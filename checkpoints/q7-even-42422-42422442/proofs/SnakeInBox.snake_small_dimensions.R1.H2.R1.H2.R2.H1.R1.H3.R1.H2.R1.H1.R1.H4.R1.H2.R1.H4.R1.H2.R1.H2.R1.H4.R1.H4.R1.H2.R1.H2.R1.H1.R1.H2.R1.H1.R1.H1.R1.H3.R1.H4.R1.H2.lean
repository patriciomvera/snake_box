import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s28010 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620398997528) (lf 57349) (lf 57349)) (node (lf 18144022421519) (lf 7896071240443822080028) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953559221) (lf 12885540928) (lf 12953559221) (lf 12953559221)) (node (lf 138554371817644) (lf 1130534361507938372) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 13355901063) (lf 1597608) (lf 13355901063) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 105563719991326) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630345) (lf 1130494775062216712) (lf 1630345) (lf 1630345)) (node (lf 2056427) (lf 1071934784021987342) (lf 2056427) (lf 2056427))) (node (node (lf 96217938911367) (lf 639043) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260774) (lf 7822230229749414133804) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 794649) (lf 1107970730014720014) (lf 794649) (lf 794649)) (node (lf 3195173) (lf 140753863868448) (lf 3195173) (lf 3195173))) (node (node (lf 118207768879239) (lf 819738701508034584) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015642742935) (lf 1135002771931267118) (lf 105015642742935) (lf 105015642742935)) (node (lf 8929278100447367282850) (lf 1098968479434702884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178841))) (node (node (node (lf 1335431) (lf 878297595318222876) (lf 1335431) (lf 1335431)) (node (lf 53328528793625) (lf 116558702215196) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228243487) (lf 963886874261880908) (lf 4228243487) (lf 4228243487)) (node (lf 62129722695729) (lf 140750777180230) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11342520453) (lf 819750800632234030) (lf 11342520453) (lf 11342520453)) (node (lf 1044928033423917192) (lf 9298122870339612098590) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939107644646129676) (lf 1107970729612066824) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17249042624) (lf 1153011674492731412) (lf 17249042624) (lf 17249042624))) (node (node (lf 7748434236364146507923) (lf 1335392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 9298023798844391161900) (lf 12282388627) (lf 12282388627)) (node (lf 1826971) (lf 1062934734143586324) (lf 1826971) (lf 1826971)) (node (lf 3506479) (lf 140748628820006) (lf 3506479) (lf 3506479))) (node (node (lf 1677910037) (lf 1134990677303361560) (lf 1677910037) (lf 1677910037)) (node (lf 11511056563710617616408) (lf 954862082686812212) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15906676933) (lf 1130537658029604902) (lf 15906676933) (lf 15906676933)) (lf 3211625))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 92369580851230) (lf 1466531) (lf 1466531)) (node (lf 141300197728441) (lf 14362001486) (lf 141300197728441) (lf 141300197728441)) (node (lf 139104664576213) (lf 1108015258624950299) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7453250302387237781643) (lf 98966986031156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 954858789789138990) (lf 59926672416781) (lf 59926672416781)) (node (lf 7852433477) (lf 882790748511567884) (lf 7852433477) (lf 7852433477)) (node (lf 3227913) (lf 1153052356557783062) (lf 3227913) (lf 3227913))) (node (node (lf 86321931657349) (lf 756691609017630744) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517816152213) (lf 963864885774172204) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241755165) (lf 1044920335768289302) (lf 6241755165) (lf 6241755165)) (node (lf 3473723) (lf 140753326932016) (lf 3473723) (lf 3473723))) (node (node (lf 101715094462613) (lf 864783497901375516) (lf 101715094462613) (lf 101715094462613)) (node (lf 499755) (lf 138550545711156) (lf 499755) (lf 499755)) (node (lf 15638257863) (lf 138004547862576) (lf 15638257863) (lf 15638257863)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 10940039198) (lf 1543577607) (lf 1543577607)) (node (lf 8412526037914533249156) (lf 810734799445983262) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042086981) (lf 917600) (lf 55531042086981) (lf 55531042086981)) (node (lf 1112522164304265398) (lf 8781388844198808289288) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 95118293049477) (lf 105564055797824) (lf 95118293049477) (lf 95118293049477)) (node (lf 34637904994343) (lf 11275075662) (lf 34637904994343) (lf 34637904994343)) (node (lf 47834326425623) (lf 738675560569667598) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 17180262432) (lf 3211543) (lf 3211543))) (node (node (lf 30238650343447) (lf 774702705234247704) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772796967) (lf 7822284274044454305838) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 130852286480416) (lf 843877) (lf 843877)) (node (lf 3162439) (lf 1153052359779008582) (lf 3162439) (lf 3162439))) (node (node (lf 1269899) (lf 783712102304301084) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 1135007169977778230) (lf 2056371) (lf 2056371)) (node (lf 16040960235) (lf 1130531062167699512) (lf 16040960235) (lf 16040960235)) (lf 92369177829400)))) (node (node (node (node (lf 155655) (lf 1134996726496591896) (lf 155655) (lf 155655)) (node (lf 86441664369572614550798350) (lf 85767142080540) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685058221) (lf 9298113881832055013440) (lf 12685058221) (lf 12685058221)) (node (lf 62129856897071) (lf 1130538759554515012) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1188963496369373188) (lf 864785697394393132) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8486322024707295297670) (lf 10603823134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15637979273) (lf 1130504670667014152) (lf 15637979273) (lf 15637979273)) (node (lf 14020088513050675216444) (lf 140747018207246) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1171593) (lf 1135023667417153620) (lf 1171593) (lf 1171593)) (node (lf 35737416622125) (lf 9297969755648862617644) (lf 35737416622125) (lf 35737416622125)) (node (lf 761883) (lf 747682760227078164) (lf 761883) (lf 761883)) (node (lf 3162407) (lf 882795691481890852) (lf 3162407) (lf 3162407))) (node (node (lf 100615985488007) (lf 864774697781821464) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 7896026217641687826484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258181) (lf 137999849750566) (lf 7047258181) (lf 7047258181)) (lf 3473755))) (node (node (node (lf 1597579) (lf 107212853313564) (lf 1597579) (lf 1597579)) (node (lf 53330676293661) (lf 117658213859356) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292335) (lf 14227767372) (lf 12819292335) (lf 12819292335)) (node (lf 7986913395) (lf 1130534363923857512) (lf 7986913395) (lf 7986913395))) (node (node (lf 11342520453) (lf 107214061273134) (lf 11342520453) (lf 11342520453)) (node (lf 3154485291) (lf 1134993975838375966) (lf 3154485291) (lf 3154485291)) (node (lf 52232104501263) (lf 698136016963354636) (lf 52232104501263) (lf 52232104501263)) (node (lf 3162371) (lf 9076870022348193775636) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 1335408) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325255864371) (lf 963864884029259820) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056395) (lf 1098963531162615828) (lf 2056395) (lf 2056395)) (node (lf 3244337) (lf 1153051258119880742) (lf 3244337) (lf 3244337))) (node (node (lf 1677910025) (lf 756691609286066204) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719529) (lf 12080218164) (lf 106115288719529) (lf 106115288719529)) (node (lf 15369543845) (lf 140754334040102) (lf 15369543845) (lf 15369543845)) (lf 3244397))) (node (node (node (lf 10000343173) (lf 878296495940796446) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 774706002426953758) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441922748) (lf 9298122900026426048596) (lf 140750441922748) (lf 140750441922748)) (node (lf 139104664330421) (lf 1099009161364930670) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 24740957888517) (lf 12080144436) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739125901) (lf 954862088324022324) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704470204565) (lf 1130531059214909452) (lf 134704470204565) (lf 134704470204565)) (node (lf 3178765) (lf 1098968476816801824) (lf 3178765) (lf 3178765))) (node (node (lf 117108257235077) (lf 711652311524687896) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973625493) (lf 1135001672419639340) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353181) (lf 1130534358420930582) (lf 16980353181) (lf 16980353181)) (node (lf 3375425) (lf 8781695115361749106744) (lf 3375425) (lf 3375425))) (node (node (lf 84122707067016) (lf 11275567132) (lf 84122707067016) (lf 84122707067016)) (node (lf 94905178124558540946620442) (lf 864791191529979958) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16040911015) (lf 134150821412912) (lf 16040911015) (lf 16040911015)) (lf 3441021))) (node (node (node (lf 2617368583) (lf 107213927809068) (lf 2617368583) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 9297969747952281223198) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295801989) (lf 90170356359204) (lf 14295801989) (lf 14295801989)) (node (lf 974953) (lf 140746615554056) (lf 974953) (lf 974953))) (node (node (lf 43432789794827) (lf 12885450816) (lf 43432789794827) (lf 43432789794827)) (node (lf 25841409253391) (lf 14362673238) (lf 25841409253391) (lf 25841409253391)) (node (lf 999917328870719638) (lf 828747553117241358) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3440925) (lf 1107993268392067104) (lf 3440925) (lf 3440925))) (node (node (lf 30238650327047) (lf 7822203197156533583896) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424767508503) (lf 105564793733166) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990885) (lf 17181138976) (lf 1990885) (lf 1990885)) (node (lf 3293511) (lf 9076870070726705397868) (lf 3293511) (lf 3293511))) (node (node (lf 85837127537679366701088780) (lf 95667980976156) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227824150015983770) (lf 105558351380544) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1941613) (lf 1098979474550980664) (lf 1941613) (lf 1941613)) (lf 878296495538143256)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087473688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 1134992876326453276) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16980091053) (lf 117660629778496) (lf 16980091053) (lf 16980091053)) (node (lf 131407344877742) (lf 1062958374113345606) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 145137145552902) (lf 107213927071788) (lf 145137145552902) (lf 145137145552902)) (node (lf 128105521160359) (lf 10603839518) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302214667) (lf 1130512367248523272) (lf 5302214667) (lf 5302214667)) (node (lf 141304224719037) (lf 1153052356020912142) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1543675923) (lf 1135024762163740707) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381430828) (lf 7896026213243641315372) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1827037) (lf 828747553519894548) (lf 1827037) (lf 1827037)) (node (lf 3375405) (lf 1071946878650023972) (lf 3375405) (lf 3375405))) (node (node (lf 7895918115861830975622) (lf 963853888912998424) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655861) (lf 864790089602433076) (lf 3825655861) (lf 3825655861)) (node (lf 7852564549) (lf 891803996086911014) (lf 7852564549) (lf 7852564549)) (lf 3408225))) (node (node (node (lf 1089541) (lf 963877533110681628) (lf 1089541) (lf 1089541)) (node (lf 10625756967207516225560) (lf 10469900316) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35737953509409) (lf 7516979276) (lf 35737953509409) (lf 35737953509409)) (node (lf 16309182643) (lf 1130538761970434152) (lf 16309182643) (lf 16309182643))) (node (node (lf 11342651529) (lf 95668451278894) (lf 11342651529) (lf 11342651529)) (node (lf 15772000427) (lf 810742502201393196) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 1130485979237498892) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 891795194289324054) (lf 3227907) (lf 3227907))) (node (node (lf 46732801187861) (lf 5829873772398985314328) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864357) (lf 11543347244) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321749) (lf 1130494776001740822) (lf 6510321749) (lf 6510321749)) (node (lf 3424565) (lf 1107986671322202160) (lf 3424565) (lf 3424565))) (node (node (lf 31337759285257) (lf 711654508266242076) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 954862083492184116) (lf 106115288703129) (lf 106115288703129)) (node (lf 7047274535) (lf 107762541953072) (lf 7047274535) (lf 7047274535)) (lf 3375473))) (node (node (node (lf 11074117765) (lf 89620801486878) (lf 11074117765) (lf 11074117765)) (node (lf 95119098552453) (lf 94568603549726) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 14227865684) (lf 581699) (lf 581699)) (node (lf 1103514964915290292) (lf 140753461534830) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9887797112474035109892) (lf 100066497495094) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 846771849111306380) (lf 100066833203254) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098995421161226388) (lf 1098955282677194764) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244303) (lf 1071947978161569824) (lf 3244303) (lf 3244303))) (node (node (lf 117110136348821) (lf 810740302104395800) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702322458773) (lf 810743596881182766) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338079) (lf 10402267168) (lf 6510338079) (lf 6510338079)) (node (lf 3522881) (lf 9003083065844430651448) (lf 3522881) (lf 3522881))) (node (node (lf 101165338624136) (lf 7084324429206577840156) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548443) (lf 100062001201206) (lf 1548443) (lf 1548443)) (node (lf 9076870068535266164902) (lf 17180262427) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3383707))) (node (node (node (lf 4765048839) (lf 11275624524) (lf 4765048839) (lf 4765048839)) (node (lf 100617059377319) (lf 100066161770526) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027664488512300269574) (lf 698134917183275016) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852597305) (lf 1153051256106614792) (lf 7852597305) (lf 7852597305))) (node (node (lf 9961448981879698046982) (lf 10939531340) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 91276186993368266130636814) (lf 138549740404848) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9076798001593970114710) (lf 1130512367651176462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3359007) (lf 1108013059601661984) (lf 3359007) (lf 3359007))) (node (node (lf 84023517546404981246148614) (lf 6715425574329711493144) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93694038668630720082395158) (lf 95665028448302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990887) (lf 137999715532836) (lf 1990887) (lf 1990887)) (node (lf 3457357) (lf 1153056760375722092) (lf 3457357) (lf 3457357))) (node (node (lf 103914386137229) (lf 7084369465202851627036) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 105560633081920) (lf 4362575901) (lf 4362575901)) (node (lf 62129722466349) (lf 140754334187576) (lf 62129722466349) (lf 62129722466349)) (lf 864780748853870616)))) (node (node (node (node (lf 1335429) (lf 107213659275292) (lf 1335429) (lf 1335429)) (node (lf 18144022470681) (lf 85769423798300) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592303) (lf 12885819456) (lf 4362592303) (lf 4362592303)) (node (lf 131407344877742) (lf 1098987171132375110) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1122439) (lf 1135001675037114412) (lf 1122439) (lf 1122439)) (node (lf 128104447385737) (lf 9298113863140357341214) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 1071941932593037320) (lf 59928551661581) (lf 59928551661581)) (node (lf 9445872513899808129212) (lf 1098959680723746836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (node (lf 7717969971) (lf 864785691555921964) (lf 7717969971) (lf 7717969971)) (node (lf 1810587) (lf 891797948303196180) (lf 1810587) (lf 1810587)) (node (lf 3506477) (lf 9076861023945032040484) (lf 3506477) (lf 3506477))) (node (node (lf 7896026205551422750854) (lf 116558433779736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542169) (lf 864790092018352180) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443580645) (lf 1062940781927301158) (lf 16443580645) (lf 16443580645)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 107212853608476) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 864783498035593246) (lf 417827) (lf 417827)) (node (lf 11806208975238779502624) (lf 917580) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 8389566517) (lf 1130534364192292972) (lf 8389566517) (lf 8389566517))) (node (node (lf 9597722763) (lf 13087653934) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 963864889532268588) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1130494775330652172) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 1062931982679670806) (lf 3514795) (lf 3514795))) (node (node (lf 99516071190675) (lf 7822122132363240767512) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 954857685445673004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241820749) (lf 1130504671606538262) (lf 6241820749) (lf 6241820749)) (node (lf 3277113) (lf 1108013059601662000) (lf 3277113) (lf 3277113))) (node (node (lf 2214797321) (lf 711654510547943452) (lf 2214797321) (lf 2214797321)) (node (lf 833265998702641304) (lf 117659824472116) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7986798631) (lf 127553751547952) (lf 7986798631) (lf 7986798631)) (lf 3539313))) (node (node (node (lf 13221798021) (lf 89620801650718) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565637) (lf 7895990176750040891422) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 1135024762163953750) (lf 1630403) (lf 1630403)) (node (lf 135805928259766) (lf 6789068426640514777096) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 95118293049483) (lf 1135007172595253302) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 105564391342144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151175) (lf 1130538755796418572) (lf 5839151175) (lf 5839151175)) (node (lf 3195157) (lf 129749620228128) (lf 3195157) (lf 3195157))) (node (node (lf 7822230218758660702340) (lf 92369178066968) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 819750796135940142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14967038111) (lf 138001997414432) (lf 14967038111) (lf 14967038111)) (node (lf 3227973) (lf 9076861041537218084932) (lf 3227973) (lf 3227973))) (node (node (lf 221203) (lf 9297933718055750565916) (lf 221203) (lf 221203)) (node (lf 1564827) (lf 954863183003811894) (lf 1564827) (lf 1564827)) (node (lf 15638241449) (lf 1130511270958104632) (lf 15638241449) (lf 15638241449)) (lf 711652308504789016))) (node (node (node (lf 10134610055) (lf 11275624560) (lf 10134610055) (lf 10134610055)) (node (lf 127005875314855) (lf 7896071241543333707806) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035945575395639430) (lf 698140414741495816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1007731) (lf 1107962482066194444) (lf 1007731) (lf 1007731))) (node (node (lf 10671480967) (lf 1335372) (lf 10671480967) (lf 10671480967)) (node (lf 131403384971431) (lf 7822203208151649861676) (lf 131403384971431) (lf 131403384971431)) (node (lf 712729) (lf 1071941932995690510) (lf 712729) (lf 712729)) (node (lf 3490079) (lf 140753326932000) (lf 3490079) (lf 3490079))) (node (node (lf 87421443301511) (lf 9297969744653746339864) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107859607) (lf 116559910174766) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925315) (lf 1130512369127571492) (lf 1925315) (lf 1925315)) (lf 3408207)) (node (node (lf 990895282651873428) (lf 100066027552796) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107765) (lf 963875879145553984) (lf 8389107765) (lf 8389107765)) (node (lf 139104127590573) (lf 1130531062973005892) (lf 139104127590573) (lf 139104127590573)) (lf 107212584894488))))) (node (node (node (node (node (lf 90117) (lf 107212585041944) (lf 90117) (lf 90117)) (node (lf 86440483642843358226989070) (lf 864776896805077020) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953559213) (lf 7896161332227578953792) (lf 12953559213) (lf 12953559213)) (node (lf 1135037413930598572) (lf 1098986071620747332) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13356032135) (lf 783720904101576748) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 86866653708318) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15637995657) (lf 85221278351368) (lf 15637995657) (lf 15637995657)) (node (lf 2072701) (lf 1107963581577822222) (lf 2072701) (lf 2072701))) (node (node (lf 783713206178758790) (lf 1597518) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071952929991475342) (lf 7896017206044386557996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1549291054145634328) (lf 1130538755930636302) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3227941) (lf 140753998102560) (lf 3227941) (lf 3227941))) (node (node (lf 118209782161559) (lf 100065759117336) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 11677728814) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876069) (lf 1107975678689460260) (lf 1876069) (lf 1876069)) (lf 3211609))) (node (node (node (lf 1597575) (lf 810737553593761820) (lf 1597575) (lf 1597575)) (node (lf 53330676293663) (lf 963856088607408156) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575607) (lf 116554675683404) (lf 12953575607) (lf 12953575607)) (node (lf 1657386792662171752) (lf 1062977065811017832) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1122437) (lf 864786796906020910) (lf 1122437) (lf 1122437)) (node (lf 1044936279962468488) (lf 117658348077086) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197556295) (lf 1130538755527983112) (lf 61028197556295) (lf 61028197556295)) (node (lf 17249042624) (lf 1062930883168043028) (lf 17249042624) (lf 17249042624))) (node (node (lf 1220629) (lf 786499) (lf 1220629) (lf 1220629)) (node (lf 16308953267) (lf 105564659515436) (lf 16308953267) (lf 16308953267)) (node (lf 1728715) (lf 1130533258775068692) (lf 1728715) (lf 1728715)) (node (lf 3522863) (lf 1153022670817132582) (lf 3522863) (lf 3522863))) (node (node (lf 18143619768329) (lf 10201333784) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719541) (lf 98962489573428) (lf 106115288719541) (lf 106115288719541)) (node (lf 15906676901) (lf 1107976778201088038) (lf 15906676901) (lf 15906676901)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 92369916772382) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 11275583518) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 786510) (lf 106115624304824) (lf 106115624304824)) (node (lf 139104664576181) (lf 1108015261108060268) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1155085) (lf 1135006073083625524) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 95668786692142) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704818709) (lf 891797947766325260) (lf 5704818709) (lf 5704818709)) (node (lf 3260681) (lf 747687700647411744) (lf 3260681) (lf 3260681))) (node (node (lf 99516339658901) (lf 7084261376612771282968) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702322573477) (lf 9298122878036193493036) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369885) (lf 1130531059885998102) (lf 8389369885) (lf 8389369885)) (node (lf 3506491) (lf 140753461166128) (lf 3506491) (lf 3506491))) (node (node (lf 101715094462601) (lf 954855490448949276) (lf 101715094462601) (lf 101715094462601)) (node (lf 516147) (lf 864791189114060854) (lf 516147) (lf 516147)) (node (lf 15638257831) (lf 130852286480432) (lf 15638257831) (lf 15638257831)) (lf 3375485))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113556504708) (lf 810734799580200990) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940561512599404548) (lf 16912449632) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986913385) (lf 1153011673687425032) (lf 7986913385) (lf 7986913385))) (node (node (lf 774704907278172292) (lf 105564055928896) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941189316623) (lf 963886879764824148) (lf 26941189316623) (lf 26941189316623)) (node (lf 65426780905495) (lf 747682759824424974) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 1107986671322202144) (lf 3277079) (lf 3277079))) (node (node (lf 47832447000599) (lf 94568200896536) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796951) (lf 864786792409727022) (lf 31339772796951) (lf 31339772796951)) (node (lf 106994141370981130044981282) (lf 135247849324571) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211591) (lf 9076861061328427384936) (lf 3211591) (lf 3211591))) (node (node (lf 1286173) (lf 783712103512260636) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 12214599734) (lf 1400987) (lf 1400987)) (node (lf 15906726091) (lf 1062950677531951160) (lf 15906726091) (lf 15906726091)) (lf 107213659242520)))) (node (node (node (node (lf 548871) (lf 1135014318682636312) (lf 548871) (lf 548871)) (node (lf 86441664369572064459407374) (lf 963856087936237596) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058205) (lf 116561118134336) (lf 12685058205) (lf 12685058205)) (node (lf 62129856700463) (lf 140750642962500) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1188963496369373188) (lf 878307491996762156) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101716168335525) (lf 954849988058923038) (lf 101716168335525) (lf 101716168335525)) (node (lf 1908873) (lf 882790748243132424) (lf 1908873) (lf 1908873)) (node (lf 14020088513050138345532) (lf 8781478919489890746382) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1155209) (lf 14228414548) (lf 1155209) (lf 1155209)) (node (lf 62125695688749) (lf 98967589650476) (lf 62125695688749) (lf 62125695688749)) (node (lf 1007711) (lf 1130494775867523092) (lf 1007711) (lf 1007711)) (node (lf 3211559) (lf 891802890870849572) (lf 3211559) (lf 3211559))) (node (node (lf 118208171532423) (lf 105563317338136) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515577) (lf 819754094670823476) (lf 1515577) (lf 1515577)) (node (lf 7047258149) (lf 1130504672680280102) (lf 7047258149) (lf 7047258149)) (lf 3539291))) (node (node (node (lf 1335443) (lf 89620667285532) (lf 1335443) (lf 1335443)) (node (lf 53330676293657) (lf 1134992876326617116) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292319) (lf 117655261069388) (lf 12819292319) (lf 12819292319)) (node (lf 16577896691) (lf 1099005862830047336) (lf 16577896691) (lf 16577896691))) (node (node (lf 11342651529) (lf 107214061289518) (lf 11342651529) (lf 11342651529)) (node (lf 90068884478223274941366282) (lf 10604118046) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197523471) (lf 698139315498287116) (lf 61028197523471) (lf 61028197523471)) (node (lf 3187075) (lf 1153055654958497812) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 16912769148) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 94564443062316) (lf 29140480991253) (lf 29140480991253)) (node (lf 1663131) (lf 1130538756333289492) (lf 1663131) (lf 1663131)) (node (lf 3309873) (lf 1153052357631524902) (lf 3309873) (lf 3309873))) (node (node (lf 3825410071) (lf 6420178592157042720796) (lf 3825410071) (lf 3825410071)) (node (lf 106115288719513) (lf 98962489589812) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892455) (lf 101165472088112) (lf 1892455) (lf 1892455)) (lf 3309933))) (node (node (node (lf 11074084997) (lf 783715955963707422) (lf 11074084997) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 7895981169550786134046) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441922744) (lf 117661971955796) (lf 140750441922744) (lf 140750441922744)) (node (lf 1135041812513980628) (lf 1130537662861443182) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 42333143932933) (lf 13087703092) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915460010125) (lf 98967321575476) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364932) (lf 1062934733606715404) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195149) (lf 1107975676205760544) (lf 3195149) (lf 3195149))) (node (node (lf 117110136316053) (lf 86871619387416) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 11543511084) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826911) (lf 1098963531296833558) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 9003074058645175894072) (lf 3408193) (lf 3408193))) (node (node (lf 101165338640532) (lf 6420241642551826022428) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564861) (lf 9298023804341949300790) (lf 1564861) (lf 1564861)) (node (lf 16577781959) (lf 138005084799024) (lf 16577781959) (lf 16577781959)) (lf 3473789))) (node (node (node (lf 4764852231) (lf 95668787241006) (lf 4764852231) (lf 4764852231)) (node (lf 10847144912193109418018) (lf 98966650126366) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15369543813) (lf 107762542403652) (lf 15369543813) (lf 15369543813)) (node (lf 7986815033) (lf 8781532959386884407304) (lf 7986815033) (lf 7986815033))) (node (node (lf 43433863536651) (lf 13087801408) (lf 43433863536651) (lf 43433863536651)) (node (lf 61026049810471) (lf 11275206752) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951382) (lf 882790748645785614) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3473693) (lf 140750642249760) (lf 3473693) (lf 3473693))) (node (node (lf 47832447049751) (lf 783709904489005080) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 95663954690094) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876163) (lf 17181925408) (lf 1876163) (lf 1876163)) (node (lf 3342663) (lf 1153052362329145452) (lf 3342663) (lf 3342663))) (node (node (lf 85837127663781805736280084) (lf 810733701276532764) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 954868679756578880) (lf 1548349) (lf 1548349)) (node (lf 68727060930667) (lf 1130537659237564472) (lf 68727060930667) (lf 68727060930667)) (lf 783715955561054232)))) (node (node (node (node (lf 1106053) (lf 734173611149213724) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 10469605404) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980091037) (lf 1135012667535917120) (lf 16980091037) (lf 16980091037)) (node (lf 131407344877742) (lf 1130533262130511942) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 145137145552900) (lf 954870334929666092) (lf 145137145552900) (lf 145137145552900)) (node (lf 128104447402121) (lf 7896161313535881281566) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 1044920334828765192) (lf 15772246155) (lf 15772246155)) (node (lf 141304224653533) (lf 1153056754067488782) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 82814444134824463330082835) (lf 1135024766928781398) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1369155862660497452) (lf 819749697698054188) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1810643) (lf 1130504671472320532) (lf 1810643) (lf 1810643)) (node (lf 3391789) (lf 1098968476816900132) (lf 3391789) (lf 3391789))) (node (node (lf 7896026205551489900690) (lf 10201186328) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 864790089736650804) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564517) (lf 1130512369261789222) (lf 7852564517) (lf 7852564517)) (lf 3473761))) (node (node (node (lf 872488965) (lf 89620667432988) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 138548935098396) (lf 303139) (lf 303139)) (node (lf 96716463925156082222497824) (lf 138546787385420) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 2007157) (lf 140753058881640) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 107214061568046) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 819749701456150572) (lf 11745452171) (lf 11745452171)) (node (lf 5704933395) (lf 85221546655756) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 1107967979624333334) (lf 3260675) (lf 3260675))) (node (node (lf 83418980732527781374738436) (lf 756690509505986584) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325255864341) (lf 94564443078700) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321741) (lf 85222217875478) (lf 6510321741) (lf 6510321741)) (node (lf 3359031) (lf 140749836845104) (lf 3359031) (lf 3359031))) (node (node (lf 1677893641) (lf 7822131141761518780444) (lf 1677893641) (lf 1677893641)) (node (lf 101716973658265) (lf 9298113875234985246772) (lf 101716973658265) (lf 101716973658265)) (node (lf 7449927751) (lf 138001863180336) (lf 7449927751) (lf 7449927751)) (lf 3408241))) (node (node (node (lf 13221601413) (lf 107212987531294) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063557) (lf 7084333437505344225310) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 14227996756) (lf 614467) (lf 614467)) (node (lf 1135041811574325428) (lf 140754334679156) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 9887797121270128132100) (lf 963870386754863158) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1062952877763674276) (lf 100066833334326) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002017000365523092) (lf 1098963530625744908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3490067) (lf 1107976775717404704) (lf 3490067) (lf 3490067))) (node (node (lf 6641530511650192507012) (lf 864783497632940056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 98967723868206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376054863) (lf 8254783520) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 1153052358839484472) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 774704902915325980) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 12214435894) (lf 2056381) (lf 2056381)) (node (lf 1908841) (lf 17181138992) (lf 1908841) (lf 1908841)) (lf 734172511369134104))) (node (node (node (lf 9597689991) (lf 116561320149076) (lf 9597689991) (lf 9597689991)) (node (lf 96218610196615) (lf 864777994974527518) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736546106338197510) (lf 1130480481410842632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 958521) (lf 1153052355618258952) (lf 958521) (lf 958521))) (node (node (lf 9961593105863866925062) (lf 13087014988) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 91277957880799342247591950) (lf 1376368) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6510272597) (lf 1044920335231418382) (lf 6510272597) (lf 6510272597)) (node (lf 3408159) (lf 140753058463776) (lf 3408159) (lf 3408159))) (node (node (lf 87421443301523) (lf 7084360455804573614104) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 1135002771931119662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892547) (lf 828752501791981604) (lf 1892547) (lf 1892547)) (node (lf 3490125) (lf 1153055660998295662) (lf 3490125) (lf 3490125))) (node (node (lf 121506572181645) (lf 7896026204447548293148) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140541) (lf 1135012667535753280) (lf 8389140541) (lf 8389140541)) (node (lf 68726792233005) (lf 891820488761327684) (lf 68726792233005) (lf 68726792233005)) (lf 89620398833688)))) (node (node (node (node (lf 1597573) (lf 774708756574732316) (lf 1597573) (lf 1597573)) (node (lf 35736342749213) (lf 1134992876326469660) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592287) (lf 138551351017536) (lf 4362592287) (lf 4362592287)) (node (lf 62129856946281) (lf 1130537660177088582) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92919001325703) (lf 11544059948) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160329) (lf 116558836432926) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285601153092) (lf 1130534357481406472) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9335178535360133824700) (lf 1107966880112705556) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013723795) (lf 10939662432) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 7896071249239915102252) (lf 12282405043) (lf 12282405043)) (node (lf 1827027) (lf 1130512368053829652) (lf 1827027) (lf 1827027)) (node (lf 3522861) (lf 1153051257985663012) (lf 3522861) (lf 3522861))) (node (node (lf 1253401) (lf 963853890657894424) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 9298023803242437673012) (lf 4362543157) (lf 4362543157)) (node (lf 15638241477) (lf 1130533259983028262) (lf 15638241477) (lf 15638241477)) (lf 3162467))) (node (node (node (lf 1409392645) (lf 1134996726765027356) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 954855490583167006) (lf 1351843) (lf 1351843)) (node (lf 11806208975238511067168) (lf 16912449612) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852433461) (lf 1099008059235991579) (lf 7852433461) (lf 7852433461))) (node (node (lf 11476770955) (lf 819754099167117364) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131685) (lf 94569275064364) (lf 26941055131685) (lf 26941055131685)) (node (lf 1744981) (lf 85221546786828) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 140747555078166) (lf 3547567) (lf 3547567))) (node (node (lf 117108257235091) (lf 7895909108658213191704) (lf 117108257235091) (lf 117108257235091)) (node (lf 93091568025198314593337364) (lf 954857686519414828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389369941) (lf 882790749182656534) (lf 8389369941) (lf 8389369941)) (node (lf 3359035) (lf 1071986461069115440) (lf 3359035) (lf 3359035))) (node (node (lf 3825475609) (lf 9297870667660967264284) (lf 3825475609) (lf 3825475609)) (node (lf 864792845495894168) (lf 1135006070466150452) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6912794663) (lf 138004279394352) (lf 6912794663) (lf 6912794663)) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 107212987695134) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6641602578041397330052) (lf 783713203023888414) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663171) (lf 14362214486) (lf 1663171) (lf 1663171)) (node (lf 135805928128694) (lf 1107960283042938888) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10537246853) (lf 12215148598) (lf 10537246853) (lf 10537246853)) (node (lf 1062952877763625100) (lf 11274928204) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7986667591) (lf 140747891376140) (lf 7986667591) (lf 7986667591)) (node (lf 3227925) (lf 130849266073632) (lf 3227925) (lf 3227925))) (node (node (lf 7822230220957683957892) (lf 92369178198040) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857884217955877012) (lf 100067235512366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967029918) (lf 127553751547936) (lf 14967029918) (lf 14967029918)) (node (lf 3260741) (lf 1153051260133146692) (lf 3260741) (lf 3260741))) (node (node (lf 1286299) (lf 94568469331996) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 116560447045686) (lf 2056383) (lf 2056383)) (node (lf 128108541542568) (lf 891813891691561016) (lf 128108541542568) (lf 128108541542568)) (lf 878288798956634136))) (node (node (node (lf 11208351879) (lf 13087604848) (lf 11208351879) (lf 11208351879)) (node (lf 127004935774343) (lf 864777996316704798) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630405) (lf 85221278220296) (lf 1630405) (lf 1630405)) (node (lf 1007723) (lf 9076861010750892507148) (lf 1007723) (lf 1007723))) (node (node (lf 11745222791) (lf 622659) (lf 11745222791) (lf 11745222791)) (node (lf 131404458746023) (lf 783720899605282860) (lf 131404458746023) (lf 131404458746023)) (node (lf 794709) (lf 1071934784895041550) (lf 794709) (lf 794709)) (node (lf 3522847) (lf 1108016358136594464) (lf 3522847) (lf 3522847))) (node (node (lf 100615985504407) (lf 98966247473176) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 963865984212058158) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925283) (lf 1044925283906158628) (lf 1925283) (lf 1925283)) (lf 3457359)) (node (node (lf 990895282651873420) (lf 864776895462899740) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 105559559356480) (lf 4094009373) (lf 4094009373)) (node (lf 138554371817700) (lf 1062957274601717828) (lf 138554371817700) (lf 138554371817700)) (lf 954846689523949592))))) (node (node (node (node (node (lf 548869) (lf 89620399128600) (lf 548869) (lf 548869)) (node (lf 86441664234464075638292494) (lf 9298023790048298139676) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12953559197) (lf 954868680561950784) (lf 12953559197) (lf 12953559197)) (node (lf 138554371768492) (lf 1130537660042870852) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 7305658333200028598407) (lf 878297596391964716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 86867861667870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1908933) (lf 137997836484616) (lf 1908933) (lf 1908933)) (node (lf 14020088513050675347548) (lf 8781397854696597929998) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 9597722761) (lf 963886881576763476) (lf 9597722761) (lf 9597722761)) (node (lf 1071961176664260750) (lf 810742497369554988) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778333) (lf 698140415546802196) (lf 778333) (lf 778333)) (node (lf 3309861) (lf 747687701318516772) (lf 3309861) (lf 3309861))) (node (node (lf 100615985488019) (lf 864774696573861912) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 138550143057966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315726437) (lf 140748495478820) (lf 7315726437) (lf 7315726437)) (lf 3359067))) (node (node (node (lf 1204363) (lf 864780749122306076) (lf 1204363) (lf 1204363)) (node (lf 35736342732825) (lf 963856089681149980) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575599) (lf 116555749425228) (lf 12953575599) (lf 12953575599)) (node (lf 1657386792662171696) (lf 1130533264412213352) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 92919001325701) (lf 95662612267043) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 1134993975838244894) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 43435743043599) (lf 140747891343368) (lf 43435743043599) (lf 43435743043599)) (node (lf 2105536) (lf 140747420860436) (lf 2105536) (lf 2105536))) (node (node (lf 15944596496403) (lf 1597536) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 94563235102764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 1071941933398343700) (lf 2056403) (lf 2056403)) (node (lf 3178801) (lf 8560181054193896308774) (lf 3178801) (lf 3178801))) (node (node (lf 2214797335) (lf 10201464856) (lf 2214797335) (lf 2214797335)) (node (lf 101717107974313) (lf 98963563315252) (lf 101717107974313) (lf 101717107974313)) (node (lf 16443547845) (lf 1130538757541249062) (lf 16443547845) (lf 16443547845)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 107213659291678) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 6420241643651337650206) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231151800) (lf 917582) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104664461525) (lf 1108015258960576620) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 24740957888523) (lf 1135014320561684532) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421238059478307651620) (lf 819754099502661684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 64327135043605) (lf 1130512367516958732) (lf 64327135043605) (lf 64327135043605)) (node (lf 3293449) (lf 90163174998048) (lf 3293449) (lf 3293449))) (node (node (lf 117108525703317) (lf 7895918115857467949080) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322573461) (lf 117659287601196) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353237) (lf 1062934734277804054) (lf 16980353237) (lf 16980353237)) (node (lf 3522875) (lf 140753863868464) (lf 3522875) (lf 3522875))) (node (node (lf 101715094446217) (lf 92369446502428) (lf 101715094446217) (lf 101715094446217)) (node (lf 516139) (lf 864791189248278582) (lf 516139) (lf 516139)) (node (lf 16577847527) (lf 130850138996784) (lf 16577847527) (lf 16577847527)) (lf 3391869))) (node (node (node (lf 4764803079) (lf 13087522846) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 810734800788160542) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 16912449648) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 974965) (lf 1062924286098276360) (lf 974965) (lf 974965))) (node (node (lf 1171471) (lf 1135012670153392192) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 116559507619924) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804116066455) (lf 1130494775464869902) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375389) (lf 140749836845088) (lf 3375389) (lf 3375389))) (node (node (lf 30238650327059) (lf 6641611576436974796824) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 864786793483468846) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892581) (lf 135250333057056) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 1153051262549065832) (lf 3227975) (lf 3227975))) (node (node (lf 18143888187405) (lf 783712104586002460) (lf 18143888187405) (lf 18143888187405)) (node (lf 2056363) (lf 1135007169977909302) (lf 2056363) (lf 2056363)) (node (lf 15906726059) (lf 1071957876786708536) (lf 15906726059) (lf 15906726059)) (lf 774708756306296856)))) (node (node (node (node (lf 155659) (lf 10939990040) (lf 155659) (lf 155659)) (node (lf 105014031999119) (lf 85768350040092) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091061) (lf 963875880890449984) (lf 16980091061) (lf 16980091061)) (node (lf 13503521126143666995246) (lf 1044943975603830854) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 145136138895364) (lf 94568939356204) (lf 145136138895364) (lf 145136138895364)) (node (lf 92919941079177) (lf 963857187447881758) (lf 92919941079177) (lf 92919941079177)) (node (lf 127556637982856) (lf 1130511267736879112) (lf 127556637982856) (lf 127556637982856)) (node (lf 114852565098911132447113276) (lf 9076861011850404134926) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 9530605704) (lf 14227767363) (lf 9530605704) (lf 9530605704)) (node (lf 62126769446959) (lf 7084369473998944649260) (lf 62126769446959) (lf 62126769446959)) (node (lf 614427) (lf 85222083657748) (lf 614427) (lf 614427)) (node (lf 3309863) (lf 1044925280483147812) (lf 3309863) (lf 3309863))) (node (node (lf 118209782210711) (lf 963853888912982040) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 9297978767246163886132) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315693637) (lf 882796796832153638) (lf 7315693637) (lf 7315693637)) (lf 3318163))) (node (node (node (lf 1597587) (lf 107212853329948) (lf 1597587) (lf 1597587)) (node (lf 10625612834976808796184) (lf 10469769244) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819226783) (lf 1135024762163740748) (lf 12819226783) (lf 12819226783)) (node (lf 16443662515) (lf 1130537662458789992) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253513) (lf 95668451147822) (lf 1253513) (lf 1253513)) (node (lf 11745468587) (lf 138549069316126) (lf 11745468587) (lf 11745468587)) (node (lf 12322848423038629232654) (lf 1130484879725854732) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 3195139) (lf 1153056754470141972) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 16912449603) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 94565516804140) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956932425629850) (lf 738675561106538518) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375413) (lf 1044936275599491120) (lf 3375413) (lf 3375413))) (node (node (lf 18143619751945) (lf 7084261378811794538524) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107875993) (lf 98963563331636) (lf 101717107875993) (lf 101717107875993)) (node (lf 7449944167) (lf 101163324604464) (lf 7449944167) (lf 7449944167)) (lf 3162479))) (node (node (node (lf 13221568645) (lf 819744752982736926) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 774706003769131038) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441906360) (lf 116555749523540) (lf 140750441906360) (lf 140750441906360)) (node (lf 1135041812513980596) (lf 1108016360619688046) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 42334217805837) (lf 864791188308672547) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884133) (lf 98967321706548) (lf 130304812884133) (lf 130304812884133)) (node (lf 990909030104334484) (lf 1071941932861472780) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244301) (lf 140748494503968) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626117) (lf 774711505085366296) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025301) (lf 11543642156) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510338135) (lf 1130538756467507222) (lf 6510338135) (lf 6510338135)) (node (lf 3473729) (lf 9076861034940148318264) (lf 3473729) (lf 3473729))) (node (node (lf 828746454143238280) (lf 6641602571436743295004) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 105565330604086) (lf 1548467) (lf 1548467)) (node (lf 16577781927) (lf 135250333057072) (lf 16577781927) (lf 16577781927)) (lf 3506557))) (node (node (node (lf 2617434119) (lf 98967322124340) (lf 2617434119) (lf 2617434119)) (node (lf 10847144907794593103878) (lf 7822239229252087496734) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276495052932) (lf 129752774959212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974905) (lf 9003074032256896827400) (lf 974905) (lf 974905))) (node (node (lf 25840603750407) (lf 116561319460940) (lf 25840603750407) (lf 25840603750407)) (node (lf 34637770711055) (lf 138549740404832) (lf 34637770711055) (lf 34637770711055)) (node (lf 1108003719927611542) (lf 1130511268139532302) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3490077) (lf 1107994367903711264) (lf 3490077) (lf 3490077))) (node (node (lf 84022336846697872777953286) (lf 9297942723055982067736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65425170161703) (lf 95665028431918) (lf 65425170161703) (lf 65425170161703)) (node (lf 1876131) (lf 747687708499165220) (lf 1876131) (lf 1876131)) (node (lf 3375437) (lf 9076897092324469669996) (lf 3375437) (lf 3375437))) (node (node (lf 85837127663781805736280076) (lf 810733702350274588) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575925) (lf 963875879145537600) (lf 4362575925) (lf 4362575925)) (node (lf 68727060930637) (lf 1130538758749208632) (lf 68727060930637) (lf 68727060930637)) (lf 810737553325326360)))) (node (node (node (node (lf 1138821) (lf 878288799225069596) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 954848888547295260) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 12885688384) (lf 1564735) (lf 1564735)) (node (lf 16040935598) (lf 1071965573368102982) (lf 16040935598) (lf 16040935598))) (node (node (lf 10268778631) (lf 94568939651116) (lf 10268778631) (lf 10268778631)) (node (lf 101716168319113) (lf 954849988864278558) (lf 101716168319113) (lf 101716168319113)) (node (lf 128656485138570) (lf 1130531058946473992) (lf 128656485138570) (lf 128656485138570)) (node (lf 9445872513900345131196) (lf 81367081943060) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10134659219) (lf 14362632278) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 9297978762848117375020) (lf 1466419) (lf 1466419)) (node (lf 1810635) (lf 882790749048438804) (lf 1810635) (lf 1810635)) (node (lf 3440941) (lf 1107975676205858852) (lf 3440941) (lf 3440941))) (node (node (lf 7896026202252887867526) (lf 7896161310237346398232) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543159) (lf 7822284277342989189172) (lf 4362543159) (lf 4362543159)) (node (lf 6778560549) (lf 1044926383417786406) (lf 6778560549) (lf 6778560549)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 107212853477404) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 774711505488019486) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 786508) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 68727329415221) (lf 140754334580840) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1006739467) (lf 1135002774548742190) (lf 1006739467) (lf 1006739467)) (node (lf 15772016811) (lf 864785697729937452) (lf 15772016811) (lf 15772016811)) (node (lf 14430150867) (lf 738675560435449868) (lf 14430150867) (lf 14430150867)) (node (lf 3350935) (lf 140747554947094) (lf 3350935) (lf 3350935))) (node (node (lf 83418980840614172431630340) (lf 7084252369413516525592) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 11543363628) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389402717) (lf 82471626866710) (lf 8389402717) (lf 8389402717)) (node (lf 3408183) (lf 140750642249776) (lf 3408183) (lf 3408183))) (node (node (lf 3825410069) (lf 7895918118056491204636) (lf 3825410069) (lf 3825410069)) (node (lf 106115288604825) (lf 116560312827956) (lf 106115288604825) (lf 106115288604825)) (node (lf 7449927719) (lf 108862053597232) (lf 7449927719) (lf 7449927719)) (lf 3457393))) (node (node (node (lf 11074183301) (lf 89620801503262) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 783713201681711134) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 1135024762163822678) (lf 680003) (lf 680003)) (node (lf 7986667575) (lf 140753998405750) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537246859) (lf 100066497658934) (lf 10537246859) (lf 10537246859)) (node (lf 1062944631225090188) (lf 12215189558) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269653250196) (lf 1130537656284774412) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3522835) (lf 140748628738080) (lf 3522835) (lf 3522835))) (node (node (lf 7822122132367603810436) (lf 92369177919512) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857885867424759972) (lf 819750794793762862) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376054815) (lf 16844718112) (lf 6376054815) (lf 6376054815)) (node (lf 3178821) (lf 1153055657374416952) (lf 3178821) (lf 3178821))) (node (node (lf 237595) (lf 7895981168451274506268) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 100062001217590) (lf 1564851) (lf 1564851)) (node (lf 1621357445551800420) (lf 17181925424) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 878287699444989976))) (node (node (node (lf 10134560903) (lf 11275624544) (lf 10134560903) (lf 10134560903)) (node (lf 127005338443943) (lf 864777995108745246) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 698136016694919176) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 860217) (lf 1153056753664835592) (lf 860217) (lf 860217))) (node (node (lf 10671480971) (lf 10939662412) (lf 10671480971) (lf 10671480971)) (node (lf 91277957943850287122169870) (lf 6715398563727063498796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 712789) (lf 1130531059349127182) (lf 712789) (lf 712789)) (node (lf 3440927) (lf 1099008059235991584) (lf 3440927) (lf 3440927))) (node (node (lf 100615582834835) (lf 7822230218754297856024) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 11677581358) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892515) (lf 882795697320525860) (lf 1892515) (lf 1892515)) (node (lf 3539277) (lf 1153056760509939822) (lf 3539277) (lf 3539277))) (node (node (lf 846763051944411276) (lf 819740900531290140) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 12885524544) (lf 4094074925) (lf 4094074925)) (node (lf 110016382146554406048989228) (lf 1130512371275055172) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 83567984533528)))) (node (node (node (node (lf 1138823) (lf 878296495806578716) (lf 1138823) (lf 1138823)) (node (lf 53328528793629) (lf 10469621788) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228309039) (lf 138546787237964) (lf 4228309039) (lf 4228309039)) (node (lf 62129856946225) (lf 1107994370387132486) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10268778631) (lf 11543273516) (lf 10268778631) (lf 10268778631)) (node (lf 828755251310133384) (lf 963857188119035934) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249052438445024641036) (lf 1098963530357309448) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2105596) (lf 140747420729364) (lf 2105596) (lf 2105596))) (node (node (lf 14161207443) (lf 138549404860512) (lf 14161207443) (lf 14161207443)) (node (lf 12148170899) (lf 864785692898099244) (lf 12148170899) (lf 12148170899)) (node (lf 1827019) (lf 1044920335634071572) (lf 1827019) (lf 1827019)) (node (lf 3359023) (lf 1153055656032239652) (lf 3359023) (lf 3359023))) (node (node (lf 18143619768341) (lf 117657945423896) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825639449) (lf 105565196386356) (lf 3825639449) (lf 3825639449)) (node (lf 15638241445) (lf 1071947981182058534) (lf 15638241445) (lf 15638241445)) (lf 3309923))) (node (node (node (lf 2483134469) (lf 10940022812) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 963862689837924382) (lf 1368227) (lf 1368227)) (node (lf 11806208974138999439392) (lf 963886874261880910) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 68727329300533) (lf 1099008061853302892) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13624254603) (lf 98966985867316) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 94569275195436) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933445) (lf 828747552983023628) (lf 5704933445) (lf 5704933445)) (node (lf 3178761) (lf 9076861016248450646038) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626131) (lf 702645111196188696) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 9298113870836938735660) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241820701) (lf 1130511268676403222) (lf 6241820701) (lf 6241820701)) (node (lf 3391803) (lf 1099008059235991600) (lf 3391803) (lf 3391803))) (node (node (lf 3825410057) (lf 86871887822876) (lf 3825410057) (lf 3825410057)) (node (lf 864792845361676440) (lf 12080382004) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16040927463) (lf 129752774836272) (lf 16040927463) (lf 16040927463)) (lf 3449251))) (node (node (node (lf 1105927) (lf 107212987826206) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855906) (lf 95668115193886) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 138552827412566) (lf 1728707) (lf 1728707)) (node (lf 1112522164304265398) (lf 140746615422984) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 11610988677) (lf 13087719478) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 11275075660) (lf 1433647) (lf 1433647)) (node (lf 5839052823) (lf 698139315632504846) (lf 5839052823) (lf 5839052823)) (node (lf 3277077) (lf 134148203610144) (lf 3277077) (lf 3277077))) (node (node (lf 7822230220957885309060) (lf 11275534360) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424645268) (lf 864786791067549742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510338081) (lf 138004279394336) (lf 6510338081) (lf 6510338081)) (node (lf 3293509) (lf 9076861042636729712710) (lf 3293509) (lf 3293509))) (node (node (lf 1302683) (lf 7084333436405832597532) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 963870382258569270) (lf 1466539) (lf 1466539)) (node (lf 1925227) (lf 1130512370469748792) (lf 1925227) (lf 1925227)) (lf 92369177567256))) (node (node (node (lf 13355835527) (lf 138549740724348) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 864777997390446622) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637995717) (lf 738675560167014408) (lf 15637995717) (lf 15637995717)) (node (lf 2072827) (lf 747675606019473422) (lf 2072827) (lf 2072827))) (node (node (lf 11745353871) (lf 117653516173347) (lf 11745353871) (lf 11745353871)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510256153) (lf 1130534357884059662) (lf 6510256153) (lf 6510256153)) (node (lf 3244321) (lf 140753461166112) (lf 3244321) (lf 3244321))) (node (node (lf 118208171548823) (lf 7084369463003828371480) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 117659421818926) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990851) (lf 1062939682415673380) (lf 1990851) (lf 1990851)) (lf 3539279)) (node (node (lf 8117414155484147122316) (lf 864776895597117468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 105560633098304) (lf 8389107757) (lf 8389107757)) (node (lf 1135037413930598572) (lf 1130533261996294212) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 963853888912908312))))) (node (node (node (node (node (lf 90119) (lf 107212585173016) (lf 90119) (lf 90119)) (node (lf 86441664369572614550798358) (lf 105563585773596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980123837) (lf 954868681635692608) (lf 16980123837) (lf 16980123837)) (node (lf 1957999) (lf 1107993270875504708) (lf 1957999) (lf 1957999))) (node (node (lf 1122313) (lf 810742501865848876) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 1134993975838081054) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613961) (lf 828747552714588168) (lf 1613961) (lf 1613961)) (node (lf 14020088513050675347516) (lf 1153012773601722382) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1171597) (lf 116561319690324) (lf 1171597) (lf 1171597)) (node (lf 1071961176664227982) (lf 810742498443296812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 761931) (lf 738675560972320788) (lf 761931) (lf 761931)) (node (lf 3326245) (lf 828752495148138532) (lf 3326245) (lf 3326245))) (node (node (lf 118208171532435) (lf 7896071238244798824472) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 7084369478396991160372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852597349) (lf 91269867372582) (lf 7852597349) (lf 7852597349)) (lf 3391835))) (node (node (node (lf 1335435) (lf 89620667269148) (lf 1335435) (lf 1335435)) (node (lf 53328528777241) (lf 9298122869240100470812) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575583) (lf 1135023662652096588) (lf 12953575583) (lf 12953575583)) (node (lf 1657386792527921200) (lf 1071984265065775208) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10268778629) (lf 95668450983982) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 10603986974) (lf 1400875) (lf 1400875)) (node (lf 61029271330887) (lf 140754333794312) (lf 61029271330887) (lf 61029271330887)) (node (lf 17249042624) (lf 9076861015148939018260) (lf 17249042624) (lf 17249042624))) (node (node (lf 29139004465171) (lf 138549404860528) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 954857684640301100) (lf 1482805) (lf 1482805)) (node (lf 1728667) (lf 1130534358286712852) (lf 1728667) (lf 1728667)) (node (lf 3211569) (lf 9076861025044543668262) (lf 3211569) (lf 3211569))) (node (node (lf 31337759301641) (lf 138548666662936) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107974297) (lf 1135006070465986612) (lf 101717107974297) (lf 101717107974297)) (node (lf 16443547813) (lf 140748629696550) (lf 16443547813) (lf 16443547813)) (lf 3195245))) (node (node (node (lf 9463472261) (lf 774706001822973982) (lf 9463472261) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 7084324430306089467934) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231151800) (lf 16912449614) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104664461493) (lf 1130538762238869612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 42333143932939) (lf 12080930868) (lf 42333143932939) (lf 42333143932939)) (node (lf 90673421238059478307651596) (lf 864790095776448564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726246480931749908) (lf 1044920335097200652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3326217) (lf 1062939679260966944) (lf 3326217) (lf 3326217))) (node (node (lf 99516071190661) (lf 711652310450946072) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702859493557) (lf 94565516967980) (lf 134702859493557) (lf 134702859493557)) (node (lf 14832803997) (lf 1071941933532561430) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 140753998102576) (lf 3350935) (lf 3350935))) (node (node (lf 828746454143238280) (lf 92369446633500) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 864791190456238134) (lf 417835) (lf 417835)) (node (lf 16040911047) (lf 138004682096688) (lf 16040911047) (lf 16040911047)) (lf 3416479))) (node (node (node (lf 1543626759) (lf 94569275613228) (lf 1543626759) (lf 1543626759)) (node (lf 56628003266567) (lf 810734801861902366) (lf 56628003266567) (lf 56628003266567)) (node (lf 97926681115943859833552900) (lf 85221278965768) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986913337) (lf 1071931485487235080) (lf 7986913337) (lf 7986913337))) (node (node (lf 25840603750411) (lf 12886237248) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026184060943) (lf 14228455508) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108007568553951430) (lf 85221681004558) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3391773) (lf 1062957271447273504) (lf 3391773) (lf 3391773))) (node (node (lf 47832446984211) (lf 6715398552731947221016) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424767508519) (lf 9298023799943902789678) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925349) (lf 135248185573408) (lf 1925349) (lf 1925349)) (node (lf 3260743) (lf 1153055660595642472) (lf 3260743) (lf 3260743))) (node (node (lf 33537319477261) (lf 9297942725255005323292) (lf 33537319477261) (lf 33537319477261)) (node (lf 2056347) (lf 12214730806) (lf 2056347) (lf 2056347)) (node (lf 16040943787) (lf 1130534360702631992) (lf 16040943787) (lf 16040943787)) (lf 774702703288090648)))) (node (node (node (node (lf 548883) (lf 10201096216) (lf 548883) (lf 548883)) (node (lf 855771350710796430) (lf 85769423781916) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 9298122889031309770816) (lf 12684992669) (lf 12684992669)) (node (lf 16040935654) (lf 1130531063107223622) (lf 16040935654) (lf 16040935654))) (node (node (lf 1188963496369373188) (lf 107213927055404) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 128104447402149) (lf 1134993975838097438) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 891797947497889800) (lf 5302231115) (lf 5302231115)) (node (lf 141304224719085) (lf 9076870019049658892302) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1204243) (lf 14228676692) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 819749695282135084) (lf 62126769446957) (lf 62126769446957)) (node (lf 104576584825608356753915930) (lf 137998641790996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162411) (lf 1062939679261065252) (lf 3162411) (lf 3162411))) (node (node (lf 6715326495144419672198) (lf 10201169944) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 100067638165556) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315693605) (lf 1130511269750145062) (lf 7315693605) (lf 7315693605)) (lf 3375457))) (node (node (node (lf 7158066364012550996100) (lf 954870333855924252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625756950164884652056) (lf 1134992876326748188) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1581121) (lf 14362001484) (lf 1581121) (lf 1581121)) (node (lf 16577880275) (lf 1108013062084804712) (lf 16577880275) (lf 16577880275))) (node (node (lf 1384585) (lf 95665028186147) (lf 1384585) (lf 1384585)) (node (lf 11611234443) (lf 783720904437121068) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879339945998) (lf 698140415009931276) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 3219847) (lf 82466593570838) (lf 3219847) (lf 3219847))) (node (node (lf 29139004465157) (lf 16913031292) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638464533) (lf 1135001672419475500) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 747682760361295894) (lf 1810525) (lf 1810525)) (node (lf 3391797) (lf 1071957873766367280) (lf 3391797) (lf 3391797))) (node (node (lf 2214797333) (lf 711654508132024348) (lf 2214797333) (lf 2214797333)) (node (lf 106115288703145) (lf 12080234548) (lf 106115288703145) (lf 106115288703145)) (node (lf 7047274567) (lf 138001057775664) (lf 7047274567) (lf 7047274567)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 864780749256523806) (lf 10000375941) (lf 10000375941)) (node (lf 99517413531813) (lf 774706004842872862) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 1135023662652194900) (lf 565315) (lf 565315)) (node (lf 1135041812513849524) (lf 1130538762373087342) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 9887652997285959254020) (lf 864791194952532022) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739076749) (lf 12080971828) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364884) (lf 1130534357749841932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162383) (lf 91262686642208) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670533) (lf 783718704340123672) (lf 117108525670533) (lf 117108525670533)) (node (lf 103915996881045) (lf 7822230230848925761582) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510338127) (lf 90170355646496) (lf 6510338127) (lf 6510338127)) (node (lf 3506497) (lf 1153051259327840312) (lf 3506497) (lf 3506497))) (node (node (lf 101165338640520) (lf 6715389547731715719196) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548459) (lf 963870381587398710) (lf 1548459) (lf 1548459)) (node (lf 15503777959) (lf 138005219033136) (lf 15503777959) (lf 15503777959)) (lf 3539325))) (node (node (node (lf 4764917767) (lf 100066833752118) (lf 4764917767) (lf 4764917767)) (node (lf 10847144912192639614982) (lf 819742000042917918) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 130852286586990) (lf 1630279) (lf 1630279)) (node (lf 958569) (lf 9076861008551869251592) (lf 958569) (lf 958569))) (node (node (lf 43433863667727) (lf 117660831105100) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026049777679) (lf 1376352) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108007568553853078) (lf 891797947900542990) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3522845) (lf 140750776483872) (lf 3522845) (lf 3522845))) (node (node (lf 84023517438318590189256710) (lf 95667712540696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 11677564974) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925351) (lf 90170355744804) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 1153055660864077932) (lf 3391821) (lf 3391821))) (node (node (lf 85837127663780156267462668) (lf 98966515908636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 105559559340096) (lf 4362575917) (lf 4362575917)) (node (lf 68727060930605) (lf 140749837656120) (lf 68727060930605) (lf 68727060930605)) (lf 810731500307120152)))) (node (node (node (node (lf 1204357) (lf 92369916755996) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 963856087936253980) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 1135012667536048192) (lf 4362592311) (lf 4362592311)) (node (lf 16040902830) (lf 1130534361642156102) (lf 16040902830) (lf 16040902830))) (node (node (lf 11342520455) (lf 107213927350316) (lf 11342520455) (lf 11342520455)) (node (lf 128105521160357) (lf 954849989938020382) (lf 128105521160357) (lf 128105521160357)) (node (lf 42336231399437) (lf 1062934733338279944) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445872513900345000124) (lf 1062930883167911956) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 100067101294636) (lf 3691421747) (lf 3691421747)) (node (lf 2056413) (lf 1130511268542185492) (lf 2056413) (lf 2056413)) (node (lf 3457325) (lf 140748494602276) (lf 3457325) (lf 3457325))) (node (node (lf 7896026205551489900678) (lf 9298113859841822457880) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655833) (lf 864790090944610356) (lf 3825655833) (lf 3825655833)) (node (lf 15906709733) (lf 1130531060959739942) (lf 15906709733) (lf 15906709733)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 89620667564060) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 783718704742776862) (lf 352291) (lf 352291)) (node (lf 11806208975238779568160) (lf 138546787516492) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8389566549) (lf 1071986464089030764) (lf 8389566549) (lf 8389566549))) (node (node (lf 2885787659) (lf 11678277678) (lf 2885787659) (lf 2885787659)) (node (lf 8633859947400709554314) (lf 94569274900524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 747682759690207244) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 738672805482364950) (lf 3482023) (lf 3482023))) (node (node (lf 86321931657363) (lf 702645109988229144) (lf 86321931657363) (lf 86321931657363)) (node (lf 93089501971846011145191444) (lf 7896161321232462676012) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510321693) (lf 137998776008726) (lf 6510321693) (lf 6510321693)) (node (lf 3424567) (lf 140750776483888) (lf 3424567) (lf 3424567))) (node (node (lf 31338296188937) (lf 711654509474201628) (lf 31338296188937) (lf 31338296188937)) (node (lf 864792845495992472) (lf 963869282746941492) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7986798663) (lf 138001997414448) (lf 7986798663) (lf 7986798663)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 107212987547678) (lf 13221666949) (lf 13221666949)) (node (lf 125906229502117) (lf 7822203200455068467230) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 14362083414) (lf 1614019) (lf 1614019)) (node (lf 135805928259798) (lf 140754334695542) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 11610988683) (lf 100066497790006) (lf 11610988683) (lf 11610988683)) (node (lf 1062952877763674252) (lf 954868685393788992) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 1107970729880502284) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 101158828245024) (lf 3178773) (lf 3178773))) (node (node (lf 7822230220957885309074) (lf 963862689435271192) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759956) (lf 7896026214343152943150) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6375989279) (lf 101165472088096) (lf 6375989279) (lf 6375989279)) (node (lf 3195205) (lf 1153056756886061112) (lf 3195205) (lf 3195205))) (node (node (lf 253979) (lf 774704905331245084) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 12214452278) (lf 1564843) (lf 1564843)) (node (lf 15638257833) (lf 882806692436803640) (lf 15638257833) (lf 15638257833)) (lf 734173610880778264))) (node (node (node (lf 11208302727) (lf 13087604832) (lf 11208302727) (lf 11208302727)) (node (lf 100616656707719) (lf 7822284265248361283614) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430036103) (lf 698139315229851656) (lf 14430036103) (lf 14430036103)) (node (lf 1024123) (lf 1062926485121400844) (lf 1024123) (lf 1024123))) (node (node (lf 11745222795) (lf 138549404860492) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943850287122137102) (lf 783720898397323308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 794711) (lf 1062934733740933134) (lf 794711) (lf 794711)) (node (lf 3473695) (lf 1108015258624950304) (lf 3473695) (lf 3473695))) (node (node (lf 118207768879251) (lf 810731502253277208) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091751) (lf 954858784957300782) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990891) (lf 891802896575283236) (lf 1990891) (lf 1990891)) (lf 3359055)) (node (node (lf 990878240020267148) (lf 9297978754052024352796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 954868679756595264) (lf 4094074909) (lf 4094074909)) (node (lf 139104127639725) (lf 1044942876092203076) (lf 139104127639725) (lf 139104127639725)) (lf 107212584878104)))) (node (node (node (node (lf 1204359) (lf 783715955829489692) (lf 1204359) (lf 1204359)) (node (lf 35736342749209) (lf 7896161312436369653788) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228309023) (lf 639052) (lf 4228309023) (lf 4228309023)) (node (lf 62129856913457) (lf 1130538759688732742) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268778629) (lf 13087637548) (lf 10268778629) (lf 10268778629)) (node (lf 1044936279962468516) (lf 963857189192777758) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124504285601153036) (lf 1130537656016338952) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17249042624) (lf 738671705970737172) (lf 17249042624) (lf 17249042624))) (node (node (lf 14161436819) (lf 786467) (lf 14161436819) (lf 14161436819)) (node (lf 16308936883) (lf 864785693971841068) (lf 16308936883) (lf 16308936883)) (node (lf 2056415) (lf 1130531059751780372) (lf 2056415) (lf 2056415)) (node (lf 3457327) (lf 828753594659766310) (lf 3457327) (lf 3457327))) (node (node (lf 13745439023113) (lf 83570400690200) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543129) (lf 98961281613876) (lf 4362543129) (lf 4362543129)) (node (lf 16443613413) (lf 1098969578946330662) (lf 16443613413) (lf 16443613413)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 92369580720158) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 14227767374) (lf 141300197744825) (lf 141300197744825)) (node (lf 68727329169461) (lf 1130537662727225452) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624270987) (lf 954870335466537012) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 1135001675372658732) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135158341) (lf 1130504670935449612) (lf 64327135158341) (lf 64327135158341)) (node (lf 3211529) (lf 9076870023447705403414) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 85772107743256) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025331) (lf 116559775957036) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389369933) (lf 891797948437413910) (lf 8389369933) (lf 8389369933)) (node (lf 3440955) (lf 1108015258624950320) (lf 3440955) (lf 3440955))) (node (node (lf 84122774184073) (lf 774711505353801756) (lf 84122774184073) (lf 84122774184073)) (node (lf 516157) (lf 12080513076) (lf 516157) (lf 516157)) (node (lf 16577798375) (lf 129750627352624) (lf 16577798375) (lf 16577798375)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 1134996726899245086) (lf 1006706695) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 7084360459103108497438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 138546787516512) (lf 1613893) (lf 1613893)) (node (lf 135805122822326) (lf 738665108900970504) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 11611119757) (lf 963875879145439267) (lf 11611119757) (lf 11611119757)) (node (lf 26941189349415) (lf 1376332) (lf 26941189349415) (lf 26941189349415)) (node (lf 7986667543) (lf 698140415144149006) (lf 7986667543) (lf 7986667543)) (node (lf 3162391) (lf 135247849455648) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 7895981166252251250712) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 864786791201767470) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348640) (lf 129752774836256) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3342661) (lf 1153051260267364422) (lf 3342661) (lf 3342661))) (node (node (lf 1269907) (lf 783712102170083356) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 117659958689846) (lf 1466523) (lf 1466523)) (node (lf 7449976939) (lf 1044936279022436408) (lf 7449976939) (lf 7449976939)) (lf 92369916723224))) (node (node (node (lf 11208417415) (lf 1376419) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 9298023791147809767454) (lf 127005875364007) (lf 127005875364007)) (node (lf 1908935) (lf 747682759421771784) (lf 1908935) (lf 1908935)) (node (lf 2056435) (lf 78068547059726) (lf 2056435) (lf 2056435))) (node (node (lf 96217938911371) (lf 117660831105102) (lf 96217938911371) (lf 96217938911371)) (node (lf 855780147877691534) (lf 810742496027377708) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 696345) (lf 1098963530759962638) (lf 696345) (lf 696345)) (node (lf 3178789) (lf 1108019656671526944) (lf 3178789) (lf 3178789))) (node (node (lf 100615582834823) (lf 7896026202248525037592) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617327796375) (lf 95665028595758) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990819) (lf 1071946881670430756) (lf 1990819) (lf 1990819)) (lf 3424597)) (node (node (lf 1302559) (lf 7822284264148849655836) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 1135012667535769664) (lf 8389107741) (lf 8389107741)) (node (lf 130307833233580) (lf 1071964473856475204) (lf 130307833233580) (lf 130307833233580)) (lf 963877532842246168))))))
set_option maxRecDepth 524288 in
private def p28010 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x427c3b450c980ca4292143c23d050d431e3ab808aa18b13241a68650a187009407150c1846a018c835c5b920d5024e2f085fe812302440008092a17f0dec14350bd889e00e4232500f8382403a85dc5bd0c2542e6315868f0c9542de37386f2a09f0ad41f44757a09e1d5a0f8c1f102b542d601c84eea16718ac32b50b1846a16ec13750238b86408a82cc235034e0d9482c8090a15f0b8c13650ad88a208d42dd826f08ea0d7c26b865ca1570b7408150a98ed2427c13650a7809e40aa852c4510b6e136c23a50a389ae196a850cfe10ec5427e3c6870ca13b0b94136509b8bfa15dc32544ef889e1644260846489db13b428d84eea13312d427550978c5616942c04767898611921aec36f0dc505be228847502de0d743b350958b6e138c23a5093811e42463c686c4a11f019c100816ea05f08cc81746e3846a1b8a846c7bb0da1422e00b8013031d422611a826d0f5f415c04746e38b6201b4137435d8f5e1b8a1acc35d079a0d627efc0831fbd065e1f983ed07de2c220c9c197003e064a329cf011d9a0cd474e464f822a054a302c6530ad2193a300c6050ace1802843c7cb0e2f1edc38b50858c7218ec604471b8ea61c6a841c5e10c214206315864c851310ac2168288a0ff10a41c2507d822a06423d2c7470f490926119803d0586092283dc115017200ba32fc67d0d41196e32d85710cbd04760ee811d0a5941ce09f9072a0f308f42e68288a0ef10947f8507587ae0b4a3a2c3c90ea61d1239bc7bd0e6d41ce2a3843aa0e3196432b838309d107ee0ed81faa04b10943084f2da04a3cb2837c23f055e00ba824c065209141b67c083b502a541ae1b3826ea0d31094221506785ba184a832c5bb08e7114423950638b8e183a830c45100e211d282fc31b07d1417611e85c90b013c9603180651e49416e11a81a306de022482cc26f20af3e3435e50558d7a0232829c2dd0c29414604687018e02413e3e086be8e531eec394504d8baa09b4825cf8d0f3d1c963df8724a09311442399047811a41163b087bf0d79410e15682fe8eff1f243de877e8c5f160433f862f0a5941062de85da849b08cc7eb824ca07f106421a503d87e210da81dc5350d09118e2278462a0731efc3b050378466092281ac2ff0c251a1633b8684a06709cc309419da06631e40ce8c76a06706b40d18d04a063113c2c484629273079449c502f865e162c020824aa05b192434b502b822a0552814c1d7083e0584103502783ae10840778208a027106480946458c8a19042c0501f87fa17cc3454f878abe10e4357c7950f2e1d3a109c1dd0425057629f85ed1f0d055e0ab801702b9113611d804b0b4e0d2c14a8260889711341e5844a8d5b004435786ac88f3020422c84e50b9611e279cc4e5203d3cb6796866d1e71409633a86691e61408e11e837905220a1a810c58b0491407e1c19004a03b16642ed501b8b964066315837d0cb90c8e19183e8a02f0c6c1c3501580ae0562809c3f30871404602b84c902b1403e08a81948e731ebc39c500d88ae08ec02c802ea0170ab416846d98f821b623d6c7bf0f59402667e8cf90a591d763c6875ca00f1f0438050058c5619727fbc11707d11c1e02a835102b11ad635a87068183078406046bb8df6157c35d87988de33fdc37850038d6e1bda800c5e10c1d3ffe7f287c29ffb17341434ffb847a0a227fcc115031d1dde20781f8895b153c29b84ad0abe1ddc7fbc7d10f1d3fd60a7813f005d3fce09d8149005d3fc6156830483f3151c0fc4fef88b211e27edcfdb0abd3fb622c85cf08f13fae11e85cf05113fa620284489fcf1d64366c7bb0d993f660ed8fd89fcb1f443bb46dd8f5e1b723d4c7bb0f513f8e315864a8d3319f434c4fe18f821d5a7efc5cf050d3f7600580010b1a17d423187a90f761d623bdc6e70f211ade35b877a8e271f1c3894fdb8f8a1e427e8c1db1fa13f6620281fa9faf1d743c687049fab100c7d947838eae1f043c14fd38e621ef43744fd18a92104c0fd4fcf8c720fe43444fcd8bc217f27e5c7310f7a1f227e4c2ad06013f1e2b885770c1d3f162b285670c1d3f0e35c87cc9f83030c2f48fb29f7f171432c47b58d6e1ed27d2c3fb1f493ef63e28fb09f77100c2214fb187ee3ec27dcc3b508853ede1d88f7e9f6b08fc12083e89f670ab416b4f938cee3e4a7d8c6770a8618e43444faf882e3e5a7d6cf9d086d1c3e3a586e78f8e1b9a355cf9d08690aae355870f05553eae127840905a1047608e82128e5f1f1c3974fa988b611742964fa7862e0cea3d9c33d1f41189e3d986269f4b150c2f7868a9f470c6c7d0c2ad08120fa27cfc1d50a8607aa343c677073618e421a86871f3b1f143a54f9b8816050c21d4f9983f607dc20581589f2f0c5c1b94f95875a073a7c9c5430d113e460a581d09f1f1bfc7c6c7bf0e11185e0778f8c8c2b18542b786169f1b182c74047518d761d42391c6bb0e451e6e355879b0ac51c7e3db871e8e3b1f4438e4f8b822a00ba10ac1dd04293e2625a84ce9f0f189434587b38f661f163e387c49f0b1d247c1c7d10de11be63cb86f89f030ebc7bfc40108851bb620482d28d731ae43764f7d8a9e157a21ec5770ace104c2a4843b03f21a6c0a1865083f3076c0a281f88877076c0fc43bf887a0efc21d4f7b83aa14dc1f8822903d53de60eb85510836081a7bbc0b103a1) (ReplayFast.packedGroup 6 0x482244c59d04bd011e7ae80471e32012c05780ad09120424085848b1d1a39ec7b180b51272097c2d3912e927316bc7ac8e7b007e3bdc0238f1900960ae449c82610b4e3db427787550eb240e436690fb019e3af40f181e50c9e3a9a49ccef71cf63d640238f1908120b5c1eb914f089a0d247b68ea709a207d42628938a29f3bdc79f8f4d088606ec2188952927306bc49c448989123d8c0238f190cde3db433a844d1e994536803894d8f421752023c487008d05b603386cf0dbe05b40784047815a011c75e82431e7e042c73d82d51dee0af40d280af1299011e7ac8047021639ea8a5c0450b2a451c19786b58ebe1ad412540479e7e011c0228595057a40dc38187050d9a1d748a384651d4e12ec0df902b03c6042406780b51d1945260d78ef6a28f130c23240479e7e00c40268049008e3d647538e7b0986451615e8fd6a287423c77b4fd78b2a40dc7eb8464a283170c2ce913f850e0a141308fa304bd44f60d28ef6a27716a413051398806110c89bc3d705ad44d62d4825ea26719c47a651318cea3d32886c04508ca092c25d910ca25f19bc7b6432b8d7e1af48038f8d049640dc136826f07ea0cac154841d0da61cd41b9512d80c643fa83ec2fd0b923fea272c11509ca41f280fc2fd203d43ee03790faa2570eac22142c98592179405d51298846111286bc06b08e60b9c86b512786360d4a892c5cd0509448e7f08462a2430ad42c046918d22181288fc4c908d944762b785fa817702ec15b511b884e11227f3c58d016a00fc16080d31fce118a88ccfc52081445e2de91158b2e176a87bc3cf03f543a61a684ca8f6f17843db50db8c564422865c59108c942ce26f8f148d6316243e340f38d6203ca858c427041d42b602184eea1530c7409050a18986425a370c6d90dc142362df90b28d634234358509fa14211d26bccd771af214b284bd0710b12010c3d08fe108c9425603490f6a11316c413650718b12175282dd09f20c9413606a802ea05b3f1c88450218b7a400280fc5c90509004636e8010927b26244a3821b12793f3e03890ac9f5f17348384fa580c2416a7ccc0632111057633b815c8fa3076c7cc47c78b6241323e0c58521d10a260ee82888f7f16cc854443d8d0210f23dec05f21ed17d630e85f48f77018c85747b788ae425a3cec07121951e5e22890948f2b01c486d478d846640823c5c677203d1e2633e902c83d707540f5420383ae080a104c1d704111a3633b868c848f08cc123424b8466092a0f6c1d503d907be0ea81ee83d307540f44467889e119a3c3c38d1f5d082e0eb820a840f075c103420583ae0812134c23504d111d6228847484db08d4136426b846a09aa3c2c6771f491d4e33b8fce8d1319dc344447188a211c2345c6770d15044e3a981128df71d4c37d46ef8ea61bba359c7970d651dce3cb87948e8f1e5c3b946c78e8e1b1a3b4c78d0ed11dc63db87708e631ef4398473f8f8e1cfa369c7c70da51dbe3e3876e8e831f443a047338fa21cca37ec7bb0df91b2e3e086ca8d531efc35445638f3a158a287c78b0a1d1d0e3c4850e8e831e14287473f8f0e143a1e4c74307911cf639f83c88dab1d041e446d38e7a0f22089c6d502251ace369811280231acc00846b18d620042354c6a90021426e347859f21351c960ed872488e701ac239506580e242c2124c58f0491409e03890649f77155c8134495884a3eea090c1df02410ade11f82b6850b08f41424283847a0a0a22dc45b09293de61118f7883eb076c0fa41f783b607da0fec1db03f9098e11d826284c308ec130425d8476097212fc23b04bd0a0611e828088db115c23646978cfa1a5a34ac67d0d290c96120832484b708ec12d421183ba084210bc1dd042d083e0ee820e8d3719f434d4f9387fe3e4a7fec07f1ff9408e03f90229fd7020c7f5511387ba0f5c1c3501b82e600ba272c0f5005d0b6e272901a85ab0b541e782daa223010c3b3510f8bc217ea7d1c4291f4544361938158a21708044a051098b8a195a826c23505ca187c826504ba09617527fec23d07063ff2144c23d0512083a883c23d06f6173414150bf847a42fa3b3c44f0b121d9a87dc45121f544162e6837b20093fb60418fec88cb113c232426f846a09ba881c40d07d144061be865aa15308d423982ef215142e62cf90b8a1f308f487c50ff806a43f60d9808ea1f7137423a509d846a42727efc23d06f63f7a87cc3791fbd43de2d890aea1eb02f429650f38b1216b430f85d4a18b18ac2d290c4a17f173485f50f18b9a195a362c78d0d8a0232877c5e121db1a3c2fd47a58d8e1e942ea50eb8f4a1b1a3b0c7610f7e1af404850e98c4217523d3c7c10f4d1b3e3df86ce8beb0b042c684990be9439e3848312a1cb009408150e385821264069416d801a05b239dc7d10e760f220b7c1a502dd438608881a121bf130c02181348bcf179c30950af846a42ba86ec597012511ce2d984ab08e5436e1b290b0a1a318ac32c44d5847a3f7a268c4d10a2613523b2c07121a11b462cc904082df01ac22884dd040211d40b78765001a1eec36880f0a1b311cc86bc0f3211a1d92392c54703ed148e291851d09cd1c263928708a1ab060c32b50d388460e141e684428dbf1efc36f50d1a14a427c835c23520d517d62ef85f4a19f0d340ab50cd8ae615d401750cb88a20dbc84a90b1213f)) (q (ReplayFast.packedGroup 6 0xa3c820416f808e39bc01c84a308ca160c2ca9041051e3c620b6c00d1ec6408c7a6807f1c8e390c2cd84a71e320cc41978f6d1d4e04ce02b911e821f00347b190231e9a01fc0238e6f1d1a3cfc02f8e471c8612ec0878f590b36129c78c832f1d4e015c236410f89760c9c0ba80471cde408c7a6819b0072022435f9007021e0a3c78c832f0b2a3a9c8ac81f11cf5043e251863b208216647b6400d808e39bc7468f3f094617247238e43001a043c0cd80910d7e1af43618fe10e723bdc3ee8285050e0b7417d82f906be04cc0b78f590b12119425d816d1d7a1b7c1bf8f4d07d210c41d083270c763dc43488f6c83e3013c0f8416d840205b20b7c4a30b920a1416e84a30b9211ec7ae85af0cea05bc7a686df1d791f862d48059227d04ce25185c9008e39bc7238e43006200dc01c8f191eb216a48b7813304c11f760238e6f021e066c04886bd2072020c03f8f5d1d7a0b2e2d790fa82670a147d18286821f00340238e6f094617247238e4302663a9c0878f190fba01fc36f8285050e3d3417d82f906fe06c41f480471e7e3bdc086843100a20b2c4a9840104b51f760238e6f1d1a017c0998ea7006a023435f800d09463af40cf81110fba1f84356895501d203ac4a0894f05f6083a087c0471cde3a3402f8f3f02663a9c01a808d0d7e401c00684a30b92162c817824b0f1a3d3419386df1d7a067c4ad830b129e0ee413e810e8dbf01fc1bc8286826700340238e6f1e7e3a3425185c900be391c721813300fe0454142828705f60be41bc837f07d23d344cf8f19006e162c36f808d0d7e3f84803910d22ee092c7ac8f6d064e40424cfc055069e096c207864e826700340238e6f1d1a017c75e899f211e04cc018803700723c6489d8f588267011c7378e8d00be3cfc0068ebd133e423c04686bf0d82401c37e81331e321b7c3c68ef7021e068c100801f12b6054c18781e3045904ce0238e6f1d1a017c04686bf1fc2003475e899f211e3db42c3805504c216a47ac8465097604cc0ac508f9eda161c193908f0d7e401c899824b212544ce7b680471cde00dc849cf19069244ca847c0471cde0234048803722ca3c624cfcebd001a011c7378e8d00be08c478c80370b16267c193834d04963d3438281a72125267e7468f3f001a08c478c86df0266174c0238159021e1324041848c8dbf011c737804f1cf646c43829091234d08c602a85a706a20982099c01f021f3af400680471cde128c2e48e8d1dee0a240d1910a801b011c7378f3f1d1a128c2e4805f02663d7404191a11eb200e404686bf0d7a3f8480386df1fde135c3b384ef1d4e3db40068231021e045475e81a9228508c62c480471cde00e423284bb0e0e3c648d8910d009e39ea006d1a11eb2162425185c902663d7404180471cde00e4746805f1e7e023435f8fe108ca3fbc26b87671d4e1af436786df001a13ec0cd80471cde017c04686c10dfa1afc80386751e9a0a2c0e08f191d7a3bdc3c68201061e08c2006c4a30b92011c737805f09fe19d427d8f4d133e07041d68ebd1dee3fec847820105ba003407851a1826611ec7ae41338b5e011c7378e8d00be468435f86bd1fc240e423a81331eb200e42c484f508c904ce0238e6f0b5e3a3402f8f3f23421af481c90fb1d7a01fc23a84d70d9e1afc80384510946172433a8f4d05160de478c8ffb201e08cc01b878d23620b7475382b91cf606cc27a80530266043c00680f103fe0662099c6d90d5a04cc05981e301c546860238e6f011a024401b81bd23423c628d8c58b22b146be2d4805908d946b6369874b086d46ae2d78037232f162c8cf51958072023a7b4c6150945159e2bb85670ca1128e7b484a31ec6465473d91971e323cfc8d4c58b0b5a187c8a69158a34f00cc8d2c05f0119465e8b986bd1f1a3da40238e6f232e3c9c031909d1e7d465e8cb917321221e8c7b484a31ec616b483885d51eb2160c2c3867500b23db47a6834b051609828d1c28b21f145ce0238e6f22e602428cfc7a50119466e3d19091012145ce02391731cdd46568ca80471cde041c746805f011a466c7ae8f6909463d8c2d690910f463cfc30f9071233d46861458f4ca33f11ec7ac519d837a02428cdcf6909463d8c2d680471cde466c8249195806246528cdc4ab020e3a328ccc19f011d465e2518f631ed2187c79f519589463d8c0238e6f006e00e401a8f191eb23a9c2d4846d2327132489744a3894646462428f58894f01648a044a39ed211fc7ae85b3008e39bc0328f3f1c82391401c9049011a128c25386bf0d7a3f848038f8d2072427423a8f2723163c642ca9159231f119423185390962463624f87710e85462e2e1828f231316742ed51879e3201448a0518588fa3d628a0c28f228142762da909ca307011c7378031006e00d478c8ea723030a5c2ce917f869209828bec5b50f7545de1989176a2f7011c0468e6ea2f31654231516d8b6a00cc8b651778b26092a8bac47f1eb945ce0dc8ef6a2e306dc77b516f808e39bc018803704be3c628b6c2ef22d702348b4d05704d9459e0d68ef6a2cb011c73781a7033e3d341a48ea6a2c7173c14251618066457602f915ca2bf068c77b515d88e64114045515b8d521b240695159807a0af481b515780860cbc125515580da0d9413751538b4e0982023c481008d45462048fb2a29f052c7c4493982ee) (ReplayFast.packedGroup 6 0x184c847857903fe3bdc0db8431045a079c0838e7a83cf08bc39e828f1e4e0a5c7a68f8d06ee16ec137836122aa3af411a823b008e39bc01c844f1c8239140f281e71d4e0f2402a8115005e02cc35484d90d653d8e23f822e86ef08bc0238e6f00ca45d2117c0471cde3d8c1bb8f19045e018403180651d7a3c9c7ae91a3226108be7b19131045e3d740238e6f203e424423d8f590072023280fcf630e7a0ddc78c828b1e4e1c3484482dd1ed1255608b8324845f0ddc78c8f63008e39bc1178039006a3d647539193235d08be7b185af22f61af481c90fb045d253e03d907c845f3bdc0068f630b5e45ec35e903908ea135c75e8f8d12aa3c9c832835f21120b7484781ff00f21b0437e894f203e3d348078ea7045e3db67b68e7a845f0794117508f80f243940cc422f89ee08ba80fc0470e7a0e2c151495586ee3c647b1873d051644c24a7c4d706ee3c6439e80471cde407c8478ebd129e0a2c4aa494f808e1cf479382a320ca0d7c807894ea11f1cf40238e6f034e058c7a6906505163c9a80fc00d00f601e47938ebd02c641921bbcf6306ee3d747b68e7b008e39bc0328f3f1ee300dc82891b086ef090c39e800d0946011c2e3807d1fde3dc473d80b9054a0a8483e82fd20220ddc08185590425404683e82fd031a040a7b8cf630946003403e80471cde00dc121873d1e7e46c415282a10e0a41f48488379011a018475e473d8e7a3cfa3a1c2f50e3e1b5239ec0471cde128c006837f1e4e018c3a18f19006e023435f90070e7a3db473d9159236216548c28f629edb041c006473d9eba3db4251800d06fe3c9c2dd80471cde1d0c78c803700c63904722808d0d7e1af48038f8d207240dc125906504da43ec1fa8317083a0aa439e873707220dca7b6c7431e32162c7b184a30b064102520d1230d7d1d0e5208ea704623db40238e6f094600341bf8f2700c61d0c7ae8f710cde3d8a7b8c055008e39bc23e91811eb23d34746c039037a0be2520c7431eba128c2e38a411eb23a348c48f629d1b011c73784a3001a0dfc79380631c8f00d487f87570ecd29063a18f5d00b216a423e82611ec619bc7b6834b22611d0e251874303e23d8a4adc4c521951d0e3a18ea7046244ba3a1c743094600341bf8f270b76011c4ad8e6e933f3e34829826c92b700d48298f988e87011c737874312ab45c47a64743808e39bc3a1834922ce3a9a3a1c19b227a3af43a1894fa2923a9a3a1c7430476003402a8115133e098412d856b005e41bc05c82d68e87011c737800d00f23af48af80471cde003403e8f5d09460dfc79385bb00f23af404887398d7a40e487d44919fc2018c11a80390b121ab4232846309221ade29c84af0d6e1d0a253c76921f50dfe03d901e801b011c7378e8d00be129c7ac8039011a1af47c6800d1e4e1ce41bf47dd864e092a39cc00d1e4e16ec2d88f5d08fe3d8a388c5770ca11b1620284428d8700dc04682ed8b1600dc2d8805f0d7e1af48038f8d0f1a092c3de908904de0c5c1fa82e905da1a4639d8711058d129e8b9800d1e4e011c7378e8d0d7a3e342428f630f7a3cfa1c0c035228d0dfe8578f3e85f7017c087909482db1eec087c6c50e1900360238e6f1d1a017c251800d1ec605b47a6918320460a441448ebd1eda043c753819f048a07c478c42458b260cd404487010495043e0068f6302da3d340b7810f1e3105be02a9180821f00347b1816d1e9a460c0238e6f1d1a017c82884a3001a3d8c0b68f4d05123db42c990231d7a460c0238e6f206e457c0068f6302da3d34148810f1e7e128c4ad830b129e0bec0068f6302da3d348118ebd0522043c7468ef7041e442a0b6c10f001a3d8c0238e6f1d1a3cfc02f837f1e3200dc8bd86bf0d823f8437e816d1d7a069c242816f1eb20c9c19785951d4e0914253815682db011c7379171001a3d8c0238e6f1e7e0dfc78c80371d1a017c8bd86bf200e45dc7b685991fc2043c0b7832f1d4e04541c08e7b02da45621c0c381009e3d64316c5952219179e2ac821486ff00347b1837f0945043e0068f632322066c0238e6f1d1a017c01c810f1eda0be604486bf1fc213ba0f8c59d2081043e0cd800d1ec63a3417c828f1e3205bc0238e6f00723a3402f8f3f0336128c0068f6301161afc087900705f20a3c78c859505123d348ac8e7b206e0ae436086fd1d7a0cbc75381f1009e007407184a783c63bdc100843104590be636884a285131664148904083e300347b18e471c8607c42ca918683e30c9c0238e6f00723a3402f819b001a3d8c04586c10dfa1afc8038fe11c8e390c23284bb228e3a9c02791411e3240dc15c81f12186056a122c0471cde00e425d846483e33cfc0068f63021e3af40cd8e8d094617240f18ef7051208041168431061e3d341488a40821f066c0068f63008e39bc7468f3f0946172402f8e471c8601fc8118f4d021e0a1c7fd828f05ba0bec17c8f19006e022435f86c11fc2401c39491771eda16640b78327065e3a9c08a8ef708620c4412282bd1cf60e047ac8465097607c41f483a18c5a0c921c0c04f223d043e0068f6303363a34251810f02de3c641bfc59d074105be0238e6f00be00dc04486bf200e092c0b6c5952321043e1bf8381094617247238e43021e0fa417c85e6821f011c737800d1ec6066c746805f021e05b47ac803901121afc7f0816e8743))) (q (q (ReplayFast.packedGroup 6 0xb5c0ef83d903c248dc434823b0486403491c923d005e207441082c1244a333465b83010c3a0b94459482188b20f8c0ed83d9199638dc6fd8e1110920c046cc82e51152033441048498b6600fc146828f192e388c032808d0c3e43ac838481d87a20f8c16b886903c2077c11d802f0ad6098c91c81db07b20774424881d110a357c7c0821b111522161e883e305ae07840ef8869047600bc91e8243246e0f649128301112121a691b83d107c60b5c0ef83d903c248c4910888f110a0c0411e802f10d2491466688978c3a225a922c499248d21a691081db103a332c6be80cb10d1221691081df03c2221492288911c6e35f4172803d1b3208f4434802e912322140f081dd0206077c0f09243047a00bc22b8890a48f115c44b861d1bfd491644281e103ba333417381031951488692292211995491615e82c11af9490e92182e705c63672921c52b0a4214642938ce305ca4022920c1e103ba040a918c3d107c60b5c6de9231197548fe0818ce6a46335bc16181df03c2223c24c8db108ae00bc11e9230a47b32ec6de83d107c60b5c0ef81e10476403491c802f1b62116424c858d007e36d423180af0ebe320c363922aa473077c0f09238a47707840ee810305ba45aa91cc25f047615ac017523783be078491a802f245b15cc91652358aea15ec3075233883610da447c1df03c22234447802e91230774448888f109203bc6758499195148c624284870542219a917c0af054142ae13690ab19ed48b62bc860e90d348b471184571bf6165415e803f08b238444348293244e325a916c4591c221e344348705015e424464b922b80ca0232914d14d0f19489e032822ca44b15ac22c8457244a0b0444784991aea097c1478df70c42225a912c1df03b633046618cb50b1a097c145828d051e32f46388cc70072019431085af0baa1e843d18fe12122119404784bb033606c40aa8caaa44701c43e3488583be07844428883005d488615f8cb4a12f07840ef900d1982012c02a8c711956425c2ea84c50f46334c84885a7012206c465e828b243d1e262a2840d0f111f862e780830fc1487e1a5825ca43b03340f6521b84e20eb415152198b42167c2655217847e08f417f40bf8a8e02fc05c852d07a607ea90ac5372125484e7e8804f23c148460c3818b005d483e25a84cca41b0d448f8520b8a664682904c6430c8e1602903c42b0ab2063410952058ae215943285203885605ec10752018ab205f410851ff8ab205f410951fd8856062410751fb8aa22a028fcc5e308b547de2098696a3eb14fc75e91b4a36715248d951e18a92478238ac39b0e2947ae1f7830923d547ce3518f6ea3e3169c13151e38a92478a8f7c27305390c1e1d6827705390c0e18383d7060547b60a28724a3a7102c8e951eb85520b1a8f4c1450999463629c918ca3cf12f43a051e58302073a8f1c14323c3104c21d46878c7217cc8da86870f861f2439d87310575477e21283008507173414151dd8a6a1d4a8edc4251f7147662038698a3af0c2c15485f1019a0b1a8eac69d0895474e0a181f48e4703bc17ac2f50e4612ba8e8c4251f6d473e2cf87118e2217fa8e6c53f0d15472e1a6864ca3930aa434851c784e609f41dc51c586f201fc7fc47218e420bd28e1c07f05011c8637c8720a383048c0fa51bf84e20c028dec31707220ce28ddc5c50c2146e62d385a30d3546de154830b058d46d62f9853f0d1946ce20986988f1714fc3c55193882607e238ac63b078f0fbc1e3874b086a0f141e182c706761cc438a43c78e261cbc8c942bb878e0aec19c51a1891e127a8c9c2c7078e0cea8c8c27d20fd44ae211912aa30f0ea42215185849e0c741a95183881e037c0fa813702820254055906f227d45ee06e917aa303093c1a9517b81ae00ba8bac24f05391aae3558688a2e717b48b8c43522df3e743454f279e4e126a8b3c48f093544f61fc913ca2cb1cdc37a44b7896e04828afc27d01f60bfa89fc0df03ea0b5c1688141227d45262ab80ef0415450e168913f8b46098289ec33b0e621f243445133876a026c0e75131849e448c897c68f05a5448e1278354a23f100c7bf510d896a13a2885c0df1fa1440e06f81f4a1cb123c25750cb82960d5a861c53b0ea542be2038f7ea12704a40f5508f862e0fe431c875302523f2e7e5833aa08b0f74169501f8a7618dc3444f8b82a210ea7bfc42508913db618b873a9ed304c40f74f63876a112a7aec0fd06093d662e182828e471c8c3be4f4d8ee21baa79fc0ab02193c9e3a387cc9e33169c12e4ef788b614b275ec7cb0ee2127a753c0df03f539ee15885fa9cdf108c1d18f7e9c8b015412d4e4184e20bfa39ec59d04b91bf603185bb011e411423a44a38b2a45621bbc05f011108be0d8915703e71c0404841e7809e056c0ed81f30a59011e03c8f8a801b0ddc006917b045e011c7379183233a3d32006c22f03ce11f47ae86bd1f1a3da41bb800d09460b7417e8f270d6716ec13644d98ca2192c18d910283cf3cfc0238e6f1eb200e40068f631eba079c03d80791e4e3af42dd873906ee45ea0f3c0471cde0ddc7ac803903ce3c642ca822d1ed90b868238474845b41448ac41e79eb23d8c7ae80471cde00e4117873d06ee128c2de800d051e0a5c8bd8f271e9a1af436085bb1f1a40e437e915504da09bc23a8ebd05ba0b7c170835f09ae) (ReplayFast.packedGroup 6 0x33c1e883e305ae20742358dfb0062332c3848d7d00aa00247118d2119ee017c72340099bf61c246be859d1a420e0435f86bd0db23e34004847f1c2209746cc872b851e1c9e2e185da84bb07840ee85bb0f7642aa004c59d0012019403180611c2236646a285c1051e1b7c12e8de3064e06c486f470989461c1484887091c4611fc9158e108e13128c3829091234e02348d48cf700c638dc92082fd1b3111ae6658059244211aa368c061233111ae0268c9700b235f402b8d21006211ac23483810d7e1af48039039206e091c8d88593064e388c71e847d1c224324328862b1c850e060d98090819f2074051881d019e0e0438484990da11c266968c8b0b1e121423d8c93191e18842d7914d04911b4640e80cf07a20f8c16b83810582077452481db13a631ec10e8b2a870300c4638804d009601246609221196a32ac0f8848b198d0c4e26684c3164d07c63c687050eba1d9a067c81d0062033c1898cc30702331c2c286d1244232d40f88705212211ec0488cc109fe3f5a368c03103be07848068055198232ac3b381b30beb1d7c36380908703033c3d48313819e20740188065011a1afc7f09007062632d42c781f08627077c0f0900d00aa0e020f8d221206e32d2067c5f5103a00c41e883e305ae07c41898065019e1b2c679924105fa36542dd923a8d97019431085850b5e467a067c06508a20b0401880b50d961c246fb805900ae35ec68e823304921bfc38187050d521b3484880cf024a0222365c6210b0a16bc3d291a6862700c436582c11c1a188436886bf0e161c9c18982dd0e56015c68c924119de42541bb8d91033e06c42e48ffb1a7e0de46ed472b9be6126459646d18b0a14ac0ef85210a32149c0f08fe1200e09246bc900d109237ca365c2c103b607840ee85c708f61b2c368810305fa1cac24c89d314922cb45958621043a356a395cdf705123632365c2c10e121b2c6fb82dd0c420c4c8d390910e551b461608ceb19e612643108b2c8d97017c3848df70d960b8c8449057234d1b2e02f8df71b1a1614142822d1aea0a2c33a8dd68513018c2d8923a83e307c42c791590e0a42442fa881d006207840ee847f045a469c032806319de222c6c841f18582207401883d107c60b5c0ef85190a4e07840f882890d96403402a859d04a60a5c3688a410932375c6c68d150362018c04486bd1f1a41ac703862b099a1942520caff156e342468a8d1100c616341ce8a4101112ade0ed89d30a32149c09884cd164d1b4628c83d103b6149c34d84d30da22bfc4e98b2f164e18fc0988d288da312646eb8e031a2a0ccc58385ed16111b2e0188d6d00c62c3c2428d750b1a118c360c75701190a2616085f507a20f8c16b86d107a2146434d8abf157a17b455b41f18bea0f441f182d705121b2c0f885bd050a0b741c582c107a20f7c8ce86c10da21ca41aa831107362ac2365c5f5051e1b2c6b0c1e103ba222e17e81028d970b0440e803119c202d444586bf0d96034c587c499090a35d2445c05f0f4f00c4046428985120a3c1488d72851317d42de91891ae642fc6c182890cca3602384c4991fcd17d61f1870905ba20741e882d7161e00c4445861d0bea31c4026804b1982488465a858d062640dc80387268beb187416083130e4e1e9c80385f5049234b66968059009a31f2696cc8b009635d2445cccd19320b04026888b1bfd2c3e1f183d90e120c0416e881d00622c3c9108d2d0b1e40dc38187290626188430e8e27199a11fc9138e14961f0f8c1ec8709060220741e882d700aa07840ef900d05ba00c46b08fdd161d41c61bc908a9fbb18740f081df201a023435f86c11fc21ca47ee4b0f999a37fc1608499156e094c138828b15fe2c3c1c88de49ac307840ef900d000e358404886bf0d823f84365872920e233348718dfea0e318747eec31305820e066608cab0b1a0e026b0c06100ca07840ef900d03ba066c6b08fdd031e41c41bc8d190362376a838c0611fba468c0de90709fbb18742ef8caf1fba34ea838c61d0bbe32f46eb8fdd858212647ee4d6180c201946928e151a8e06c48d18de49a5b488465a8d7f0c3a0c4c393872b0f4e42442fa8d7500ae341c04888b383be07740cd81b1033e35cc6968379031d1c2638488a983c20774448c103021921a6031909c8f5311fc6614709903a1c2443492210f5232d42c7861d006240dc3818729021222a465447a9903a01341e883e305ae1c24434861d2442224412487030f521ca42fa88a9021233aa454c2e7062522460268d75111712640508ab690d335fc2c78ccd0062092438290910eba21a402680571932349429585210a32149c0f081dd11160ddc447c1032011222e0d68d6090d333340188dff109312642314709903a0f441f182d703be076c0f0900d00aa1c246ff8ccd1a4a126416089d303ca3582384c1e103be403440e805500960f441f182d70c3a1c244348cc118e232ac2c68849196e0a142d585c3212e331a434c2c10c3a2af2384c61d00aa012c0f081df201a00c443482c11116322c68a888f1b1a0b942da806306261c24136488f83c2077c806828b051e375c6fb81b10b5a466c3e0488b893216343d5c5f50f5622163ae846290d3187402a804b03c2077c8068cc118e232ac2c68849196e0a3c66385ad212d212617285b500c609b438588219fc20e0240ec3d107c6)) (q (ReplayFast.packedGroup 6 0xbc018848504d601340ed83df0a4e016c1aa84cb02ae066c2758d751b0202443ab90b489d711fc275919d0d7e401c8bb8e030946334a2eec1e103be001c2cb85ff0af215ec01780310ade1804242826b1a9601341f183d90d1e11fc086924106021cac18c84eb233a361466d86bf200e128c70544eb997a376c6eb8d7300ca165411643198522176a188c4ab08fe323a135c04d1a96001c6388601191632642cb83e307b21464293826b0e5631fc18082e506220a5c90f816f193a31dc26984c515810c462cb872b18fe0b94652868f190e08ec64585190a4e3274188831900aa094c63b84d3098a0ccc5a743198b2e077c0f0802f0af217fa188c3d107be1cf491c805506ad09ae64c859718fa07c42ff85dd04d631f46d182bd06320c4465243198a42149c14890bf0dbe328463c84eb09be2ae2188cc870d1e19cc64e426b98fa165415e8233089e326463383e303a6076c1ec81dd18fe0c0417285b50946291455789cb0dfe1c0c14e80c71f1a1e6c394838b06220aac13583190436106c1f891ac9b4731f42d585c30b8231fc64782e500e2128c7c7826c83e3128c2ca803f03e1352e6a5800703e601346638c930066324c80085ab0b8e17247928d95011a1af491d8d829b3f01549064d839f1a1eec6794d5780ca411c8644d4ba042001a696c28f0bb51ade35f8088892f12c424b86b69a030de41524b2d9be635d4524c0652355290605a89c38956435a40ec5c5200101ae03590d883e7013400383e303be0f440f0881d03e631c464585a1201a0b4463e91a9193217843378c9d194a1a3c2fe48858b8e400242cc19b037a06cc6eb8d1500aa22120f9c04d000e0f8c0ef83d103c219d4337866910b2403416889c303e6334c6f48d811ee246a4031805f1c92367c67f837b20f9270e66b8d831ee246a4031805f1c9a368c6b08d0083e707840ef900d08ae07cc85c8cdb1b0a3dc48d48063138507ce0f081df201a13245248def19b6361452081f32361292634786009483077c0ee819b035206cc682837d031d216628c85271bae380c70588591c0d2076003845f0cea19bc334881d0a32149c6438c9d194a328442cc59f217218ac34791cb09992076003804d0cd219bc33a8039148229243aa8fe120721e8487988591a1220745968065161e13e40474b2d965a3862694cd290b9217146d14d299c9a17346ce481d903a171c2e58e4c9a13018c0464859809a001c33a8a4114923f843d090f30cd219bc22f85190a4e16ac2d785b110b2132c40e8b2d8a42149c70e8d910c563eba42cc007103a2162520c0390cd219bc2c486bf21223f843d1846521e613d459685ab0b5e16c401c858908ca12ec42c845914812cb684887a321e600e42c486bf1fc2119425d8d090d7a40e45878b2d10b134267268e5121723922596c5c70bc2116484887a321e61af47c686bf1fc216245208063164f419c1364b0f80ca11d240ec5210a4e07847f7881d1b4613ac7268cd72022469c680481d88f2400440e8d46949300e42c4845f2222119427784bb149202440dc8d5694930244046819b1492018c0ed8d9f219e3422524c08d00ca02440d4819b03be078411e8b0f05162c9c68c805b14912c9e0ed81dd164d2c3e0ed81dd012202340cd81a900ca2c3c593d1c502ae0d346a54b0f9a3243e46824ab786a2056a524c459005d290601c90b508ca12ec52090011c9129062cf89c31c9a43bc72a49c38b3e18ac85c8e511b4e23862f0905c90b3387471090b91c3101360268db910b219d46d5482f898620ba445c45708b21232442c1df03b61464293815521d2054a42cc04d1b72001c1f183d10cd237343378dc91ba6167c315868f0c9a0d2c1688600903b06a404847a989d63fba3d2c1a901151d662c4858b1b6201646b747098d1e0f8c1e8909b0c0a0c4e12a82d0809b32ec0f081df009a1c2401785790626001c2cb83e307a21d6416885fe8ecf0194388475988b236d422b8db1007e15f42458c8300ca176c14b828f1b56361c38887650d7a37347c690391f9d1c460de808e8e1308ec1e883e305a215ec00385970bfd1b6642c821b11c111ae06688708627077c0f090cc819f15bc301404d809a122c641404d809a16f400385970032006c2f08581090a36c423f8db5019e0a2603286bf0d7a3f8481c90b5214a37243158dcc809b12146d8848b190600c4003859707c60f44026805505a235bc2ca80cf0d7e3f8480390b508ca092c6e484bb064e1c42067c09103723542026c4851b62122c6418dc319760f8c1ec85190a4e343402d84cd0986033c1478d870602013423f8db4819f076c06789c2809b01c40f081dd22da48fa003c81d001236f465d8007009a36c2068c701011101360268c8300ae34340d980591ade07cc1244007801232ec6de881d0b1a126414482c31ade0154686804b190600c423187590ebe1b3436383130116001c06780d086270154686804b190606b46a84289801232ec6de8499103a0f441f182d705120154686845f0a32149c1894289801232ec6de881d006235bc24c858d049207c64428704819f07946a84009903a00c4067846b1bf6002464b804b009248846be8d21091607c47114009819e0f441f182d7103a11ac6fd8ccb00621c246be80551a42002471186d905121d9c71b4289a4820bf41448d988ecf187c2d690a08db3) (ReplayFast.packedGroup 6 0x246be8595008a056c35f8fe108ca12ec35e9039200e001c7088087091a42d48648e3d1c86166431587dd0ca1056e0038e1100ca0cac6fd80091afa01140464007865637ec0048d7d008a001c0ad808f0372357a0adc1671a4200246be832b1bf6165402283e70a56077c0ed85210a4e1afc7f0900708ca092c25d832702b6079c439400782ce348422c805d00c63664447804f000d059e0048d7d065637ec2ca8045036617d48a340098012004c028800680130cac6fd80091c46122c23f8c971c2200e4032816704ba05bc1188de3051e06f40b6808e84bb0024711848b192e11fc7088065065637ec01c8d2109220a3c87f816d9b7a366435e816d1f1a0972248c0091c46059c2ce82610696378c3368e430b7e176a0b3c0091c46122c64b847f1c2201941958dfb007238f485a875f0d8e059c87e8d2082cf38f40b786731bc500265228009192e113451a4009865637ec2c4823b03be076c0f080390012384422c802f00ba02047238d451a4206a404786bf1fc2119485a84bb156e38f2004c0650b5e0cac6fd80390b1231b40e98a410186059c8d390490d7e1af484884a9094a12ac7f08f8d20721e8c71b846508c62c3c2ea853909ae12c43a087b109223664312800900fe35148168797001912463dd862482cf030c19580650b5e37ec01c844f18da074c67b808d209201346de86bf0d7a424403c807b1f1a40e43d18d451b322c3c87986e309c2154c0b384909483332c520810719ed267e16e899e94830cac6fd8c6d03a6019401c808d20921afc35e84a9094a3f8481c918f161d0cae1f181df07a2076c0f0848508f6121c7118e11192e16bc1958ccb00a6038c0838cf71abe36f416981b9201a024435e8f8d2072425487d8d9900fe3512195c487192e290469081b3065635f40f081df201a00cc23d8e1100ca121471185af011e1af47c6903921f6351403c807f19ee366484a8dbc94830cac6be8059090a388c0ef81db0cde38f42648ab68657121c64b80330656348402b8487192e00cc2428e23148229163378e3c94830cac69084851c46077c0ed84c902b60d3451ac6751bc50cae2438c97090a388c2c5847b1c2201942d78c6d03a643fc35e866f0cea19a481c8e3d1bc6390c58790fb09ae0cac8828d98933f3e34136416d80ba16ec02d8d4500f205b467b48a98b723e92447c1df03c208f4041802e90ef16540229051206d21ce009800690b7087453948598b0a175241ace150e9b351c02d8d9c8dfb150c1ff868a894f3eec244cf85086d11ae041916287bf150c34543658e2e1d32124c04d08d631d403d8c7f00f231e437e848904920a5c643836518e2320c2538c9705820f441f182d707be0f641c280fb15ea2c4c1868443161909260268c8308d631d403d84a700ba325c63882c1106a01f46478c7f0b7631f4124899f0dfd12260268013190611ac63a807b0dfa0f441f184a705ae017464b8c71058201f46478c7f0b7601e463c81dd146a122463e82490dfe3e3481c906502d611d241acc7f1906326430e87e2894f01342358c7500fa323c03d8c7f0b7601e463c8c8300ba20d464c84a7213920d681086fc8fc70b94873909c8dfb01342358c7500f631fc6418c710dfa0b9464c82dd192601e463c807d07c60f4463d87e305ae325c160862103b6077452789d7043a2d1a3f1cc8f0bc21e7430985c519411bf663a807b18fe01f464785bb00f231e402e826d094f129c3864011802204d2235c0e50219016e0d484dd0df9013602d8487015e016c02683e307a21f8c11d82d110ce11ac15e8109047a32dc1ec921719520b8c435446b83b6205c11d846b19691f8e02d80a303be0784017805b000e077442281db103215e42b585190a4e02b42fd88770fc608746b4868f09fa132c43948039ada0b8c67047af8bc242ea3abcd6d212a35ea18cc3e307b20c6239ec803106a086442d4729994a1a3c64e47038a560f8c29083d90a32149c0f081dd0602223a2eec1bd1a2107ce03187af21390496019870880b707cc0268d4b00b6331c7138c93006604942ee87031b2a018c384c10f21391c0e22c81df03c208f4017805700aa37dc6bd84a30e0a424404881b91ab5177609281f300b6324c68e85190a4e11ec266804d198e11ec6fb84c30bba35ec0d9803301221afc7f0895b1c5607840ef8459047600bc00387091c6517760199144824b07cc02d8c93009a331c0198d4b000e0f8c0ef83d107b2078470685dd060208f42468457201a00bc1688057024a355c7178469217238ca2eec1f300b6352c713804d198e07840ee8a41020633ca092cd1d1af60af4119806508a200cc1e881db07be38ac1ad8593066a09148ac8aff139a049437f80c70d5113ae65b8d9d1b222904671405b80b6043218cc3012481055e01980391981016e1e883e300b60b4400385971a96055a135c5c30631055e0f083e307b20774081872b0601016e00385971a960f8c1ec85ff0ade016c2ed8291060222a202dc0070bba07840ef85970bfe15e42bd802f006212141358d4b07c60f6402d872b060211fc920815709d61afc35e8fe120721c0c85a88588e073864724847319fd13ae046919d00ca376a0abc0910d7e3f840ab8cc1216a334a0abc157216a37fc6f9916119d5055e70c8e4922c233fa02dc0070a320f442ee81e103be165c2ff85790af6)))) (q (q (q (ReplayFast.packedGroup 6 0x13c68e859500ca091601c81e7811a1afc7f0914683a7024c6fb81a383b6078452288768127001c0ef81db03c2115c02980e305720b3c6bd80370126365411e888f005e383402e807b00fe02346798d410d7e1af48039039206e11cc3cb85931c4e38bc69487b6812700dc031808d0d7e1af48038f8d206e15843dd810719e5002602d8087000e002422c8093006200e401b8035111e11ec0d140938012016c00381e704ba19ec0e9800708b2223c6b08053009e01446758d151aea017c04681b30d7e091480380931c05097602d800903ce1164176888f00a6013c0288db11bfe187c12e42ed80b600240f3847b1b1a041c031808d1b62490c27541d3800e030c0e981db03c2004c02e808300fa038c167847b1aea02346358d8d05da33aa0f3c00900b6001c1f181db07b2078422f81e70702004c02e807d05fe138407182b9059e023443b8d6f100613aa1c0c1e70012016c00383810cf70f8c1ec84e1020e0bfa1c0c1e70b12117c004845900b60e046c380630cf2013c7238d0c8cf3077c0ed81e1005e038c11d82b90bbb21dc6b74381820e490c1c0805f011a13ae35e90911f1a1e8c84484ea8703338c2ee80630f8d079e02d800908b2223c028804f0b9e162400381e70702343487990011a490e061c086bf1fc24442049c78d0b3e0ae404945dd8a56148428c8527020e40220f3c01303ba1e843d18fe1200e4244232808d012201840cd81e71a0a41c42ee41e783ce22ca12ec1dd1aea34542c58dff0b5a17543d087a3200e424481780910da2375c0cd90711a75079e096824a834735d468a85a302b60b3c13183490545002602d800703461784004825d006200e401b8035000e076c0f080e3059e35d468385a103cd097633d800703b607843818065011a1afc80380e304ba0ae43c6873884bb019404686bd1f1a1afc8038fe1000e178406181db0a32149c0f080e305720b3c3c686790eae35d411e85c908ae168423685fb04ba19142674703800e076c0f0810701c633bc15c82cf00be35dc04687010f1919ee00385e101ba014402780530186077433d86bf011a0244032806300c2066c6f98d191aee364469f8589045e41c46ed467b800e401c33d8d151aea162c12585ff066a167c701467b9fc2001c33c8d1912b638642cf85fe8cf3162422781d300ca16bc04690490d7a40e423a899f0cf219ec63482330f35002600381db03c236d403282cb011a1afc7f090070e06038c029804f0eb236c4686846512b612ec6e4909b00111c0e00382b9059e1e346b742cb83b6078416541a380b6077c0ed81dd034608f4381881d0fba38542d6861f0fc643cc2c487a10f463f848488465011a024425d805d00c2066c69f818f06f2376c0d890a71a311f8e00381df03c237cc22b8053005e1f8c02e91968fbb001c0ed81e100ca16bc824808d0d7e1af48488fe1200e40e43d18475106a270c3ee878d148b0ae4071499f8aa616244cf8462938731bc2a980c303a6014c0288dff1afe16248bc899f891e463a41ac0070c3e12ac8798a490e72014c0288b2c8e73041c39c481d847a001c0ef81db03c200c40018039006e1f7430f87e313861ce403d802f08ae1b8c59647e38a56076c29085190a4e07843718d788fbb076c0f086e31afd1ce60ed81e10dc63382381c05b000e076c0f081070fba0b2e01887028347016c0d18063059636d46e187bf020e339a381c0371ade1b8e16780e28d87018c009803124750b2e0d1806300b6030c0e982cb18de1b0c009803100a202346bf82ed0e051b0e1658c6f00c6030c00381d303b607840718107059e33e43618d7e8597018c0ed81e10c3e42743f1870d05724244046803101c5068e02d800703b607846c38d911b3a187c5248d6d024b0b3c02880e280b7013402e81a30dc601ec03c82cb024a016c65b8d911a5e00cc2d787390119016e02686e300f60b2c0d1812500f201742d8805b02ae00cc01a8cbb198632bc5228ccd1956488c82c8587197a4314669405b809a01e402e808d0d7a3e34844881d05ca36d402d8d32903b013403d807910690496026805d1b72331c6ca81251c4d0b2e37180070bc2013403c807b034601744cf82cb1986364469f8033011a1af47c6908906ba0b748dd8e1c8597013402e81a30dc601ec03c80070bc2267c165881d14890b2e019808d0d7a3e3481c82cb1a5e414c844499f9c1a331c6ca8d41006616ec3ce808d1c5e1af44cf91ba948b32bc65b879d19ad29062dd87ba946b400400347b78f6e38aa439cce108e635fa3eecdb519ce36e46e185ad0f7b12ac82446e3810e0432315c5b5213a09b41778ce683470f64026807d07c6020c17f808100ba001c270847b0346370c6c38ce722da32ea0d1c1a319f233cc67186b119d5068e0d186bd21223e343d184eb0f7a45f471344eb9b2a36748798d8c89c31784264c5c70c25068e04891a7034512c67ed868a89231724800432b89d6361a0adc05102b509762d0805703cf11b4264866f1b01068e65981a3195d05b62e4908282cf060c0e5415b8b460b3c12f400987a2146430085ff0b3e1a5a003c007192e1204708848b1c4616bc0ef81dd00121d5481c90fb0cd23514721867500ea378c1be81c3031d00260038c970916388c1958dfb001235f42ca804503be076c2329147097634840248155038a28d2003c32b1bf6) (ReplayFast.packedGroup 6 0x1c0e2a38f8a80df01bc3cb4345880a07e218cc5a30631045e1a281168267169409946e380b244d2368c54923ed1b0e21391fe8d6b14cc2af46b18a82487233dc541086e1c3c90e4679887607ec05c8ff48c5b10340a5864906ad18ae138907e8c1b037c8e945dd8812076c06f8fa30a2e07f2295c40b03f1004605a803b0021149e186903e8a4310a472044eb891e14e428744738d5e157a1ecc17b08560e121d0c409208a0d521c0c3f3203d0cae2a181ec85e30d84178431980a20b3c13143118b3e2382176c0390b1216bc176808f0d7e1af47f0903908ca13d458742ed8b5e00e42c484ff09f2427c23242cb8bbe183208bc11707410976031908884933f84803862c845f01142ca8464840301d408a81bf0329079e0ef81e104b9068e19a824a82db412c136406980f2040a018c4e317bd002610d8bee800f079c00481a307c60f6403482ff000e324c0b68c8f08b2223c23d8031191505b600481a3000e079c1ec8069242e0804124846f0512077c0f0888b005d001e00381e707c60f6403483050bc20bfc00481a30492165c117848521ba17ec63e8c8b057201147eb84c10e5101a610081e70012068c124800700d205b42e1822f2106170c1428291190e09242428c8b18fa08f463a8c8303be078464c82e7062222ac8a5802f009e31da0b6c069047a080400481a303ce31d46418249192605b464c82e70c3e16b41658c8f08b2223c23d804f1916428463b42cb83be078423784ab115600bc144c053091905b6034816d000d01a600481a303ce31d4641800718fe0b8c034828905da323a144cc7f0492320c23d867b19163264358847f192508060d180090492001c0098c7b03c2076c07182cf0046079c63a8c8307c60f640ee82890596323c447808108fe0bfc63c82a1040228da165c0090346079c63a83e30a420f6429381dd08de0b2c17f807f04e631e427484dd040228f2165c0070012068c64181e718ea0a2402e82cb00fe31fc176c7bf0d66326438685e10ed246ec8528ca0859711bc290852703ba31e427484dd04022962144c2dd05ce0b8c64c816d18fd079e00481a3020e09220e9c3b50539068e04c810b0099055e03887be806300241248589000e00c4027805101ba31dc63e86010e52256c19a86b4824b16ec0388f8d164d01f60228595206d016e17288b68013002423f80070012016c0ab8485024a01f46f981a3009a017404686bd1f1a074c03d8d91213a408470a41d38a42049428c852b0a4e001c004805b090a37cc0d18cc300fa055c026805d011a1afc80384a31af21af47c6859703a63854315872b1b21068e00381db03c2041c0718cef059e017c0d18d76824b001c004805b024a055e01b803903b6078424281570dc635d2092c06500b6002400381db03c204940f38485020e038c15c82cf011a1af481c887310ee33ac2398dfe845f0a3c0ad41e7801216f451a4125800e0024810812483a716f42f083e307b240d488b85bd0bc240cc026412580ca023435e90391f1a013403e80070012165c0e981250b8601fc0f385610b6633341168d2d10e5079e032808d0d7a40e4824847503ce13746a341e78956137466f41d380ca023435e90391f1a013403d807903a611d40f3909d09ba34ba0f3c04d00f601e43a641d38b6616ec6ce412588de0cac92186b280fb001c02d807d1b6a0194004859703b607842428db1024a038c15c82cf0bb9049601c8db500ca1484293804d011a355c35e82891b9a3e3481c85bf1f9e176c6c3827700fe13a432e407d824a01f467383d908b2016c44783e305fe361c03180090b82001c0f38cbb22da074a0f3c125010234cc0d483d908b2016c44783e300fa0bfc6c380630012170400382cb011e1af47c6862b03a7420c6e1412588b2016c4478d8700c60024026847d0cf236c202dc013009a013c02d8d0d00a235bc0298db10012001c0e98125229636aa0e9c05b002601340298db100a235bc2ca804f1a1a00c46c3806303cd04962e182912229016e009804d00a2013c029803100120f8c1ec812503a6170c11782ed060a0a14148831900ca0e0427581b10d86023c02d86bd207221ca361cdff22ba33aa275c013009a013c0188d2501a233721c0cde519d203462d987bc80b7016c0d880d0863337cc68c8d770126376a176c013020e0132132c229044624c2122c21d126908be00481d30b8628d20e9c1d3024a001c0049021002636440188d9d063216cc3de8ce283a704940098009000e099403190210632490c3d386bd1f1a427413685bb1c29049623f800881271654117405b8b2a455a004c05b001236e40498df7007204946ca82451c1a074c2dd8063011a1b0c6c186bc83a700240928d9500c6016c6dc80931bee00e4043800703a602346bd86bf0b46056c16782631fc20a8c1a4834b1a3a256c7154245801204946ca806300b636e400381db03c2091400981d30dc635ea122c4590012016c0ef81e1048a35ec12ec23b00a200ba122c05b024a00246ca8db900c6024c6fb8039011a1afc7f0859503a6013c8a38d1c824b002402d8db9012637dc0ee812508b2223c02780511a3a35ec2ca822f048a377c0308d4120e2066c04888210d7d0916004805b1b72024c6fb812508b2223c0288d7b0b2a013c1228d1c824b001c0ed81e11c1a09740928d7a84bb01940498df703a6)) (q (ReplayFast.packedGroup 6 0x14cc2988c269c1b144c09049c3803a270a705c5f307fa47d2703c5470e51080e21081d704051c3e3a6870f19fd19462be856b0ca1380e20d8aa68d6303342f886b09b630eac22546458a8a191434b43df87fe1b9c3e2832b07be030c6d84d618c7635821b8c9a305d32a9c10c8a2c84073e0c399873b04060ba41b84dff8c0a313c7a24dfb83f2194237ac41f0de937de2cb8fcc9be7097482b912c9bbf169c3264c4f9bbe313c5dd4ddf8c72377a3dbc5470f6d1c060478701206d2e5e2a381fa931303840a081f492ef26244bb8b9684a70ecc12980a50539350620f8d409bdf0fdc29e8f689bd307540eb89b69af305d46bc4de59f3a40fa6f1c1fd04620b426efc6371761376e1778f2092ef10bc4bb4dd787da0cea3c3c15f0f0d30ce1f9868a8e6f3f2c346462f8b9618ba37ac6f50e6e30ca6e9c41f17c532ae15483f50da5317e202911a98670c5c1c78caa8d1b0fe43464c31a3c2484c0ac4b479f8a443a596cb2d18662d242f88c5e965b2d1c2f68b2c968f30c45a34dcd87322abc3cb497793120e7c4bb4dc988220fa21ecc271075a0f626bfc3f71afd370e1cd83be9b7b07041094db985a217846dac5a30bf535861fb81311ac10dce1c78372989f18ec6274db18bd20b526d5c41d1ed9369e7e987969a8b0fdc0948d450f2d0ce618b83389b4709c42148fc8825b18fc29d812d2279367634e911e9b33108c8c34d9587f2207269fc39919ce1e5a375c6eb170504c60988d3e9b23109c7dc4d8d884e100c2244d3b8a8634ea6c3c41717c526261cd839d13113616098863b0675360e2e085808dd732ec63042f78c660bda358d1b70dd61ac26c0c52107ba18aa6bfcfbd0e9635f61cd84369af70e345f14d79864218aa1c4d20302f60e241ec4d7784fa0bfa6bac32107d10bde121833885e70bdc1e282f29ae71bbc3e787529adf16642ed85710c9935b62ce82d49a7734ec7d84d6187ee14f409881ea9abf1d2c6adc417086d352e1ff85430dce1f146a54821883e20826a5c32b1f821a2a08dc11b0649351e02c913a9a8b1ba439883369a8305ac2aa837322ca081a69fcfd3067534ee3e686b90f2d33062a183ff19820caa699c2d705a634be02891529a5b014402783529a532f8c692c65518ad0b1e1f782c69a43103432485450d35347612f804b06a5260668e8981178d347660a83931345346620090689a2b180477c4c318be630c267cc5ef10b1097e1a98cf904bd34462d185fc9a1b1a0482747b98e361ee20c4c189030a00ba683cd0500fe0bfa522c67f1489341618282ff0b920a1a647cc8f19ff0fbc21c48f391e223cc0174cf986a6169c1ab485987fa0b1c843868c8def0c6c42c469185521bda286c2c70d221c642868747093d33de37582c699e7168c7e6418d831a336a677c559042d1c867ce8f928e3f10745f146f78c161c82178c6f30dee1b4c38f82f099af109c7db4cc18dde335a1c4ccc1071133ae2928517099933a6352878899cf1c3c21b4ce38d4a1a62670c54923c20d3434d4ca5994a2b6266fc53d07e204ac0f54c6982fe46421a1c3dd06860b4a28ccc6915b1111683a8444867b19f4204833d05a614641a5869a8d2b11b48d7805305a1191e20486470bf21a5266ec3ff1f3d31f61ff8c7c99b70c6c1c24c7f87fe150c63f4cd78f9e1a32669c21300f20852666c409029a03840fa4ccb9d9e39fc1778eda998f0f741684cc381620a72660c5cd00f60a1265ec5bf0cb132ee3058c4286830d041f44cb78e661b921d0c0750329095e12b83a0996b01dc8924cb380ee0a1a657c4251f0132ae0b0837285070a0c7f5828100fe13b2654c3bb1dc932964ac839315a1328618e811506a532763508ee099330fcc3444c978cbe35aa649c24f05a9059e1d38166991f0d948f54c8b80a61332039c07300f20722643c18108ee13b2641c241162531fe3458fc3065531f63e286e70a860cac34580c30bd2454263dc68105620fa263cc17920350b162f782a9058931de0b984b698eb3e141034c7183be0c747d041018a860ffc63881ea81ff040407f4c719f863e4a375c7170dd531be09e814d005d26061cf8395130131b6387843898d70d6437184d098d30e7c4ac4ac187ba0f3c1f18ac098cf0f741e7835481ff03fc0174b4f827200ba596c5ef16552c9e29f854314192c4e18e802e8e433eec210872095eb09cc0808302956f0c0455b830495833ed489083e89573106c20b8a6e949310645244ab780f60a1a557c70f077d296612782a09493105c5ac4a45863e0fa216cc2d906b528f61f48fb50562160219ec409067928de2449028946b014c23649c3804a06524cfc07705011ece1568409000e1ecc168433d85a60cf41f4495b86920b5233cc5470cf124c620b8fac91671d4421b48ab9f26048c31984d0911f106c104487782c2080a439c7510871216621583e8906b0e7c21b470388161c0a410c16b0aaa081a40ec5ed2399200e15686ec85b30f7416c47e3893e1f763a38718854b093c15247bf855a0b4a3dec60d23051c462d88858817f076c05f459380c61c4215dc3f50575068e2c981a2860f026c18347b7896a47a23d3c22724291e5e1fb90928eb310248914757808a3f5a0ecc043228d044e0ec8112855708dc155474d87f61ac2195c3ff06551ace03886b28e73169c90f472b87fa46d2394c40f1d4d) (ReplayFast.packedGroup 6 0x43ec89690c91a9a34ac6818079201d174667e8107199d09a6031909d213e16a40198031052e055c340867f0cfa0d9c13485c51c72180c3378a591bbe392a134d09f0ba2171c13445d1a13e11ec2e843678c421c42134d09f04ba0b7430a85d0806700c414b8157047636ec64a8d9706ce186422b8059213e16ac2e385c51c1e38c43ce8d4316ae1c343dd8cf5006609a25abc76921911866018829702ae32546fc803906ce365c134870d21223422134c0630d0209a471885b904da09bc16e86190b8e383c5ab876b0d8e34225abc655184909a6340867f0b8a3efc30c835f05ba09a21b3c031052e055c64a8d9700c636ec714909d0e1a42441b38df90e1300e468443679b2e018c6dd8e29213a1c348488fc1199201443b485b50476115c23d8e0f204e12ac87d8cf51a860d9c019c079006600d4664907b1a3d0d9e6cb80631b761c24714410f8cfe195c32c84d706be0da2018c03102ae0a8a018c5d7047616746a483671a6e00c4340867f213e16045ab8df5007219fc08786570cb2060c0de8810821f364c0318e1f021e43025abcb57197a0f841ed8387214e42946d44cbd87ca0f6c6e78da5245a0c046988e4e96af19fc1e983db0cfa195c32c84d706be0da48498da886d3416c612436796ae34dc0ab823b192a16741b48c81190a0f941ed83e10b7e16f41c38ca306020d9c64d43698d0219fc2c08c8519021a0465e83689a931a0433f84591b0534e6340852907ce147c28b8e091bea11643174d3782ae0a8c11d859d0bae36bc6c5868107ca19fc1ed8581245a0c046f38d3185ca22e265ec3e507b6181c172830111712d5e0ab85d3054513c6340906286d3183c64d403187c20f6c1c281570a3e14941518cbd1bda16f42e084f10062429472b403187b60f841c28b5700620f941ed83011b6e364c70b836786ce0b945ad403187ca0f6c1808d371a620da40184d3786ce34e46a48b5b05ca34da69cc36700612d5e1f283db06020f841c28daf1b1634e46ee8de706de138c5ab4ded84760f841ed838502ae0a8c2ce8cbd0d0219fc2c0845907c20f6c1c28ded214a36a472b90a786ce2372852c3d307b619f4849c4430d3d37b66c58d391bba1e746f64cbd8cfe32f25abc2e516ad24f6122893d2126087c10c8a02a12729ec11289b68ecb19ac70f4157852a0a640ab8dbb0cea36ba0abc295051a0a648498de11b2e1204707876505320a3414a90931b2e120470785bb00e238c4852826d0e1a1da461284d702ae171485341579b2e38a40ab810919e9429e33f8656a14b0a64718828d1b2e1a0416e82e5237638a284fc6810cfe08ec22b85a90b011f0634087c11bb243cc8318de68f83116434085290cfe0f9c28f851704761f0431785810b8e427c850c66b1c11427e879866b1c9d425e71c90f31bf91f062d185a70f8216c43388da08f831f043388e3ea12719d46f8c67d0d3a37c2844c675210f19a46f6507d8cea37722c3c5890b0e381281bc2bf206d12c62f684b0a0eb10140fa50718b7a1724150416d8b6205b2835c41b0aa23e1a348c0ef0d21419e1fe85ef096141862a885351c3141661ca8d5aa0a300e42c68464849b16541264701857e1c02697c34b1a5d413e1af8f8d20c93f06019808c98db00dc0464c258b7641823d5c499007e1eaa5cbcf7b045231b259dc405172d119e59d85f3184909361268466888b100c222444788023f0422342d98812093c16c5045a16e081a81ec30f19fd40d61d891d4a0670c6c1d390caa05f100c895501f87e60c3c2f7916f19fd406e1878434a0230e3421a500d87da35f27eec3f703d535e62a391e885db01941764767806e1d9a63bc3ad1af12c9e09d8c768f4f14d459341a38082068a135c59904d50f8e1fb87a687a30f8c00385e907a20b5a343c3fd0d0d26a620491309283103c89f44e580f21392258c53509611f6e1f88fdc8fab1f5440a82270fb51f5610e82210fa9095e2cc8256926724cc4a082271351402620c841716b524ce10e8221126540061fd81ec947310541f4484f9472213a7f3c01d0026038a7eecce703d924e609c89389faf15442a68aa29fa73f0c3c54fcf883640f2378c6f10abd3f362e785809f97103434d4fc187aa0f2c1aa4fbd8d5e0efa7c5c23b1f153ee62a4869a8def077437b467b87f619ea7d2c45d0afa15cc32c84e69f4331bc21d4f9f88ba15f42b9865909e13e3e1f881ec9f1708fc1694f6d8bd2001a49cc4b912713da60c18cda9e4b16642ce83549da313f45bc4ea789ee2a4e27d8a92868710241a14e5589ee13ec6254e519c8248ca726c3b31c93052c7bb49ad847626b2102c5510d76081249cc31d1271033e2b280ce969f106c21c4a118a6a14dc2998a10947b102451e426584ca088c11489a8909f213c10e88249473088c114881284cb099451c49fb87e20fcc27b8a269383013c5a749ad847a0a724a1c6e70e99216e4a1885b13f5250e1118229135d099610e89c0848b099412282651286089c4d6426584560992122c221048928d62d08a349c870e2c21b4e4187e20fbc1f989d89c7b140471e46f18de2081a71ec4f7132b13ec4ca4e3789ee38ce27d8c029c5f05f42744e2b80f201ec66d4b139f6a2c4c1f44e2785ce0b8c7684e238aa21d021c0c38107e63eb2710c551041138762a8841b1c33157c37882089c2b15441024e118a6a))) (q (q (ReplayFast.packedGroup 6 0x1bc01f858500621eac165815b18e634bc64f80011fc21e848794001806213bc331800119461f1c7ef8c8082b716143d586070bd200c401c90f30f421e8c7f0909102b600c41f283d305ae1ce466a90ad195a0d2472242cb807e16143d5806f006243cc3d0879f0f463f847c69091059631cc65f80390b0e40c4658835105ba0b942358cb886a300fc2f480310476097465c81571ffa169c333866519a90b2e879879f0f5a01bc2d6803f0c3600c41a882cb05ba0b942358c8086a343cc3d1909100de181c018803902b5064e0ab8d0a82b70f941ed81071a120234182805f08d63392037c03f0b0a012c6fa87ab198a43cc3d087a31fc242440378c910072041c046805f19e101be0258df5006201bc0ad91110462346a0adcddd1bea0f4c1ed85170a4a386c2658d59088613042188ad680df012c6fa844d1c3642b41a88d1a807f012c01f81931c2500fe01886810cfe08ec22c803300de37e4712815b0b4633240ab85811b7600fc6cb85ab0b8e38a4172810f036f120464a410f80c645aa037c68120c601bc025823b1bfa168c0878d3880df1164340852907ce147c28b823b036e0d5c84b90f30b46055c31787c11c9e2d5c037435788b21a0429483e70a3e145c11d8dc10b4618bc3348dce836f1e847f0819300624444337866a83271a0433e8db480ef00fc424404b8c32012c337867d0d3a394a025c4e708de00c428f85170a4a37e430c84cb1c5a130424680770326012c2748d4309ba2b8a0c9cde11c5a0f4c1f08d1f06ae0ccc564404b80960f4c28b81bf2056042c0fd407789821644237851f0cfa14941a88d1f03b21d543ad90390dba01dc2748d4309ba438431c8c4880ef012c01883e507a6147c1ed851700ee070c6cb81090216309410a81fb036e357426b8193074624f21a8c0310bea0d242d183511c8901de03b8379021234144cf46198b4e18622fac05522fd139e2ce80310bb619f434e85bf1cae167430c80310bb619f434e85f50b7e1d9433090410ec2147c237852509ce296430e8dd494b3136c62d47659c7e199400647618062380471c8e4f0072163486487631fc213bc0ec8e4b0462349a335cd23046238fa333ce09001a126466c4661891619821a8c3e507a60d42330c59d0062198464f85db0b7e199465146618b3a1866018867f0cfa08c4675864a8beb1a0433e85fa86a3042c16b41b780620f941e9825b04c2168c16b410f8cd6198c6ec8b571c0901be3318e4a806708ec2ce8d488063043c018828f00660d447078db70516377403785c51c2e06dc87945c58d021724307458780c2069c8ca44c98d02186c3078dc686a300c4147828b00de08ec0ab85a706a2043a1c1cfe121690d4617680391bc238b40de85f509dd0bb633a82698cde37aa087c269006600c4145828f047637d46ec8df902ae169c0874269806600c4145828f047616a484f81570b9a37743b28e0e836f1e8c8488091036e35620abc6810cfe11647e6410f8ce23812019c03300df055c018828b214a329a019c031051e0a2c0198de100de169c067c6731c5901be018828f051600cc6f0806508de19fc28f852500de37e40678e2d0cce3ebc71840cf807200c4147828b1bc21a0433f867d1bbe192c12783510976347c0d8808f0d7e3f8482886031c4901be018828f0516378484f85cd0cda38c2019c675006200cc84f85cd0516421a019c031051637c417681bd0b5e1d8458784d7006200cc69e90a10cfe17341c186608067135c33f806f21e23822018c1570066043c64080311b1e033c1768d92819f1164340852907ce147c28b823b0cd2369431785a704d100c608780310066033c6c9851f08ae08ec2d485170d0214a41f3862f1b4a2d5c3318da0819f043c01981571902033c01a8d0b026609a63378da0819f043c01880331b12055c640909f052e19fc33e86cb1b3619bc0678da114b2377a087c1570062043c0198b570cde327a087c03116ae00cc1348f8d0f3e00c430c87bb06ce1c3484880631f821a0433e8587021e198c66a8cbd1c7d043e01982691f1a1e7c2648063006218643dd87c706ce1c348488fc10ed2309426b810f19da196c2e283a5212e0c646674ced8d0219f40068cd9197b0b3c688410f8d02183c0878e4e8c3300cc0188b57197a00c401982690e1a42447c6879f16ae018c7e083670cde335430c83191c7d1326134870d21221c2c7f08033006213245ab858700c61c2401c846509fe4652384c66f1c0917462c490bc899319fc33e85d108f60d763378e1a84d300c433f867d0ba200c401982690f7633d43d190910e12018c018803304d21eec3d190910f3e40e484e90950b6209bc1af825d05ba38046768cfd06ba34f403c84c91bea309426b900f011a00d468b44c98d02132267ece010d0246ec7044cf58b0e018c84e85b104de0d7c12e82dd0baa33f43318d03007209741868d090d7e3f8467a90bc9a0719fc7048fbf1c0133f630a8e4a99eb19f431d863718360ebc5e04cbd8cde372a5abc67f0cfa1742134c033006209a43ddc67f0cfa19bc2e88dca8f3b1af481c90a3184918662d486810cfa0d2c12786031c7d17461a58dde84d3018c84e8033212a427c13487a321223f042e885c70c3233c40838cc48c33427c01985b1212a018c84e82690f3e1e8c8488fc10ba2171481c826f06be00c461284d70b62) (ReplayFast.packedGroup 6 0x1b1436e90750bf6256a2e6c4270992100c22185790ad6173488586aa89d3109c2648403088622041da83a909d11aae2fd84270992100c221856b01be1b7483a82d5192617d22c3c3a3202d12562648403245a15cc2c38425055a476c24a8ab68b0f13242b980230b0d194630589028c973a246ed8f428bbf10947e445cd884e037c39490750a2236f22adc81501de20b2292ce27199513c606f82d089d3249442e84590a49132627888410992249411386ab1021132644f89250ab614dc27486ab0b9a13243c886e707f607ac09185de8993132449245cd86a21404405455b89e22102274c4f10d562494274801b0052038c2bc856b0bfe00b40aa84570ab6173474b882f1dcd17362bc856b0bfe156c74b8e770b9a0334449455b8ab613f444985f1120d156e3f485f1100d13c62bc85730ad6008c202855b09e215242ff869b0ca247846cf834d1fa241a40858e6f1ff60a7444045259f4a1c22278c55b0d3a13c422583af110113c62b5857d0c9615e42fe922d0036098c2788f731e8a3c742928f6e8ab7076c42285471f5215ac35585731fb2041c085888b0bb6156c2ac887b0ae615f432c88568ab700b4011855b084e42c401883a9032921ee21183a90061217649285730afa196442b85590e11215e22c802d0046063c276855a87c313ec1f046ab8d56215c429c69d1ec51aae42b80ab0046006c01484070d56476c6c8885290af15ac2b980ad0f75214e0718890909320441138840908b0f4c1ed867d0d0120e61cf87da892b0eac24a46618802198240cc811045623aa269c45708ba051426947ff845221023fbc4031b21139e07e84e68b7b106c81e44f18b7a13c23eac819043a21123e0c3fb058207b23ddc5db11151ac61fd86b08f5b24bc1a888408f57057c27747a988b2115c7818e5d1dd63bbc01c8d568f3b0fcc40e47938a6e0fc483547658a6a0fcc835476190ba087441c475b8ee21e4a357c6af086d1cf64a187908e73153c2a888568e13140427b87fe8d570d14202854923c61944355869a8e03123c75e4663a216198a378c4590ab205f49038f9e87870e6c31c83f30ea644f43e783c311651b76016801b081e037c703815903e91aae2bc856b221617fa340c69d089119ae7ce92328ccf104c32646638bfe46ca0fec41303f919861d1912889a7151c269462f862e0e4432a8d408c3b0fcc35546198ab238ba2f3c0ad03a1177e22b845d0a8a13322dec6370b790e1621183848b9b173409580cd0fd11736476812b0fed16f631c88be8b6b109c2f34591884a410a2c3d02f1ff515be15e8cc08a9710b48ff45298faa1cf2292c2bf112d0936022824c89e3242431d88c489df154420f86f089d323b427e87f689cf10b410a437b86f6337226fc31b0812460226acfd30e9912661d38f6886bb0c348094351924a0d741a884d50f221b9c3e2832b09321bf226ac5430993157c2a585510a9a153c22c845d10ae23fc28084d487071404403435d8a8613241a884570f220d741c188ec86a31a0c34e835089ab38bc3fc44c98abe152c22c845d0abe13dc280855111de1fdc717885287cf100422443e189ee24121d0c4fb121d0e0e37387c5115633721bdcfc30df90d7637387c519ba13147c943578c66048c080435188ae3baa176c58f0e010b2e2f085e5060909a62b2856f0bfd069e03081a68387162c2ea41a7806e069c04741b783860e820c9c4051efd05b6324903282b70ff42f785350d15020e2cf868f210101de2c6807680df01bc75884df1dd901be26e84db1d6500fe2c790368063112c22184070d390006000806f0062351c1a58231213e121c242847b007e0004242867d0d3a020a067c7911ef900fe6898de11912377484485cd1b1600fc89640838cea38d2037c031000201bc2d485f50a2e149426791ae80df0004242806f04d23782037c001090a0bb4067404b87fe3eb437e403f8d7a413c3ce403385ca043a000c04b000200fc01981b71c1d00ce019848b192100fe000803f009600c40378df51c1e113c2c6859d010605bc5ab8d1b1c3642b43aa85db0b5616f42df85c31c2e387c6c985df0c5208d43cd40838096377404185bf0cda387a041c04b0b3a00fc01886810cfe08ec2c08db710f618743078e1680df00cc00084f11c5237e401c803f0b1a00c41f283db1b761eac664806f010611ac0838304810737846dd8e291b2e16d417281bd1f3101be00080331b7613c47148df916ae020c7168d9700c642741c1870a8003012c000806f1bea13c4700406f800201bc025815b20fa1a040b6415b8d02056c0b6c48120c6326a0adcb5700960d72037c06f010e174c246406f800201bc5ab84f10cde392a0abc06302d901be22c80010d0219fc11d806f0b5616042d382ec80df174c01f858500de3f843d085d50c4213242e58f2c80df00fc2c2806f0c4217543d19091216a4674165406f88b21a0433f823b1b8e171c85a85810b4e372a000c03f0b0a186c2d6800100de055c3dd8db3190a36bc01c815b0baa3f843d190910cde44442c98dcb006208ec2d3823103250b2e0188dd91bd644441188d1282b716b430d85851299055e0258db680df012c2408db6800301bc240806f0b5a00fc30d85850476000464685d50f3e3e340ad8d8f02ae169c384415b85ca0972041c0310a3e14942e784d50106468c1bd87a88003)) (q (ReplayFast.packedGroup 6 0x3b840d68e68870b08ec7a28f1d070a3aaa220c19d08910e1615f8828833b0b0c11f8241070a0fa41c2844303b60774220819d1086205c10e8874833b0e14221844103b6077400c80210056074c1d4906d031e067440644418476076c2b68019005615fc6a78d51057e219c7c081d320da20bc32688291d310e1622089ad10fd0b0e0038fb50802206c1618441135a15bc4d6886d0aea08f42bf824107090b0e16181d310fd0b0e34682c28e6f03f417f468d88960e2c202840107d615b42bf864d0fca0ea439b868d107615ec2b685fd1edd1cde4608801112220cc48e88d50252150c18b87368d1b1a3441147e5880a1f9241dc82d044e20ea40dc0071f6a101416180af015a1f9643a87df044e205a346c2270fd915be2bd856d0afe21b443e864d0c7217f47a54385873a0e443ef886f070a43541c342c3880a10042b6857f04760b0c057881710da21f4433864d0c723b742b78ec885871014200823d003200ac11d82c3110e219c40d829d03a641b443887e485871014200856d047a0064015857f04761a3414e81d3088241b432682c3112e227a161c23b0585227e63f880910e2230a44bc57b0ada08ec2fe82c090e315ec2b681290bfa3a5a346c4050802205c436887d0a8621c437787cf0c721a32438c74d10e1074e11e823b03a520ee31c883a912708fc12084031f163db41f44891918218e448e484f884e101c7da46d9909e1b6441941bb835e06e40dd8e589117239c112883c90933b34772832f865e212242dc38d10b522062bd856d081e21962fd8f8a90bb02ac4d6485b87be357a1c2c23d04820e1242bc41b10c121261988100908b0fdc1128d3e9083076c33e84131f6920c64638639125520be4438639113120b63f68639101120a644387e50252206a40cc86d0c7221f2329c5510aae310a161c65310450b061608ec7057a3b62160c2c305823b1240ac80911860e644724373862e0dca052c0a504a20a72408c649229d0c1618286ab05fd202e0b583910caa107c7cb44898912081a403c28d196514ee33b853b0e7d1ffe20c83090e1d1fe621680fd041d1fa67c28fba8fab0c2481f47bd8b323f8a3ddc21519a619e23adc3f322de10e21a8c2ad06a119061568ff106a30bfc7d9835105a1180e7c18f7885c31d6c24d40b99f063eea053c03705c10276053809d005d013e05c804f0035178e10a84e9879607ea188c3110bc21904301445b833e13a21bbd09520ae0dda008ccdd00220caa05ec053146a11b42d2869a808f178c05e845a8037006c02347ad80363e823d4c01b14791d8600d8c828e73006c589464580361912384c01b13811bc600d8c6e8313006c0c446dd803631e207fc01b01fd1abe00d8ac08cf3006c33c46ab80362382188c01b0621199e00d92108caf006c7f9465180364822315c01b1fe9186600d917a8b9b006c3de44e5803613922c0c01b20dd15f600d905c8ae7006c2c0402f803600ba2b5c0552281156e231918d08c913a601b8061011d092608a81bf0092092224ac06318d911760008d7088b332ac3a541e98c42163402282bf2451079e031916918d904766208b7d0c16316a08cc119023a0f2c21d412b825607a203cc2ad0a4210a41f4862b000e01e42f481e705a5115e00d8429055a0c6c7d18c7103c20f44696802f1c5635da1e7c3dd079e0d4a1d0c01b01b641321bac37512a60e6c4a84375873a0e7c56343518036168c47041e78036079c026406b80d6000c824402d83a20dd40e4400990b62a140048a0c80372494274801b08ae117401687ad1af20e82016c35110ca249439c84e9005a006c22b845d08b215146bc84cd1082052c29b83f1119609861cd826088b30e8449243e187361aba1a8c92506a20f8400d845908ba13dc30c883087c312541f0435187c20774274835109ee156c33e85451f52156448c455b8036116422e8619122514a61f8905887c3249400d86f107c113a601689250446219400d86f1123213a424a84f3121d13a649287ff0059134e07e9202899302ac90d44958e06006c2b5857d03f2199c269438381fa10b47f8426188e648ca0dbc3ed073210da014c42d1eb9008e2ac84e68037006c3528925004602bc91685730ad6176c0148efd1de60e0c30f8ee0804724940148022805b006c475402980362062011c023003615cc2be865709ae1a94916845908ae3bf47758eef1cba16cc01c806505c1008e3d486a50037006c13084c9245a41dc2ef80fd092a06dc294401b924a156c00d826109d21d8424a88b90992100c895802d004600a408186510faa0ed42b9857d0cb248b47428e8f214e3a2a2bcc60b21c9156e1308925109206de26485790ad6037c36e910b20ea17ec64991390bea0b52016c261124a22e401681ff043a088407787f90ab6006e26485790ad6006a016c02d10ca098449285cd109100b607288650992100c89585730ad600b421385b52162364422181b70f75006e06f910b0bf6006a130c7090992249491684e90e72157c3c78f830d5612542ef886504c222e4292c0e50a49098610484211171006e264856b003644e416a83b507620982355c4c9080615e42b587e901be3f442fd91370d551fa642084e910ca1c2449284e90e72157c3c886e70f1e3e0c408902907c6237473788ca8e131324492852f0a6e14cc39488288d5713242bc856b01be) (ReplayFast.packedGroup 6 0x6747c582d50dda0fac208840f0186231c010866311c9008646380c3107a0f8c20c802107160b7c43e885d10290b7e0ea80c3047a08ec33b832b0dca1bbc3e78f9306520cc439d82df1d850f8e41e856f11690676013889b0bd2239c1f1808903390f8e2f48007047e09040ce83018cfa37220cec23b047e13c41b5883d07d61024463819d08320c3449385430c2234fc30b8804833b08ec11f84f1107a22d445686fd0c2221ac3e688a10d720f8c1d6819c804f009c18088e68cc720942b7c5431ae60caa180c89b105e19f4175c40306d5009e44d8027047e08ec278883d04760fc41758301083648cc3a4874b1f061b9c1ef856f101224747bc81a11ef515be11f823b08220b4406180208603110411f824104760c0433e84111f160b4442885e9018615040038a390fb50c061f8823b0882217c1ef874b10ae10da175c663073e1f7a013c89b004e08ec11f84f11079009e2bd8575047a08fc17580270852183c18040278fae0e542bd856d047e08ec01380c305aa0b4420885fa804f15bc010c019004200ac01387db06de14dc47947d78ade08fc11d88d910de104442e83b305a223443f987d685d70fc411d823f088208f434183df06d61bcc3a583cb08120bfc46380e50c221f942b782ea8fcb110411e82410fca217483f884310ea057c70a47e5871648cc3f2461790f2235c1d6823d0476330c43c461187e2216a278c40f09e10dae2bd856d10c90bae4268e2111a9083648d8229106d016e02d83c90d49022620a83cb079215ec2ba8801088210ac308881903aa1a0440683f1086e1d2c04488b71db6354c11e8ecf085610541758ccb0da60834757836b11b502260f18415079608fc11d82ef05a2030c30b808890330f24473880d107a11041e4857b0ada15fc2a4910b05de17fc76b869b19c237ec1db48018af615d411e860f10020c0c40c883d020e3f4240cc681100210a440688f9082a0f2c11f823b06de19ec06182d1113520363318818900315ec2ba860f047a00840138103116e1fae292882c8faf030c1b746818792239a331c38b0339185e186883706de23d2044c36f114d016e3eb8ee1047a3b542bd857501121104308805b1df902261e487d71dc220340ce838b047a3b541e58663082a15ec2ba823f004208ec01380890c260bbc0818efd05a2185c17288a70186228c1b7c5410fb502261e487d71dc220340ce838b047a3b5404486630aea0084015857f085219641db818f1e061e2475a836f0d02233a3ebc0890cc60f243f584410fad1fae3f5857b0aea184c4008837103e20ac40bc30d024b182c7a1408990fe04940448833088215ec2ba86111e8615fc21586591e8e08f4790823b1e2e02ac734803711523aec10688169067198c1e486d8824b0f240448663024a110436c4817847a0b9c45b412591ce22dc18689288113066c2bd8575047a08ec76a8ecd1dc2203405582a11cba018c01b808903e61af477e812508fe3bba406c57b0aea15b443c85db1de6187c3078efc8fe308a4490472b8e561fae44587f08faf239c3eb883c879319f422483c9087e067443f4449912601321e4c407089242bc2bd85750c22108c33188170792218441e887f04323d8c40643c9847a3b5477e83c905ca3b821e4c0210056212c450886b1ec6063c1e487ea8cc715ec2b6866290630e3418b8dd6905f1094449482d9cfa3a041728e7e904f0fc45cb43d98482105c20c88d507b222b2411c34d076d206e20c88b690330e5443747ed873e0e6c3f6481783ba19f44274813872a3ef435a4617906e207c409861710550636215818c9003089440647f387360e5445d47e5847a08ec42183ad19851f5e112821b0fad1f4e7b68f8a8e8b08f411f82ef0e5b48d4180435386aa0d5c1a9466b8a6a088c1f9839b0cd61d4a395c88b0fa608a4400456f882e10642b78441114104b618b812c8e4314d464c4433861210ca37cc721086d1a361f88ce719bd1a062b7883d07e210dc3a586e7101a337c48544738aa214dc23984368adf106c20b884c888308f411f842d0e6d0f8e3f583e3103d0f4e41387f307c622f20fec54903f90bbe177888311460c3c45842ef83a62224186889483a70c2418588e2809b0134220887e809b013421188db07a6075c0e9867705de01342128415118e226c45b83f9062e0aa43a287cf0e5623e21e9c04d084e21820e9c04d084e218449583d303a621fa1e9c04d084a22dc44d82a9118e0fd417783d3061624a21e9c42311b620341c7816100560084213818f062e075c20a8d350e761cb4757833b0432048c8f0883c83a702ac0e943c982c23ad2173c6070c960b9c1728e8685df226c418857f009a108c2ba86590c660f2c17786970a8a231c31d890a85df109c2118425124210542bd8575047a10fc81288c711b624a443088b707ea0c5c1c8830b03ae15441548f311e3e3cbc6d683c905de0dbc37c820a809b013433e83d30d010b0e1618899112a17b44464441875e067605789ac809b06744208019004e008411f8241080e0fa4071804c870b353c15f8d5085870b0c49385f111ed0b0e2f985ef11e906760ce80af10fd0676161819d0882112c2028401070a20642b6857f047619344338f45057e3c721c2c56d003200ac2bf823b03a641b43268385105e20b42b78ea1057e3a922b7c56f057e3b340d68e628adf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b4c038806b1d9500fe00d8ef1007e16bc12e403f9dbe006c778803f0c3e188477d800d1e0617843378eff0b3e43b201fc03f00663ba400d8ef10b1217540198ee900363bc42c487a11fc2119425d879f20721204776866f03b243ec77f8e9b1d6606fc12481150e0e3b2a01fc01b1de200cc7748043008a3a6c765828d04623bfc320844d1dfe006c3378ef0807b15dc2ff401b821e006c771803d1da6016401f8ecb0b3a0a5c76f886920823bea02cc03d1da607a438690910e163f8401e8ed300363b8c0198ee902de0a5c74d90ad1dfe34bc1f18e78803700f476980331dd200e400d870d2122164a00dc03d1da6018c0198ee900721b040f8803d1da6018c0198ee90072411c01e8ed320ca0d8435982dd0f2a00fc7658c25204e006c00687af1df621a476f401b80c600cc7748039046a1634828846300361afc2c9401b8aa63acc11d80331dd2113c6b18d6708c2076474d805900aa1ab405980eb00363a0a02cc4b3022613aa01fc105007b01bc74d80331dd201641478ecb0b2a0a4c72d82911dc63b7c11e847f1dda019401e8e7900f61afc803803e80f700cc7748039234a069c0d9403f80663ba402c828f1d96165476f82931cb611fc7768065007a39e401c803f00fa003415c90dd020e3bec0688e8280df00cc77480590526396c1488ee3051e024c765405980de122c72d80331dd2016474d804308fe3bb4032808b0d7e3f848568eff0b321c9a037c48b1cb6016474d81b1033e3b8c8118eb280b301642e180331dd2122c72d847f1dda01bc03290231dc63a3480e8efe80b301640b78ecb021e00cc774804520463acc030807b0ebe1b1c3d2407b80663ba413590b51dfd01660f8848b1cb601946b2805900f60dfc20e8efb1d9616cc05340599d06122c72d80651dc600cc774805908e21d8c3b58fe10d8e42d43b38eff04623b2a02cc1bd00ca00cc77480391ac6359c25284a91dbe467474686bf0d7a3bfc7f09007207208c45878ecb0ac20bb411784a3097a156a019c033090a3bc2019c059006507a60f48eca80b304cc02c41b39d66013c74141a3851617d2082c1e91da500ce0198ede80d7068c0d94033890a3bc4019806b1d9604140d1c44d00b104160d98ef080b319bc77f40339cb6121477880591da6018c74d803500d63b2c0198efb034600343108711020a1e8a0d1c5a9090a3bc42f085fb0cde3c0c3478efe806716c40194105a12243fa02cc4851de201ac76580590cde19d477f8ee305160d2a035c06b1d0612147788e9b090e041400681a30f42401c8d881c28347396c77881a31dda01947b881c3820e39e20d1c0711da63bc417d85cf05fa420a082ce5b00e23b4c77880410486188401f8705200e42443d081c308b616b47598efb06fe34044a7406b850201ac76580711da612147788e9b0082017c8d28f71020a1afc8488e79001a401c3d185a1146a1e340d182b91dfe0c4417dcefb0b5a187c0e1410580d63b2c74d8041020a00fa035ce9b00d600d4140406b80d60a062438e5a80d712147788e9b06ee06c40cf8ee31d6601ac17d8ed280d70de414591a300fe0a041438eed05ba16ac2e4806b09563bea1bbcd6506ee3b4c2488eed07920a2c0d9449186ee3b4c365915d001a124477d41e99dbe01c60f48e5b00e209762408eec83d307a4778807103e311fc77641e984ba3ba42ca806300e23bb42d881e903e21f1c00682dd09c23bea12ec07108f63bb20f8c06304ba3e3433141058e0a42448d24071820a01c4087c48b1cb501c608285bb00e200dc0f88e79007a043c2c7849505ba00343d78efa83e300dc0f886bd234a19c20f8c5bb00e23e3484e826d20a63bea082c0711de2162c0f88e5b007a04120f8cef10b16488c6b18d670d0e46c437f87051f1a40e43ae9095204e309424385531dd207c424b822e8d0f3bc4082ce7900e2041472d86631f1a2904338c1071d05198e01b9054820b162c2dd81050dfe1d543cf85d50c42003478184871dd2011403e822f04960ae425d863b21363bfa082cf8d020a42547414495892a415c43446418ce23b8a0d9c6751dc506a60d981a91d36013c759461788263ee2274c211041e1444274434b8696454a308c03905f1065600b8013032917160ef861907a1161e21482ad05fe17147f8427d88520ab417f827d0cfa10442c3861903be35d22c3c4110cfa10a415683d1064619022b7c0ad039d15ae1f882230e921d2c7c186e71ef206840f542e786120b9a29ec60d12810e161c280068a0f0224440412b8a7a04aa20ec0010ad50f96185869087c7018c7e0422d861608b21e4c0010fc10f061128cde86d7108c2c3416d881a05b2198c599210108fe1eb823e85e3107417843298cee1a1a17ac40f1bc50b9e20c8c8e85c7102c3d642df84463872162c2251b9908b61fe82c4807b00f411642578b2e095a11fc3e50d5d083620c85050a0e12bc17a877d078221ca05cc0b90f1d008644d8089041a008444d836b110208f411f83cb08061cb440f88a3045222b2106c021113608fc11d802709e20834473408988221f4c044420d861a0832044c23f0482016c180402788060f241b54021913608fc120802108063e2c2f48007004e0224180419d85ce3a441718f2a804f100c11f823b05a2037c2018f8b0bd208fc11d82d1018624ac63f883c8043009c44d823f0476) (ReplayFast.packedGroup 6 0x7ac6be905902e204d21a5c36d06e60e5c49185510a0212d42a2837f027e248c29b88e9101e157c3c886e703da07ac0618123099e133447d868f08d21d3444e85e705aa0ed41a543978a8a248c09f83f70a02203c40888c8870b02ac0e6437386e6248a1b6c36d12450e06203912a86ff04fc491822911d20dfc09f8923044e109c40791ff06d90dfe09f8923043a218a1bcc1231fb90dde1f8821b02d6155424443358fba46da170c129073a3e9a09fc923027e20fa15fc3ed20b10a4e2df82818502176a09fc13f06e50a062cc85970c2d053e22784530a660b8435a413f827e053c8c9892c829f1404407413f889e114c29a814f0502151c38185010fde04fc3a9872508761f2c061840f0ee21f9c15f87f4827f0a0438185350cee115422987ef09ee1d4c3fe87c3027e1f640eb8e228503140419a414f850223ec2ae85350cee113c22a84530526053c3a0876d06ed053e14981d7029e0dca1bbc49d018647b48e9890d1192227420791c1089e115431f90c30efe131a140c28106e713ec4864281868a23a40fc83eb028a14d433b845508a60dcc0eb855108360a043a0815f0e92390c0e5437383f20f2c1b691ff10c50db627b8916829f1ddc0fc91ed029e211a1b3c1f923da053e1e683cb01b603541764141828624e48e9819f030202540e44027804e48040a0813705c504fe2ac84b5027e053c1b080bf016a00ac23b823a86c3156425a854703b6084410a85e3016a0f6c87a42938be60a4a19ac4fb0ff50cbe2079102804f05f48ff9201004e0f541e580f9087638340cf43118ab20b8c10883110bc5013e2ac85b5084e3f448f0804f042505462a484b50c920544267431181aa02d217ec78b0612379217dc4b9030e04f485442ef82ea05fc0cf42ed964e0b8c079820e85d713a4171c0f901ea00aa0f4c2c30856151c1078215030a14740cf81e9034d0b0e07c91fc857f17cc25041a780ee1c9205ec405084e069a02bc4130a9202f40fe8057026611b42d086168527113c229853f1e4e1e2a0b8c6e102e10a3618683f30c160572145c2250d190a060eb845508a6143c37d820684fb0fcc919425d873e0e0212ac53f0bda1d6a124c0ad0391090605681cc847b17b437e423b8ab2443210bc40120bd03ae0758216846b14044c24231861a1e4a117c797196e0dca106c45308aa1cfa0fdc395072e0e444b941f187e624c464c41e9833e43dc06041e7826e067a0ecc3ef2035074e27d8a9a838705ec90181c701ea03e4053411983b6046429641bf861e1e4a0dec40f03f506ce07e83028033006413e41a980321712027c019009d027600c809c834f00643dd41a38032115a0cfc0190741062600c82e282270064322410f80321c22082c0190de103fe00c818881e7006436e40eb803203fa068c0190cf102d600c8666814f006432b40898032194203bc0190c55016e00c8618809b0064272402f803215ca015c019005d009e0fa81f70796144410940218d4e3d0200cc019004e00ac34f887f047a08ec917848b0ada15ec00c8507005617f401082c31e8100862b6857b0032141c01585fd004e15d411e857f047600840e982ef0e8a10a432c82c3001a3c6c7948e710b72079a015c05b1081009e283804c80330064013804c803320f447380a7016a034407583f101e610e43a586e701120064015810502a63a54414870f00ed04160798d510cfa0412079c67d047600841c280f3020b103402d8fb481e71fb401083f1086e19ec3a586e700ed03ae47380a7016a0344350823b1dc23b3401082bd057e31fc48e88090a6e20e2068c8e701a202d4053887f047a08ec661883d12420e2c1f884370e9e1dcc29b84730abe153c42a40d1816a21fc2ba823d0afe08ec66183ad01a2197400d80eb11aa13dc46940d1a3fe016c068883c81d7195448a40d184761a844958ee11d9a008415e82bf18fd02d605a868101a20bac02640d191ce02d63f8883c814f029c02688e710ae110440d40a790fe029c4738089057210542ba856d047a0064015857f08923e042018443075241b432680210cb2343c6e5845d1b12373c19a836d1175029e217883d014e1b64395822907b1029e20a8089057200844958d55107a0ae42ba856d0afe090411d802107be3b146a8874b0f520efc19788c681271fa4809408b8c1603bc10682de80f7087c814407787a623c2038c39b0c3901be29a875a80d710b418040458dc60154268404384aa1d8201fc5c101023fba019c067016a03ca00dcedf007e396c0198ee9007201143d19091234a3a0c3d08fe1003601dc0e1401b801a00fc72d80331dd201143d08fe1216a3bfc2cf80450f423f840198ee900363bc42c481d91d3600fc72d80390f4642448d28e83200e010c769823d012246740d48ee31cf2068c2518eca80b3030c086404580363bc40198ee921e63bec0218ed3007e396c022800d0cea3b8c02c805f00c23a0c7598379129d016600d8ef10cde3bfc33a8ee300863b4c01f8e5b00663ba47238e9b00b23b2c2d381a280b300e415f82ed09fe1d5a022c01b006600fc442848c808700cc774803f1cb6006c778858900c61f1c77d80431dda01141b388850019011601f8e5b00663ba400d8ef100e23b2c11d80630f3e1e8c7c69091212a46541f18e83035239e2021c01b007e00cc237848c807f006c7788edf007e)) (q (ReplayFast.packedGroup 6 0xd02028c0510631189620491848c3b153c83342178846085a2bdc41b0af5186615685208bc70ebc3024473845211ca194c39b065116561f886f88913106c2444507844641aa0d1c409034513ae111876489d3106420d8a5489c3106420d8a5c88170e4c27443338bda30ca05fc0bf0ad10b662a78a90817f140405f8533131d02fe4c580bf12960b7c077899283e310640f84263861a01be2f6806e83f70fbc1b641b78e9a2c8a05fc57f081616540fd82d9036e02fc5ba854f170a053c57e40bf8832098c05f41f1861217cc03741b783f6165420582d90a66381c0a69207201202fc768896d12d225940f88966817f481c0a68533017e12f4299854f0abe13ac3cc8751036e141c21b42d985b2178c27085330a9e157c3c887c50666279c3c589ca866714cc2a7855f0f221b9c30c42d98ad214044c984190a66153c2af89a7127e1e443cc83f30dce1f143a88f7b1f1e30cc64c84370246030c2f486330666257416c897a89c32bdc5b984d513c1102e20584e08a8f106430e44e18b2a07ec2a38b6f142613841f885370a9e0db461c46198e9a2bf22f1c5e3143a1ffc59a45e3883214cc2a7855f0f321d4430c85e313b618761848cfe8bc710642f1461992c61ffc49f454789c216540fd85468bc70fc441a45478a8e15a6280896e8a8f14cc2a78501127e15a44d244e987e2356a08cc5f1023102fe2ac89a7017e053490384eb05fa260c4bd899912c618fc18b840f01be470489e44b99ffe430a1b0c3ef0fa907ee2ca82230456252c2ca822b06c2481c205814d03f60edc350826309d212e2131c559017f12d413180bf01f2041c0d344e98c0a3d5431c863712e912e63028979132e18ec3538f54881712e402343618b2a0c461158229127d0bf61f982fc82bb0ff4185815c85f7016c7d542638a8e15641b080db0bc505362ac82fb029a036c06a82e3016a08420a6c55905f6053417580b505c6098a0a6c40b029a07d208cc30b0c49011e2ac867d236615247e89213008e046418844b98ab2076c350865f0a92104c7e891e124260c4409e9073023212e4023853084c708541eb84e90bc507f6131805500a207f2102c0e502be0812309c60b0ab906760ce864a8beb1604168432388460c8a143c01704a20a1a2f0c6930bee3bda2eac5971ad9158e84185628b8b109c36192070b830ee422145bb855e0302265c545096a483c26581150d1e156a2b1c5630c2516ce280894a8b6311dc04245a985ae16742fd45a784a2402a2d1c2ad0806450c7ea45658aca44720efc1df1fed15f61278c671f5511867f5907909d9007e212840320ee164400f8fc71f8a34342be401f884a0ab46829077003e11822cec2d70b460b4206cc02b01b203022cac5011315164e27d8c068b1f03bc2a9458d89f6302a05cc0b91ef9162e2a288108b13422c815457f8a02263a2bdc41714e115d627d8a148ae713ec510450f8a6e157c3c887c50a1d15c629a8537140901ae156806a8adb0edc0fd8ee48ad30fc41b6456385620b5a2aec54f21c9156e16b82d500aa16022a9c5511c3114c62b3861683f7154c0fd85308aab13ec5b0455383f60e7c1cd89708a6325f41ce8b868a3b42145cd863717290a1e1928571050d0d06000834089d713ac4c1838d12f5143e5ce91dd1835141e1f98bc081d710b407544eb87260e645c744bd897a2eba274c515018112e601284b91ded12b627d8c2881370ecc127809b23dd03860c084ac81b3036407044e589f62fda270c5011325134627d850113310f861f683e10abd131e1908300897b2f5c61f812d188d12ce27d8a7683e30e3431f81f08937123c8f3849a895b05dc015409d805602748f244ab85a20b542cb8e7a8953182c4c9412d871e04b2252c4fb18110d661e7912f06b1045e1278fab05aa1a3c633403d822e255430b856900790c668f883190c2d128e71e8c5687830e7c55783c08943048c418449d89f62cda24bc5310a663082070c0e1005512561f28bf8892348642ff448787261f6a238c7990ea2370a232c5f90bee00ba231c429237d11867e3832488bb109422dc69d1fd1115e6928bdc88ab0fdc0f6445382463dda228cbb90c7e312a227c40f131111362f685ef16510b9e2f882e68893105c5ef43238cfe0c8a019c121005500160028032802300140084441800a1aa221dc0050ac51076002879a87d7001435643e388322df21edcd2500350a961d782a487b30fe425843d38a9e31021e4c393146d01c631c80708743108c1d486c4872f155c30580ef1f76400c872437f8dea40a21a9c409049e0c6c1a94373855a368c290860701ca43920a7c535029d0db618684191f0d022e186808a827f1b9c3e2813e86973e0c106425b884203bc830420d8e921f0c21b81718ce61c820a7cfdb0f1504fe00283ff0a8633740f6881d022200ec8ad404584b63c64022400f8a861b943e187c10df9002e39e86b4800b00141bf813f124611442298501101e13dc48b8901095a0394900400590c60014491855106fe04fc29b81d5125a19dc10687910abd00161b980050f121514491855106fe04fc46488fb0016476434c88e908220e6c44e841b0cf5002e1bf89230bd2053a002c34b06da0dcc1cb89230aa20dfc09f85370a02157c20d837309760db426b837f027e248c29b800f001600143c787910f323e0c37387511ef2) (ReplayFast.packedGroup 6 0x31e4d180c7036a318c63081d9055a0d5c55383ad8ff2134c21680fd02e605e40c2805b1e7d0d5e1f9881d0f9e1d443e686b90f921cc420d8aef014a2f8c1d68a2d043613f415f80c306ae2ef21d6c3f31c0e18341a08c51177a090c31f8339871a0ce2052c27118ee18641d680a483b3318c6308b83051a310a0dac0c70c022cb463086a316960c3c7a041259df2032e7a084311e9d031e63089a303b2049435280c7154e1fe421680fd02e605e40da40c79346442c516854107e2247c20d821b0ca635a457780ad1cba0f145f183950fb6122406580c702ca05a41f543c5803212e41d68271014b03ec07b80a5005504965c1830d0d4a310c30a812485ef104417b409b855a026a19ac557058f03bc2bc41d998c2268c62183350a722d2c2a0848f061e17c40668507093e086c3ba87510e360b1c1e28aa709a607645f14539969617c451685491fa247847cd91930b390cd62478b8316960fbc2f88539145a15040668335093d14e62f88fd12326030c62891b70a721f8a2cec0c302462ef4628830f0e29149e1cd852687d70fac35b45918272051c01545818a923e6c8c982fba366473c368409b81360bea2bfc3ad1b0115f6599839715f515766bd8bbc8a17142c1034531861a2b0a28bc3950cf512a61eb83d5076626a21a7c395069d08e691984370832296a11bc23704721cea22cc41900e107661ca81d886cb46dc1b28360879f155c254435799260d5c2f4838b00950d5e1278fab0afa0d5c1e740ff88320e3418b845901fd141e2a085f1019a1d347a691a089fb15047c744c788221a6c6908d3286870d0c69944b9855a10a4263445b9be63b52219d1551d690f4e0888010831315247e8910b01a20b0c0fb80d50cc60b2405d81890a6107a6159802a834f28743a68b3481ff0fbc20c843281a30b0c0f480f501a2069c03b83cd01b6067c07f84b687830c3c28343a1861a275a17bc2d305ee1a6a131c41904c50cf659084b1163d09de0a78c5c837b037c2078ccd037a07d41618517027a160437b410581be0e941278fab079e0abc082809704ee45d20fbc0fd03ed085621183c0841f0844100810c83ef10ac10a820f0a2201220c2c0fd1a0e1fe2024c2c303d206140cf87d1021a01240fb41df8a9a0f4a007c749001e33fa0a9c1df02a50c8e02a857e836b3fc402d84111f8e0d420c5c5f1061e0c8a02ac1b50ab2139c02a402f8b9233bc0c3818b08223f1c017432387de1c3c1e2864a836b16cc0da82230a02262c02a83230a020cf488584d112ba0e84028433d8cbe06d2191c1b504461404191898a8667201c086432380aa10940da850108b6195a0dac1b50aa2140429980551316269435a82df0f221e6407286e70f8a1d4419985bd134e258c00c82ad13060afc4bd833d127e037c191433d9f1e030c191cfab12b906d62808551134a1ad43c886e70ede06d44b1814f0e9a17c44d3893f1fa2030c9058992836b01542a889a50d6a1e443e286e70f1e3f9429984b9127e08f44d381b51306107c2a980e520ee3f1c2c890770b920ab4201842506a21194061845512f60cf468c41b58cfa0ab420184250032039407d89930352123c25783e90646181c19081b50bbd1306214905e897f153c54744bd881e0ab406f859c86830ab4278431981ee03ec01543058bba0c64278427f8b7a273a0dac27f005d06ae1f881b5068248cc37281ab0c0506d67bd83f1068206d491941b7836e281a0a8c3bd06ea3b92028cfd1084a1b140a883b900a210943628305238e025c07d830305fe41c415a860e897310941e0cfe922161a72182c405167641cc0cf422798e20cf42f485f9000e1ecc522805b01f60c1205fc0c30c720aa41858858817b033424786391c15015602a83c1017e263c113822114262a24027814d0ab2481c61d8ba9017a2f4c0968c2880ab0f0405f805512de089c11089e914ba013c0a68559240e2e145a980bd16b604b45bc415da2ce12fc81d4055817e184c02a815d0b6a03944d28559017a266402789a7029a264c4bd860b097215720aec055134a252c2a8861302ba442c4b1899309530c2c1548421091e182c391415d80aa26944d384bd12c612a40ae44bd80aa269c4d2894b0c26381c4cc89930bda154429980ef0c561de43b787c522ce130481d4055817e0f0430986590b6a039421385590426061c05e920719a6013c0a6819f05c6185425e90750a9e405402480550c82182c8728fe50f6204640dc84fd1cd61d5c7304663a3c219f420281db0846085c0ef8c308c270f0405f85010c26197c4d289930c16153c2da80e521ca3f943d884270ab2084c0c382e319a6101c08c89631b1a016c26884690995197e28086568c27140432b85b501ca269c49f89a5047a1f0c7f286131325197634e8d8c8cb30f0411085b28caf252c328c21d127d19362f98c648c971d340668cf688771da421d464585520c2c67c43c1878215fa16bc54f0ef61ad212cc2d90abd00be02d846505ae0b54158858104b200ba320c9a509fa314a1e0c6410a020f02320c0bf0b6a039428085330c821e3c2af854f132519067f289930a9e2694315d0e50c1625ba1e0c3c113261e3c2b5c54f0d690f067c1896f13263eec4a540d98b020362143c013050d0dde11283c08117088c045434f883e0dda118c21b04610d0629b856a85c30fdc1704319869e))) (q (q (ReplayFast.packedGroup 6 0x30d41b8839d0a823512024cbbd00e605fc0288049008e00bc88584110cfa2e0c5168c3517c61c7c2a0816303ba109c6c685590b6a17141098cd301ea061c05a805b04a20b542f084b509b1058e18b8a2d07ee066c1b88aa70f2e05843728f830a16080a024c07302fe011c88586150cb6066c6308a2d17c6315c02481291a4a058c7548ebf032a193a0ecc19b08ad05fe0398153240e0f6a0a9c047221601cc17481d9154d054603987970dd21cc409483f70336011c208867d1a8a358419d824318a218cc168854501ba054c7c4402f982a06cc0bf8073033625dc0a883b71b0e1a940f7802f127a15b2017c047055a00a407e842d1f8e3efc17f8f57005e34920f7cb8b13ea0c1c5e84151808e01cc0cd8411003203f407b80fb0d4a24f40d481510972016c2d3802a83b32e0c6308c43072e30d20bfcc15186a2e0c5de841900e606cc1838a2c826327d45e8821b06dd048632d90d10b9608ea081c17f02ea016a063c545098d01ce4d18073008e031c3fb8aee80e704844d18047018e01cc1d88fb7089612a45774073808e2a9c0ec80d70186442c5168c350a82374c6308be31bd210445de83f7062e0e440988c510a8a080434d8c430ca6082c5c180490c2a03bc2bc87790dce0a9c0f78cfb024601cc081420b855a476c6994201808e442c5168bbd01860fdc06e80d7186a15042f48c4323421dbc3ba87350dde202c0f78c5702460796070824883b3011c0f281d922720ed457741e58762112c08b8aee83b3011c1e8841103b20ab421291db0b460b441808017050e0c947e385de83b32f8c5de8391062e011c5c1910b145a2ef41fb85e9186a150463082b91886194c024848f01de0e5c25787790e5e1dbc0ec91a122ce07943ab83368243011c4d18239082244ac60a410fa40224e417140f381e6144c288821304220f5407c82e3021e04820d9d10b008d06260e380ab1a39038e7f380e3014e322a068c321027612da023cc61093e062420380d1008d06265778047093e101c1da8d991b22110c20a818923c637a45a58aa717062f8c516830b05520fec30a80491886194c7978dc501de1d0c17883630415062624f8407008e0ed46cc861500922d2c5de8b8317c60c2c1c88f2e815f446481181b2809f09a488a4047893e02bc0278046817702ec4ac40af893e108c27e804680ef0e8c18d8f250bb61c9c2df836a80a30e3c2514047893e01dc212840720d2011c07e80230ff2104c1dc81951386014407180af021901460ee91e103fa00f480782011a1a062457a4047808e268c02882e8831341c43074051893e01dc20989a309f2014462b40bb947e08644e240779696127c21180bb00ee127c2118427080e170205dc189170628b461a8381188501de5a5849f080e3664024861500ee2e0c18582a90e3e37145de8be3145a30d41fa83170a8203342f8850c80ef127c20380470846109c6cc80490c2a07744d1867d23c23f4401e80d507d20b2405d86170ace01dc04b8b83061606e47334423954e2d2c5c18c43079e30d21c0c5f1056e150406687190e8e46821b2c0ab1f290ade1fd91d683170c2c8e44047808e2d2a027c4271f022bba024ccbb1705011e0238049093e1b0c203912b06c90126023849f080e013c01184e701fa1fe4288836500923664211404f808e127c0c584c1009e0d920c5c047093e0624260404796962a9c02384310316474424f4047954e10c4023849f080e03468ed8aee808f011c577407b856e0b2421e4047870210c402383b500f603441c88ed706162e0a1c0c4310702011a218cb4b154e127c0c5843109fb32bc57744c1970628b43588c348863104c24f84c103150dfe814837f0de6199421844c1986a2ef44d18be302c2374c3178c5709fa28b43a68541098113f64d1805180a2136627f8c5089831ba411787310cca0b82251c39d1715104e209849e88472b744e2850715c1104e20983a915dd104e2118030808f011c209449f808e3052209c41316c5115e27c84a288631cbc170441387ca2fea1e4c417043e0f221edc4f918ad01ee03d8a64878f103467143658cb60f6c5f14239885e031a0c5cb8307ca310a023c047186903465ac83e517a901ee5a883e51755011e6308b4b085e031c0238a2d044a062a023c42f0d4a031c068807b23661b4413490d10da210bc0cd8981154e011c8f088231eae13e422b40d1969631842f8842f0d4a01ec063839f06ca0894516830f0cfa076c20991b30da247847e886330b3e048c06185ff04720f1c2bb85e501a2296c2608a6486cb01ec0c58a2d085e1a9433e81db23661b442cf85ff0aee179455380d18856034426c423987de0d9203dcc61085e031c10f82391696106c81e87490ca63e0c03d8be2847331845a5842f018e08e432986a50836087c0c5903d0e923e0c1048a2d01ca10a48d986d10597167c16585fe8473087c2be83ef073e08e20fec4130a9246e40fe43078a82211211ccb8303fe08e462142f7860e0abc2c842398fd208e2153c72f0da60a9c17b43eb81ea02ac2c881c682730ab409c853c818f031c61a43ad855a0eb206cc0df05c60bac0bc80d881370ecc04d4139881e113c06f81f51e7e04dc18c409b813604e431243c581ae016c0708095039d0bee35282fa86af24e404d40c7818e30520ecc3f71b0904c61fb8def0c7604c20dac3b31eed) (ReplayFast.packedGroup 6 0x61c074801102a206640f884fb18a6162c19141f18022022c11885750b16140449b41998022061c0748151033106ce05c8c008333066429b80b9046a162c27241998a0213ec0cc8934830f03a40088151030e26d454f8a7902c62a320c3c0e9002205440c38a811556106418681b302c62a0c0378a8e836726bc03789ba830f03a40088151030e2aac191858b09f626cc0b18a8a830f03a4540415182a215440c381b30c1a14044c6899b130e1ad418687990ea20efc1ca8957020a25fa0c3c15103de07ec3538201030e474c06186011df2080c62c8b4103e230aa101c44d16860b9c61642018a0213ec4c3852b180507ee2a891e3040214044c6895f133614cc0fd42019636125460641ef82820c8a0a8c151153e29e41008a4b0c1a07ba100c5470e961f140ad8aa123c607be280894482a3054c64e81510c1a1c0c540830d0832252454b825d155106ce306832282a7478c191415182a20c341848a4e82a329f41858a4680232d4c2b4815100221a0c81a40118ad203a40088153044608a44d5852b02e313ec52b415394a608744ee87030aa90046074856902a229742a885350336054c00888af16ca279420d83f3041a13ec7c18f79041205fc37386ef0e961f3c0b8827c82ff019c1e981ea802303a42b4815102a629742a8853509f605fc20d83f30d76081c10484b102be2de40a58011074e0902008c19b00ce0fcc4ef8b55114a41640b2874b0dce00420bfc9dd07fe12c45ae415394ba1a0c35385350a5618342aa860108363be427d8467203e2be20a8c569170a054c2c58150828f272c18789e481d303a40a3817f16a6335c5b441958d3a0f9a0bfc569028f05fc0a381b30d8606520bfc14702fd076613382f2838b18c419241b3828e03a45ce4155a0ae41920a3c0e902aa335c0758bcd180201cc32d8c110caa1a9460c8615028d06662c589fe830f1c0c71e415581d214044c584271f022572074c15501d22d4a0aac0e9085e1a940c3819902aa27bc06c8580833303a45d78163177d065627b8bb8831b13ec5da418781d205fe280897a82c7153c1f882290a6e0db20aac15513de2ea45dc8bc101b22c2c17e84f307162ed40a285e682ab009c4f740d9865e1ca422781370a2a0362074c0e902aa15a404489e882ab08a42b480eb00e6196c00d8b5b0caa2df20a9c4f716f9054627d8b788267140427b893a81d310bc074808901d61a940998a3113f201cc514865b0caa185450e81478c163dd2099c0e901d614dc114807309ee2f7c294874f0ee63df4620413189ee13ec50f412b872a2b52075c42b0636480c1d3817b07120b0c1f540e98a0203a40f180ea8237140419184f71339045e2a78a1c821f3df450d40f386120e82075c4190a020c8c4c7899d127e2694299854d04520fc41868f8681d30c8c49f80a3933a1c0c279899881133e6c8e980db01aa03ca039c10f028e043c0be806b813e0722028c6011e1d012621091488067027c0e28032808f106c10d8543203d005e0748067027d004e00b8013033101060518099005500be6278f548053011c208867d005e01040ee8049055a00a407e842d00d629141a882ff18e2037402d85c904e601fc23280eb068614447e54049808e0144020802f00e6066c6c6804915dd014601786a50f1201440398047221601f404440b5a40e0762044c9c515b20ddc5724051805e1a943c480470082442c039819b01122604028871f145a02d460a4089849e0774208867d063610ac37b83a518f61d640448279031a444c846829e80a32d8c4f18b7714920a2a020c02f008e104433e804102a60ab468c8425044d01268858411049e0ebc08b835901ba012418e811a80930ebc4d483d71f010106024807303362604023802f00821a9402482ad025601cc0cd893d0f1232a40cd893d055a01447d5412b81be15243688fab05e9046e099815480a3030c02881310ca640a43798f830dce1d24516812b1f9e3012020c073033601240208ca507761a940d9893d1dc90106024802f00e6066c02389810d4a1e24885805100e6011c01780490d4a442c20880410d32324c29780c31ba6066c49e8981182a1f6c516404180e6066c023802f00921a94885893d0f12191c4c0824f064e0ae47708ee51d9a046c4118e9d0082091c37f87051f1a1d740d08eb5211611b477591111de60a6c14887af1cba3b544348efc8237066c49e87890c8e260412784111e02046c1ad8e9d07ba1a5477584c518a1046e0cd893d0b123ad40b08bc7023627d2099cd210c92045c3ac805b063e025c232827b22e904c65e38ab9026101260178047026639bc02441338cfa00647d180fb035101f656c853115d50126039819b0d4a06cc49e802f0f12011c03e8519145a3b8456c8e030516012208dce03016b0a2c628407d9ad21e24323831b08220ae433e824f074a3b348938ee506aa190c0998eeb00fa1bfc7c680b507ae1ea413c91130b7e0a7a05ac41105a60b4423280dd0b5609e481584331da9014653d89b7152a380c14540498a623132017c047009200bc15681dd005203f403587f91f8e006408d402f977a011c885807305d202d4023910b145a01cc028802f0092109402382ad221630d45f184f90a820c5c0a88c56816b2ef40398047005e442c0248425055a006407d81a906020c5420884b900b60b44121819b145a)) (q (ReplayFast.packedGroup 6 0x3260078274818b003c12d406789ee303a007c11b04e614ac0a581cd021e019c20d80c502da0e9c064800f02221d247c18f7902be0902088d03d138d003e1398327023614ac0e6810f00ce03140b683a70192390425d819b037e0444123800e822313dc62c40c9826a0974720841b0aa20c9c08d814b0976066c635863301921a2412382650f85032627b8b42818b019c20d810f039a0c9c08d82730a5612ec0cd80c91c82044406287490e963e0c37387c502b608ac13e8535203e2084512415b837e003c5f2834f18b104460338327023609cc29580c91c82106c08781cd0976066c12e8abf05363de41238111026b13dc4ea4111883615440bf820c8193046c1458272818b40f44e3852915a5019e08d82730a5647442a8806702da056a033c10f023609cc29591d1018a14dc03340c589ee2802033c11b23a209cc08782a30a5615442af878f1f06019c4f888211401019e3c886e70f1e3e0c2a884bb064e046c0cd83fb0e9a07b40f580c9018a019c20f8bc280cf08241038067022204d436b8441119a05ac46f410f839a0c9c08d82730a56474425d819b0b16059c129841b1c8208e40878535203e091c4e3800f8a6a106c2a8800f04cb05fc30142478236052c37386ef0e961f3c72887210716091a087c41b053e1d3c3b98a1115e206fc08742399c82106c12e829b1ef22afc1328abd0aa2106c25d84b11efa08e43a4874b0dce05fc50442658f321d4411c4253823609cc29591d10b1615440adc25304ca056c3e6877302364744144417f9f0619dc0eb8209046e05fa0adc78b02b62fc2132ca0500162fca129c55113a22c841ff833d1631073608d82730a5647440a583b3015609941458253050e106c72082c9054e07340af834b1ef10a9e20d829f0e923e0c153429fa07a0a7a164c41b05360a9e7bc815f0399094e1d9831b04e231dc6348253005603dc1598520850f15c42a882a30abe1e3c3c882871f061f14153815b1792208460642a7981e05ac5e542a389ee2c6a145d1d119d1099608d80ab076609cc295814b0b1609940e6815f0516106c7208f791f061d2414d903d041a0a7e517852917c90a6e7c187491c8208344ec852916290a2e08d91d104e614ac2c58287051315442b8855e850f15443c787911f061f147bc8207083e2f245e589f10f0a2c3213ec9f702b62f9a0a0c1411d4d09ce08d82730282395213dc4f7093909ce139815084f315ec5388517151109ce00d827303a509d600d811b23a22a02139c57304e613ec0df8c5284e713ec08d91d118150996214826484d32a7c30e8a8c84cf15ec21c426584e2126212ec5350a6e276212dc01b14a1091e3198c6a848b13ec573423f89f62f6a11dcd190d4108c627d8a3a83d3154416c401b8236006c04fc7f902f205cc26980fd085a027c05581e88037046c3fc801b0766134c21691ff02f205cc057c7f901fa10b408681e9015e07bc144401b89ce144407e8231085a006c20686a5078e0b2c34b401b823608c43508ee509a610b48ff865b0cda006a0dbc1b717e908e655a8ab30a5226fa11ac4fb17d508c62168fb7023508b621482ad03b60c12115ca27104227da113c5ed234106c674e81b11cb907a60f48d0484230fec29b81ea83df3fb40f78302841709d42eb82a283df0bfc7e38fc50b8e08fa0d3c2ad08120c4a06dc4f700ab015401d801101d22a8c0d38221043a07bc06d860d145107be551822103de40d45518221043a07bc8f18a2883df257c4cd898d079e26420d3c01101d201545518c5b185e0e5c62040db92761c0c4ca4055807607bc0d3820b00aa0ec406d821d09f6050c510420b80aa0ec4074814303a5069e008820b007607bc02a83b123aa14cc02a83b10802069c8958fb7089612a4210855301ca185414187ea834f01548f185330172154435a87910dce069a105c03b03de01541d8801101d2082c8ea8055076208447db844b042712a45214211937a29443588aaa841700ec0f780550762036a101c15f0add07ee10e857283df00ec19183b1095a050e0a585e681b724e40a191d301aa036c0cf80e1012a071a0daca910c162aaa0d5c4fb152d066610e8223140d059e0a58166830f13ec59e415189f62cfa099c2291379022e04f802a80770044074803b011608ac1118229026625144da852b152504ce0458229044604cc0f789b88267022c1148223026607bc4dd8009051a26c2099c08b02a608a4073c2231379022e0458a79044208744c38a010a5638ca045c1ef048a039c10e84fb011627fa073c2450966022e0a581b504c900ee0cc8c5b002203a40a88187033207ec210855101160c3409989fb08721d243a5874f1f061b9c389877304123de435a80e701da285c29b81ab104e3e3c088803b09f604d436b86db08821b341198911045a034a099c01101d205440c3819903f60c3404584210aa204cc29b81ab07e2209c21c87490e963e0c37382091ef23e3c07380ed022200ec10184bb026a1b5c47e8440840713ec61e4133826204cc0b68a0b102627ca0fdca010a6e02e45fc41f18a02261a0ccc011030e03a40a8819903e207ec1018c450a6e03bc16f4203884228bc1f9820d04033e0c7dd8a1883f708c4186808b09d6286a0f8c011084207c460b85350b1e2ff20f8c551002207c429b80b917fe0ffc2588be883e3281412d89fc8333) (ReplayFast.packedGroup 6 0x88c2a880d104f500ce00781970836088c58484fb041a2c047c18f7902be00cc27b8b0281c3004c04a9193013a09ea068c0ad028a179c0e4838b01e9031604a81108157060c7ca409582660314009800f02620254055853307de088c2a882608157088c2a8814f044615441f780ab006613ec5d940ab82be060c2448395171902560098133018a008c04580950f161f2439880e10156034401981350c720d940e484a114d904d6098800f0026031406880330c0a04cc04a85f3026903460078023002603140998131011602543c587cf0ea21f2439885f307de05dc0c18181033e47b4302813514da18e420b831701a20ce419482bd19a104d631b80ff8c0247ca070c0e1006608c2070c1770302067c8f68230812b022c098801302660314011800f01fe0384019c145096a07e439281cb03920f3406a8095006503fe01181310116004c09980c5001e05dc0c0819f23da038654c86050c7603fa04ed1e11fa2079c04a921301aa038409b919300ae321c04e8477091a041c14982910b6104ce062801300a6003c0118131151204cc27d866b184d04ce27d8ba080a705143db872500a603540f241318026464c09840ff8c022aa435385f11edd034620b9010818b008c7eb8013018a03448c984f704ee30ba068c0c500460fbc0078ea701a2125c07f86a10c0a3c0422883c118b104c600782fa81a3008c0628ea701fe1a840688d1481ff003c17d801281a338441f780d107821932068c4f3185103160098023044603140a291930e4a030c5568a890f1617cc3e5877124162a42062c22300463a9a035c42116d1004e035801301fd01ae035821d0046004c540406b940e004e0358013018a039429b82de817b05d4068406b802601ac05e80e50aa2106c1048f830e92003c80689ee823302e45b340ff836e2fd416b8c0081270c2404940f582be1222064c3f108e5004e07a80ff0192004c591855100162fd207fc0c9043a03d60098a068193004c0118a808027004c5a6806b018a032400980f501fe1ffc61c40ff96e22db416b874c81eb27944eb81190a8d0326062806b002603245a684f701ea03fc5f38c5b030615fc57940ff88360e3433d8c3881eb003c5d280f501fd032600980c500d6003c4eb89ed141e03242b58a18823b0fc420d839b08e5004e062806b002606fc1f885370aa204843c787910f323e0c37387511ef23dec919815f0239048635a8f7d1649004e2a8800f0242274c4e680130d6904862a885bd0e9e1dcc35a8a12818b008c555806b017a0444045853700460314548411d8716048c120411984021d22009c3ed08361e3c3cc8f830ea23de415f8013087104460118a50821f004405c8b9281ff15ac5d640f587e214dc20d800f0f1e1e443cc8f830dce1d447bc81eb246633fc0af812307160e14558830f1599032620d878f0f323e0c3a88f79057e33fc009c15f0025022e011808a817b008c4de406b804601aa057c02303a5022e0078a6a8027106c009808b0afe09fc5f3408b822226fa035c2230191009e0618454804713dc035802701f20d9c0078a2900462d1461780bd188101ae01380f9015e13dc0358bdf01163042035c02706ce03e427b80af00d6003c5e78b89162227cc224839b045219ea045d203058605ec1d580f501a2022c0e1406ba4060b0c0bd80f501a2029c035802a815f13dc1af802701f2043c07f8c5d168a30bc60880af023a316c06d81190f720ada07cd20101f203d4053812081ff13dc1af8027001e008c087822901fe1d2c3a786e70ee63dec091812103be1ad4617412182fa0922087c36703ba28a4519855923fe05f425a92010cfa151484c83cb0a5a03d409091f90d3502be3fc817302f2027c20390691b2202ba011c0e900462ee207fc229057d03ce6c88ae881b72da43618b7c814728a4620816318b5009e05180271ca9031618784711ef9028e05192071ca9028e2b980db09f6031407986c30146312a079cc0b01d207545bc8b3f17b60c246a980fe81b713ec062800f0a96027c07e81df144214dc5da810d0186157c3bd8454818b13ec2b982290146302c3618c4a8147135c72a401381e6051a007c0130646140405180c500260c8c007831109ee07c2009c00f064e004c07484e70a3e144428d80fd013e022421691ff03ba031406d82290262052c7c884cf067e0d1c1f482b301c6043206dc32701d2139c28f85110a36027c21691ff03ba38dc0a58f91099a133c19f8469068e0fa415982ec8027004c06d87030281036e0078013018a03260998a80818b0c9c06280db1cde32bc21280c9030a0ad401184e70a22146c2008f7f0d3a38f42488d208193031400985b2818b335c00983b1064e474402a84d702863a9a009c0c5001e004c38182230b1903160648013818a004c381903509a1004e0078221043a24fc20080c5001e07fc1d8810f1f6e44ac1ea84fb026a0c9c02a84d7029606240098e4904bd04d610e8a20821f0ec411d844a818b031400782230442043c8f1898a821f0314064c199001d031600780c501921c0c0a98e3c8193088432840c58762031400791e303f5031631683d50061006e26b8130801f0c9c06d800f023609cc00d852b137a046c13980c902ce0314087800f003613dc1348aa081930314064800f003609e2087c01b001e032408d827302da162c13c84f71495)))) (q (q (q (ReplayFast.packedGroup 6 0x6418080f701f6029c01640118016003c00d8229075a2a240f486b50f1e1e647f28751201a2a442bd83731485003e00d8537004e0044007821d09ee008c05c8bae801f009c005800f007629ac7db83b10896084c34e4027807613dc022801b043a002c81780ad0a6e185401380b918822f5c210855309de14940af846122660a0a013c21d0a6e2dd45ad8f7d083e154c3c880e50dce009c0864045807610bc27b8045001640bc201861500ce29c455181b5072213ec54d8a43076a3d8c2f3856f0d3a052409d8181078a156c265868f090a3d443378f4880cf1b0c079404581b6297201dc01b0076011400884f700462e742a8821d0a6e0fc41b68bbe808b00ec022801b043a14dc03381b316d1019e037801a8077002c038806709ee00ea038c071082a13dc03d8a8123fe304203dc41509c247fc1f1407180f613dc038801b07ee02b429b81e3201a1d2c3a786e70ee607ac091807f014609640be81c880ff2dd42b58b6e80f713dc00d822900e32a0460880f90b1901be1cd80c880cf003c53540499a96033a00fcaad18fa29aa00dc01f0036002c024869d1ec63fa41eb853c8093007c00d869d00cd007e005910b1462007c037800b0036442c038855113d2287416389c90efa0ed437d8203009101c6005910b1425007e00d800b221615cc009c2ad084a100c8ed911f23a240bc2a280c70bd21a3c0038301003e004c07b80fb014e133a037c00b221626f4005801b22161fdc4e4401b801601ec00d80d90e52183409c910b0eee14bc03780710b261544087823507b204645ff407194be29f453f8a7323f60f62037c01b0016037c394852f00de0b7c072808080df006c00580df081e07d409187290a5e442c30680d900f601bc53383c3155101be00587290a5e442c09c860d01b201fc1f6807101161064186836d00de12fa045c00b0eee05c203fc01114d2098c530401b940e28c403d801b00fe022c20d855107c101fe03f808b8a66284a03fc07b00360fb403f811706da27a203fc00b075a26f200dca3100f601fc00d8a130aa21ad43c887c50f3a28ca00dc07b00fe284c00d8011072e287200dc9ef0d4a1e2400d800b14520d5c4e4407f8016003c4de407b801601ec03f8777011602742c9855103ae002c885860d02721ddc394852f012a08d405784a51b2a1f0c7f282c709c902be5b38b610cee17b46ca87c30f961dc424d8b5e813b01ec005807f0eee022c25940959722297c5cd8b99172a00445c985ed0aa2075c24782c70ef21dbc3e2815d0a75022e03f800b0eee01ec11181ab0016442c30681390eee022c11187290a5e05c4556830d08b101c65438a5509d20c34038408b844629845338a6900220a34531408587e645ca03fc07f140d0206056810c80ff039c03dc07b00160364503407b80160364518800b075a036430a86a509ee01ec07c8a2880f7002c06c83ad0aea205c4f44077926602ea035c40100ed015e1f6852680ab0894205405384363f3a022c41b00d500f606e81a68067134c075403180222d42011c32700a9004e08f81c4801f0eb4074400b8062154401e80230016004c1a28033001e015c029807b07fe12c40228b0680f727341ec89d680a7015c0188551007a02b4011801300a6002c1a28033001e276458486b50f221b9c7ee81230bce07241d5815f09de2c5202bc0310aa200f401180530016004c1a28033001e2cbc57f87530f9a1dcc09040538062008c00984070016003c0568b0b0026002c01e83450066276c59a8b310ad61e443738fdd2256048c58b87ab039100ce29b853313a500c600581108047002c0118031043a2942018c00b002600f41a289da801700c402b821d0aa2002c0188057001e01ec10e85370aa200cc5d28c37008b3f6c3a94033802600c402b800f00f6087403f80450c3a18e40198ada808b003c009803d00f61804056803100ae087429b8c1d1efa1e44373805320020ed402282c080ff2e9c30e8b9e80f7004c0188057043a15440058407183e30e41f28b6f23b62b7a02bc0570d061a7401e8013068a019e7b189c880af00f400983451466004c2038013007a00c41a28a31142628741e789e923b62722029c21d0a6e15442af87910dce084480081230186071c102810c806300c4009885300a5013e34e8f7e8063008c555804f007a004c203808b07ea0d1401189bd14ba0754154830b00a60ed46cc803114e210541c883171b5a1b5438b82b71511014e0118a42809f004c203802323b6290a01ec1510026014c007803d0d3a3d8c122403d815a10140ed867d23c2484c7e880570b02027409b80d5033e013c1d583b5038210fc01e83e900f60c640f7848d010a170c140404fa3c204dc7e8819f00ae07f405681cf00fe0204246829d0502013c902861680a7004c057857300a60ed410e855100162b7a029c573015e3954056856f00a6060c20f823e80a708742a881d1039e048c0af9045042100ce08083b508a5004e0198b230066004c00780670d0602542f980c500a6181428e80fe818b008c0198067012a02b43c587cb0ee21f0c39985f30026003c71b81450e4a072406182ef24162f1453a8b9310162fe204ac033002613dc5f680530469019e019801300ce025402984a4812b019c04e801280cf00cc09880668067031404a801301c200cc06880530cd6061a068c00f032e) (ReplayFast.packedGroup 6 0xab47e28fc70e6e1aac2e480cd0c3200b2066c0710a86006c09a80cd018603841128486819b0ccc16a40898296003c0bb85ef07fa0ae407e830f019a01c40be868b0f9e1d440ad9203011204d4002843482b7052c0bb81f702b505f629f805e819b03340bb417b8296003a0bcc2c501d105de024803a8297012401d814b00e205dc066c01100be150c066803282ef008c024865c82eb18543518efc806717b4380823c8033012435380330cb6050c30a80191ee9030615780d70182124c2d4417381e20c34093415b81c2008c007815b003505c67a1816b82d6008a0b6c00f02570c340408225025505ae185830f00f5059e18580b882c7139c288872882b717bc1fe8417061e056a0aec5ed02b70e4c8b84157809203520a9c6270df905467518ed9035a39920a7c63701a9052e62f810380921a72077c07501ea03bc01840538206014a0a4c0e102430e7c00740dd80921a9a04ac0af01720c3c04a404388120fa439c804301ba0522045c06701e2086c090407f80fe17b40454149879a331a0a3c4e107e645c20a2d1110f06047a002c0050ab9050e00286ea80fb001403e4141800a313a09fc0051c0504ee0028dd2826f00145964135800a361a099c005128d04c60028960825f001452d412b800a25aa093c005170104860028a2a823f0014281411d800a2d6208dc00513e904660028b8a822f00145e84113800a2f82088c0051845043e0028bd8820f00146284101800a26da07fc005150903ee0028a6e81eb001453240f3800a29ea078c005182503b60028bee81d7001458240e9800a2e8a073c0051761038e0028bba81c300144d140db800a268206ac0051691034e0028a4c81a3001459940cf800a2caa064c0051639031e0028b38818b00144ac40bd800a2b2a05dc005158502e60028aba816f001451f40b3800a2b42057c00515b102ae0028aec8153001450140a7800a2832051c00513d5027e0028ae4813b001456e4095800a2baa046c00515c1022e0028b6a810300144f1407f800a2dfa03dc00516c501d60028baa80cf0014552405f800a30d202bcda300ea01ec02b80671b4609c403a805f0102100c1e6807f052a1a7c16e8ef31d3a116c72e407f88520d7c83f838708f21a7c81684d71dde0da476a40579b4609c403a808d00be02042078403079a0ab47d5842900ae122c16a829720fe0e1c34f808a80cf368c1388075011a017c20783cd055a3eac214806700ae0b5414b907f070e01fc32740678c32368c03a805f04e2020420182dd0212019c35382cd1de639747708ed51df216143108156811b09440548066811701fc00289a30c9e06c4772406780ce0b52040c0751b46017c20782ad1f56020402b82d504a20a5c14c842904e20f341c3907f000a40b405589a30c9e06ea040c0751b46017c20784030c32132407e893c80ff3f1c0c1910880f72d1c16a4075820e1862033d10f0b2e0a8202fc2ad1b723eca02bc597221d014e12784091f560bdc893404f8052003a01ac21b0a860fcc33b80530fb6165402587490e9618d431e85eb0bda1c7411b86e719ba049c097832d0e7602dc06986c908820aac20e80ed061a18240ec4017802e081a014c00500ae00d40148bb7144631541cd8fb10f861f3c399875100a60d8454e8b7b09a61fe45ee80190f0d00d6002802900ae0ae4350804f03fe007c1cd806705ba134c3fc80fd09ce027c00c865b1d26043428d85111cea3d5c02f81c11d5a13d401a808d0d7a1b3c07880b301c63142033c005073600a46318b8305fa30d2027c0050052007c51680051c06318c0278aa680af00140248c63000a01bc00f806700e23ec43e7875100ae2d2c1d68b8280cf00141cd806700e30014516406f800a3182033cfb10f9e1d440298aa6809f086c6bf4049800a00a2022c653111d00be0028605005d00f60028dfe80770014631402d800a2bba013c005154d008e0028b4a803f00145de401b800a2f8a00cc0051a51004e0028b8280230014621400f800a3052005c00517f5001e03a8190800b001c08d4003827e3e3c0018004800f002c00780070806013c005800f000e4744056902f00360044009818d0aa2087429b84fb17b630a435a84ef0f22057c37383790391001e00580230812001c00c801f0036004410e800f0a6e306c0248c008047001c00c801f00221544011801a803f006c008800b001e106c08e80c9072a2e3c04d8ad48033001c350801b00220874005800f014a007c00c8551004708742874019823a2b3a003c0070b1a002c0078023005a006404d8011004e006a00cc01b00320042016c0070016003c0528244804f106c09580c880332e7420d80c9072a2e3a003c0230016104400d8011001e02b42a28ce90d4a1a642f485f7000e044c00c8b9d083603241c5839504162b12011c01b002204742c6801b0016003c008811d055a10442a286a50d321a5c2f48633000e00641fb8551043a14dc2af87910dce1cbc0f680c305a2090c8de8bcc803302b400c40118016003c00883ad08063dfc34e801303a50046005800f075a0044540401f874e35ac0d140118022002c00783ad03a50046008800f0046006c114800b075a29ac013801f0a5229c200fc01f0e95009e01e80bd074e0c642c381a280470044005800f075a1a943c48a6a80230044005800f075a2a0200cc2ad0852)) (q (ReplayFast.packedGroup 6 0x40846d1400b801600b414e800100da021c04982cf059a0944086800306320c8403c4093809233cc68885e5011f118c001408780da000c1af800b0f5e0124351801308fe021c09081431e5639cc7b081550121021e7a98f3305ca3c8a03fc0490bf60ac42784039809202ac03785ed0139002e02491d500fe174c024813701ba04740a28f291e8239c40658121183603b4064853f0f161f2c3b887b5001601bc8b3803903e6188a03fc06f009201b406e805f00fe02bc05585ed024901fe036805f01ba01bc024800302ee015c2f680131e820c34007406d8092475202ac04900fd01160248565222900d603885430202086402a908f01f500be080804900ce087c06d4017820202d431c80f4802300b400180e10022005c00984290202009c329821f02ee0fcc138802f074a336c0af8149091100be1f9802f0202009c070821f027a042421b874b0f8a04ba017c04900ad005e0808027043e05dc1f98003005a005c01180f1003e01b40828070802f024c0bb40058202009a001c00f009201bc351808f00921a8c0bb800f014e042c080801b000a009c6e882dd00de012400180710272008c2f786011e81000e329806f07e6012401781010a86086c0238087169e05a40b287490e963e0c11b86e7002e000c022400580de003c053810b02ee04041878027005a008c0eb8139013601c400f80050069023e047830d002504d602486a30269052e0a48f32814f05dc080800f004e006c05380e0828b012430081371e9d021629f808500dd04be0978022827f012479983b30079042e080810a814f0fcc053413d820204fa07ac70301e903368d782d50b42443a058c13d028a1a7c0c181cf019a02c465a90d2828b0eac34f413d9b62060c1b2813580fa023e30a808e8267107c43b40f188320e64078412f8f16017a095c07b043604ba08fc219004d042e09d813f01e504260708399003d03c610f84a6816b18dc54d40998616004a047c1431e85021e63a826681071984038893d1dc205cc07e816a80cb0194037406d803e03f40164065826e18040b58f4080c30124078823d0f863f9419a800a80a303e47704019803202d4013404180ce0584089403f81be12aa014d07516760562003c03f000e397c0998028807f001c72f806100c6019475b8f051e1600fc78390231e1a19a4020403f800e397c0318f0500ca3c2c2e780611d6e19cc3368f131e723c52014c0291e1a00fc23f8f0a807f001c0288e5e805319bc78986691e2a19d4783806d05b63adc01f80071cbe11ec7848029232a3a7c35f834d1fc2174425d80490c0901b60038e5f1e16014604380e0808311e478a4029834200a2003c48b1e1a047c056848101320124084810b01c201bc7628019034a06bc75b8e9f022a001c7fc804106fa148c2dd8050807f01b426b8083007e023c75b84dd1e16120c0958e5e811f023c2458e5e810713e4070403f89ae3c5485984db1d6e00fc785406d89f23c343348f1501c204d475b84dd1e16172c78684d70cde3c5c33a8f1321b63c1c80291051e220d7c1d38f050b5a020c0368f0f04de161430d904a826b04d42e58f0b010e02b472f413589ae3c3433786751e264064783413383723b12095c0871e1604ac23e8f088257023c75b8061033600e484682f91e25023e04384791e15021e0438f09090a3c34047811f8cea3c1a047c08f09ba3adc26b91010255023e0438f09011e3c1c24286751e19023e78b812b010e3c24032819b023e3c4c047804902820ec406e411f8b4a04cc047c4bb023e1e0481c84750b5e023a099c0491fc504ae0438f091e2a19a4047c4851e19021e01c80650336431c85a8f1308de021c22f848d007201940cd808f0d7a40e48648f150b7e16642ed812980921ef47268330824701243538f16823b04dc68a411b81f23b92066c48109d9028629f8226812f086420f8161012e14141bf4097819a1994117402b8142025c015405b80b617d2080c01900dd005e2ab841b002e223a07ec3a506a503e600c893c80e703d4039810081b3012434e80d880ff01fc09340d99ec600b2019c5430065010e0d48042815303c405480ed09aa0322066cda705c102d60b0801a814f194c1e44051826e0142051c87b0059022605e839d0189020610c8d3a80e7019c69d813280ab03d410c80a2809b10a48af4031862e062a017c677007500a626181448033052c0448019009200a2010c049004100a635181430c2a05c200cc08902ee052c01780190062003c014805501c100c600c8177005e052c044803101c20154007403180921a8c07c81430c2a05043028f7280330064018807301c100c60a5800f005e02240bb804d01020894018404d82ee0224017804d07e600643d38419016a089490380a702ba046a05ac41902ee095402f4031810201fc018404d861a01fc0664019805e052c02486a30112050c30a81751e8600640b6402f81b20cbc39480df0a2200bc0de814d199a04f4107804d05d500be0a580d91c0e038402486a3029200bc05a83b6819b066c186812b0062020202ac7a700aa0894018807f0bda0c340bc405587e61e9c04080a701460c3420c85ed073245c2018c54307e61a2c1bd80310f9e048c3a8835d00aa047405d83a509bd00c62a183f30d160dec3e781290ea20d7401840898112008c0bd842d01fa05dc1c183ad02c6) (ReplayFast.packedGroup 5 0x3d0423a82330bd610ea014c3bd002700242e1806f002600a405182710bb6445401781390baa01c4061805f011a00cc0bb402f81ba012404a8086805303640248013016200248c5806f002e0a44014816b06ca0034029804e8053002400b829101ba462c056819b024639a4799803701221afc80391771e8a04a43368f46802f037400485c3222a01f401c8f4080270364001400d8092103c01f400989160022005c17700e2012407e80a50162013a004c06f02020124005800d0012004c01a8405008a0a5c1d483af076a00fc07081370c02005c0338157005e044c071804103ae10840a88dbf062e0fd475c81150316422c0618028802f012409b83af075201bc0808677002e14bc284853f1fb2033c07f80e9022e030c1fe84210061005e0248137076a03841d7806f09fe005c08880cf01d202fc59d40178cee01243008137075e0ea41c580170d0a1f0c3e487310096178c07380c7021e3cf471d83f9057636aa025c049026e1a143e5877100de2cec06186450142034200bc06f0c72005c07583cf00e9011603780490156027402285ed00960ec438180e109fe027a025c049015602f46b786391dea39b40dc80d9018900d6004800b01b201c4080805507fe00d405b8077018a020405e8e6f0166012c3e187cd1f061ae4099832b01ca0162025c06f103a027201ac0090016003402580d907520ebc14b807100aa0e2c080804900ae00d403983df1a761bcc08c80ef0265015e06c80e080ab0124030404b80e2004c2e9804900aa012c02b806181560404024806707520ebc1da811301c6025c06d405780de17bc0a9404b8202012405c804b01a901560378101005e059c185804b875e0ed406980eb010204c2017c06f0092055c18581268013003402480dd00ca002c06e800d071601bc0808049001202ac0b98c1b1dc2022c0178e07027d0026005800d071600242f4805500e2003c2a1806f020213840258147061a04aa02ac597081e037c02a807e8013002420780df05aa01560b781f4801303741c5807100de040402b84e100aa0024095830d010901560378ef91dc20c3402a405780e201bc080807b01e60184076400d8016012403c802d052e00343df80570806000a006c07900de0124006815700c6306c18780dd010f04dc7a04063820201240068067005a002c65780a3076a038c08980db012e01c40818192801b008c005802d052e176403c806f0bde040c77c8f1b1ce23ca416e803700c6012463686bf0d7a401c7c686b304da3d7c2b085b908fa092c0068f5b064e42040dc86111edd01e60168597009201e46fb85fd0bca477c0474079809201e46ce800280f3))) (q (q (ReplayFast.packedGroup 4 0x360248601026e18540a18f3a801710bc004819b002100260708057000e01bc024800b001204dc30080dd1e823dac30f8f648013002c00480570c1a381c003806f009203740a08605007a3d9c30f8f72801700240038049001604e420780df1c0e158c2e680cd0b8e1232005c0490c0204dc02b802100ae01bc04a816b00ae001c26480028013038406c800302ee01c40378101001e009c023821b0046002c0164007800e003400140078012001c148806c801b0034737800d000e0024138801300de040402480dd010600a4082816a8053002400382910026052a006c007001209c4051800d00920374032400d800e0024147800d0146001c004828f0522004c037807101f203740bb8849003d005e00c8eb4800f012434e80090b86004c003918b203a445400b802900d610047bf8f588053028c1dc4017888e11140448144800f004c00485c3000e00a41ba80170bb60374799802f097a0252017c11b00dd00a600380130012170c0a485db01ba3ccc12b8094800f00bc0148327001209ac06e8049002600ec2e1918b0bb644542cd800710060252003c06f009201447a280071e823cd41a085ed0bde053c126402f8012170c36f826b01ba012401d806f050a11ac03e910700ba3cdc7a28ebb1e8e462c2ed91150b6e18a427180070b06) (ReplayFast.packedGroup 3 0x3400880692386012430a869d033a02ea008c04900221a743304011801a004a000c00d00161024004819b0202005400e802503c20abc02d80010022085c0c780138c2a050c004806f00921a7400c8ec08023002c15780d71f5604d4006c00b0812012400680f701810036008800d00160ab40018429009a325c021400d801600240cd806f002203e411680028017002c0518012801700340058009033601bc02480f90151004e00680710012001410c806f001a002400c807100260124329813b040e1bcc3e286fd00750036024800f08ba0032009c049026d004621280490329003e005800e801b008c006809900dd)) (q (ReplayFast.packedGroup 2 0x7a001c001003e001404080088003000c0048101009200040ca8e6f00da10fc0038071023e002400b806e800f01b4024819507ae002c20480df03ea0d242784001805a00040058409000e093c15283af194200aa001c011001a002c004819b00de040402480030d4604140414011801a04d473781010002) (ReplayFast.packedGroup 0 0x24803b001e002c004800300e208547038001003604b408340018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28010 : (runProg 6 (evenMask 217) (s28010,get4 s28010 0) p28010).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h44 h60 h63 h64 h72 h80 h88 h100 h103 h104 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u100 (R u72 Z2069 72) 100) 104)
  have u112 := (R u104 (R u100 (R u72 Z2074 72) 100) 104)
  have u120 := (R u104 (R u100 (R u72 Z2075 72) 100) 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28010 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4102 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z729,Z5142,Z729,Z729⟩,⟨(R u93 Z1527 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6556,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z4312 u20 20) u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z983,(R (R Z5267 u63 63) u127 127),Z983,Z983⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5980,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7078 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z343,(R (R (R Z4647 u63 63) u103 103) u127 127),Z343,Z343⟩,⟨(R Z1196 u88 88),Z5436,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6162,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3489,(R (R Z7487 u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z547,(R Z4997 u112 112),Z547,Z547⟩,⟨Z1403,(R Z5579 u112 112),Z1403,Z1403⟩,⟨(R u113 Z2521 113),Z6390,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4136,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z784,(R (R Z5177 u63 63) u127 127),Z784,Z784⟩,⟨(R u29 Z1567 29),(R Z5796 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2853,(R Z6598 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u72 Z179 72),Z4374,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1038 u88 88),Z5301,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1949,Z6022,Z1949,Z1949⟩,⟨(R (R (R Z3313 u112 112) u124 124) u127 127),(R Z7214 u64 64),(R (R (R Z3313 u112 112) u124 124) u127 127),(R (R (R Z3313 u112 112) u124 124) u127 127)⟩⟩,⟨⟨Z455,(R (R (R Z4706 u63 63) u112 112) u127 127),Z455,Z455⟩,⟨(R u93 Z1292 93),Z5462,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2321 109),Z6214,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3542,(R (R Z7577 u64 64) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u44 Z569 44),(R Z5049 u112 112),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1434 u20 20),(R Z5618 u102 102),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u113 Z2554 113),Z6440,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4188 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5204 u20 20) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1645,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1645,Z1645⟩,⟨Z2978,Z6681,Z2978,Z2978⟩⟩,⟨⟨Z244,(R Z4450 u112 112),Z244,Z244⟩,⟨Z1111,(R Z5333 u20 20),Z1111,Z1111⟩,⟨(R u44 Z2150 44),Z6062,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3353,(R Z7394 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z496,(R Z4921 u20 20),Z496,Z496⟩,⟨Z1341,(R Z5495 u120 120),Z1341,Z1341⟩,⟨(R u45 Z2338 45),Z6270,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3594,(R (R Z7681 u64 64) u88 88),Z3594,Z3594⟩⟩,⟨⟨Z594,(R Z5077 u20 20),Z594,Z594⟩,⟨(R u29 Z1470 29),(R (R Z5652 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2604 113),(R Z6476 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4250 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z933,(R Z5238 u102 102),Z933,Z933⟩,⟨Z1729,(R (R (R (R Z5865 u63 63) u112 112) u120 120) u127 127),Z1729,Z1729⟩,⟨(R Z3051 u127 127),Z6802,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z290,(R Z4534 u112 112),Z290,Z290⟩,⟨Z1153,(R (R (R Z5392 u20 20) u103 103) u112 112),Z1153,Z1153⟩,⟨Z2204,Z6114,Z2204,Z2204⟩,⟨Z3424,(R (R (R Z7433 u64 64) u80 80) u88 88),Z3424,Z3424⟩⟩,⟨⟨Z518,(R Z4961 u112 112),Z518,Z518⟩,⟨Z1362,Z5535,Z1362,Z1362⟩,⟨(R u49 Z2490 49),(R Z6334 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3642,(R Z7793 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5107 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5700 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2708 113),Z6512,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4059 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4114,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z748,(R (R Z5157 u102 102) u103 103),Z748,Z748⟩,⟨(R u93 Z1531 93),Z5736,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2794,Z6564,Z2794,Z2794⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4326,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z988,(R (R (R Z5284 u63 63) u102 102) u127 127),Z988,Z988⟩,⟨(R u100 Z1860 100),Z5988,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z3181 u64 64),(R (R Z7117 u64 64) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4668,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1203,Z5441,Z1203,Z1203⟩,⟨(R u45 Z2301 45),Z6182,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3498,(R Z7502 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z555,(R Z5007 u112 112),Z555,Z555⟩,⟨Z1409,Z5592,Z1409,Z1409⟩,⟨(R u49 Z2525 49),(R Z6404 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4156 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z793,(R (R Z5182 u63 63) u127 127),Z793,Z793⟩,⟨(R u93 Z1590 93),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2895 49),Z6660,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4388 u102 102),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u29 Z1044 29),(R Z5308 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1995,Z6030,Z1995,Z1995⟩,⟨Z3317,Z7288,Z3317,Z3317⟩⟩,⟨⟨Z471,(R (R (R Z4718 u63 63) u120 120) u127 127),Z471,Z471⟩,⟨Z1311,(R Z5475 u102 102),Z1311,Z1311⟩,⟨(R u109 Z2325 109),Z6222,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3547,(R Z7626 u64 64),Z3547,Z3547⟩⟩,⟨⟨(R u44 Z574 44),(R Z5057 u20 20),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1444,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1444,Z1444⟩,⟨(R u113 Z2558 113),(R Z6448 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z906 u20 20),(R Z5213 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5841,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2991,Z6690,Z2991,Z2991⟩⟩,⟨⟨Z264,(R (R Z4467 u63 63) u127 127),Z264,Z264⟩,⟨Z1131,(R Z5345 u20 20),Z1131,Z1131⟩,⟨Z2182,Z6080,Z2182,Z2182⟩,⟨Z3372,(R Z7408 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z500,(R Z4933 u120 120),Z500,Z500⟩,⟨Z1347,(R Z5501 u112 112),Z1347,Z1347⟩,⟨(R u109 Z2365 109),Z6280,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3614,Z7719,Z3614,Z3614⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z5087 u20 20) u63 63) u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1483 29),(R Z5659 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2614 113),(R Z6482 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4256 u20 20),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z957 u20 20),Z5245,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u100 Z1753 100),Z5899,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R Z6828 u64 64) u88 88),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z315,(R (R Z4551 u63 63) u127 127),Z315,Z315⟩,⟨Z1160,(R (R (R Z5407 u20 20) u63 63) u127 127),Z1160,Z1160⟩,⟨(R Z2237 u108 108),Z6126,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3454,(R Z7451 u80 80),Z3454,Z3454⟩⟩,⟨⟨Z529,Z4972,Z529,Z529⟩,⟨Z1370,(R (R Z5541 u63 63) u127 127),Z1370,Z1370⟩,⟨(R u113 Z2508 113),(R (R Z6346 u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3649,Z7844,Z3649,Z3649⟩⟩,⟨⟨Z693,(R (R Z5114 u63 63) u127 127),Z693,Z693⟩,⟨(R u93 Z1499 93),(R (R Z5717 u102 102) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2734,Z6522,Z2734,Z2734⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4120 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z772 u80 80),(R Z5163 u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1535 93),(R (R Z5742 u63 63) u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2835 u120 120) u127 127),Z6582,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R Z4340 u103 103),(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1024,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1024,Z1024⟩,⟨(R u45 Z1886 45),Z5996,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z3197,(R Z7169 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z408 1),Z4685,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5448,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2313 109),Z6190,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3527,(R Z7508 u88 88),Z3527,Z3527⟩⟩,⟨⟨Z560,(R Z5030 u103 103),Z560,Z560⟩,⟨(R u60 Z1417 60),(R Z5599 u102 102),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2530 49),Z6414,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3759⟩⟩,⟨⟨⟨Z35,Z4168,Z35,Z35⟩,⟨(R Z802 u8 8),(R (R (R Z5189 u63 63) u120 120) u127 127),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1623,(R (R (R Z5807 u102 102) u112 112) u120 120),Z1623,Z1623⟩,⟨(R u113 Z2939 113),Z6668,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u100 Z187 100),(R Z4406 u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u93 Z1077 93),(R Z5314 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2084 45),Z6040,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3321,(R Z7298 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z478,Z4904,Z478,Z478⟩,⟨Z1322,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1322,Z1322⟩,⟨(R u45 Z2330 45),Z6244,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3566,(R Z7641 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z579,(R Z5065 u103 103),Z579,Z579⟩,⟨Z1451,(R Z5633 u112 112),Z1451,Z1451⟩,⟨(R u49 Z2579 49),(R Z6454 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4218 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z921,(R (R Z5221 u63 63) u127 127),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5846 u63 63) u112 112) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2996 u124 124),(R Z6698 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z269 u8 8),(R Z4478 u102 102),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1142 u88 88),(R (R Z5358 u20 20) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2186 u108 108),Z6089,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3385,(R Z7419 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z504,(R Z4939 u20 20),Z504,Z504⟩,⟨Z1353,(R Z5516 u112 112),Z1353,Z1353⟩,⟨(R u45 Z2386 45),(R (R Z6302 u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3619,Z7727,Z3619,Z3619⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5091,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),(R (R Z5675 u102 102) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2626,(R (R Z6489 u64 64) u88 88),Z2626,Z2626⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4278 u20 20) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z967,(R (R Z5257 u63 63) u127 127),Z967,Z967⟩,⟨(R Z1787 u36 36),Z5954,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u60 Z3067 60),(R Z6877 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4602 u102 102) u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1169,(R (R Z5413 u20 20) u120 120),Z1169,Z1169⟩,⟨Z2241,Z6136,Z2241,Z2241⟩,⟨Z3460,(R Z7477 u80 80),Z3460,Z3460⟩⟩,⟨⟨Z536,Z4979,Z536,Z536⟩,⟨Z1381,(R (R Z5562 u103 103) u120 120),Z1381,Z1381⟩,⟨(R u113 Z2512 113),(R Z6356 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3675,(R Z7848 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z714,Z5127,Z714,Z714⟩,⟨(R u29 Z1503 29),(R (R Z5721 u102 102) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2750,(R Z6532 u64 64),Z2750,Z2750⟩,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4128 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z778,(R (R Z5168 u103 103) u120 120),Z778,Z778⟩,⟨(R u29 Z1555 29),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6590,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z4362,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨Z1031,Z5296,Z1031,Z1031⟩,⟨Z1943,Z6014,Z1943,Z1943⟩,⟨Z3208,(R Z7199 u80 80),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4692 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1267 29),(R Z5455 u102 102),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2317 109),Z6198,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3533,Z7559,Z3533,Z3533⟩⟩,⟨⟨Z564,(R (R Z5041 u63 63) u127 127),Z564,Z564⟩,⟨Z1425,(R Z5604 u120 120),Z1425,Z1425⟩,⟨(R u113 Z2550 113),Z6430,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4176 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5197 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1630 u64 64),(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u60 Z2959 60),Z6676,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4420 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,(R Z5321 u20 20),Z1095,Z1095⟩,⟨(R u109 Z2122 109),Z6052,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3337,(R Z7338 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z488,Z4914,Z488,Z488⟩,⟨Z1329,(R Z5489 u112 112),Z1329,Z1329⟩,⟨(R u45 Z2334 45),Z6252,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3585,(R Z7676 u88 88),Z3585,Z3585⟩⟩,⟨⟨(R u44 Z583 44),(R Z5069 u120 120),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1463 u124 124),(R (R Z5642 u63 63) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2590 49),(R Z6470 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4234 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z928,Z5229,Z928,Z928⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5858 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6753,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z281,Z4506,Z281,Z281⟩,⟨Z1146,(R (R Z5368 u20 20) u112 112),Z1146,Z1146⟩,⟨(R u44 Z2191 44),Z6096,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3413,(R (R Z7429 u80 80) u88 88),Z3413,Z3413⟩⟩,⟨⟨Z509,(R (R Z4947 u20 20) u112 112),Z509,Z509⟩,⟨Z1357,(R Z5527 u112 112),Z1357,Z1357⟩,⟨(R u109 Z2421 109),(R Z6316 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3635,Z7761,Z3635,Z3635⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5100,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5688 u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u100 Z2670 100),Z6496,(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4298 u20 20) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z971,Z5262,Z971,Z971⟩,⟨(R Z1817 u103 103),Z5966,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6944 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u72 Z331 72),(R (R (R Z4618 u63 63) u102 102) u127 127),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1187,Z5424,Z1187,Z1187⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6154,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3465,(R (R Z7482 u64 64) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z543,Z4989,Z543,Z543⟩,⟨Z1394,(R (R Z5571 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u113 Z2516 113),Z6368,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3682⟩,⟨⟨(R Z720 u80 80),(R (R Z5137 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5726 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2778,Z6548,Z2778,Z2778⟩,(R Z4092 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4104 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z745,(R Z5143 u112 112),Z745,Z745⟩,⟨(R u93 Z1528 93),Z5732,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2785 u102 102),Z6558,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u65 Z130 65),Z4314,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z984,(R (R Z5277 u102 102) u103 103),Z984,Z984⟩,⟨(R u100 Z1854 100),(R Z5982 u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z3158,(R Z7080 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1197 u88 88),Z5437,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6164,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3491,(R (R Z7488 u64 64) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z548,(R (R Z5001 u63 63) u127 127),Z548,Z548⟩,⟨Z1406,(R (R (R Z5580 u63 63) u112 112) u127 127),Z1406,Z1406⟩,⟨Z2522,Z6394,Z2522,Z2522⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4138,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z787,(R Z5178 u112 112),Z787,Z787⟩,⟨(R u93 Z1580 93),(R (R Z5797 u102 102) u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6654,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z4378,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨(R Z1040 u88 88),(R (R Z5302 u63 63) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1989,Z6024,Z1989,Z1989⟩,⟨(R (R (R Z3314 u112 112) u120 120) u127 127),(R Z7233 u88 88),(R (R (R Z3314 u112 112) u120 120) u127 127),(R (R (R Z3314 u112 112) u120 120) u127 127)⟩⟩,⟨⟨Z459,(R (R (R Z4707 u63 63) u112 112) u127 127),Z459,Z459⟩,⟨(R u93 Z1293 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2322 109),Z6216,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3543,(R Z7587 u64 64),Z3543,Z3543⟩⟩,⟨⟨Z570,(R (R (R Z5050 u63 63) u112 112) u127 127),Z570,Z570⟩,⟨Z1440,(R (R Z5620 u102 102) u112 112),Z1440,Z1440⟩,⟨(R u113 Z2555 113),Z6442,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4190 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,(R (R (R Z5207 u20 20) u63 63) u127 127),Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R (R Z5831 u63 63) u103 103) u112 112) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2979,Z6682,Z2979,Z2979⟩⟩,⟨⟨Z247,Z4462,Z247,Z247⟩,⟨Z1114,(R (R Z5335 u20 20) u112 112),Z1114,Z1114⟩,⟨(R u44 Z2151 44),Z6066,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3355,(R Z7398 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z497,Z4926,Z497,Z497⟩,⟨Z1342,Z5497,Z1342,Z1342⟩,⟨(R u45 Z2339 45),Z6272,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3595,(R (R Z7684 u64 64) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z599,(R Z5081 u20 20),Z599,Z599⟩,⟨(R u29 Z1473 29),(R Z5654 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2605 113),(R Z6478 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4251 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,(R Z5239 u103 103),Z934,Z934⟩,⟨(R Z1735 u36 36),(R (R (R Z5868 u63 63) u112 112) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u60 Z3054 60),(R Z6805 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4538 u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1154,(R Z5397 u20 20),Z1154,Z1154⟩,⟨Z2209,Z6118,Z2209,Z2209⟩,⟨Z3427,(R Z7442 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z522,(R (R Z4965 u63 63) u127 127),Z522,Z522⟩,⟨Z1363,(R Z5537 u112 112),Z1363,Z1363⟩,⟨(R u49 Z2505 49),(R Z6341 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3644,Z7835,Z3644,Z3644⟩⟩,⟨⟨Z671,(R Z5110 u112 112),Z671,Z671⟩,⟨(R u93 Z1496 93),(R (R (R Z5701 u63 63) u112 112) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2713 113),Z6514,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4060 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4116,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z750,(R Z5159 u102 102),Z750,Z750⟩,⟨(R u93 Z1532 93),(R (R Z5737 u63 63) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2797,(R Z6566 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z4328,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1017,(R Z5285 u103 103),Z1017,Z1017⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5990,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z3182 u64 64),Z7124,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z4670 u63 63) u127 127),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1205,(R (R Z5442 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u45 Z2304 45),Z6184,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3500,(R Z7503 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z556,(R (R Z5011 u63 63) u127 127),Z556,Z556⟩,⟨Z1413,(R Z5593 u112 112),Z1413,Z1413⟩,⟨(R u49 Z2526 49),Z6408,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4158 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z796,(R Z5185 u112 112),Z796,Z796⟩,⟨(R u93 Z1591 93),(R (R Z5803 u102 102) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2921 113),Z6662,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z184 72),(R Z4392 u103 103),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1065,(R (R (R Z5309 u63 63) u120 120) u127 127),Z1065,Z1065⟩,⟨Z1996,Z6034,Z1996,Z1996⟩,⟨Z3318,(R Z7291 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z472,(R (R Z4730 u63 63) u127 127),Z472,Z472⟩,⟨Z1315,(R (R Z5476 u102 102) u112 112),Z1315,Z1315⟩,⟨(R u109 Z2326 109),Z6228,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3550,(R Z7629 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u44 Z575 44),Z5059,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1445,(R (R Z5627 u103 103) u112 112),Z1445,Z1445⟩,⟨Z2575,(R Z6450 u88 88),Z2575,Z2575⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4198,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z907 u20 20),Z5216,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5842 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2993 u124 124),Z6692,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z265,(R (R Z4468 u63 63) u127 127),Z265,Z265⟩,⟨Z1138,(R (R Z5347 u20 20) u112 112),Z1138,Z1138⟩,⟨(R Z2183 u108 108),Z6082,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3373,(R Z7409 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z501,(R (R Z4936 u63 63) u127 127),Z501,Z501⟩,⟨Z1348,(R (R (R Z5502 u63 63) u112 112) u127 127),Z1348,Z1348⟩,⟨Z2382,Z6282,Z2382,Z2382⟩,⟨Z3615,Z7724,Z3615,Z3615⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5088,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z5661,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2615 113),(R Z6484 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4258 u20 20),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z958 u20 20),(R (R Z5246 u63 63) u127 127),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u100 Z1754 100),Z5915,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u60 Z3061 60),Z6844,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z316,(R (R Z4552 u63 63) u127 127),Z316,Z316⟩,⟨Z1161,(R (R (R Z5408 u20 20) u112 112) u120 120),Z1161,Z1161⟩,⟨(R Z2238 u108 108),Z6130,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3455,(R (R Z7452 u64 64) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z531,(R Z4974 u112 112),Z531,Z531⟩,⟨Z1374,(R (R Z5554 u102 102) u112 112),Z1374,Z1374⟩,⟨(R u113 Z2509 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3651,(R Z7845 u64 64),Z3651,Z3651⟩⟩,⟨⟨Z694,(R Z5122 u112 112),Z694,Z694⟩,⟨Z1500,(R Z5718 u102 102),Z1500,Z1500⟩,⟨Z2736,Z6524,Z2736,Z2736⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4122,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),(R (R (R Z5164 u63 63) u102 102) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5745 u112 112),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6584,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z4344,(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨Z1025,Z5292,Z1025,Z1025⟩,⟨(R u109 Z1917 109),Z6006,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z3198,(R Z7172 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z429,Z4688,Z429,Z429⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5450 u120 120),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2314 109),Z6192,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3528,(R Z7509 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z561,(R (R (R Z5035 u63 63) u103 103) u127 127),Z561,Z561⟩,⟨Z1419,(R Z5600 u103 103),Z1419,Z1419⟩,⟨(R u49 Z2531 49),Z6416,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4170 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5192 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1627,(R (R Z5809 u102 102) u112 112),Z1627,Z1627⟩,⟨Z2946,(R Z6670 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z194,(R Z4408 u120 120),Z194,Z194⟩,⟨(R u93 Z1082 93),(R Z5315 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2090 45),(R Z6042 u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3323,(R Z7305 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z481,(R Z4905 u20 20),Z481,Z481⟩,⟨Z1323,(R (R Z5483 u103 103) u112 112),Z1323,Z1323⟩,⟨(R u45 Z2331 45),(R Z6246 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3572,(R (R Z7642 u64 64) u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u44 Z580 44),Z5066,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1453,Z5636,Z1453,Z1453⟩,⟨(R u49 Z2587 49),(R Z6456 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4220 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z923,Z5224,Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5849 u63 63) u120 120) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2998 u124 124),(R Z6708 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4490,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1143 u88 88),(R (R Z5359 u20 20) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2187,Z6090,Z2187,Z2187⟩,⟨Z3408,(R Z7421 u80 80),Z3408,Z3408⟩⟩,⟨⟨Z506,(R Z4941 u20 20),Z506,Z506⟩,⟨Z1354,(R (R Z5520 u63 63) u127 127),Z1354,Z1354⟩,⟨(R u45 Z2393 45),(R (R Z6303 u80 80) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3620,(R Z7729 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z618,(R Z5093 u102 102),Z618,Z618⟩,⟨(R u93 Z1488 93),(R (R (R Z5679 u63 63) u102 102) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2628,(R (R Z6490 u64 64) u88 88),Z2628,Z2628⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4288 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z968,(R Z5259 u102 102),Z968,Z968⟩,⟨(R Z1788 u36 36),Z5956,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z6880 u64 64),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4604 u102 102) u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1171,(R (R (R (R Z5414 u20 20) u63 63) u120 120) u127 127),Z1171,Z1171⟩,⟨(R u44 Z2243 44),Z6146,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3462,(R (R Z7478 u64 64) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z539,Z4980,Z539,Z539⟩,⟨Z1383,(R Z5564 u103 103),Z1383,Z1383⟩,⟨(R u113 Z2513 113),Z6358,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3677,(R Z7850 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z715,Z5132,Z715,Z715⟩,⟨(R u29 Z1504 29),(R Z5723 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2754,Z6534,Z2754,Z2754⟩,(R Z4086 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4130,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z780,(R Z5170 u103 103),Z780,Z780⟩,⟨(R u29 Z1556 29),(R (R Z5752 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2841,Z6592,Z2841,Z2841⟩⟩,⟨⟨Z175,(R (R Z4366 u63 63) u127 127),Z175,Z175⟩,⟨Z1035,(R (R Z5297 u63 63) u127 127),Z1035,Z1035⟩,⟨(R Z1945 u40 40),Z6016,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3209,(R Z7200 u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4694 u112 112) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1281 93),Z5458,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2318 109),Z6200,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3534,(R Z7560 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z565,(R Z5043 u120 120),Z565,Z565⟩,⟨(R u60 Z1426 60),Z5606,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2551 113),Z6432,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4182,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5201 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1631 u64 64),(R (R (R Z5816 u63 63) u102 102) u127 127),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u60 Z2962 60),Z6677,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4422,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,(R (R Z5322 u20 20) u112 112),Z1096,Z1096⟩,⟨Z2136,(R Z6054 u88 88),Z2136,Z2136⟩,⟨Z3339,(R (R Z7342 u64 64) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z489,Z4915,Z489,Z489⟩,⟨Z1330,(R Z5490 u120 120),Z1330,Z1330⟩,⟨(R u45 Z2335 45),Z6254,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3589,(R Z7678 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u44 Z584 44),Z5071,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1464 u124 124),(R Z5645 u112 112),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2591 49),(R Z6472 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3854⟩⟩,⟨⟨⟨Z87,(R Z4236 u112 112),Z87,Z87⟩,⟨Z930,(R Z5230 u112 112),Z930,Z930⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6791 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z284 72),(R (R Z4510 u63 63) u127 127),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1147 u88 88),(R (R (R Z5382 u20 20) u102 102) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2197 44),(R Z6098 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3415,(R (R Z7430 u80 80) u88 88),Z3415,Z3415⟩⟩,⟨⟨Z510,(R (R Z4948 u20 20) u120 120),Z510,Z510⟩,⟨Z1358,(R (R Z5531 u63 63) u127 127),Z1358,Z1358⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),(R Z6326 u80 80),(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩,⟨Z3637,(R Z7762 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5101 u63 63) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z5692 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6498,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4300 u20 20) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z972,(R Z5263 u112 112),Z972,Z972⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5970 u80 80),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7029,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u72 Z332 72),(R (R (R Z4619 u63 63) u102 102) u127 127),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1192,(R Z5426 u112 112),Z1192,Z1192⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6155,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3467,(R Z7484 u80 80),Z3467,Z3467⟩⟩,⟨⟨Z544,(R (R Z4990 u63 63) u127 127),Z544,Z544⟩,⟨Z1395,(R Z5572 u112 112),Z1395,Z1395⟩,⟨(R u113 Z2517 113),Z6378,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3684⟩,⟨⟨(R Z721 u80 80),(R Z5139 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5727 u103 103) u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6550,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4106 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z746,Z5146,Z746,Z746⟩,⟨(R u93 Z1529 93),(R Z5733 u112 112),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6560,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z139,Z4316,Z139,Z139⟩,⟨Z985,(R (R Z5280 u102 102) u112 112),Z985,Z985⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5984 u88 88),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z3179 u64 64),Z7103,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u72 Z380 72),Z4652,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1198 u88 88),(R Z5438 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2297 45),Z6170,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3495,(R Z7489 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z550,(R Z5004 u103 103),Z550,Z550⟩,⟨Z1407,(R (R Z5586 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u49 Z2523 49),(R Z6398 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4146,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z789,(R Z5179 u120 120),Z789,Z789⟩,⟨(R u93 Z1581 93),(R (R Z5798 u102 102) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6656,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z181,(R Z4385 u102 102),Z181,Z181⟩,⟨(R Z1041 u88 88),(R Z5305 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1990,(R Z6026 u64 64),Z1990,Z1990⟩,⟨(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R Z7237 u64 64) u88 88),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z460,(R (R (R Z4708 u63 63) u112 112) u127 127),Z460,Z460⟩,⟨Z1304,(R (R Z5473 u102 102) u103 103),Z1304,Z1304⟩,⟨(R u109 Z2323 109),Z6218,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3545,Z7599,Z3545,Z3545⟩⟩,⟨⟨(R u44 Z572 44),(R (R (R Z5053 u63 63) u120 120) u127 127),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1441,(R (R Z5621 u102 102) u120 120),Z1441,Z1441⟩,⟨(R u113 Z2556 113),Z6444,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4192 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z901,Z5208,Z901,Z901⟩,⟨(R Z1654 u88 88),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2989,Z6683,Z2989,Z2989⟩⟩,⟨⟨Z255,Z4464,Z255,Z255⟩,⟨Z1117,(R Z5340 u20 20),Z1117,Z1117⟩,⟨Z2156,Z6068,Z2156,Z2156⟩,⟨Z3357,(R (R Z7399 u80 80) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z498,Z4931,Z498,Z498⟩,⟨Z1343,(R (R Z5498 u63 63) u127 127),Z1343,Z1343⟩,⟨(R u109 Z2361 109),Z6274,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3596,(R (R Z7686 u64 64) u88 88),Z3596,Z3596⟩⟩,⟨⟨Z605,(R (R Z5083 u20 20) u112 112),Z605,Z605⟩,⟨(R u29 Z1474 29),(R Z5655 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2612 113),(R Z6479 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4252 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z936,(R Z5242 u112 112),Z936,Z936⟩,⟨(R Z1736 u36 36),(R (R (R Z5871 u63 63) u120 120) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z6824 u88 88),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z300,Z4546,Z300,Z300⟩,⟨Z1155,(R (R Z5398 u20 20) u112 112),Z1155,Z1155⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨Z3451,(R (R Z7443 u64 64) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z524,Z4966,Z524,Z524⟩,⟨Z1368,(R Z5538 u120 120),Z1368,Z1368⟩,⟨(R u113 Z2506 113),(R Z6342 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3645,(R Z7836 u64 64),Z3645,Z3645⟩⟩,⟨⟨Z682,(R Z5111 u120 120),Z682,Z682⟩,⟨(R u93 Z1497 93),(R Z5703 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2714 113),Z6518,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4118 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z767,(R (R Z5160 u102 102) u112 112),Z767,Z767⟩,⟨(R u93 Z1533 93),(R Z5739 u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2809 u63 63),Z6578,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R Z4334 u102 102),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1018,(R Z5286 u103 103),Z1018,Z1018⟩,⟨(R (R u100 Z1868 100) u108 108),Z5992,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z3183,Z7165,Z3183,Z3183⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z4671 u63 63) u127 127),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1210,Z5443,Z1210,Z1210⟩,⟨(R u45 Z2310 45),(R Z6186 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3505,(R Z7506 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z557,(R Z5023 u102 102),Z557,Z557⟩,⟨Z1414,Z5596,Z1414,Z1414⟩,⟨(R u49 Z2528 49),Z6410,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4160 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z798 u8 8),(R (R (R Z5186 u63 63) u112 112) u127 127),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u93 Z1593 93),(R Z5805 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2928 113),Z6664,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),(R Z4402 u112 112),(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨(R u93 Z1070 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1999 u40 40),Z6036,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3319,(R Z7292 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z475,(R (R Z4731 u63 63) u127 127),Z475,Z475⟩,⟨Z1317,(R (R Z5477 u102 102) u120 120),Z1317,Z1317⟩,⟨(R u109 Z2328 109),Z6238,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3563,(R Z7637 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z576,Z5062,Z576,Z576⟩,⟨Z1447,(R (R Z5628 u103 103) u120 120),Z1447,Z1447⟩,⟨(R u49 Z2576 49),(R Z6451 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4206,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R Z5217 u112 112),Z908,Z908⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5843 u112 112) u120 120),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2994 u124 124),Z6694,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z267,Z4469,Z267,Z267⟩,⟨Z1139,(R (R Z5348 u20 20) u120 120),Z1139,Z1139⟩,⟨(R Z2184 u108 108),Z6086,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3375,(R (R Z7410 u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z502,(R Z4937 u20 20),Z502,Z502⟩,⟨Z1349,(R (R (R Z5505 u63 63) u120 120) u127 127),Z1349,Z1349⟩,⟨(R u45 Z2383 45),Z6288,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3617,Z7725,Z3617,Z3617⟩⟩,⟨⟨(R Z615 u108 108),Z5089,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1485 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2616 113),(R Z6486 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4262 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z959 u20 20),Z5251,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1763 u102 102),Z5935,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6875,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z317,(R Z4596 u102 102),Z317,Z317⟩,⟨Z1165,(R (R Z5410 u20 20) u112 112),Z1165,Z1165⟩,⟨(R Z2239 u108 108),Z6132,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3456,(R Z7459 u80 80),Z3456,Z3456⟩⟩,⟨⟨Z533,Z4977,Z533,Z533⟩,⟨Z1378,(R (R Z5555 u102 102) u120 120),Z1378,Z1378⟩,⟨(R u113 Z2510 113),Z6350,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3671,Z7846,Z3671,Z3671⟩⟩,⟨⟨Z695,(R Z5123 u120 120),Z695,Z695⟩,⟨(R u29 Z1501 29),(R Z5719 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2748,Z6528,Z2748,Z2748⟩,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4124,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),(R Z5165 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,(R (R (R Z5746 u63 63) u112 112) u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6586,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z172 72),(R Z4354 u120 120),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1029,(R Z5293 u112 112),Z1029,Z1029⟩,⟨(R (R Z1920 u102 102) u103 103),Z6008,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z3206,(R (R Z7190 u80 80) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4690 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,Z5452,Z1254,Z1254⟩,⟨(R u109 Z2315 109),Z6194,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3530,(R Z7510 u88 88),Z3530,Z3530⟩⟩,⟨⟨Z562,Z5036,Z562,Z562⟩,⟨(R u60 Z1420 60),Z5601,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u49 Z2532 49),Z6426,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4172 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5193 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1628 u64 64),(R (R (R (R Z5810 u63 63) u102 102) u112 112) u127 127),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2953,(R Z6672 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u1 Z195 1),Z4414,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1083 93),(R Z5316 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2110 109),Z6046,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3328,(R (R Z7306 u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z483,Z4910,Z483,Z483⟩,⟨Z1327,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1327,Z1327⟩,⟨(R u45 Z2332 45),(R Z6247 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3574,(R (R Z7651 u64 64) u88 88),Z3574,Z3574⟩⟩,⟨⟨(R u44 Z581 44),Z5067,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1456,(R (R Z5637 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u49 Z2588 49),(R Z6458 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4222 u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,(R Z5226 u102 102),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5855 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z3009 60),(R Z6710 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4494 u112 112),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1144 u88 88),(R (R (R Z5362 u20 20) u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2188 u108 108),Z6092,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3410,(R (R Z7422 u64 64) u80 80),Z3410,Z3410⟩⟩,⟨⟨Z507,(R (R Z4944 u20 20) u103 103),Z507,Z507⟩,⟨Z1355,(R Z5523 u102 102),Z1355,Z1355⟩,⟨(R u45 Z2395 45),(R (R Z6304 u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3632,(R Z7731 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5096,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R (R Z5682 u103 103) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2651 u20 20) u36 36),(R (R Z6492 u64 64) u88 88),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4294 u20 20) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z969,(R Z5260 u103 103),Z969,Z969⟩,⟨(R Z1789 u36 36),Z5958,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z6883 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4606 u102 102) u120 120),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1172,Z5419,Z1172,Z1172⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6148,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3463,(R Z7480 u80 80),Z3463,Z3463⟩⟩,⟨⟨Z541,Z4984,Z541,Z541⟩,⟨Z1389,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1389,Z1389⟩,⟨(R u113 Z2514 113),Z6362,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3679,(R Z7851 u64 64),Z3679,Z3679⟩⟩,⟨⟨(R Z718 u80 80),(R Z5133 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2757,Z6536,Z2757,Z2757⟩,(R Z4087 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z781,(R (R (R Z5171 u63 63) u103 103) u127 127),Z781,Z781⟩,⟨(R u29 Z1564 29),(R (R Z5794 u102 102) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2844,Z6594,Z2844,Z2844⟩⟩,⟨⟨(R u100 Z176 100),(R (R Z4367 u63 63) u127 127),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1036 u88 88),(R Z5298 u112 112),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1946 u40 40),Z6018,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127),(R (R Z7201 u64 64) u80 80),(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127),(R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4702 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),(R Z5459 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2319 109),Z6210,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3536,(R Z7565 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z566,(R (R Z5046 u63 63) u127 127),Z566,Z566⟩,⟨(R u60 Z1429 60),(R (R Z5607 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2552 113),Z6434,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4186 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5202 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1632 u64 64),(R Z5817 u103 103),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2964,Z6678,Z2964,Z2964⟩⟩,⟨⟨(R u65 Z227 65),(R Z4434 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1107,(R (R Z5323 u20 20) u120 120),Z1107,Z1107⟩,⟨(R u44 Z2138 44),Z6058,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3351,Z7390,Z3351,Z3351⟩⟩,⟨⟨Z491,(R Z4916 u112 112),Z491,Z491⟩,⟨Z1335,Z5492,Z1335,Z1335⟩,⟨(R u45 Z2336 45),Z6256,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3591,(R Z7679 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z5072 u63 63) u127 127),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1465 u124 124),(R (R (R Z5646 u63 63) u112 112) u127 127),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u113 Z2602 113),(R Z6474 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R Z4240 u120 120),Z88,Z88⟩,⟨Z931,(R (R Z5234 u63 63) u127 127),Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5862 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z3049 u124 124),(R (R Z6792 u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4512 u63 63) u127 127),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1148,(R (R (R Z5385 u20 20) u102 102) u112 112),Z1148,Z1148⟩,⟨(R u44 Z2198 44),Z6102,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3417,(R (R Z7431 u80 80) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z511,(R (R (R Z4951 u20 20) u63 63) u127 127),Z511,Z511⟩,⟨Z1359,(R Z5533 u102 102),Z1359,Z1359⟩,⟨(R u44 Z2442 44),(R Z6328 u80 80),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3639,Z7789,Z3639,Z3639⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5104,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5693 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2681,Z6500,Z2681,Z2681⟩,(R Z4057 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4306 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z979,(R Z5264 u120 120),Z979,Z979⟩,⟨(R u100 Z1847 100),Z5974,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7069 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4625 u103 103),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1193,(R (R Z5430 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u44 Z2255 44),Z6156,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3471,(R (R Z7485 u64 64) u80 80),Z3471,Z3471⟩⟩,⟨⟨Z545,Z4991,Z545,Z545⟩,⟨Z1396,(R (R Z5576 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u113 Z2518 113),Z6382,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3688⟩,⟨⟨Z722,(R Z5140 u103 103),Z722,Z722⟩,⟨(R u29 Z1509 29),(R (R Z5728 u103 103) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2782 u120 120),Z6552,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4108 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z747,(R (R Z5147 u63 63) u127 127),Z747,Z747⟩,⟨(R u93 Z1530 93),(R Z5734 u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2787,Z6562,Z2787,Z2787⟩⟩,⟨⟨Z141,Z4318,Z141,Z141⟩,⟨Z986,(R Z5283 u102 102),Z986,Z986⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5986,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z3180 u64 64),(R Z7106 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z4660 u120 120),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R Z1199 u88 88),(R Z5439 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2299 45),Z6178,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3496,(R Z7501 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z551,Z5006,Z551,Z551⟩,⟨Z1408,Z5587,Z1408,Z1408⟩,⟨(R u49 Z2524 49),(R Z6402 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4154 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z790,Z5181,Z790,Z790⟩,⟨(R u93 Z1582 93),(R Z5800 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6658,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R u100 Z182 100),(R Z4386 u102 102),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1042,(R (R (R Z5306 u63 63) u112 112) u127 127),Z1042,Z1042⟩,⟨Z1994,(R Z6028 u64 64),Z1994,Z1994⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),Z7285,(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z465,(R Z4714 u120 120),Z465,Z465⟩,⟨Z1307,(R Z5474 u102 102),Z1307,Z1307⟩,⟨(R u109 Z2324 109),Z6220,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3546,Z7625,Z3546,Z3546⟩⟩,⟨⟨Z573,(R (R Z5056 u63 63) u127 127),Z573,Z573⟩,⟨Z1442,(R Z5623 u102 102),Z1442,Z1442⟩,⟨(R u113 Z2557 113),(R Z6446 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4195,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z904 u20 20),Z5211,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1655 u80 80),(R (R (R Z5837 u63 63) u103 103) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2990,Z6684,Z2990,Z2990⟩⟩,⟨⟨Z256,(R (R Z4466 u63 63) u127 127),Z256,Z256⟩,⟨Z1119,(R Z5341 u20 20),Z1119,Z1119⟩,⟨Z2161,Z6078,Z2161,Z2161⟩,⟨Z3359,(R Z7406 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z499,(R Z4932 u112 112),Z499,Z499⟩,⟨Z1346,(R (R Z5499 u112 112) u120 120),Z1346,Z1346⟩,⟨(R u109 Z2362 109),Z6278,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3613,(R (R Z7687 u64 64) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5084 u20 20) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5658 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2613 113),(R Z6480 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4254 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z955,(R Z5243 u120 120),Z955,Z955⟩,⟨Z1737,Z5875,Z1737,Z1737⟩,⟨(R u60 Z3056 60),(R Z6825 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z314,(R (R Z4550 u63 63) u127 127),Z314,Z314⟩,⟨Z1158,(R (R (R Z5402 u20 20) u63 63) u127 127),Z1158,Z1158⟩,⟨(R Z2236 u108 108),(R Z6122 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3452,(R Z7448 u80 80),Z3452,Z3452⟩⟩,⟨⟨Z528,Z4967,Z528,Z528⟩,⟨Z1369,Z5540,Z1369,Z1369⟩,⟨(R u113 Z2507 113),(R Z6343 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3647,(R Z7841 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z685,Z5113,Z685,Z685⟩,⟨(R u93 Z1498 93),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2720 113),Z6520,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4119 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z771 u80 80),(R (R Z5161 u102 102) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),Z5741,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6580,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z4336 u102 102),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1019,(R Z5290 u103 103),Z1019,Z1019⟩,⟨(R u45 Z1873 45),Z5994,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z3195,Z7168,Z3195,Z3195⟩⟩,⟨⟨Z406,(R (R Z4672 u63 63) u127 127),Z406,Z406⟩,⟨Z1216,(R Z5445 u102 102),Z1216,Z1216⟩,⟨(R u45 Z2312 45),(R Z6188 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3517,(R Z7507 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z559,(R (R (R Z5028 u63 63) u102 102) u127 127),Z559,Z559⟩,⟨Z1416,(R (R Z5597 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u49 Z2529 49),Z6412,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4164,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z799 u8 8),(R Z5188 u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1606,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2933 113),Z6666,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),(R Z4405 u120 120),(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨(R u93 Z1076 93),(R Z5313 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2001 u40 40),Z6038,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3320,(R (R Z7295 u80 80) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z476,(R (R Z4732 u63 63) u127 127),Z476,Z476⟩,⟨Z1321,(R Z5479 u102 102),Z1321,Z1321⟩,⟨Z2329,Z6242,Z2329,Z2329⟩,⟨Z3564,(R Z7639 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u44 Z578 44),(R Z5064 u102 102),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1450,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1450,Z1450⟩,⟨(R u49 Z2578 49),(R Z6452 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4210,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z920,(R Z5218 u120 120),Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5845 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2995 u124 124),Z6696,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z268 u8 8),Z4470,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1140,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1140,Z1140⟩,⟨(R Z2185 u108 108),Z6088,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3382,(R (R Z7411 u80 80) u88 88),Z3382,Z3382⟩⟩,⟨⟨Z503,(R Z4938 u20 20),Z503,Z503⟩,⟨Z1350,Z5514,Z1350,Z1350⟩,⟨(R u45 Z2384 45),(R Z6294 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3618,(R Z7726 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5090,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),(R Z5674 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2617 113),(R Z6488 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4266 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z960 u20 20),(R Z5253 u112 112),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1765,Z5939,Z1765,Z1765⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6876,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z320,(R Z4600 u102 102),Z320,Z320⟩,⟨Z1167,(R (R (R (R Z5411 u20 20) u63 63) u112 112) u127 127),Z1167,Z1167⟩,⟨(R Z2240 u108 108),Z6134,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3458,(R (R Z7460 u64 64) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z534,(R (R Z4978 u63 63) u127 127),Z534,Z534⟩,⟨Z1380,(R (R (R Z5558 u63 63) u102 102) u127 127),Z1380,Z1380⟩,⟨(R u113 Z2511 113),(R Z6354 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3672,(R Z7847 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z696,(R (R Z5126 u63 63) u127 127),Z696,Z696⟩,⟨(R u29 Z1502 29),(R (R Z5720 u102 102) u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2749,(R Z6530 u64 64),Z2749,Z2749⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4126 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,(R Z5166 u103 103),Z776,Z776⟩,⟨(R u29 Z1554 29),(R Z5748 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6588,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4356 u120 120),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1030,(R Z5294 u120 120),Z1030,Z1030⟩,⟨Z1931,Z6010,Z1931,Z1931⟩,⟨Z3207,(R Z7197 u80 80),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4691 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1255 29),(R (R Z5453 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2316 109),Z6196,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3531,(R (R Z7511 u64 64) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z563,Z5040,Z563,Z563⟩,⟨(R u60 Z1423 60),(R Z5603 u112 112),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u113 Z2549 113),Z6428,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4174 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5194 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1629 u64 64),(R (R Z5812 u102 102) u120 120),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u60 Z2958 60),Z6674,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4418 u63 63) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1091,(R (R Z5318 u20 20) u102 102),Z1091,Z1091⟩,⟨(R u109 Z2116 109),Z6050,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3335,(R Z7308 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z486,(R Z4913 u103 103),Z486,Z486⟩,⟨Z1328,Z5488,Z1328,Z1328⟩,⟨(R u45 Z2333 45),(R Z6248 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3575,(R (R Z7659 u64 64) u88 88),Z3575,Z3575⟩⟩,⟨⟨Z582,(R Z5068 u112 112),Z582,Z582⟩,⟨(R Z1462 u124 124),(R Z5638 u112 112),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2589 49),(R Z6460 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4224 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z927,Z5228,Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5856 u63 63) u112 112) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6712 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4498 u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1145 u88 88),(R Z5366 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2189,Z6094,Z2189,Z2189⟩,⟨Z3412,(R (R Z7423 u80 80) u88 88),Z3412,Z3412⟩⟩,⟨⟨Z508,(R Z4946 u20 20),Z508,Z508⟩,⟨Z1356,Z5526,Z1356,Z1356⟩,⟨(R u45 Z2397 45),(R Z6306 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3633,(R Z7732 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5098 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u100 Z2664 100),Z6494,(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4296 u20 20) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z970,Z5261,Z970,Z970⟩,⟨(R u100 Z1800 100),Z5962,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6941 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4614 u102 102),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1173,(R Z5423 u103 103),Z1173,Z1173⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6150,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3464,(R Z7481 u80 80),Z3464,Z3464⟩⟩,⟨⟨Z542,(R Z4986 u112 112),Z542,Z542⟩,⟨Z1391,(R Z5567 u112 112),Z1391,Z1391⟩,⟨(R u113 Z2515 113),Z6366,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3680⟩,⟨⟨(R Z719 u80 80),Z5136,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5725 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2769,Z6546,Z2769,Z2769⟩,(R Z4088 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,Z5172,Z783,Z783⟩,⟨(R u29 Z1565 29),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2847,Z6596,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4368 u63 63) u127 127),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1037 u88 88),(R Z5299 u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1948 u40 40),Z6020,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7203 u88 88),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4705 u63 63) u112 112) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1287 93),(R Z5460 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2320 109),Z6212,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3540,(R Z7567 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z567,(R (R Z5047 u112 112) u120 120),Z567,Z567⟩,⟨(R u60 Z1432 60),(R (R Z5617 u102 102) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2553 113),Z6438,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4187 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5203 u20 20) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1639,Z1639⟩,⟨Z2965,Z6680,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),Z4444,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,(R Z5325 u20 20),Z1108,Z1108⟩,⟨Z2144,Z6060,Z2144,Z2144⟩,⟨Z3352,Z7393,Z3352,Z3352⟩⟩,⟨⟨Z492,(R (R Z4920 u63 63) u127 127),Z492,Z492⟩,⟨Z1337,(R (R Z5493 u63 63) u127 127),Z1337,Z1337⟩,⟨(R u45 Z2337 45),Z6258,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3593,(R Z7680 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z593,(R Z5073 u20 20),Z593,Z593⟩,⟨(R u29 Z1468 29),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2603 113),(R Z6475 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4246,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z932,Z5236,Z932,Z932⟩,⟨Z1712,(R (R Z5864 u112 112) u120 120),Z1712,Z1712⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6794 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u72 Z287 72),Z4529,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1149,(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),Z1149,Z1149⟩,⟨(R u44 Z2199 44),Z6106,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3422,(R (R Z7432 u80 80) u88 88),Z3422,Z3422⟩⟩,⟨⟨Z512,Z4960,Z512,Z512⟩,⟨Z1360,(R Z5534 u103 103),Z1360,Z1360⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6330 u80 80),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3641,(R Z7790 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5106 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2682 49),Z6510,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4058 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4310 u20 20) u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z980,Z5266,Z980,Z980⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5978,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7070 u80 80) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z340,(R Z4628 u103 103),Z340,Z340⟩,⟨(R Z1195 u88 88),(R Z5434 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6158,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3488,(R Z7486 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z546,Z4996,Z546,Z546⟩,⟨Z1400,(R (R Z5577 u112 112) u120 120),Z1400,Z1400⟩,⟨(R u113 Z2519 113),Z6386,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3710⟩,⟨⟨Z724,Z5141,Z724,Z724⟩,⟨(R u29 Z1510 29),(R Z5730 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6554,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z4100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28010 ok28010)
