import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s18924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963857187447791646) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 8264952088618760306734) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513037) (lf 9445624759837960749076) (lf 15906513037) (lf 15906513037)) (lf 16577880243)) (node (node (lf 109960357789828) (lf 1080973874818842696) (lf 109960357789828) (lf 109960357789828)) (node (lf 1482805) (lf 10403020812) (lf 1482805) (lf 1482805)) (node (lf 778267) (lf 130855037943876) (lf 778267) (lf 778267)) (lf 8658083905)) (node (node (lf 117110136316053) (lf 8855148809891132719132) (lf 117110136316053) (lf 117110136316053)) (node (lf 516139) (lf 16845684774) (lf 516139) (lf 516139)) (lf 7315726437) (lf 3211577)) (node (node (lf 2080563215) (lf 7084360459103108497438) (lf 2080563215) (lf 2080563215)) (node (lf 141300197728433) (lf 16509747227) (lf 141300197728433) (lf 141300197728433)) (lf 132507057873069) (lf 3391869))) (node (node (node (lf 1597587) (lf 12215148598) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 8265042165009354391606) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130856783577230) (lf 129753378816036) (lf 130856783577230) (lf 130856783577230)) (lf 17114783987)) (node (node (lf 11611119757) (lf 1144046259834699888) (lf 11611119757) (lf 11611119757)) (node (lf 9002857885867424759972) (lf 1130511268139532302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241820701) (lf 9445777915210640457808) (lf 6241820701) (lf 6241820701)) (lf 1157564758318907584)) (node (node (lf 87421443301511) (lf 7084324429206577840156) (lf 87421443301511) (lf 87421443301511)) (node (lf 1400987) (lf 1130533260654116912) (lf 1400987) (lf 1400987)) (lf 15906676901) (lf 3162439)) (node (node (lf 6510092319) (lf 105564659515436) (lf 6510092319) (lf 6510092319)) (node (lf 46734143692805) (lf 9445480638052814864392) (lf 46734143692805) (lf 46734143692805)) (lf 16175194287) (lf 711652308504789016))) (node (node (node (lf 11074117765) (lf 783720904101576748) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 1130480481410842632) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 9445561724836340236336) (lf 16309199059) (lf 16309199059)) (lf 17248985273)) (node (node (lf 401423) (lf 7084261376612771282968) (lf 401423) (lf 401423)) (node (lf 93696104730989123407757334) (lf 936833944576983060) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 17114603743) (lf 3359007)) (node (node (lf 1677910025) (lf 8264961085922410414108) (lf 1677910025) (lf 1677910025)) (node (lf 12953559197) (lf 13154607172) (lf 12953559197) (lf 12953559197)) (lf 15638257863) (lf 3490139)) (node (node (lf 1466531) (lf 109963377180726) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 135249057988616) (lf 15503909063) (lf 15503909063)) (lf 62129722695761) (lf 13087506460))) (node (node (node (lf 10134560903) (lf 1080962877555081268) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783085) (lf 1071941932593037320) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098995421161226388) (lf 9445615772429915291704) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1711431637323710524)) (node (node (lf 12013723795) (lf 7084360455804573614104) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 891802896575283236) (lf 35737953542169) (lf 35737953542169)) (lf 140752589652176) (lf 3391789)) (node (node (lf 237595) (lf 94568603549726) (lf 237595) (lf 237595)) (node (lf 12953575607) (lf 1130538759688732742) (lf 12953575607) (lf 12953575607)) (lf 16175145191) (lf 3309933)) (node (node (lf 819750800901554310) (lf 131955757547606) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128106595147973) (lf 9445525676248111906828) (lf 128106595147973) (lf 128106595147973)) (lf 141303419363505) (lf 1144003926019784732)))) (node (node (node (node (lf 1138821) (lf 1008913529518686238) (lf 1138821) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 8855446057362144362542) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129756332327052) (lf 114359276273686) (lf 129756332327052) (lf 129756332327052)) (lf 7852679221)) (node (node (lf 1006739467) (lf 1080980469741125716) (lf 1006739467) (lf 1006739467)) (node (lf 64324987412517) (lf 1062934733606715404) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056413) (lf 8560226107782356140102) (lf 2056413) (lf 2056413)) (lf 8657969217)) (node (node (lf 117110136283269) (lf 98966515908636) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584834534455200006170) (lf 1130534359494672422) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7852630117) (lf 3473723)) (node (node (lf 999903581552459926) (lf 8855256897381701435422) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 1130533264412213352) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1080994218402152620) (lf 3506557))) (node (node (node (lf 4630585349) (lf 13422362659) (lf 4630585349) (lf 4630585349)) (node (lf 26941189316623) (lf 8265096213702441074752) (lf 26941189316623) (lf 26941189316623)) (node (lf 7583965257) (lf 9445525690541763067942) (lf 7583965257) (lf 7583965257)) (lf 17114783959)) (node (node (lf 96217938911371) (lf 6420169582758764707864) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 1130531059349127182) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 134156257230956) (lf 15101304989) (lf 15101304989)) (lf 3449251)) (node (node (lf 118207768879239) (lf 6641611578635998052380) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548349) (lf 1153018270220419099) (lf 1548349) (lf 1548349)) (lf 1892455) (lf 3375445)) (node (node (lf 532509) (lf 109962840309806) (lf 532509) (lf 532509)) (node (lf 14295834821) (lf 101164197019656) (lf 14295834821) (lf 14295834821)) (lf 140203773452463) (lf 810731500307120152))) (node (node (node (lf 13221798021) (lf 900827139401121836) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 1130494775062216712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 9445669811227397324848) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 135256306679992)) (node (node (lf 3288440841) (lf 9371657641756916432920) (lf 3288440841) (lf 3288440841)) (node (lf 135802102669463) (lf 1130538756333289492) (lf 135802102669463) (lf 135802102669463)) (lf 14967038111) (lf 3490079)) (node (node (lf 31337759285257) (lf 7822284264148849655836) (lf 31337759285257) (lf 31337759285257)) (node (lf 864795044384964764) (lf 1071964473856475204) (lf 864795044384964764) (lf 864795044384964764)) (lf 16040911015) (lf 3440993)) (node (node (lf 10773348927598900822020) (lf 117660629778496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 9445831918823750402056) (lf 1646665) (lf 1646665)) (lf 62129722499121) (lf 878297595318222876))) (node (node (node (lf 11208351879) (lf 1080963977066709046) (lf 11208351879) (lf 11208351879)) (node (lf 105564995961004) (lf 1153059502443986952) (lf 105564995961004) (lf 105564995961004)) (node (lf 12618104422856248672326) (lf 129754720993336) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 14093889002893308837950)) (node (node (lf 46732801187861) (lf 7379562404179991855128) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 1130534359360454692) (lf 106115288719541) (lf 106115288719541)) (lf 1990885) (lf 3457327)) (node (node (lf 1269907) (lf 105563719991326) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 16846028880) (lf 12819292335) (lf 12819292335)) (lf 16175145161) (lf 3285391)) (node (node (lf 1400875) (lf 7084333445201925619756) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 8560226075896518934540) (lf 128107132035269) (lf 128107132035269)) (lf 132507057856689) (lf 13087522846)))) (node (node (node (node (lf 1138823) (lf 1144021518340046878) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 8265006135112823734324) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730823) (lf 140747555733526) (lf 16040730823) (lf 16040730823)) (lf 16443547861)) (node (node (lf 1155085) (lf 1080981571400237142) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 1130484879860072462) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 130855172161606) (lf 1826971) (lf 1826971)) (lf 17249067201)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 882802294390292528) (lf 1548443) (lf 1548443)) (lf 7852564517) (lf 3375425)) (node (node (lf 253981) (lf 8265042151815214858270) (lf 253981) (lf 253981)) (node (lf 565315) (lf 1130537662727225452) (lf 565315) (lf 565315)) (lf 69826438324271) (lf 3408255))) (node (node (node (lf 2483200005) (lf 15033172035) (lf 2483200005) (lf 2483200005)) (node (lf 61026049777679) (lf 9372026963314640552008) (lf 61026049777679) (lf 61026049777679)) (node (lf 1974481) (lf 9445624769733565399078) (lf 1974481) (lf 1974481)) (lf 9372058511608756486326)) (node (node (lf 11745222791) (lf 7895909108658213191704) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 1130537656418992142) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 140753461313646) (lf 6510338135) (lf 6510338135)) (lf 3211529)) (node (node (lf 118209782210711) (lf 8855220867485170778140) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 1130531062167699512) (lf 4094074925) (lf 4094074925)) (lf 7047274535) (lf 3359063)) (node (node (lf 794649) (lf 100067638165556) (lf 794649) (lf 794649)) (node (lf 14295801989) (lf 108860778528776) (lf 14295801989) (lf 14295801989)) (lf 1974385) (lf 963853888912908312))) (node (node (node (lf 4764803079) (lf 900827139535339566) (lf 4764803079) (lf 4764803079)) (node (lf 62125695688749) (lf 1130511267736879112) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544200348022960848916) (lf 134152230699056) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 2056435)) (node (node (lf 5436219405) (lf 117657945423896) (lf 5436219405) (lf 5436219405)) (node (lf 9076653869361651925158) (lf 16845553686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3260709)) (node (node (lf 101715094462601) (lf 9371810766343270563868) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592287) (lf 1130517868967493702) (lf 4362592287) (lf 4362592287)) (lf 9076870068535266164902) (lf 3195235)) (node (node (lf 810742502000967812) (lf 116561655005256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874311) (lf 6493920523659648335884) (lf 57729796874311) (lf 57729796874311)) (lf 111225898279995991998988336) (lf 878307490923020316))) (node (node (node (lf 13356032135) (lf 963877535526600768) (lf 13356032135) (lf 13356032135)) (node (lf 131954281685164) (lf 747682759690207244) (lf 131954281685164) (lf 131954281685164)) (node (lf 1108007568553951430) (lf 9445795916415010439224) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9445881521099734106334)) (node (node (lf 117108257235091) (lf 8265042148516679974936) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526455) (lf 1153011674963247140) (lf 12953526455) (lf 12953526455)) (lf 1892515) (lf 3391797)) (node (node (lf 85837127663780156267462668) (lf 123155906297886) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325167) (lf 1130537660848177232) (lf 17114325167) (lf 17114325167)) (lf 16040960235) (lf 3408241)) (node (node (lf 11745468587) (lf 8265006130714777223212) (lf 11745468587) (lf 11745468587)) (node (lf 1044949476249747652) (lf 8781713105571002810380) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 141303419314353) (lf 878297595452440606)))) (node (node (node (node (lf 1204363) (lf 11677491246) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 8855401024664405458996) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 107763145932836) (lf 16040648847) (lf 16040648847)) (lf 2023543)) (node (node (lf 11610988683) (lf 1144037459110920259) (lf 11610988683) (lf 11610988683)) (node (lf 101716973625493) (lf 747682759824424974) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321749) (lf 9445831952908610863174) (lf 6510321749) (lf 6510321749)) (lf 17248952545)) (node (node (lf 84022336846697872777953286) (lf 139648446742556) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564827) (lf 11812429872) (lf 1564827) (lf 1564827)) (lf 15638241477) (lf 3547567)) (node (node (lf 4362330137) (lf 9371954882630858309662) (lf 4362330137) (lf 4362330137)) (node (lf 1614019) (lf 7674476113383164837896) (lf 1614019) (lf 1614019)) (lf 16175194343) (lf 3539327))) (node (node (node (lf 10000343173) (lf 16107044931) (lf 10000343173) (lf 10000343173)) (node (lf 97318524477583) (lf 9372026976508780085344) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948553) (lf 130853024677926) (lf 16174948553) (lf 16174948553)) (lf 17249001705)) (node (node (lf 3288457229) (lf 86871619387416) (lf 3288457229) (lf 3288457229)) (node (lf 65424633159703) (lf 1130493676355878932) (lf 65424633159703) (lf 65424633159703)) (lf 6376054815) (lf 3375389)) (node (node (lf 7896026202252887867526) (lf 8855247889082935050268) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499757) (lf 891820488761327684) (lf 499757) (lf 499757)) (lf 7986798631) (lf 3539287)) (node (node (lf 319523) (lf 123157382692916) (lf 319523) (lf 319523)) (node (lf 12027736542807803314182) (lf 127552476479496) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 62129856946225) (lf 1143997876692082712))) (node (node (node (lf 2617434119) (lf 864790088998453300) (lf 2617434119) (lf 2617434119)) (node (lf 4362477613) (lf 10402988040) (lf 4362477613) (lf 4362477613)) (node (lf 134704470204565) (lf 9445804919216218685488) (lf 134704470204565) (lf 134704470204565)) (lf 1711438234930479196)) (node (node (lf 663601) (lf 7084324427007554584600) (lf 663601) (lf 663601)) (node (lf 1515577) (lf 792723704772952100) (lf 1515577) (lf 1515577)) (lf 123709958095056) (lf 3211559)) (node (node (lf 101165338640532) (lf 8265105201110486532124) (lf 101165338640532) (lf 101165338640532)) (node (lf 8523341879) (lf 1130531063107223622) (lf 8523341879) (lf 8523341879)) (lf 13282160193960349040712) (lf 3228009)) (node (node (lf 10846928735012479320070) (lf 139651399532616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 7231916387398939181068) (lf 44535120437257) (lf 44535120437257)) (lf 132507192107185) (lf 1008892084880957468))) (node (node (node (lf 110511187370119) (lf 1080969474624847936) (lf 110511187370119) (lf 110511187370119)) (node (lf 12148170899) (lf 882790748511567884) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553853078) (lf 8560226106682844512324) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9408965512754617893054)) (node (node (lf 99516339658901) (lf 86871887822876) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 882796796832153638) (lf 12416622745) (lf 12416622745)) (lf 1990851) (lf 3408183)) (node (node (lf 990895282651873428) (lf 8264916051025648255006) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 70922862534705) (lf 16846258284) (lf 70922862534705) (lf 70922862534705)) (lf 7584194667) (lf 3449251)) (node (node (lf 8633859947400709554314) (lf 8265105209906579554348) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747592) (lf 107761669537806) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 9445818464107209818288) (lf 864777994370547742))))) (node (node (node (node (node (lf 155653) (lf 1008893184392323102) (lf 155653) (lf 155653)) (node (lf 59926672416805) (lf 8264961095818015064110) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906414733) (lf 140747421515796) (lf 15906414733) (lf 15906414733)) (lf 16309182643)) (node (node (lf 900803497552822404) (lf 1144024269602144328) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 31339638579237) (lf 16845471756) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765570287955020955674) (lf 134153572876356) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 70927023743073)) (node (node (lf 99516339626117) (lf 9371657643955939688476) (lf 99516339626117) (lf 99516339626117)) (node (lf 516123) (lf 1130531060959739942) (lf 516123) (lf 516123)) (lf 7852597349) (lf 3277113)) (node (node (lf 86441664369572064459407374) (lf 8264952079822667284510) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197695665) (lf 16846340214) (lf 141300197695665) (lf 141300197695665)) (lf 16175177957) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 12214362166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 8855446061760190873654) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783495310) (lf 130852890460196) (lf 130856783495310) (lf 130856783495310)) (lf 16577880279)) (node (node (lf 774704907278172292) (lf 5829873772398985314328) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9002857885867424759956) (lf 1130512367651176462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761885) (lf 9445795929609149972560) (lf 761885) (lf 761885)) (lf 3187075)) (node (node (lf 100615985504407) (lf 7379472334386467536924) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056363) (lf 1071953478740197424) (lf 2056363) (lf 2056363)) (lf 16443547845) (lf 3211591)) (node (node (lf 237593) (lf 123156845821996) (lf 237593) (lf 237593)) (node (lf 11953940559313576148996) (lf 7674638242969750470664) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 17114718443) (lf 878288798956634136))) (node (node (node (lf 13221601413) (lf 878297596391964716) (lf 13221601413) (lf 13221601413)) (node (lf 7010555477762724118670) (lf 698136016694919176) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916691) (lf 107763951239216) (lf 14295916691) (lf 14295916691)) (lf 17248886969)) (node (node (lf 663567) (lf 7895918115857467949080) (lf 663567) (lf 663567)) (node (lf 93696104730988573316399126) (lf 16845537300) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15101321375) (lf 3408159)) (node (node (lf 3825410071) (lf 8855256896282189807644) (lf 3825410071) (lf 3825410071)) (node (lf 12685058221) (lf 16845930564) (lf 12685058221) (lf 12685058221)) (lf 15638257831) (lf 3318163)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 14430036103) (lf 140746616209416) (lf 14430036103) (lf 14430036103)) (lf 62129722695729) (lf 774708756574732316))) (node (node (node (lf 11208302727) (lf 1144013269854871604) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849709) (lf 1130534357481406472) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653250196) (lf 108863999754296) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2089087)) (node (node (lf 14161207443) (lf 8264952076524132401176) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271937331252) (lf 1130512369127571492) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 106994141370981130044981282) (lf 3457325)) (node (node (lf 253979) (lf 95668115193886) (lf 253979) (lf 253979)) (node (lf 12953575599) (lf 1153030364848504859) (lf 12953575599) (lf 12953575599)) (lf 15638257865) (lf 3342701)) (node (node (lf 1035923583015338118) (lf 131956428636256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 7674728317161321299980) (lf 110514274869385) (lf 110514274869385)) (lf 132507191877809) (lf 1144000075715338268)))) (node (node (node (node (lf 1204357) (lf 1080953531370700830) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 7822239241346715402292) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129757137731724) (lf 9445669796933746163734) (lf 129757137731724) (lf 129757137731724)) (lf 7852564533)) (node (node (lf 9597722763) (lf 1144030862041055299) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 1071941932861472780) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810587) (lf 9445669823322025230406) (lf 1810587) (lf 1810587)) (lf 8657838145)) (node (node (lf 7822230218758660702340) (lf 100066027552796) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564861) (lf 1130537658029604902) (lf 1564861) (lf 1564861)) (lf 7315693637) (lf 3506491)) (node (node (lf 999903581552459918) (lf 7896071241543333707806) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151792) (lf 1130534363923857512) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1957999) (lf 3539325))) (node (node (node (lf 1409392645) (lf 13422362691) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060967) (lf 8855446067257749012544) (lf 61026184060967) (lf 61026184060967)) (node (lf 7584096337) (lf 101166210285606) (lf 7584096337) (lf 7584096337)) (lf 17114783927)) (node (node (lf 10671480971) (lf 6641530511643681980440) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796967) (lf 1130533258372415502) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810645) (lf 135255768875116) (lf 1810645) (lf 1810645)) (lf 3482023)) (node (node (lf 118209782161559) (lf 6715398554930970476572) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575925) (lf 1153059505128341552) (lf 4362575925) (lf 4362575925)) (lf 7449944167) (lf 3391829)) (node (node (lf 794653) (lf 123156980039726) (lf 794653) (lf 794653)) (node (lf 15369576645) (lf 7674728314962298044424) (lf 15369576645) (lf 15369576645)) (lf 16040911023) (lf 819738699561877528))) (node (node (node (lf 1105927) (lf 1144008871808360492) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 792718755695558664) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 127555160834096) (lf 1744981) (lf 1744981)) (lf 140753999036600)) (node (node (lf 5435924489) (lf 100065759117336) (lf 5435924489) (lf 5435924489)) (node (lf 135801968418967) (lf 1130500273559961622) (lf 135801968418967) (lf 135801968418967)) (lf 2089183) (lf 3178789)) (node (node (lf 3825410057) (lf 7896071240443822080028) (lf 3825410057) (lf 3825410057)) (node (lf 1564735) (lf 1130534361507938372) (lf 1564735) (lf 1564735)) (lf 16577781959) (lf 3490145)) (node (node (lf 88255274414894044026257412) (lf 123158187999296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 6493893502061884063756) (lf 44535120453701) (lf 44535120453701)) (lf 70926084153393) (lf 819740898585133084))) (node (node (node (lf 13355835527) (lf 954868679756505152) (lf 13355835527) (lf 13355835527)) (node (lf 131953275027628) (lf 698136016963354636) (lf 131953275027628) (lf 131953275027628)) (node (lf 12617996332616565440534) (lf 130854232637496) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 14093889002892771967038)) (node (node (lf 83418980840614172431630340) (lf 8265006119719660945432) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107974297) (lf 1130537657895387172) (lf 101717107974297) (lf 101717107974297)) (lf 1876163) (lf 3178801)) (node (node (lf 1269899) (lf 109961766567966) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 1130531063778312272) (lf 12819292319) (lf 12819292319)) (lf 1080992019110461640) (lf 3309935)) (node (node (lf 3154485291) (lf 8855220876281263800364) (lf 3154485291) (lf 3154485291)) (node (lf 114912455598217) (lf 8707800028486463782924) (lf 114912455598217) (lf 114912455598217)) (lf 141303419347153) (lf 774708756708950046)))) (node (node (node (node (lf 1204359) (lf 11544059948) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 8855301945472603127860) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027382927) (lf 91270471270436) (lf 14027382927) (lf 14027382927)) (lf 16443547829)) (node (node (lf 3020136461) (lf 1144031961552699459) (lf 3020136461) (lf 3020136461)) (node (lf 93091568025198314593337380) (lf 1130485979371716622) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056403) (lf 134153707094086) (lf 2056403) (lf 2056403)) (lf 141304358904033)) (node (node (lf 47832447000599) (lf 117658213859356) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 1130511270421233712) (lf 2056381) (lf 2056381)) (lf 6778560549) (lf 3408193)) (node (node (lf 4362330141) (lf 8265096195010743402526) (lf 4362330141) (lf 4362330141)) (node (lf 581699) (lf 1108016358136594459) (lf 581699) (lf 581699)) (lf 110621361578709332567834670) (lf 3441023))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (node (lf 91276186993368266130636814) (lf 8855446078252865290324) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101206729) (lf 114360350015526) (lf 15101206729) (lf 15101206729)) (lf 17249001717)) (node (node (lf 11745353871) (lf 8264843990133075312664) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508519) (lf 1130538755930636302) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523620447) (lf 140753863966836) (lf 8523620447) (lf 8523620447)) (lf 3293449)) (node (node (lf 118209782145159) (lf 9371729701549977747484) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074909) (lf 1130533261190987832) (lf 4094074909) (lf 4094074909)) (lf 7449927751) (lf 3408215)) (node (node (lf 6510092313) (lf 105565196386356) (lf 6510092313) (lf 6510092313)) (node (lf 15369543813) (lf 9445624753240890982408) (lf 15369543813) (lf 15369543813)) (lf 62129856946281) (lf 1008889885857701912))) (node (node (node (lf 1543626759) (lf 1008901984982138926) (lf 1543626759) (lf 1543626759)) (node (lf 4362477615) (lf 1130512367248523272) (lf 4362477615) (lf 4362477615)) (node (lf 12544308438262509879316) (lf 140749300564016) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2056427)) (node (node (lf 401417) (lf 123155503644696) (lf 401417) (lf 401417)) (node (lf 9076653869361651925142) (lf 1130531059885998102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8657838161) (lf 3309861)) (node (node (lf 101715094446217) (lf 7896161312436369653788) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523358271) (lf 13288128539) (lf 8523358271) (lf 8523358271)) (lf 1908841) (lf 3342691)) (node (node (lf 1026915284114751620) (lf 117661166649416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 6493992581253686394892) (lf 44535120453641) (lf 44535120453641)) (lf 111225898279994892218925104) (lf 900827138327379996))) (node (node (node (lf 1122313) (lf 1008911880586788928) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1130494775330652172) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 7674737355146901635140) (lf 999917328870719638) (lf 999917328870719638)) (lf 9445881521099734106302)) (node (node (lf 99516339626131) (lf 8855446045267516456984) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639129) (lf 1153059504323035172) (lf 12416639129) (lf 12416639129)) (lf 1990891) (lf 3424565)) (node (node (lf 103914386137229) (lf 131951999451166) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325151) (lf 1153059507275825232) (lf 17114325151) (lf 17114325151)) (lf 16040943787) (lf 3457393)) (node (node (lf 11611234443) (lf 8855301941074556616748) (lf 11611234443) (lf 11611234443)) (node (lf 936859236700815496) (lf 9445795892225754628108) (lf 936859236700815496) (lf 936859236700815496)) (lf 132506789224625) (lf 810737553727979550)))) (node (node (node (node (lf 1335435) (lf 13087653934) (lf 1335435) (lf 1335435)) (node (lf 6936768500368374268044) (lf 8855446060660679245876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130856783577286) (lf 108862657576996) (lf 130856783577286) (lf 130856783577286)) (lf 69826975260759)) (node (node (lf 95118293049477) (lf 1144037463741677664) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702591025317) (lf 1130494775464869902) (lf 134702591025317) (lf 134702591025317)) (node (lf 794717) (lf 127557308317776) (lf 794717) (lf 794717)) (lf 17248952513)) (node (node (lf 87421443301523) (lf 6420241642551826022428) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056383) (lf 16845766704) (lf 2056383) (lf 2056383)) (lf 15638241445) (lf 3195205)) (node (node (lf 6509813785) (lf 9372026940224896368670) (lf 6509813785) (lf 6509813785)) (node (lf 1630403) (lf 76974940848136) (lf 1630403) (lf 1630403)) (lf 132507192058031) (lf 131954482479139))) (node (node (node (lf 11074084997) (lf 16107724912) (lf 11074084997) (lf 11074084997)) (node (lf 131403519221927) (lf 2056219) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 134151559610406) (lf 1728595) (lf 1728595)) (lf 17249001657)) (node (node (lf 5435940877) (lf 6346391613663047041048) (lf 5435940877) (lf 5435940877)) (node (lf 93696104730989123407855654) (lf 1130494775867523092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8523603999) (lf 3391773)) (node (node (lf 7896026205551489900678) (lf 9371756723147742019612) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499741) (lf 1130512371275055172) (lf 499741) (lf 499741)) (lf 6912794663) (lf 3359067)) (node (node (lf 1351843) (lf 131953475846196) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 129751499767816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 70926084202601) (lf 711654507528044572))) (node (node (node (lf 4764917767) (lf 954862087988478004) (lf 4764917767) (lf 4764917767)) (node (lf 7583703085) (lf 16845438984) (lf 7583703085) (lf 7583703085)) (node (lf 1098999269653364932) (lf 107764488110136) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1711438234930479164)) (node (node (lf 1543675923) (lf 8264916047727113371672) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 1130500274499485732) (lf 35737953558581) (lf 35737953558581)) (lf 140752589668572) (lf 3260711)) (node (node (lf 828746454143238280) (lf 8855401011470265925660) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 1130533262130511942) (lf 4228243487) (lf 4228243487)) (lf 1621353597059760200) (lf 3309929)) (node (node (lf 10847144907794593103878) (lf 123159530176596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 7674638245168773726220) (lf 57729259970569) (lf 57729259970569)) (lf 132507192074449) (lf 1008913529384468508))) (node (node (node (lf 110511187370117) (lf 1080969471201927232) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308936883) (lf 891797947766325260) (lf 16308936883) (lf 16308936883)) (node (lf 778333) (lf 9445669822222513602628) (lf 778333) (lf 778333)) (lf 2105473)) (node (node (lf 117108525703317) (lf 6420178592157042720796) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526425) (lf 1130511269750145062) (lf 12953526425) (lf 12953526425)) (lf 1990819) (lf 3424567)) (node (node (lf 990895282651873420) (lf 8855211861385427648542) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8657575985) (lf 16846274670) (lf 8657575985) (lf 8657575985)) (lf 7584194605) (lf 3187075)) (node (node (lf 1417261) (lf 8855446056262632734764) (lf 1417261) (lf 1417261)) (node (lf 1044949476249731208) (lf 9445624756539425865742) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7986913395) (lf 878307491057238046))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008895937332641822) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 8265006131814288850990) (lf 59926672416781) (lf 59926672416781)) (node (lf 129757137731780) (lf 9445831925420820168724) (lf 129757137731780) (lf 129757137731780)) (lf 2007157)) (node (node (lf 109961364447366) (lf 963886874261880899) (lf 109961364447366) (lf 109961364447366)) (node (lf 31339638579221) (lf 1044920335097200652) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827037) (lf 140750642741316) (lf 1827037) (lf 1827037)) (lf 70927023611969)) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (node (lf 417835) (lf 1130533259983028262) (lf 417835) (lf 417835)) (lf 7047258181) (lf 3359035)) (node (node (lf 855771350710796430) (lf 8855247890182446678046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 869299194305118384) (lf 17181139072) (lf 869299194305118384) (lf 869299194305118384)) (lf 132507057823917) (lf 3441021))) (node (node (node (lf 1089541) (lf 12886237248) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 9371954895824997842998) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 134151425392676) (lf 1712209) (lf 1712209)) (lf 16577880247)) (node (node (lf 1171471) (lf 85772107743256) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 1130517865209397262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305045) (lf 9445831958406169002064) (lf 15101305045) (lf 15101305045)) (lf 3260675)) (node (node (lf 118208171548823) (lf 7822194192156302082076) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056347) (lf 1130534360165761072) (lf 2056347) (lf 2056347)) (lf 16443547813) (lf 3293511)) (node (node (lf 4362313753) (lf 100067235512366) (lf 4362313753) (lf 4362313753)) (node (lf 97926681115941660810297348) (lf 96766150443016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 140203773485231) (lf 10939990040))) (node (node (node (lf 11074183301) (lf 864785690951942188) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 1130484879457419272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309215443) (lf 108863462883376) (lf 16309215443) (lf 16309215443)) (lf 140753999134952)) (node (node (lf 5436219407) (lf 8264852997332330070040) (lf 5436219407) (lf 5436219407)) (node (lf 101717107859607) (lf 1071941933398343700) (lf 101717107859607) (lf 101717107859607)) (lf 1827031) (lf 3440927)) (node (node (lf 31337759301641) (lf 9371765730346996776988) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058205) (lf 1130531062973005892) (lf 12685058205) (lf 12685058205)) (lf 16577847527) (lf 3375457)) (node (node (lf 10773348927599370608674) (lf 131953610063926) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15503777927) (lf 9445795890026731372552) (lf 15503777927) (lf 15503777927)) (lf 70926084186193) (lf 878296495806578716))) (node (node (node (lf 13355786375) (lf 878307492667850806) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607919) (lf 1130537656016338952) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 114361557975096) (lf 1761367) (lf 1761367)) (lf 70927023792239)) (node (node (lf 7748434236364146507923) (lf 8855247886883911794712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445291032) (lf 16845668388) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1892581) (lf 3359023)) (node (node (lf 1286299) (lf 98966650126366) (lf 1286299) (lf 1286299)) (node (lf 12953575583) (lf 1153059506604736582) (lf 12953575583) (lf 12953575583)) (lf 16175145189) (lf 3162479)) (node (node (lf 1035927981061849222) (lf 139653010145376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 7674737324360576057356) (lf 114912455614601) (lf 114912455614601)) (lf 141303419347177) (lf 1144021518205829148)))) (node (node (node (node (lf 1335429) (lf 1144003926154002462) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 8855256909476329340980) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 129757137633420) (lf 129752439291926) (lf 129757137633420) (lf 129757137633420)) (lf 7852433461)) (node (node (lf 11476787339) (lf 1008923970718318659) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864357) (lf 1130534357749841932) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827027) (lf 127556637229126) (lf 1827027) (lf 1827027)) (lf 17249067249)) (node (node (lf 7822230220957683957892) (lf 105563585773596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548467) (lf 1130538757541249062) (lf 1548467) (lf 1548467)) (lf 7315693605) (lf 3522875)) (node (node (lf 8191210140077751713934) (lf 8265006123018195828766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231119024) (lf 1071986461069115419) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 69826572574823) (lf 3359103))) (node (node (node (lf 2483134469) (lf 13423370312) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060943) (lf 9371954901322555981888) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712329) (lf 107763280150566) (lf 1712329) (lf 1712329)) (lf 16577781943)) (node (node (lf 96217938911367) (lf 7084252369413516525592) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796951) (lf 1071941932995690510) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832803997) (lf 140753327095916) (lf 14832803997) (lf 14832803997)) (lf 3514795)) (node (node (lf 118208171532435) (lf 7084333436405832597532) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575917) (lf 1130512370469748792) (lf 4362575917) (lf 4362575917)) (lf 7986815079) (lf 3424597)) (node (node (lf 6510092317) (lf 131953073193006) (lf 6510092317) (lf 6510092317)) (node (lf 13490495621) (lf 107761266884616) (lf 13490495621) (lf 13490495621)) (lf 17114718383) (lf 864774695835664408))) (node (node (node (lf 1543577607) (lf 1144021519279570988) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622125) (lf 1130500272620437512) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 129754184122416) (lf 64327135043605) (lf 64327135043605)) (lf 140753864818872)) (node (node (lf 401421) (lf 105563317338136) (lf 401421) (lf 401421)) (node (lf 135801968320663) (lf 1130511268676403222) (lf 135801968320663) (lf 135801968320663)) (lf 1826975) (lf 3195173)) (node (node (lf 84122774184073) (lf 8265006121918684200988) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592311) (lf 1130537660042870852) (lf 4362592311) (lf 4362592311)) (lf 16577781927) (lf 3514795)) (node (node (lf 99517413499013) (lf 131954281152576) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 7674485122781442850828) (lf 57729259987013) (lf 57729259987013)) (lf 62129454063665) (lf 864780749122306076))) (node (node (node (lf 11208417415) (lf 954870336271843392) (lf 11208417415) (lf 11208417415)) (node (lf 1080969475564880044) (lf 698139315498287116) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104422856248672278) (lf 134152767569976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 14093884494345342271550)) (node (node (lf 86321931657363) (lf 8855301930079440338968) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639157) (lf 1130538757407031332) (lf 12416639157) (lf 12416639157)) (lf 1876131) (lf 3244337)) (node (node (lf 1286173) (lf 116558836432926) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 1130533262801600592) (lf 17114325175) (lf 17114325175)) (lf 7449976939) (lf 3342703)) (node (node (lf 7181017131) (lf 8264952087519248678956) (lf 7181017131) (lf 7181017131)) (node (lf 128106595131529) (lf 8781587004781436207116) (lf 128106595131529) (lf 128106595131529)) (lf 132507057660081) (lf 878296495940796446)))) (node (node (node (node (lf 1335431) (lf 13087637548) (lf 1335431) (lf 1335431)) (node (lf 103915728511117) (lf 9371810779537410097204) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730767) (lf 96768029491236) (lf 16040730767) (lf 16040730767)) (lf 16443416757)) (node (node (lf 95118293049483) (lf 1080987066810892384) (lf 95118293049483) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 738675560569667598) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728667) (lf 140750776959046) (lf 1728667) (lf 1728667)) (lf 141304358904001)) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 1130512369932877872) (lf 1564851) (lf 1564851)) (lf 15906709733) (lf 3473729)) (node (node (lf 6509813789) (lf 8265105202209998159902) (lf 6509813789) (lf 6509813789)) (node (lf 614467) (lf 1153059509825962102) (lf 614467) (lf 614467)) (lf 13503521126143666995246) (lf 3473791))) (node (node (node (lf 4630814725) (lf 16107044899) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943850287122169894) (lf 9371954912317672259668) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948553) (lf 9445669805729839185958) (lf 16174948553) (lf 16174948553)) (lf 16577896681)) (node (node (lf 783713206178758790) (lf 8855139800492854706200) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 1153006726288506894) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510338079) (lf 9445804952201567518828) (lf 6510338079) (lf 6510338079)) (lf 3277077)) (node (node (lf 7895918115861830975622) (lf 7084360458003596869660) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499765) (lf 1130534360702631992) (lf 499765) (lf 499765)) (lf 7449927719) (lf 3424599)) (node (node (lf 794689) (lf 109963242962996) (lf 794689) (lf 794689)) (node (lf 8412670170696942895236) (lf 114358336749576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 70926084202605) (lf 1080953530968047640))) (node (node (node (lf 2617368583) (lf 1008901980485607470) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446959) (lf 936833943771676680) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308434414017740820) (lf 8781713125362212110384) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8658002029)) (node (node (lf 663561) (lf 131951596797976) (lf 663561) (lf 663561)) (node (lf 9076626847213796245654) (lf 747687708499165220) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12987084341976450695248) (lf 3326245)) (node (node (lf 828746454143238280) (lf 8265096193911231774748) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228309039) (lf 13288824902) (lf 4228309039) (lf 4228309039)) (lf 13282160193960349040712) (lf 3178857)) (node (node (lf 1026919682161262724) (lf 123158724870216) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259986953) (lf 7674593209172499939340) (lf 57729259986953) (lf 57729259986953)) (lf 132507192107241) (lf 963856087936163868))) (node (node (node (lf 4899151881) (lf 1008911876090257472) (lf 4899151881) (lf 4899151881)) (node (lf 3691421747) (lf 792718755963994124) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 108864805060676) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445881521099733975230)) (node (node (lf 117108525670547) (lf 9371954879332323426328) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288703129) (lf 792724804284579878) (lf 106115288703129) (lf 106115288703129)) (lf 1925315) (lf 3522869)) (node (node (lf 846763051944411276) (lf 139648580960286) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 16846225512) (lf 1581121) (lf 1581121)) (lf 1126030764565946538) (lf 3482023)) (node (node (lf 15772000427) (lf 8265042159511796252716) (lf 15772000427) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 90169483231246) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 141303419117745) (lf 810734798842003486)))) (node (node (node (node (lf 1597579) (lf 12080930868) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488486564) (lf 8265006136212335362102) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122059750949006) (lf 9445624768634053771300) (lf 122059750949006) (lf 122059750949006)) (lf 69826975260727)) (node (node (lf 10537246853) (lf 1144046257687216240) (lf 10537246853) (lf 10537246853)) (node (lf 134702322458773) (lf 792718756098211854) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321693) (lf 134154378182736) (lf 6510321693) (lf 6510321693)) (lf 17248821441)) (node (node (lf 100615582834835) (lf 6641602571436743295004) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466539) (lf 1130531061630828592) (lf 1466539) (lf 1466539)) (lf 16443613413) (lf 3293509)) (node (node (lf 532511) (lf 95669054717996) (lf 532511) (lf 532511)) (node (lf 1728707) (lf 9445372551661757775880) (lf 1728707) (lf 1728707)) (lf 17114734831) (lf 702645109250031640))) (node (node (node (lf 13221568645) (lf 17046986878) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221903) (lf 138004682096667) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839167571) (lf 140748629475366) (lf 5839167571) (lf 5839167571)) (lf 16577798329)) (node (node (lf 3288457225) (lf 6420178589958019465240) (lf 3288457225) (lf 3288457225)) (node (lf 93696104730989123407855638) (lf 1130500273425743892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101321431) (lf 3473693)) (node (node (lf 1253401) (lf 7084369465202851627036) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 936856485035114564) (lf 12953559221) (lf 12953559221)) (lf 16040927463) (lf 3391835)) (node (node (lf 1368227) (lf 139650057355316) (lf 1368227) (lf 1368227)) (node (lf 14430052551) (lf 130851011411976) (lf 14430052551) (lf 14430052551)) (lf 62129856913457) (lf 878288799225069596))) (node (node (node (lf 4765048839) (lf 963869282075697204) (lf 4765048839) (lf 4765048839)) (node (lf 7583834161) (lf 1130531058946473992) (lf 7583834161) (lf 7583834161)) (node (lf 990909030104334484) (lf 8707746009480191049784) (lf 990909030104334484) (lf 990909030104334484)) (lf 1711438234930348092)) (node (node (lf 10134659219) (lf 7084333434206809341976) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 1130504672546062372) (lf 31339772813337) (lf 31339772813337)) (lf 1153045214564942032) (lf 3326247)) (node (node (lf 101165338640520) (lf 8855446047466539712540) (lf 101165338640520) (lf 101165338640520)) (node (lf 8523341871) (lf 1130534361642156102) (lf 8523341871) (lf 8523341871)) (lf 1621357445551800392) (lf 3195245)) (node (node (lf 10847144912192639614982) (lf 131955623329876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874249) (lf 8707655913298387664908) (lf 57729796874249) (lf 57729796874249)) (lf 132507192074417) (lf 1080953531236483100))) (node (node (node (lf 83572078723204) (lf 1144019866924638272) (lf 83572078723204) (lf 83572078723204)) (node (lf 12282388627) (lf 1130512367516958732) (lf 12282388627) (lf 12282388627)) (node (lf 761939) (lf 127556503011396) (lf 761939) (lf 761939)) (lf 8658083953)) (node (node (lf 99516071190661) (lf 7084261378811794538524) (lf 99516071190661) (lf 99516071190661)) (node (lf 499739) (lf 1130512369261789222) (lf 499739) (lf 499739)) (lf 8929278100447367282850) (lf 3522871)) (node (node (lf 8117414155484147122316) (lf 6641611579735509680158) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241712) (lf 16375513115) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 13429734148749317144620) (lf 3219847)) (node (node (lf 24741897609229) (lf 9371954890327439704108) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906513093) (lf 9445669792535699652622) (lf 15906513093) (lf 15906513093)) (lf 16577896691) (lf 954852741804097566))))) (node (node (node (node (node (lf 1106053) (lf 1008893184392585246) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 8855301942174068244526) (lf 59926403915789) (lf 59926403915789)) (node (lf 120960239304844) (lf 9445624760937472376854) (lf 120960239304844) (lf 120960239304844)) (lf 7852679253)) (node (node (lf 109961364447364) (lf 1008922871206674499) (lf 109961364447364) (lf 109961364447364)) (node (lf 64325255864371) (lf 1130531059214909452) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810643) (lf 114362497499206) (lf 1810643) (lf 1810643)) (lf 8657969249)) (node (node (lf 117110136348821) (lf 95667980976156) (lf 117110136348821) (lf 117110136348821)) (node (lf 417819) (lf 1071947981182058534) (lf 417819) (lf 417819)) (lf 7047258149) (lf 3391803)) (node (node (lf 999886538786652302) (lf 8264961087021922041886) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9445602264933595545776) (lf 17181925504) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16175177901) (lf 3473789))) (node (node (node (lf 2483101701) (lf 13087801408) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 8265042170506912530496) (lf 1433647) (lf 1433647)) (node (lf 6510223433) (lf 140748495257636) (lf 6510223433) (lf 6510223433)) (lf 17114783975)) (node (node (lf 3154370575) (lf 6346382606463792283672) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424645268) (lf 16845488142) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843421) (lf 140753058660456) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 100615582834823) (lf 8264916049926136627228) (lf 100615582834823) (lf 100615582834823)) (node (lf 9224227824150015983770) (lf 1130537658700693552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15369543845) (lf 3342663)) (node (node (lf 6509797401) (lf 105564793733166) (lf 6509797401) (lf 6509797401)) (node (lf 11953940565910645915652) (lf 9445525674049088651272) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 17114718439) (lf 13087473688))) (node (node (node (lf 13221666949) (lf 878307491996762156) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651726) (lf 738675560167014408) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 114361021104176) (lf 14430134419) (lf 14430134419)) (lf 140753999134904)) (node (node (lf 106505) (lf 8855148807692109463576) (lf 106505) (lf 106505)) (node (lf 135802102669479) (lf 1130537656821645332) (lf 135802102669479) (lf 135802102669479)) (lf 17114587351) (lf 3473695)) (node (node (lf 1677893641) (lf 7379562406379015110684) (lf 1677893641) (lf 1677893641)) (node (lf 12684992669) (lf 1130533261996294212) (lf 12684992669) (lf 12684992669)) (lf 16040911047) (lf 3408225)) (node (node (lf 10773348923200854310916) (lf 109964048269376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466154191170060422) (lf 9445804897225986129928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 70926084186161) (lf 783715955829489692))) (node (node (node (lf 10134610055) (lf 1008906378532118582) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607917) (lf 1130538755527983112) (lf 132504104607917) (lf 132504104607917)) (node (lf 65426780905495) (lf 9445669815625443835960) (lf 65426780905495) (lf 65426780905495)) (lf 14093889002893308969022)) (node (node (lf 1220629) (lf 8855256894083166552088) (lf 1220629) (lf 1220629)) (node (lf 1405158271937314840) (lf 1062939682415673380) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 1925349) (lf 3408175)) (node (node (lf 1302683) (lf 100066161770526) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 13959299099) (lf 17114341567) (lf 17114341567)) (lf 15638241481) (lf 3211631)) (node (node (lf 8486322024707295297670) (lf 139654083887216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 9445624755439914237964) (lf 128106595147913) (lf 128106595147913)) (lf 132507057856721) (lf 10940039198)))) (node (node (node (node (lf 1597573) (lf 1144001175226966046) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 9371765743541136310324) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966988999) (lf 130851950936086) (lf 14966988999) (lf 14966988999)) (lf 16443662517)) (node (node (lf 765696608578928779) (lf 1080981569252753494) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 64325255864341) (lf 1130538755796418572) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056415) (lf 129755660517446) (lf 2056415) (lf 2056415)) (lf 17249067233)) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 1153012772662198299) (lf 1548459) (lf 1548459)) (lf 7852564549) (lf 3350935)) (node (node (lf 2080612377) (lf 9371810767442782191646) (lf 2080612377) (lf 2080612377)) (node (lf 1153027620096901296) (lf 1130534364192292972) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 69826572574767) (lf 3383707))) (node (node (node (lf 4630618117) (lf 15033720928) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810471) (lf 9372026958916594040896) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843409) (lf 108862791794726) (lf 1843409) (lf 1843409)) (lf 16577650871)) (node (node (lf 10671480967) (lf 7379400274593406222360) (lf 10671480967) (lf 10671480967)) (node (lf 34638441930775) (lf 1130534357884059662) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810589) (lf 134156391448686) (lf 1810589) (lf 1810589)) (lf 3547567)) (node (node (lf 118208171532423) (lf 8264925057125391384604) (lf 118208171532423) (lf 118208171532423)) (node (lf 532541) (lf 16845832248) (lf 532541) (lf 532541)) (lf 7047274567) (lf 3539285)) (node (node (lf 532505) (lf 139649654702126) (lf 532505) (lf 532505)) (node (lf 15369674949) (lf 7674737322161552801800) (lf 15369674949) (lf 15369674949)) (lf 9372026984762366017710) (lf 954846689523949592))) (node (node (node (lf 2617319431) (lf 878307492130979886) (lf 2617319431) (lf 2617319431)) (node (lf 3288719405) (lf 882790748243132424) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262509879364) (lf 130853695766576) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2089211)) (node (node (lf 663565) (lf 109961363914776) (lf 663565) (lf 663565)) (node (lf 7010591510958326464662) (lf 1130512368188047382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 17114587295) (lf 3227941)) (node (node (lf 101715094462613) (lf 8855301932278463594524) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592303) (lf 1130538759554515012) (lf 4362592303) (lf 4362592303)) (lf 15503777959) (lf 3162467)) (node (node (lf 125906229502117) (lf 139650862661696) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 8707502790911056789516) (lf 40136939708425) (lf 40136939708425)) (lf 70926083956785) (lf 864776894858919964))) (node (node (node (lf 13355901063) (lf 963875879145463872) (lf 13355901063) (lf 13355901063)) (node (lf 131954281685166) (lf 738675560435449868) (lf 131954281685166) (lf 131954281685166)) (node (lf 135804116066455) (lf 140749837434936) (lf 135804116066455) (lf 135804116066455)) (lf 141304358887615)) (node (node (lf 99516071190675) (lf 9371810764144247308312) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719513) (lf 1153011673150554139) (lf 106115288719513) (lf 106115288719513)) (lf 1892547) (lf 3375413)) (node (node (lf 1946329101) (lf 117658348077086) (lf 1946329101) (lf 1946329101)) (node (lf 12819226783) (lf 1130534362313244752) (lf 12819226783) (lf 12819226783)) (lf 7315742795) (lf 3375473)) (node (node (lf 7181033515) (lf 8264961094718503436332) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035209) (lf 140746884644876) (lf 128107132035209) (lf 128107132035209)) (lf 141303419314385) (lf 783715955963707422)))) (node (node (node (node (lf 1597575) (lf 11678277678) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 8265096207105371308084) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966907023) (lf 9445561718239270469668) (lf 14966907023) (lf 14966907023)) (lf 1103514964915290292)) (node (node (lf 10537246859) (lf 1144037461594194016) (lf 10537246859) (lf 10537246859)) (node (lf 93091568025196665124454420) (lf 1130493675953225742) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1126021967398977690) (lf 9445795924111591833670) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 141304358772929)) (node (node (lf 47832446984199) (lf 131951865233436) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564843) (lf 1130517867491098672) (lf 1564843) (lf 1564843)) (lf 16443580645) (lf 3522881)) (node (node (lf 253977) (lf 8855446048566051340318) (lf 253977) (lf 253977)) (node (lf 680003) (lf 6493884492663606050824) (lf 680003) (lf 680003)) (lf 16175194347) (lf 3506559))) (node (node (node (lf 9463472261) (lf 16107462768) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943850287122169870) (lf 8855446079352376918102) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16175079633) (lf 129753513033766) (lf 16175079633) (lf 16175079633)) (lf 16577896633)) (node (node (lf 122893) (lf 9371648634557661675544) (lf 122893) (lf 122893)) (node (lf 65424633258023) (lf 1130485979774369812) (lf 65424633258023) (lf 65424633258023)) (lf 8523604055) (lf 3277079)) (node (node (lf 7896026205551489900690) (lf 8264952078723155656732) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094009373) (lf 1130537659237564472) (lf 4094009373) (lf 4094009373)) (lf 7986798663) (lf 3490135)) (node (node (lf 303139) (lf 116560312827956) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 8560226073697495678984) (lf 1630279) (lf 1630279)) (lf 62129856946257) (lf 1080947480969371672))) (node (node (node (lf 4764852231) (lf 1144021519413788718) (lf 4764852231) (lf 4764852231)) (node (lf 7583703087) (lf 9127026696) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262509764628) (lf 9445795912016963928112) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8657936445)) (node (node (lf 5436219401) (lf 139648178307096) (lf 5436219401) (lf 5436219401)) (node (lf 9076653869361651826838) (lf 1130494776941264932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1153045214564942032) (lf 3162407)) (node (node (lf 84122707067016) (lf 8855392004271011168284) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228309023) (lf 16845946950) (lf 4228309023) (lf 4228309023)) (lf 1621357445551800420) (lf 3211625)) (node (node (lf 1368103) (lf 131954818023496) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 8707610877302113878028) (lf 57729796874309) (lf 57729796874309)) (lf 141303419363565) (lf 1008895937198424092))) (node (node (node (lf 9740205143286557491204) (lf 1008913531800387648) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12282405043) (lf 1130500272888872972) (lf 12282405043) (lf 12282405043)) (node (lf 1108003719927611542) (lf 114362363281476) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 9445881521099197104318)) (node (node (lf 86321931657349) (lf 9372026936926361485336) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526453) (lf 1130500274633703462) (lf 12953526453) (lf 12953526453)) (lf 1925283) (lf 3359031)) (node (node (lf 990878240020267148) (lf 6420241643651337650206) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362543153) (lf 15838961772) (lf 4362543153) (lf 4362543153)) (lf 1941613) (lf 3252619)) (node (node (lf 11745452171) (lf 8265096202707324796972) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 7674638246268285353998) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8892402629997261095088) (lf 819744752982736926)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 8855301946572114755638) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130855843971214) (lf 114360215797796) (lf 130855843971214) (lf 130855843971214)) (lf 69826975031351)) (node (node (lf 11610988677) (lf 1144046255204073539) (lf 11610988677) (lf 11610988677)) (node (lf 6936804533563976614036) (lf 882790748645785614) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761941) (lf 140751448047696) (lf 761941) (lf 761941)) (lf 141303419248833)) (node (node (lf 118207768879251) (lf 6715389547731715719196) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056371) (lf 1062946279485440048) (lf 2056371) (lf 2056371)) (lf 15906676933) (lf 3342661)) (node (node (lf 794655) (lf 98967589650476) (lf 794655) (lf 794655)) (node (lf 1613893) (lf 9445408580458776805384) (lf 1613893) (lf 1613893)) (lf 140203907735727) (lf 878287699444989976))) (node (node (node (lf 10000375941) (lf 17047249022) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 698134917183275016) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430150867) (lf 101166881374256) (lf 14430150867) (lf 14430150867)) (lf 17248985321)) (node (node (lf 5435940873) (lf 6715326495137909162008) (lf 5435940873) (lf 5435940873)) (node (lf 93696104703966975552176150) (lf 1130504671472320532) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1843423) (lf 3490077)) (node (node (lf 1677910037) (lf 7379517370382741323804) (lf 1677910037) (lf 1677910037)) (node (lf 12953559213) (lf 13153894427) (lf 12953559213) (lf 12953559213)) (lf 16577798375) (lf 3440987)) (node (node (lf 1400995) (lf 105565330604086) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 134149546344456) (lf 15503794375) (lf 15503794375)) (lf 70926084186217) (lf 10940022812))) (node (node (node (lf 9597689991) (lf 1008905279020490804) (lf 9597689991) (lf 9597689991)) (node (lf 11216124835161333678124) (lf 1130533257969762312) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1098999269653364884) (lf 9002893914660080746552) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1711438234393477180)) (node (node (lf 14161191059) (lf 8264925054926368129048) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 882795697320525860) (lf 35737953558553) (lf 35737953558553)) (lf 140752589668560) (lf 3375405)) (node (node (lf 101165338624136) (lf 9371954881531346681884) (lf 101165338624136) (lf 101165338624136)) (node (lf 8523341855) (lf 1130537660177088582) (lf 8523341855) (lf 8523341855)) (lf 1621357445551784008) (lf 3244397)) (node (node (lf 100617059360903) (lf 123159664394326) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614661) (lf 9002803818478277361676) (lf 114912455614661) (lf 114912455614661)) (lf 141303419363537) (lf 1080949679992627228))) (node (node (node (lf 900803497552822404) (lf 1144021520621748288) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929043885775664726162) (lf 936833944040112140) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761883) (lf 129755526299716) (lf 761883) (lf 761883)) (lf 8658083937)) (node (node (lf 117108257235077) (lf 8264852999531353325596) (lf 117108257235077) (lf 117108257235077)) (node (lf 516147) (lf 1130517866820010022) (lf 516147) (lf 516147)) (lf 1876069) (lf 3178809)) (node (node (lf 1302559) (lf 8264925058224903012382) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 16846323828) (lf 141300197744817) (lf 141300197744817)) (lf 16175177963) (lf 3375485)) (node (node (lf 59926403964965) (lf 7084360467899201519662) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027366541) (lf 140747018862606) (lf 14027366541) (lf 14027366541)) (lf 16577880275) (lf 954849988058832926))))))
set_option maxRecDepth 524288 in
private def p18924 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xeee0dc83930dae1c840ee83bb0552119409c4b37837234bc1158b368ef71dec2ac4db780c60202685c77b0ab50b360de82cd1a1536d6266841a99b312bc66c42c7837a0b1a395c7830e550e961c883a49b6706e40ee4d9f837214c46cf4747837a1d1a6b2c1b91ac91d1e16287469b63141429585bd0ab10b1e2a682c69b5f170c2ac4417882e125a237c39b00de11bc1e34dad8956117a3bec62f1b5117762ee856a8ebb1df43ae45398566350c29c476d8dba1c3c3b647058f1e1c141844dab8562364a6d4c1bd0e8d369e31782d488c70534041446188c2121c2314da5807202026d1c62f08ed0ed61cc83b49b4312b40bb46eb8dd61b5a6cfc2b103b9367611385948a7306e429c4d9b8ada15f20c4c1891b013666095815c9b2f0f842b547518efa1d4427141e5837a07926b9c1b9009e14e629c8d72858f0b1c0f24d95872200a41d24d19829e34626c9c1b90a76077210ac373099e34fa107c215041e0c9a6c8c7251b2215526c7cd8f0ab536463a1875a9b1f35643aa4d658456076a23cc39b07c6359223bc477091a11e26a3c43f08e9333e01e80808d6f0e6466746b385721ada233c53708ce0eea16bc7430d650b5616a831505ad1da60db8d468d6f06e435b455d83720acc0ee877b0ab904d600381348d6f14c402c81dc854f1da435b42a5854e0c34152474780e21d1a6c6c125099211d26c5c0fb095a117a26ec437097e13722d6c4cb0b3a19c209dc3710b5904de09d8013026d36260dd804103a1336600c809719b11dd63c386e38eea1b8a6c3c52f0ab536160f582369b0702ac01147718af61dc26bac0dd0269139e27284e70b5d332634e84de97ef332411b41c7836e00b410381c6979b03740854bcb979635d45e680cd17ed360604580b49aff131424b4d7d99e60c9c300827e81c7059c0718496918f35f4479819f118d35f60cb81b1132d22ce242841a831313340c444e1914622ca26fc4e1090a137a6bdc7990e1b0c2438c870c91ff0af43c986fb8ef21bea459c8ff1166064446248ff832e068c47f48c19af635f40da819f118135f66bd88c5033a23aa6bdc197036206bc4c6418b86de062a0bdc16502f519be33783630b5d0e3e1c78d79836a06c40d588ac9aef130c26c4d75818202dc5ed4bcb8186033c06c8bca83e706fc0f980229ae70acc0ee4d7186c60e126b7c01509f935b629d83b987260ee26b5c39300ba0eea3bbc1bd0a9213f20f1c54900c6078a376c7770dd92cde0ed877b99961d52375c77b0dd52b1e59b828b158d35a602f841c9acf113c3c2872d8ef21cb26b2c03d0769358e27e86510bfe125a6b0c90f035627526afc95d0322265a0e5c1b71a02072a6aec34f06f9356e197865a8cb3126c32c43a387220e8a6acc77b0e41355e15989c09aab06dc0e34d5380c201fa6a8c0c701aa034c5ed4d4f80be019420e4d4d866a196a6a5c3910a0a0f5c1d14d49897e13626a3c28b0a0e00c40e44d458372016415881db1a870b9436b877b0dfd350626783730ced33461b58cd09a7f059c0c44d3d86ce19da69dc1b103561a1c45a48a3836206ac0cf88a29a7334e4516867d145534e6344868114710e3e1c788b3035223aa1c7c1a3035e25321c6c1bb0076149414d81d4810f0e3c185838c810b021c00380849a6f01840424d35997a1d1267bc26119ed34ce1b886789a63146c2b54d2f8b7a14ac2ae4d2d8a0e071a695c1bd03c5349e0de8d269a5306f42a781e29a4f0b140f24d25837a150c0f14d238c2a1922690c27705a1347e023810a8e031b343804d1d8ef61d5268dc1fb04d9343e0b28d0e9a33037409c46798c9e19e2381c7690e0507860de81e09a2b0e6468a4d17873206ec02480229a2b10b41da4d138956125a3b2c77b0ec934465578aad092d1c7636687568dab1d0c38e46cd8efa1b32353c6a70da9023e0b5808e9a1f125c189817c9a1b104c20882469a1715340f241e7837a079a684c34702f1341e08280f50045341607880ff004505e62568178831713340b380b30315340e0b28d028b5b193c26585ad0ced1d7e19f83888d6b1da435a46f58eee1d7a357c6af0de91c6e3be871a8e8f153c0f247318f1e1cc2370c7830dc11cde3c087468e6b1d3439b46a98d521cd2681c4af068205ea680c71d0e861b4a35fc4af0d7d19ce327867299ff1c6c3be875699fb15c42c447738ee6174267dc6f30ef21e123c6c1f104891dce3c6878f0edd042608483b108c51aae355877299cb0cdc6724cf9997a1dfa67bc33f070932ee17a8cba99eb02740bd4cf3837e07041934cf1814a092266ac34d19a91aee3c186ba99df33741be40e381c60622378c7830de133b61ce849699d710f42364ce9813e07341114ce78af60832672c4a319c715ec32f4ce184ee337e0f88343064d33763c0871299b70d1407c8cb6915f06bc0d488ae99b305ec0bb83450215335e11b83050579335613a82bc99a7128c32e4cd182ce048c0c44ccf8a460ed2666c6cb19971dec36b474f8f320df438bc6af0e2d1a8e351874f09c533263358cc78f2a1ba63ba86e88dcb1e3c3724cc581ba008a661c1670315330621f845e8ee3174432f87710f031e0c3c046c18f1e1b0265fc7970d931d343644cbd8f1e1e3265dc33d070932e627187550ef61d3a35fc16501420d1c0bd46ad8d5a1afa0bcc16501f605e265bc16502f1) (ReplayFast.packedGroup 6 0x3aee1018a6e91fb06d447e457f8afe160c27e4eb9837e06f41214eb7895a022c24b831302f53ad6096812f00453ace1b584c9026234fa758c36b02460612757c4c9024a061a65cc4c9024a34fa0bec09d02f931e6218842091fb06ac0cf88fc8f9b06ac3e64bb798f22edc1e78c888d2732e42ac432d81f20a92126c32d049a1a4a756c4c50786108a755c629098e19d2754c0fb1ad93a561a28e949d4f1a3431485ac8d2707ac106459f8d260dc62cf83709d4b03ec22e4e9f825205721b8c3710ced39de3c9866892d73a7c73b896a9d47183414a4ea1888e039274fc96b1caa067c4ea4e9d894e3a1a74dce89046e1b9436f4e55894e3952745c2fb1d1519b625d835f0c3e19b274cc33d05ea0e22741ce830f093a5e1af84bb0cd53a5607c81749d2714840e94e2783d6389a2ffc5ff08913a461288772997f0cf41c4466d822a19b465f81829d1f1c1436f820a9cf70bdc1c44d31899634c234fc69f1cf53a36348813a9d170d041c44e8983d609441064e8789821a3c26d4e6d895239b2742c27519f7183467d4e838e5a114a2c0c5850b0213f2740c60519a539fe1a986689cfb1a6473dc43709bd37761b08ddc9cf30cd4306865c88db1cd42364e77833a271a73ac58f0cd539ce13b82a29ce333bc32e4e6f8202117a67dc33519f61972736c4bf086e1362735ccbd0cd539a622180e49ccf0bec1c24e538952394a732c3670d220cfc731c2fb0711398621f84729cbf099c72ec69b1cb70bec0434e5982020a8a3b9c58f0ee5395e2548e558d3a394e25f84da89bb12a426e4e518f121cf426a47738ee619aa26ec69f09b9393e2618cd09c87187c13a8e429c9b0d84178838899f733ec14a4e4b863a0872724c3170439391e0838cb69c8b1cb42274e439af619b2720c61f0cd138fe13a87049c7b12f426d4e3b81d205c239ac7350f2d38e602281d09c6f12a40bd4e3586c20bbc1c44e338a3636be01d81d287cf0f9c6d74e319c120a343804cc580ce3312717c53b03b5079e03481e69c5b14c40278d771b6609d41aa8707846e1ba43834e2b8a62141c2e685588a1f11342874d438e860ac46a14b3780d22cda714c5310ab5389e38286df041938962ed856a9c4701040e94e218e0a1dfc32d4d978a32365a70ac5271c29383e0228e0e9c3f13246614e1d8a4e01241b4429d808a149414e81d49c371ccc23445738a0e380a0fcc57303f1386601480769c2f14ac2ad4e1580920ed2709ccff074538461188d7688b3011c22c4d658a6a3592707c51b1c1b0a640ea4e09851a3822705c5130745382628881c887d317cc1f4856a9c0f15042b54e0584ee0b4a380c70105c937566ea83a29c0700b41008d549c0300cc14581c89b1f0f3402d8d8e9bf700d41e68dfb039137fe24284749beb00ec0318df49bfb146c0e94dfb8d9a1d5c6c34d7f887e35fa6fccdcd0ab137de14587690e020b9a6fac5430a360da60f28d2b03aa0da40e94df38a4e07526f8c3ef1bdf17cc2b543eb807a0fac0404ded8a4e074a6f5c06102a201f26f4c03b03a1379e03283e70101379601e83ed0101378e07c8de1868a377e2578cb691671be415e42419166101a0f3c2410a92079a59bc241166d377617783849bb71b8c3834dd98eae15526ebc22d0b29375667f85549ba70d941c54dd1895e370a6e7c22704d5367e02c8d9e9b9b1d546e5cd591a6d363e29783b90a0a363a6e4c4cf1985371e282855a9b8b140c2ad450f8a1e0e920eccccb03b1370e1a08cb697eb0d940c240c381862fd26e0c27901c936fe01b80808187030c60f4dbd84fa03926ddc4af02ed078e11d81e29b73147c205445988b21ada6d7c0650ef136ae267818c95c32b8457184969b4313340c34d9380aa08a46bbc53103b533d628285588bfb19342fe864a80af015c67a47278e4e34da2afc5030abd34b6246841c99eb34dc29d82290e4d339e2618cc299ab018404047278e4e1b5e36b81da966f152469546b5899a0dcc66140058d6a00123c7c4cd19851e0e2a783c68ef315041e3455d8a6215723a9c5011b5d1d362988b368a73013c29c474b8672339a2eec53d0bb9119e1c984668e8701746d54741836e34b2084c4ab02111cfe2578cf4838b06dc0e241c9836e07220b8c16102e10e9e1c883a68e330b6c66a418382c6060a0ecc1b903b1076e0dc81da8dfb1c6437e470b8e9a1c2a39ec74d0e951c963a187248de71de437947098f061c22352c7830d491cee3c7873a8def1e3c37b44e38ea6138a241c73f09051cee39d84828e171d0424147098e7a120a184c70b06111c1e38483088d4b1c1c18440058d4a0012279c4f30b1135b60b28da09a8312a46bb4d3d80ba364a0f1c1bd03c5071e28681c68b5b193c2d64d3780ba35b267bc36319ed34c63278d3c9a4f01b46934d1d8a8634c2072c16901c907e60df81f88ce3193c33846758c9e19d233bc64f0ced05d60b2817482ef05940bb417d82ca05f20eac1bb03a9074e0dd81d28aeb194c2ba43c787360f1a13fc1c104fd11261ce844883a306ec0e8418782ce061a0c6c167031906160b3818499a70cec66942cd80da0b32237c54b08dd342e3278d4099c3046c011472180c21c3e0a88082844b054469b41dd8a6206e468581dc843f087c18782248dbb16cc2aa43bb8a5e0eec68e8d8686d30da467042c780c60b1a36bc70f0db9)) (q (ReplayFast.packedGroup 6 0x2b061b28cb8948f32dc0bd808b1a0d041e13b8107148d2a7e1af8668950712dc7204a8186de02cc0c644d78c2a117a240cdb9080d0ade5418a81092d0226253842f09ad00ae65e866b0cce120415b8704800b02240158004953b133c1b98674952b121424686151cdd2a26091836b059d29fe2ce8d0a94e3330c4b54a618686392c15046278b4e189c338477b8ef6108252cc5a309f926c6218840a8ef73604035841a85830dcc6d542bf85820bfc15f4779809e35da393c3e51b7d1b7628086dc8e4b0f9c262851908f212ac21f849687c314641f08071076a1de4248c4ab1afd100603080dd029a04e20b7c0630a9a38720b5c2910391031e3bd81da818b10b420e40579362296454f8b7702d205940b58a710792015c0b7840101462a7420181fb1512031c0de802307361c9406240c7953e05ac0b2805702de028c0fd8b7708062a7453883c902ce031c6c08a61044e12445428726818f015c0b78a9f16ee2a7453883c908062a240b58165014607ec20080c5818a2a1454a405794e20f2454f8b7700ca018c02f80c714fe2a742018057018529c653880c680af05ac0b280a303f62ddc54e8a89150a015a538ca9f14e20202542c513150929c65bb840114e12a7e003803702dd2a760b2816b0432028a02bcb3915f2015c54f472796721c9c57c44918922122c24a8ae115aa1c9e02e8726950b00d45424a8995b22c4401a8a88818b2cf40628a9e952b307c0628a94953300d42898d549517005c6b74a8996ee05940b580a303f6086456c8513150b0e8c6808d5494ff100406347278a761c9a53dc5131c0129e628283a28fb701043ed4a6f809229ba0c7c5e90a86063a3edc5210432074a0c9ca79032606843ed4a798fa2065443b48098ff61ef40d68808900b05940b387d70322201253ac5e90a2a381a538c4911a9d29be1098e9294db06044b14a6b856238c2527c51b1bdd292e2ee8422947f0f3c1dc49a582d205ac0de807100451c962488b370835078616281e086430a6422f4311939624540c989708437128c19d865e840301c469440eb859e0ac44d24005800a03aa0c7c5150ad5031e0b7818f14ea031c05b8a4b00be2a720c7c0d3019a030451f805f14d505be0c78b1906420c4418c816f037606f410d88130e4a08045278af5082a0912527c1bd14e20c6475c8a6b0452205a392c1650f7e06ec0498a6e82df293c58c8a7900761c945278a7906220c8401d821b14f600e458c816f040229b20b7c3110642293c53c803b04362c640b2816f150129ee0b2816712c20644482416f840205ba53cc16902d6008c0b387e902ca06443e04a55873610720c7c48b149e063c0de8a79080d081601c8158831f2954102818f163229840688a7a94ab063c58c80d114a929e60b4816b073200f40114a55831e2c640628a6a840b0c441908a790436063c58c820501a20edc2488a7114de29fc5428a55083529fe1e88dcd1c5529e60b581691a2e122c2034a6186420c640b58167016a1064122418f949e08140b48165063205ac0b38a610376148401d802303aa1f043f4818f03261e9c65d882694c329fc5278b1906420c4410d8c1f040229840b4816b102620540114a6182ca00e4560816f82de241252ac5150ae217542c44a4f93622962523c2ed0545290e5aa83cf168126c60698b1892ef14b42ad48419026024c3df476b8bce15aa3b0c2b3136108c62d98556840b081458c41cb83960e8a102cb77046208142458a98840b08143b08a810ed6105405c8a428ed7034452a4761819208143b080bd14d51d8606b841514fd091e3b086d5074508161188025040a1dac12382030a1a355436786f51082298401e8b489083091c28682030ada16e42be476b89160e7c2064725819a29ba123c247009200f45234247949e00ec56f4205908208c40128247040a25dc2868d550d961d941908319044e035c0648a7f151634342b685b90b2a14cc53d424786420c644208247044e05a40b58d1701ae032453f8a8b14f234342b685b914f614cc028859507721c943b54a7994f20f3c53c8a7b07b2104c53f4977819229ba420c841158a05ac0b380b912ee02d45214977819221061888321044208c44208a89040a0c44190822102ca059c57a8a6b045a246c0c88976958b122c1188a99807a1032544c20502ca122c4828a89158a011c2064a8982de2a2a420c169091605ac68b840c84630c4419082211d8608c2102c2051d762a22118c2311d7a0c44190822102d20c64245816b081a0e6401181bd048a2bd454c8841040a3b345444205840208145734a99953208b41148b06953312442458495153208ac6884af582d6059c05a42319d7a0c44190822102d20c64245816b02ce2c7c53a8b2315b2081c2068399004606f41228af5108208c405a8a9c9d7b0c44190822102d2122c0b58ebd163e29d475f8ad9040e3b142064ebf86220c841108ec29d7b0c4419082211d860c64188832104423b0476482431d7e05a4245816b1d9a3b2c75e80229d9b29c45358a6f0452080c4204ecb9d7e081418883210442204a761c16902d63b0a764c48b1d8f10542054ec58732204c0114ec383a606ec27580229d7f0c44190822102d205ac5448ebf004606ec573820110253b060b4816b037a008c75fc48b1d7b0e6420648438d9a1d5c2ab484182d205ac42188410045) (ReplayFast.packedGroup 6 0x34a446d89e31a7228b413681a9065e3bf42668cd1005608fc62b8a391bc631642c78a02847f15ec11f8de313d900ae4938941005624ba46dc9e31bf60e3c273c6bf1bf623040c58dfb1a5234e4516826d035e236c27388de99bb0cbc16d8adf19ba35726fdce891bf61afc789c2fb0edd3a267448dfa9e1f185472c4e89867e0e241b286bf1e1d37ee6fd82fb010e3a24135836307120d047874f119d123c3e48a819112e13a266fd82fb1d11390e0f58e429d13398c0434dfb9bf6234c0cb89709bf73c3c3b7c8d303462452015c58f0af607ac01586df0ede3a2406785d08d7b13246fd4155806e0552142c1610d7a0a140b84f0f99b2398e0c5826a9c430d9473141fd866207f414682831c413c3654482391d612cae04e81769407280416d8a0293f30dd469c858f18b232f45958a3918ae15ec4f6857b15be27e44fb4ef1865e197a311c623088a11c2090cd830242008a6e9c44701ca0c7c24b4d638a96358a67ec1eb06621a9266cc3411ba51b862c38cd88cc30cd4330401980120064085465b8f02196c144c6e10d4a0a241054a3999fa15c451c4a2d93e228ac69c8a2d140a09b42734e75899a059467984af0e7e038c73a40158036005405a4305860a09cc77882328cf318ac33c4f0b8d22393271fc3551c7d180e301844704fd3b5e4c6825d132d0a4e13a82929ccf3b5c2be475f86ca1d7a6edc3651ccd28e627285ae8227044c47f427d84fa0b4a51bca39150628da4f7c10f02b108f6685823d0d6915062a084fc850b0a2c1428ddb04111af619886bc847f27bc16d89f0811b08fc0464e4386aa163c25b8e428d7b1ae435e87050dc60c14141820891ff0d6430f88ff15053a8e28d81d481d303a47514cfb894603a467d4df3809237ca2d4c26506c60e1a2d2c5a50b513c26151804505413c1e00e800f01453c1601b8db69e0712ac2064e2381f2388c74a4eb79d6e272a76cced9049107de0fb8097011d3c060ff865a8a2f146c28b82a49dff1e0c2044d299a5227c412d8a2a9dfb34e43508c409df714742c44ef98eea196a77bc4c70cf13bd614f8eef03a507e62908588808300fc02082a4811b02340fc417d895e0d140be47358e6a11a2779c447092d39d62668ced1ce93bc60eb82ce9bd7119c1a28165095e378c39f8b111bd62cf2037c06f083911b625b861f150610f4089846c9c473bbc711829e8ef710c4262877a9ddf0a7c29282a284f3133413c44e78b1e3bbc2738c589ddf15ec2c78c5719fa3162364c2a1064e070c0f4820a86131b241844eed8cf629fa015c35d0dca00aa66ac36719a927e666f849113f13bae3488e989dd315a43264ee786ca330a772c4ab08091e3e1b2878e9dc70d541ae8a249dc31334668478f814a1e3a76fc36519750ab615687049dbb1a6c135445d8926122422e4cd58d2a335276dc4cf19d933ae67589ca9db336a421141218242368276bc6f50eb135fe6bf89ca9c9339241c34ed586ca0e22769c5490b5d3b464ae858f125d3b3e30a8d149d9b360c6d04ecb886217e22bac5810aea13f25d7c3cd175d3b2620c84769d8b09dc1674ec3899a3b0669f806719853afe1a18103013605d275ec77f197a2a0a0c4c1670312061252cc3bd0cef131420d46278996189c52c86768a9b048c2a68a889cd3133469f8e6919851536169854d1a5601a40c242bf8df60afa75dc3670711079603181e49d7318ac54e4cdf896e2c1a59cc36f19bd16162c28b3881430284257840a886b13242b48435077a0fe41f8803d00fa01840578d2d08e53ade46982df1385335e2678d0b153a34fc661858b0c32043c0528cd69d230cbc32e4e798b3a19e213cc31504f239d66c18cc29cdf185408082a4863b0d0c18e829e9cd3046c6c14dc986e6372266ac59d19a9392e02f806702ad390626685a11c81391e08082791c1539060598c789bdb07046f64a81824a2a02717c65303ea0c9a11ac343039e184c150402b805608d2670c12119c138ae02f80809b93360c6e44e1d839e184c1524e1184d217e2705c11b1cd1360e0578d8299ab132c33b42c399aa0562056c233060a0b0a054c0ad0151381e0e680fd0549380661a8c0b0562319a0bec10302f937f60798103004537ee75a8d3e9413094c12e8a08815302a40114def9a7e038c09c4ded84f2008a6f5c0f300450d461a8834d130d36e60208dfc869f0d3c6dc4dcd8d1a29fa6dcc34d140536ae1cc839b07e1365e00c81389aff094c4d54d779bd634fa6b7c3a90809353e66681c49a53097412c89fa9a23133c1b9867899c7127c67145a98b5213f2675c25d13c5291e2568a4699cf1a3409d4cd9868e02841104467868a119a5aac10108c12d261d48460863b0c74111462d8c0e1d42312c6250c5a13f25a0c5970b3213f259ec345196d2ce61a18263039e07c410e4b2386ba3a4258fc3ef1b6d2c660b28eb68a27144c6fd4b1180123362083c615020d2c1e1ae8e74934b12c467546dd8a561b721f0c9a507c12be6281897682d714440b54a3f80a228fa1f4c51907d12bd60278e10953f12ec54f4a8386b22a0a25fc4bf0111189e26586268e4f01943934ae7806a382a570c05d1c5d2b7e24f8e7895b315046cb450f8066143a233c4ad1c8d016e02d846695ab0d94673473f82ca1cfa562c34102f12a062668a80934b0e6c4d24783809237b2038c0710f05))) (q (q (ReplayFast.packedGroup 6 0xb8465f89c505b6145a65fc56503fe273431c86350c7a145431589e70d0232fc1468516997f146c61342e18aca07fc4e685190c6a118430c8c6105b60b844e288d50c5e18ac07d89e113ce245c25b868119a633e473f4c6d8c7218d42b281ff139a27743068c5f138a0b6c630c6390c6a18f428a851698bf18ac4f386811965317662f8c610caa317228bc51718d1319e16684a102b929ee6108c270b6a308a3bec5c7193d1dbe1e78c188e3f195464f46f59daa021c19f826a8dab1dbc6d246d39a8e36fa1c3c33d19820e1a33eced512d5195e60f8ca5051a319a2b7c77d00e1145e637865518d9129661e8655187512861028db683ff18e425f81fe874f12944eb42af867e39220ffc6390c6a18f42b3851b0aca145428c84ff03fe2efc1d382af1a023aea1d3ccb30d0e37ea157cbbf0c1a0e9c6378c2706ea00d40e486d10da61c0c36a8ae7055e0b9a1d3c67d0d0e3ae2157c13d055a021420742ad879e051464a846f182107fe31c86350c7a146c2b285150a3213fc4f183a713ba07fc659860d1d3626ea0ffc6390c6a145428c85650c7a159c4eb8bbf0742186433f89e706ce18ac31489c513c207fc3068cbf137507fe21e84b10936145428d84ff19522df46128c6d0cae128436786f5055e114c394873b055a15bc0ff857c855f039c145851713750ab639889a5055e0ab2250c43d14f6072454c845304ea07fc39487310e0a0abc4d243a793c62efc2258ebb0cfe279c6808ca9184a00d41d3871f0d4e2a640fd820309423142680c655184234046344ebb984e32cc6378d01806a382468083a6832b245c0ca89729d7327944dc8367197d3a96343802a9d370cf46608388977f320c642865518fd129603a88d4881f2eec5e18655177d0c3e252845b091a136a124c30f0616159c209840f1db2092431780708d7b0d9435e42f186c20bc41c24e8985f61a6c774411384ea044a741c4331a91396613b82eb1cb139be16d837c9af707ac6bd8b069c772b7c3068e829a4b01a46924e0b895a3a92588c16516211c5e1ab87169bfb0d0476a4ded81e2382a083c345020d05ae018816a9b5f009c60f43bb80ba0eea6d1cbad07ae2ee26cbcc9d19060f645df4a958672197252ac12b1b4509ee0808615152a295413d4d7d896612d44ba4d5d85f239ba6a8c48f0841353626284729a8f004400380a28aeb153c27e427b8686087453082a3039e09ea0fac4fd03ea15d269cc1b1119934a6389837c99d72e645d1cbad17462ee2272c4e5078d330618a830b054109ee13d8b40843b06ec10e4c8d891e106a62cc33d1ae1315e1ed8c768f4f1e9c0d98826988337f465b4b99973231f41e78c8c843b06fc10e4c2997322eb45d1c3cd17612e661ea83db18e92e5e0a588ce965715dc02b491b96562484129891a96570964127892c951706c40d588a48e6f1cdc32e4a378356067c47c4a2d836222e60cf88b889cf139c6a880cf01b22e5a504c3451bda0a8c15081bb1bf928162578404940714846d749f9836a06ac4a3499d836a06ac4864963899634441b9846f1a7d2576032803b0101255601d8e2a929b06ac49e494181fa03bc6c1492f824a11ca439c873134e093c4d040a18b0e10c4050492792d2094c4b148f3836a067c4b448df89a22302439c25904a626723ebc4b108d11e660088d968edf004c003810c8e2f12e408a81828ccf19f458346019a0a057a107c20f19b10b5667c865e805737ec01588da824f049c0ef82d484db0d0475d41e7802a09b427e40e181c20c9a09dc03702bd00ae09d802b19b233ac0f38c52869f270c4dc82db1395079e09d802b19b2278c34489ca805700ac0f342cb813603dc0ba42c986e63ae4755813881c30b2c070402b805604ec1a08ed505ee083e54e83411daa0dcc2678d3f05923b0435a8d0b02ca193c0708327011a083c0ba8eab1a3104ee09d834e89cf35445cc80cd1745079e0f3802a85571f5c0d48872827704ec0158367067e3c4c1c4427f82a234fa136ca8b003a02d20f3c23d04dd0386070827e82773c44188802b0ede3c4454e8d0b05560be4015876f1e22133c668826d0276079a1a7c9cb03522452155c373099e059c32786b519a234fc046811b0c0109b64f881a9124d079e333857b067200ac1888d0b0d6a079c052858b1a5209b4273894d125e25041a7868903d62ca46208c2905561c1a273c1a9012628742738a048ccf28ac0d4895c8c030d246be427f8c0209fa273c1eb06aa3a6a250c13b04d500ae01589e488f70ccc2508e3a805700ac16c8dfb1a72139c460831111be06741a9832f132e3b5c1be87110e2632f43c086bf1bc612bc4bc89830af62b7c32f8d4d132611ec30282f301f639fc66089870c3e2652273c18b1bf634e4015871705b2237c0d48353065e09741be87110e2632f43c0866709ce1afc1978d3905b20d4c1be87130f021c4413681671bc627e44d546678e2e0e3c4978ed119be199c26689590c3204946a3895505f22b7c49b471785b228ac0d481af06a60cbc4ae88f314060dbc65c8a090f321c5c675837c941328dc1798a2294070cbc1a982d914120df43888713197a1e042668cd1144628dc65c830b02f228cc56f82f9143500ae01588df03521afc48a48df9bf6272a015cdfb0056236e4e5819d12e11d3e25780f7165500ae0c5802a847f1d3c541402b9bf6) (ReplayFast.packedGroup 6 0x36c0d2853f0ad607fc31e86350c7210c429f856b19162dcc11a8c490bf211bc1f084191816380461a82e517fa013437f822903b1036e0d283b5095614fc2b581ff0c7a18d431c83e90bd2322c5b98ca5081611bc1f081e51c0236bc7188c1e81770f242b58bc307a610c464f402d97860f3c6424005834a14fc1e4856b0b6207fc31e86350c720014016804b0bce176c6f88c5319620ddc6298cad1966036c61380bb04060a341578387133d036e5c28b871c6637d40fd8c3d00ba08ac6b286eb04bd02ee6138203051a268453089b2809732141e58c9e805b18e46f38c94800b0f2405d81c5034a0ed40ff86350c72379c6db8de5010a38ac6188bfb19322f9c0258061027a301c15880051c6600b2002c1ff056206e431c8be7034a18d409e8c99000a0754016c16f005a38c2002c13d08960a041a181011cb2300441180db0009071605d83c9034a0ed429f856b0c7a18e41ff8403038a05bc7198ea303ca17e40428e2b04f507161e480bb080607fc31a863904aa07ec6f38db71bca02146188c99192e018409e8509051a301c0e282b10e0109561e483ff034a0ed431a8de7010a38ac3698d2d1b1505be5798af10e4a307205dc3c90176069420183ff076e07fc31a8639196632b4284816f184e0a3412a820318a61774715841e84ab36dc6f28c3d00c230440e28ccd0e8505be5c28b8702de3a8c0f28c3d0502314c6f280851c5614ec030813d17fe30441148d4481770f2429f863917de38ac5ff80b90176314c1f48c9e846b0a040ea865683ff18f431c8c6e83cb08443c141e3842236e20d9c53b1ad5069612482e103fe146428a85650a36159c27f863d0c6a18e415681e3034a0cb436887030366079465685cf189907962e285c918a506ce1bc81b30822079462985b9196107962da85c7189d06ce3be8c46834b14fc12481e307ce18bc0f2856708de069417081ff0aca146c31e8635010a09bc1388de7027a06cc012842918ca307c64e8c0914d630ca0f1c1e30c7218d428a823483c718e429f86350c7a13fc2b3851b0aca145428c81ff05c20924156830f0d961b44665870304aa0b9c01a81e318d232a4042826f027a089c7188ae10552079461b41e38c7214fc31a863d09fe159c28d85150a3207fc17082490aca0ab418786cb19961b443818255074231bc2da8c6b04de078c1138ae118550e8631c853f0c6a18f427f85670a36145428c81ff05c209242b282ad061e1b2c66586d10e06095413783a1044e32cc57085b51876078c65743a18c72146c2b2851503fe0b84124853f0c6a18f427f85670a320ab418786cb19961b44381825505ce00d4042826f027a089c7188ae105520e82173ca7b03c609bc609822715c109561bc82e7094a09541d344a598de171c61f42e79966171c628425584aa19546294255851a00d42e38085027a38c417382a904aa07945708c3c86f330846568c6919523134146837905ce04f4042430f8c7218d431e84ff0a36159428a851903fe0b84156830f065b0cb46108c69195200d4704432d865a0e9e60a85c7184d0cb601a8a99040630fc7048c50861f18e431a863d09fe146c2b285150a3207fc17082ad04e207ec54c8c271842195461242ad98b6321460c8c7f190616d42e385c5051a32046218c77082231d41378271055a07ec6a742498a32145431a863904922efa156c22704762b8461642498c7218f42b385150a320b840d282490a3618d418782ad1b2e1c7c1ec85c517850c3e6108bbb1952009c1e78c8f08de30340a28e3105520ac46d48c36855b18e428a8635081e18e431e85670a2a146417081a50492146c31a83cf055a08d611a8c94855b00a41e7846f082229ec18785b5055a32cc71882a911a90c3e6078caf028a38c415482b11b5230e2124cc6918b631bc5d485b50b8a0f3c6358c650822318a11acc8f0caa324a0d9c1f10a2a146c39384110492088a0d2c2e103fe146428a851b0ace18f431a853f0c7206944da81b30c7218d431e85670a36145428c81ff05c2271c34489c105b631746388c170af62a120d9c5670c5627642b3862f0366274a0e5c58d0d4506ce31c853f0c6a18f42b3851b0a2a14640ff82e1034a271c30c81cb136a1a2425b8e7f0f221e0456f89d1061e12ac4ea845b0366123466888ce8397159c4b541a5938e0a0427f8689046a072c19688cf138209dc1508345034a243a196c2df119d072e62e8c71182e15ec01a81ca846b0a9466084ed09d613a4077832d01fa08d4154896b1972372431842358d1212fc1d38cad0af606b4491893f04ee08d21d3ca2104ee32b411a857b13e90b862b2856713ae18e431a85150a320b845df43a183ca1292170cc6d0742318431a851b0c72159c2b2851503fe2734170840f079e0e9c09e8517138a235434584bf13c5235664a846f1b5230441588c3c8a2f0aa43158c5f13ce38c43408c2685c315940ff89cd18c218f431a851b05c2330415285670072319c46a85171389319e2b281ff139a18d431e851b05c20a94196814d122e319c0d689e298cf18f431a851b1982159c274853f0c72129c7438e3d18ce3b143184c6d8a3615941708c6d1aba2772636c6390c6a18f428d856503fe31844e684ff11aa271431589e70d023aea46ac2df11a9145e041806100c63b12170c565137631b431a86390c7a159428a81ff139a)) (q (ReplayFast.packedGroup 6 0x293205bc3b700a2090c05b81e2808b011470641e38c3201843278b870cca16ec51883f70c8a0e3432540b7848618642c58051076e02dc2a8853700c2123c2498b4308e2141416b81e316f216cc2aa87570eaa1c6c6ac805b15a201b41628d191586143c3208b7e83c71414030848f0912124c0f142d784862d0c282853700c2123c244849305ae1f6c15b802f1c26371a16bc61900a21924030824316f21b743ab871b16861414019c29d158600cc1d1424380a22dd205bc5370c3201441db839300c2123c2498b75168611c428280b70a4214945bc8b7f0b6615b42fd85550eae1d543a88d590372016c58086491a4e2b4205bc50500c2194c328848f0912193c24981bb09fa02dc5bc81e38fb6084c15b8b1b005e16f46ea40b78b6615b43cd88a11122186c349405180a2078c28d86530ca206ec2b4856309fa003c7518b1b016e0bdc189831b070a02de41d825d104d014602881e30a3608a403083230636193c05b8d1d031b0914075c9d913ae163c4d440b78a3601843298651037620b42b084fc80a302dc28d8229169600a4028806101a62c941098a4f171e14a428583b90e461c6c1d140b794b6146c1db848f07de08a44aa842280c303ac05b827b0a7e150c6f9828107923854030818d1c1e2e0c52d814b965e2c040a58538845314f471241e383a2122410981e30819074624484070fb610120e7cb5714b60f4c5b4418d8912124c26b40eb81d6018416b832d16b103ae16b806114b60f545ab40b780c20b5c188406185ae00ec0758ea31be601841708b5880c303ac6f9803b1d460c6c1da805f091e01840c68063016e07440e78acc83a30f345ba40b785ae03ac6f9803b1d4607441da805f042208a41e68aa9016e2a1a114c2e1168903ae1e480eb0109073e18d832304862bec5508b13045229b2075c3b500be123c00b82d70ca619440dd80eb039e2d6428d83e109f9073e1da806105ae2b3c0318afd00be2a8c09e8281091e0c6c18f821f039e063416c82b1059e259c0538d4481d70ed409e828100c2018c07581cf1602350c56841cf85ae0f24244849305c22cbc70a838d064103ae0758b75076a017c16b83c9091e146c52540eb876a017c247806100c60b5c0e780eb07c314f421140eb86360c8c121848f031a2aa458e8b0315a608a407582f50302249a075cad316060c6c18f80eb1661073e18d8323076a017c0318243002e194c32881bb09fa146c0e78b1d197621ca1dac03b079202021d3cb5716ea0f440ff42d787920b5c1f44387845626b21bcc3a1074d07962448a6f03ca102a16bc3e708060f7416b81bb16861e0c293827b03f608642948547070e2dec13d852906f2155c11885bd076a29bc5bc4379809e1e0c0fd87570eaa1d746658af506f215b42d9857c86f30edc1f08b6d14de0de21f0c3fd07c10e1e1c38b090ada16cc733823085af100c1e48b431be6385430a82d688070f9c1ed83c907d3257452d43e796ea0e860dd851b07410f862098aaa8433194c328839b0ae907e632981f9043229041ebc02f14f10ed659083fd162d0e961e6850e86f32c5c6c98d6516de2d4420c8aa485af14042818b9107fa2dc2085c531009e2c4c0148505074a2c9c2ad85050eae1d6c38d82d71b2a143c1bc844b157a04f40228299021603740a08aca874b1414328829b0a4a185c22583a519fe38a21d3cb1d074e2a1c1ff80d716d50e9e0648b1c8743194c328839b0a81084e2f68212864b194c192848f09122d3c59d839b1ac50e1e57f8afb07fa2c12109c653042607e21bcc3db1c3108c62808230865b2dd41ea8a5a8623296c5ab83cf16850c3e5a183d716d10b9e47e831085c32d5c1e68b42855f34dc5b042ad829a2f3213dc6530ca206ec1cc852709f908d61cd86530ca206ec11a84fd0a52151c6e38d2f169509565c78db1168d08d62908525046a14c45828b0b0b86157a11ac7531b8a2e4210fc52f0a622bf20ffcb7907fa2da20eccb011636364c55340c780ba031a0e2c69b05ee16a20d2c34102e905be14c8d88818f14c4063415b867e099c1c541499a7e25aa06dc3731dd502ee26183651a7d014e47988da8097018401c8462805b00b464a40058c7207fc002804b008e00f431a863d00920a940218007034a14fc1e4856b00a60fa42f3821f184e02ec5e48bc5174e0a34101899e8177314c0648bee80a7014c1e480bb076e11bc1e3815b0c5e235446540bb978632541e98c9e80a72f0c0a48c02809700140ff863d0c6a18e4029816f007200ec05d83e70c5e0a94230804b190a0f246598c03184e2354146844d141502ee0258c9480a700140298037034a14fc1e4856b0be6179c01d821f0c6a18f401c82a503fe18e46138c5301760a2c1468c048177267c1018cac80a7069429f83c90ad617cc2f38639005a014a002c1a50a7e0f242b58639000a036c0b785e7034a14fc1e4856b0c72001406d816f0be602ec029c053192a104c5ff80bd18a5014e0d2853f0ad6176c2f985b10c722ecc5e28ba7178e11bc209856d173e2e7402981c50ade2e820e2c22d0a6a076c3b68dd682df2f0c64283d9193d036e31c853f0c6a06940ff800501760f242b583b509562f0c6598b87192a0f842378c3d18220514158816f01b6109420581c503ca309c0138e30838b314c2fc8419017a2ffa0b7c3fd0806327c0658bee81b7) (q (ReplayFast.packedGroup 6 0x11e414c803a80bb1364350403b884a00bc293807308f23234212802f03ca149c0398479010600ec13d8df30f060184247864f092615142388b5716f22c6c5808b830b0e173402e89e10aba279c30f8b2f05da2712041c073005e020c1f68b74810701cc0b7802f1be6012470a80cb084a123c068810101050346189831f0c2a0a8a065c02f1c2a01cc064c52709260e3406440839ad2020a039c425005e0794039802f0076297c3ed8a6f1482034452640738076035c0658b210fb629da01dc425005e09ec294852700c2123c0dd857700e60634085803b14ba170428081f914a6106c2a48df9149107e65268323063608642a38a490bee298c1228386807700bc3c1857706460c4c0c68221084a00ec0b7802f04f637cc0248399091e0c7c24981bb083a16ac02f808b016a01f468b894119c2039201dc03b02df00bc1f1895c821700bc212827b07420a7205cc545191901ce2bb8425005e01cc0f28425005e09ec05c83a10a8e17da05cc02f084a09ec14e802f084a149c1cc865103762d042fb407380e61094017827b017206341bc81f902de0fe408541f98b9216dc58e853d1649074629e8b7a831b00bc21281e482df14f401d40b98b8202e4085c06113ad03260228dac8173154c0398425005e09ec1df83f880b717042db8b8a80771094646402f805e10940e8403384723542017c03b16d200bc01980b916b2032402d8b5f0caa190c5b240c9806610b428d80610ca619440dd829b165a0c6c18f853f0a862d841568afc81730f9c01dc03316ae00ec5b4841116f500ee01d8b1b16d200ec08580c9017214ac01785b314b605bc38d818d005e1404019806103762cbc2ac8755199607e45a6852504320c946b98afa83f301840148a78831b2da401785b30a5605bc2b685010c0a124c244845b0caa2e1c2fa883905ad05be29585b30a0201846ec410b819202e4295802f0b6615b4280806103f21d5c3aa871b19961d94085805b042206345288a650486143c520816f148908466ce8200831b016c38d802f0a0201840c68af515f62c2c121850f14e62aec0b7c21102dd0636017805b046a06340dc821280b7194402d423588262ac2109c52b0b6615b4109863b0caa2e1a109c6050a02154c10985fb0ea220e42fa86448427104c559410b80c229341dc810b15ed07e601785010641032605c802f00662cec52980290a5616cc03080c919e902e6019823516ad00ee5b4803b046a2da401d824b0a5600bc2d9850100c20c8c18d80b914a215643aa8ccb03f20ed457d41f984561de205cc0611b621d543b28b69007614ac01785b30ada02e42ca80bd844e08ac1008a48817301845b4802f0b6636c401d80bd0eaa1d94295856d017106362098a9a8173092c191831b0b2a104c686822b04022a6a01dc03316ad00be01981f916762d6c3ed8a7d005e00ec5ac8213162a02e45ae80611b6203263ab871b14f102e63ed8a7d005e00ec5ac850504262c540308a790e361d5c05c8aa3166e38a457e403b84262c543ed8a7d0a42179c01d80c914a500ee03083230636193c01d83ef163e08a40c68b5c83f30e840fc8b890fb6084c5438b1d019208d452e41f9882207e41098b78846b0f944ae41f9846a07e41d28b21074633fc12a43a5874a2e3c3ed8a03151a032453143a580c236c43ab871b16f209560308e93004a29e211ac06106460c6c0dd8b4716962c4c290821915f60914115874d1352013c1f28a5083f301840dd81f907460954290821904690e8e28280611c2e2c920fcc0610eae1c6c0fc8b210fb60f5c53b41f98eaa332c0dd81f9171e148410c8b091b26104c55741f98eae1c6c28280610b7a0e944eb83e516f207e401483a2874b0e6c32881bb074a152c2c08b78874b16f43ac86ed0eaa332c0fd83230636193c1dc8245074a2c34655822b0bd626bc12f868117290ee6191831b076b343410043a586460c4c18d8245074a17ac1108b050e4e08ac3bc8a5e874b0184580864f04561de44d789a90cca0f9453442cd8eae38a214ec53d191900ce01981d0853720b427e42998eee3232121c02f074506ce2b48daa80b7149414e829b08ba185a019c06100b60a64019824316862cbc5c185030a5e37143ab87550e36332c6ac83a5076a2b0c52d81b316020b346c78ad085af20d431689dc836701746cf81dd03662b441548465080101462f1823a806701445ba80330a0a2d0a019c2d70eae1c6c01943b58a5e28fa019c061168600cc5bf42d780c2361a14cc05b00a22dd45c1852f0c6e2dfc5a18b750a0a018431d8b8705322b0c287871b0eae15542df85cb16f2084c58d4299808a148432a8b78816f274430689b480b701441db80b70b620b5c02d8b7505320fda190c0610aa90b16247831b0291016e05b85b10a6e01440308b75168614141628ad11b22016a162cb43016e16c40288b7505ae018424783b70c32124c23885370c9e33d44ec89d30eaa187c6658d3d13820b1458042d7816e14dc30c8051076e0e4c030848f09262d0c5ba84710a0a10e45ba85b10aaa1d5c30c864f105227644e9861b0c961d442f585df16f215b45bd40b7885a02dc247831b00c229c420a8b7a855b0b446ab429980762d0c282853700c21224249838d08b62dfc2aa87570eaa1c6c6ac83a500b62b0c5688299055908ee329864f04763b4a0f1ca5f0426) (ReplayFast.packedGroup 6 0x20cc0da800f002e01f2007c243005200841cc839d007621fc08588331c1612cc0f1800f10da064c24c887109aa1d1465e8240801f003c1cd84251b69090e01487d1035601f2120ca831dc22192010c02100f908b612e85d2804300a43d340178042005a114c25706ba1dca014c10b106608a435f802880e70d8403941b385d234820adc4b3160d032e1b2815a80e70ba47024029845a01cc0858833004220cc06580290365032e01080ca845b10c4039422983561f02108c35d1af502e6728804480e708b40078399073601cc783824080e7084405c84eb09f20e641ce84af1c16336c03940b9821620cc007839b1b6a02e2108c0290421084e1a08ddc8423003c1cd8db512d506ce212842d1092220c44084b30af62c8c4b5818b10a1020e0178ae4801f003c03ec10b106501ce30b8e88803b394456f40178cfe20fa007c2110862084400e81b3001e19fc126400f842200740d982470cf601cc1cc8213140a176472d80170736003c1cc807d01060fd441641b380e608442d8839b073206cc10984af0452281420385d718f6322c65082430a5e08f43ed8c1e836706ac0d9423d8a0a00d46ea41b3842201cc1cd8399045206cc2eb85d504860fc43e94229886208420d9c21107321024783822903621e7c0da823d0fa101ce1cc842500e628140d9424d83561f920d9c4250422109c0d581b30fa508f6133833f1bb501ce26980730422161c2bb801d047a09343c887810936197c19c819f0fd9093625982110b163a5c335835d0b421fc211ac2d51d2d01ce0d582110bb2175c2c38577003a01cc66c8235048f19fc345887e846b08442bb8587035601cc2eb85d919b2091c24d82350cbd091e2128399042215dc2c381ab00e612bc20380910bae176466c801d0efe1e1c65e86e3048e213443f824d1c82215a123c2110b1612cc335835306ba16844274235865e0ce44234073842200742c587e50f8a12cc33f849b0672168432f87c90efe0d74735403b80e600ea116c4f509d60e6411a822c84870e6c1cc8c7b19160f34650423d833e2042108c4ef09ea08442d7810b1066062c0cf87e883c706d40f142358b122812116c4f509d60e647838589081108a60d5819f0f7908861a083848423042c01dc8330043008400b803b0442133c1b982290d220842114c03b0f4d088601d80b9833e06c43d1403b817206d401d816f03c7067c3fd40b983c6088434880b88443078c00e8221017306d405c422185f6021c11e86f482df0d9c110403b8cc6134401d869105f6067c0d5816e81070e6c1cc8083176e0f341ea8baa84431a44745401d8d1a0072041c39b073231cc0418c8884270e642ed85d514090076265801c84230b2469f40b58d163a4200ec3710736005c00e859d084629fc05a41e382ce078a0fcc36b024638120f2c61516a9078e3278eda83ab29fc015419387360e740c941d386e632e20e8c32f1ce1071619a8cef15bd064e264892e831b0d9473d416f8f7a09b440841459a6a135205cc10b10ee12bc05c410b894e10bc6a440eb882a137a039c165095201ca068c6170c990226261808881930d9470f40b983561f42026c2f518b100b62428cb6805300a41e48017001e0202014c3c909de13ac1cd8399019202e40688b990ad608a43b585b10bde17cc01680eb028a042c013883300520f3c63f8c810a1a080c299856d009a355436586cf0eca1bb42c9868504bd00a61cd8c8f040600a440a414581720e641cd80d117320f2427584ef0ad617cc07585ef005a08a452180c90622005c00781d503a60da41a1816f079e30bc0a28c9082df0e646168c81028b08ac419881b0d160714413410b81a20e6c1cc876f183503ae068839b0732035e62183cf1889034605c80d101d617bc06b40eb81a202e4064810b028a03ac44d414587360e6401680d10172035c2f385db081e2ef431a86651781042e1cd8399005a19fc41f810b06ce034405c80d70bce176c20786350ce5042e1cd8399005a19fc34580d1017221fc075c0d70bce103c31a85ac81af0e6c1cc8ba281a30e641cd8c2917720f2427584ef0ad5032e343867f1141032621780b987360e6405c8bad17620f2c5da40b987360e6405c83d307b231d205cc39b073231dc1e78c8681070f6c5d74077867a0712039c64f098233b2014c39b073216c40fd80290a1a01cc6cd8c8119220f3c5424073804e07ec3b186a71aa900a61cd83991846306460d856d0052142c1e782470af901866da81e6809b089c116822b17f234946164049809a009c0a28076808b0ce42bd849b0cbd00ee0c98808805f00ec5b4802f1be6011429380491d9d011601780610a4e0114244849308be012468a4061805e018402485271a29018601783a9005e37cc189831f0546040413d878300c20c8c1fe83ff0442020c5ba80c91a4600bc3c183fd06460c4c1ff8221010a092c0308b9700e617d4017827b0a8a1e0c1fe832306260ffc110824b00c2078c05c8a6281932dd45998d230c9a15142fa8b35017316cc4eb4083805e37cc189831f054604043c183fd06460ffc110827b00c217cc597831f063614fc2a182d10c9e07444e088cf01d60b7c13089c680e729a40f1865514c900ee017827b0076152c21280b8807701cc01d80830aa600bc6918df280e700ec03980c9005d00ee0398425005e149c1cc86530ca2))))) (q (q (q (ReplayFast.packedGroup 6 0xbc18f83130c0a0a841ea8ae516ae009c0278e0900fa1b2c2378ccb1b3e2b42019c001005e2e1c5978ae51602019c01d8034804b06a4487400380062e1c01285f500020084189848f0912136401982c5009632dc6b04033861e00f4019804b08b20204017806500be01540614033807a0b0c0424025800200bc0108b8700060094025831b06260e142d8806900662cbc1bb8adb15ee2af4283853110861da2019c02f063e0c4c14f831b137e26cc1688633006501a61898489196e00bc18f8001053e0c6c1c28b870c9e01a44e789b3121a00cc19a84a30c0a197434c877f139632f447e81a71506233465c89c880d30aa41898489196e00bc18f829f06360e1459782db12121a640d6834e804b0c6c1898385091e0c7c1678d3f004a2cbc58082b115a100964df819d12cd000e0108001170e01a4041800300962cbc5808ac30ed20a2c3688703004a0acc01ac6331705009659782e5035e0b8a001c0830ca6123c18d831f059e2cbc5808ad10562367c36c871b0d9a1da45618459168600d454c81fb1df62de46a58b691a7e25ac00182e103020092034c02f15ca00040108b8700d2154c3278b2f009e19242378b570a262d0c01e8d53027a05345618df706ea042c350406980020084034831b091e052403f841106360c7c167802f06260a843278b2f16022b440278b7b0a62050c1588d45141e163c506407f80ca333c187406980020156597804f16022d5c56881431a8500860008b8716ea18fc02a8020809f013c597405d946e26e2010cb75170e01742f880210c72000431f8069063e00bc18982a100fb0c7c18d82d1165e2c043b08b8280d312242a18f05031e15ac28c840c8043296c5ba805d170e00042f8863f004210940418067039e0f6456c8b4280cf00bc18f831300630a84597807d16fd00860178ae50be218fc01080310a3215ac2a18b2f16fe2e0c146814a806300bc18f83130c7e0a8432984890926116c033851514ea00c418881fb016e2a145a64067892617c431f848908b600bc18f831305422cbc5b48b7f004e06dc327828d0a22382405b89bd103e26ec4db86cb0622181c2088b7916f615e40e5405d96ea00045c3802f06260c7c02e863f054101765c3800116ea01740338b1b06ee2cba033c31b06260e144d9405d8c7e01560178b2f15ca013e1468b7e806700bc0198add15d60a3c55c4033958e0a341488abe806317942c440038af62622000c2550002034c001800100662e1c0278411005e190431d824700aa1c9c0338031151e2c341218aec806310440338247005e14b42ab875700ba1b340188ad680cf16f45bd405d848e1d5c3aa86cd1996364c01780591c06104c54b4059891e122424982b680ab091c1258323063609145248a6714c629940dc85310b7a02f42fd8557103226b43ab87510bd615b452f404f8002000c0198b87009e19041238a5b05c2087c212802f07fa01545718b5b0b86155c3ab86cd0ae60ffc53e405585c200f410f824b005e123c244849315ca2c0402a85c30aae1d5c3aa86cd199615cc57081d9056e089c02f807e80ab07fc170404f8002000c5c386410c76091c11d87551ab2013c1578b0c809f296c017823b0eae1d543668ccb009e2b8c57e85731b261acc53e8aa3159e00dc02f870e809f372c58040318ae629ca001c0010066000c0698a5a8003000458d4003844a00c40428069000500c603183ea8007123c18d8151029100065c380330106013c1c185f50c8218ec02e853100ce000c0008a5a800714c41ea83db16ae2d0c2088b7b00062bd4012c413154d000e665875504620ff45bc4001810a04f40a8815304de09c411381fb00aa1b6436d86cd054e35540008025000600c47158ac9156e2a440c082b90231015657081db00b2015456784131525019e298848f0636156c3ab87550d9a332c05f8a710292019c1128a6502d6291406e814f0776104c52940bf804e1de43a082271a3501765c380330c76064c02e848f09262c0405f832d026a2d5a05fc063010a05441f5806984820b8202ecb01091e0c6c538814900d208e40f04033970e0954019804f8c82091a019cb87006618ec5c1403384aa00cc126825f01aa0b3405f804f04aa00cc12f80d50a6206e4366805d0ea102fe126882a809f0934027864f0c3a276202ecb8703c600cc02e824d04aa097c06a864f13b214c4017855b0eaa332c3bc859103de2dbc5748a3d004e07243a080bf0491035606a8afe809f097c12a824d170e078c019805d005e09b45748b090a0e013c0ee426d84be09541268b87005e09fc027827b04da18ec576427f80662bfc06a825e84f714ac017804f1b66332c3aa8af904da1904575426d8a0e077212fca5b049a123c18d8225029109560c98b74849b064c5ba8b8703c62c6c1c1848f06360804187824d007a1c8469f8052849b123c24484d880bb017458d4249867238b202ec48f0912193c1c185e100b9091e01785070a062baa11dce290ab614b4586420194b60f745b4403383c62e1c0198b1b0bc208ea019c1e3163632340198200848715cc29888428483123c24982c708ea01c203fc48f063601fa0f1c0d916d101fe03f827f1b01064e3218b86826b01c43a3847481bf148c10c407d851a26d201dc31b063e1864156402981be038c1858cb6804314fc124856a802f002c09a400f8216) (ReplayFast.packedGroup 6 0x7f60b281b916ed079e0bf8207040213dc27884ed09f6079c0fe80a7033e084410c8697156a06f210cc4f709e216bc0538191043233cc0b280eb155908662448e830001084605384fb09da13dc0bf84f103ce20140de8cf30b5e225c2c78aae83fb07f40cf885283fb07f427b84f10d2e16bc0c887c702ca33cc2478001086610820fec19f03f9081e1bf8365021600ac101c19f0fcd080633d81ff8d0e07f6085802a805b00b469f41398882344a002c647000a1932003c00b000e04e20fac0e702e1009e255802681c7133c0714119895e04620c6c33d031907ce0b38b3882270b74089415b8d06056a0bdc4c902f506ce1b081b2830306044a141f1805e2ba2022c687008907be1aa8cd683cb0cc414441e3840e07f20f0c337050907767608dee83b70bfc18240ad86aa02b20ecc3311c85030e1a280c2817b01a405e40e9867603a20e0c2f91e1d01660e08058839f10fc0b541cb86ce1a4475541c783e21b820dfcd5d0f0607920dec1bf0382193c1b383268377072c00a41b7855606d43e641a7896608a2086cd49024a3abc209847681d71f1c3ee858f0fc1036633f8a82819b3b2468840c78d1e342c07586b4816b13042cf4087893602d2030c4b30cd5005600a82f7018e021a00ac813002a0d9c41e801506c6205c066801506ca1f9c030881c819b00541b0882080c301840b18335002a0d2c13a81eb0e1a1e2c02b80c1893619fc54a40618182031c02b849b002a0d8c1b0836706ca0d2c0de81bb0fd61fcc40687f70fde0ce430684b30cfe09d40f587fd00c203343bf865f0aee0364335879119fa2bbc1018b2881b3162c76540cd997a1c143358b2904562c3a030c7ef101a1fac27b84f109da16242d7880b00c2163c2bd8b8c818f00541b1836706ca13dc27884ed0d3619bc2c480c10fd6202c40687ef04a2071a060c19f00ad018613a833906960c6c18c8cfd04221e445418491111d015e085882e804f10e46b74015802a0bec085882f03621e9200ac01506260e1200fc1ab036d005600a80270682396c085801f105d009e1c58015802a204c2bd869b106d007e3df81a70f49005602b8cf30682003400d80a30216005400f884117b9007e6798341001a006c05184f709da1624420843103762f4c6798341067a13dc27884ed037a00340df801f09f62f2c2738bdb01820914030802717b2101c255810d0c2e2f445ef844d0522216a060c5d717c2134c417401580ae33cc1a0810b001a006c05184f709da033406c80c10b1216c42188bcb09ce073c2eb85d5010e2fa400a8227018e0f2471540c7837a2f5429881bb183e141c27884ed047a031c5f1802717c900560068015099a35da0e7c0d9037a03345ea81bf048a073c5f640c1818203640668beb179e10540de80cd17ae06fc1228bf1039f08ac42981ab0f8d072e0df81c1067e08745958326839310cc66441c78b1e15ec62a41b9836e06442bd87ea836f15ec3e140c5898a0ef40624151893e1c220a6c68f098218a40a68e8709be121c0a84181836e288c0c081b5143d06de0c08a1f01be06744c441ad88a2039c59e4181835a060434e8a22830306040cf8988835b06044c4819f1ca6288a0c0c8690176060451140bb868212a471b80bb196d064e266818f99863b04027418186ca0d0443481b111ce1cfc031417b888e04b423a40bb8176052456a416b877a35320a9c2f902b105462088470829b131c338414b8b4e168c018407980f601e40114149811600fc007414399860c2c0bd41358d161a1c4e641218ae2151c01840e38c9e0dcc0714119875a027420340df885e350206ac43d096211aa007c00f1989034e00786bc8187003c62040bf801e282205ec00f03e902de00789408153003c3004085801e0482041c00f19c101fe0078ecc80fb003c2d24071801e37aa034c00f1681019e007862680c7003c7344059801e09e202ac00f1b05014600780a8809f003c523404b801e1892024c00f1d6900f60078d048077003c2bf4035801e341a019c00f03e500c600784fc8047003c011402780ca0f8c1e3849108f1008645788e90346251a001c49f1c7500060198027004200040178313063e2b94597850700062d5c6c387570d9a1da456184590061000e0178ae5000200cc0138003037a0c4c18f82190a4600c2019c02700060084000802f15ca2cbc5a1803b006a1ac43ab803d08de2b440248032807b00bc572850712ee2e0a01ac02f006a2b9201dc02f15ca141c5ab8d870eae00d638d8ae6804f000c0108001004e0b845a183db006700d452d4027800200840018b2f0066140c0de803b0432147c5bc8035005e2b941008a5b0822009c5bd8e090a561c74118403b8aa62d5c29783d1074e2da401d86cd0eae155c11885c316f6014458d403b96ae154c196802f007a2b92019c033165d00d60388da9010a04ac25040338066296c0de802f15ca2dfc01a830f05c2153c10c84110a3a2dec5bc852b0b6615b401d87670d9a00f60e38f0500b100ee0318595044e34aa01ac00f005e2b9428381bd0aa6194c328852308b208643bb84fd15860e9c5bd85290ed216cc4214033837a0f541ed8b7f16ae037c5a1400380420004001803304022c04597803514b600bc1918313091e122418f849307b62b945bf8b4308b20ff41ff829f15862de411182b70516081c4cf403594b6)) (q (ReplayFast.packedGroup 6 0x6143e7810b0fb219fc34387e319aa1f7a0c7c0650216067c3ec414b80ca052c08587d9096206ea0c2c065029f042c0da87d882970194085849b0fb1038e25b83970726187c39a8a82817f042c44380bf10bd01960018065033e038c5628065028206d43fc414181f605e43a7814081c70194071814b0ffe1d3c0da814710d5052e03280e31bc61d3c0da814b0962041c05f860d09a62df41c88393029e2d9c5a983df167d053e1c886b7167d052e42c87f5028f0d9402b40e3833e019608580e300ca201c0b18147110e02fc6f1885e828f042c562819d10e9019608580651bc61d3c42f8107110e03ec0bc81419d520c3404b8ded00fa008c1858e4b030904de1b780510309041e24f81e681c712bc08584b70972226440386b50e9e038c02a4065821619ec03284b7097222640a0880680cb042c33d84af00ca21d434088990282067440340bf87220e5c1ca849f0c1a06da032c10b07220e5c1c98341158a336c71a8cb7110e217c43380e7066a183413a818f0e521cbc39886af08d611a415a82948007042c03287b30f3a126c08587b3096211941cb8393072a000c30c87d70e6604dc3dc870902c61e8405f867b0d16080c3d640bf872a0e5c399870902c61e841b984cf060e0bf418187390dfa1e040dc8ec1017e1ebc0618106817f1974302810f0c32079c3d4862b0f561e6400382bd05b202fa09bc10b0f66000c30c867f028d000e08587b307260e5c00187d70e6612c41ca8b810e11000e08587b3000619ec33f86870f7216b43db400388ca000c3dc81a10f56053c087813706e6052a0a7c10b0f6612c41cb8393037211ac08a814e8343000c3dc810b0f660db40a581d50f4206843d683411e15075608782150f7106e61cb83950e661c240b1814f842a1e820a5c10b0f6612c41cb839308d61aa43a484d5029e10ac3db400382161ecc1c883970726187c3d580030f5e079c3d4834505da052c08780d50e661cac228844f01ce1814739414b84ee042c3d982d300e60dac3d681a10f41000e00181078f5a042c0da87b28007042c3d981070f520cd42588397072a0d041b080030f42058c1af870b03fa1e5c3c487451c9a19ac32f84d50d3616dc3db40038682000a0a3c4b1072e0e4c3eb814b0d520c0c73b41118222344a032c1b100c90446221805480cb019408587d90222221a01ac0351ad9050608581d4827f1a840154111821604440cb88068223133408581ff01870d041b280c280cb042c088820100ca1f6440384af0216127c0b284b707220e5c1c981af10ea370c1b280e708a21ca439881fd08d6043c5fa8d3f16a628ec246841680cb08041c8813f167e080409f844b08ca0e4c0a38b5300ca050452b4147840204fc1c98207028312641c88397072605040a381b901a9081e5a983e314ad019603284e508f104fe24c84b707220e5c0fe81bb0e5204fa0c6c69b03190806088810b040206c4403420182160804103820f83622262103c10b03620752101c18d041d080608581b111321a4408581ff835e21d209fc13f08a107f61cb8395096e1cea0a5c3970726052a0ddc397072606ea0fdc6b50832258a0f8c37300ad079e1c8839715be18346b341c9835e1ee20a5c14b1c3506f6076807e8377052c399846a83731ccc395845082a32b043ce41118972058c1cb839502a21ccc08841b79c8a120a088c397072604442354193899239820c7c45508fa115a0a7c4cb1cf1012e13b82ed1dde012c702414b872a0e5c384400f899a12bc02a802906360c4c69f800f196d00a60b28029092d0526688836d1dee005a001c00303250486001814880f3000c03c40eb80060482069c0030295030e001818e8177000c05d400f8006003a05ec00301a502de00180c28153000c05e4085800602da041c003015101fe001808480fb000c0414071800601fa034c00300f9019e001807080c7000c034405b8006019a02bc00300c50156001805480a3000c028404f8006013a025c003009501260018048807b000c01e403b800600ea01ac003006900c600180308047000c011401f82ea05dc185801b890a34fa00ac6291a2100361ae8bf68007042c4178203105e006c4178003002a0d9419f81bb070a00342478d3f036206ac3d287bf029e370a006c489091633ca001c003001a1a6c0068003003e1f9c0cf8191105e13743df401f801a0d942668d3f00ae06ac0d887bf06ca059c1a08dfd19e6122465b814f0f49007624d801c801b0034417801b836a2092006ce7d000700340018879036a006a001c00d0006006e0858894800706ac0d8819f0fba1ed440581650682006c5608ac506ca2274447888919e619fc21e84891b86336c073800310c1006e0b283410379003600d86bf001a042c0db401b84e2003627b84ed00b60e041a0833f0b12003400d80eb0d6a342c20a810b00561a1c215801f194503ae19f834103fe042c01584f709e216bc2768589003e32d40d580ea8037062c006c4ed09ee016c19f8589001a006c1a080a3070207fc0dc884117e5016e0f3826b0402081c0e48cf3000213dc27881e7037a16bc0fd883d102e163c02d8b8f042e10b454680cf16dd016e0f883c9091e2a145a5842d08362dbc56c805a839307240b387e683cf07240c587e6839307240cf882e8393079c103820109da13dc130858902fe07f467981c90001) (ReplayFast.packedGroup 6 0x4261b2814a820f166409c806300760ebc772410186d609dc175854c81d7056c0c08a8312b502a635a837305f202a402b80851c0e041c307815081530dcc08c810701fa07c2019c431099a0be40b381011aba391c30a84ab0212117c09c8e1d005e00cc0888d2d078a02a2064c43100aa032463c841d0b0603aa144c2850b163612064c4af099201544d880c90839078e198835b03c502360b3864f06e6342c54e86b5011a0852143c27506aa33f4459428384ea0cc438982830de20a4a141c7110e261c143c08f0084fb0cd432d420b8efe1b9c38284cb1b0a09d42c582851439047608e827c83c707ac2bd820b0506078c144420b9d1e0a1c77c820a81cb0c3407240e19a1618e4688408d811a038214acda317690a3e4dc827513850a2e1798d98851309447134173865e0b6c0b98d28847f0d4c11f428586da19e213fc18b1331097e67c86668367132412f40738d0e253a036c33d1c99005e03981b3002e01b46ba8ef484f70d0417842798d1623ba111c68b044509c633f895084df067c0d888bc84db06ac45542558356229a0b4c1691ba506f607b81bc849f095412741398ca204e20d3c683034d064e2d8819282830cf40a041ef86e607ba12fc0491a7d093e1278a0704b627a2127c257049e27ca047ccc3062e023a12ac25d04a609644f5424d883200543504249835622a20b5c09b02d5091624a8244848f19fc4ba40d18bfa03420efc67f11ad04ce0ef81331b4d09162498603064d090e52c8000848319fc50a423d8d1619fc3438a2e84770d0c6744239890e1012118c063078203120a9c1251d5e02140a941a78856069a115c49d09322522062c4310835019621884c5077a15a403280c480670154019422982d23bca04cc41b0902034a019c0330132008a043c4af010d08961de8a54823f121c6ff4033804600cc047409b8252047a04ac0950135083610686bf146d088e33f898e823f047c011421f89a21a1c463421d8cfe1a1c4cd4219823e03b40ac4217877a0fda03cc02300f23a7a106c6bf0419084633f868711ed083e65c83151d5e0494055807f037a3a82106c99d15822a2a04dc09b0045081e1258e5c805b046c076802c84070d94100c69b1d1507fe15f879280b7184402d815181a605420fec4e909e5053e085814f13bd06e607f8158829f067c4b7814f06ea062c0dc41f7826e12340768dbc829f27240fb814f033a26520a7c1f71392053c0d4806b12b107de0da89c883cf0dcc02b81e5868e0b2a0eac2fb19ed06e64e481b913bd072667287750e9506e60dc81ab1225071e02b842d075a01ec1fd41b9833e1afc0dc41bb8186340a0dcc96f0682053c6ed82fb1dba3b520dbc095090e01fc03e80e4809b0984026406b899a1d3c257800f1b4201ac0a1404b8686059c13b812306d63ac47178085009506b617d86910de905e61b2817900ad064e33d8ea482f303dc04d81a4829f053c0c981790352067445880df1185064e0d781788007000c271417991a2064c0bc41a1893e1834330419b83d6093c10641939caa053a0c2c60f0c26018a0bcc1790346252a0bcc18502f1063e19c8ce2830b395c0a7417982f2065c4c5417981be053a0b9c7811de2356c23f81e482af098c0e3405180a207da0a8c6331a21053e4ef81b111a1052e761806682830d9c3488e7a82431a44101401b9d7e336c74a80f9090e025403e801b062a039403f4119899619d4310805a820f0be470e406b812e01f2001c003035601aa062c3bd085a19da043c4c902ca10b406284970232111c02a406b821620c2027c173010e0484027806b0325033606682c081930f0c061c097013a008a05fc179061632e205ec3bf0075022e04581571c9600dc0114087899210fc256816519860c6c24b40658c460fc41d58062801b07ac006400f8156003a001c00300ca021c05e80bf03620324061819f0f41030e064867f099206d43d6836501863b043d7810700ce1ea2064c67f033e03245608cb9061605e40da886b020e378c42c40c9836a1fe456287ff020e378c3fa40bf8cfe02fc0d887b0817f067c4008de310ba041c0a08884817b021c03280030216223406487b3017e21d40ce8807021621d465c836f10aa094c1858179110e3acc433868119ba02f442f40bf821601940438003111a042c06487b31582201c25d8163158a378c05f40c9821606bc43a8341032e201c26480c906ca34fc6ef81211a05038e58c8034810f0194001810b010e038c0a5888d039621d20a5c14b10de05bc34887b10336080c400414b8396052c753887a8297072c24d8397072a052c3fc8163096a1cec3bf80450d7e21120a5c1cb0362074c3d640e3821606d40ce81af111a201c0e987b2817b049407c8152810f000c4498065010e042c44c80bd036a21f205ecac50f72042c1074087895e042c44c849b07220e5c44580870c1a218c0a5887d017a1e1439681ac817b02f434d80e3113d052e6f181c881e7111c09680f31b8102f6085889905ee37f40cf880e810f222c085889909360e441cb844f0e5a1e14043887d0682067c4078ac116221cfc05e40e38216226402286bf109501960a787cf00061f5408587d9033e06c40a887ba80070e4c03281850f9e063c3dd81a100061f8c10a86b5021e052c3488b630832342a001c1a100ca063c3dd800301c63b843e541a180ca))) (q (q (ReplayFast.packedGroup 6 0x1140028ac500cd00160cf8065000a2582032c19f00ca00144b6406580ee01bc0228e890d36005c17d856901a21494302849906ea04f419c865d0f0a1cb40418065029d020e24c843d18de329c6138df708a501be0cf800512e6019c0028045093205bc6be806e80f31d3c681809700f101de0228005002e019c0b78d7d00ee067c4b2407792d6109c00e4067800a28da030ce391bd2057a02dc2fb02b901661a68e6e808b23cc002c059000a009e0b384cf02720dcc02d837300ee015a002c005003e0164002814f017e04940e78027084e27e2013c059000a053c21f84c9024a11cc5408eaf082621cc1348c46803f2b040a7400984ea0b6c47f400580d606ac004801f000a109c013890e800b007c00484d105f61a6c76a8329000a3584013c36500c1001624d84b1000a03bc26a401f8012007c0d58427084a01640da8167128e133409c8107083602f4013401f808a3b8424d8066801301ac0d580090962007c1b284cd03163b846618945123e060449580a5001b096c006401f80120114266818b19a224ac48f8111030100260d58008802709ac1c5400980b212ac266818b0026022c1b282fb028e3b0400483b100ee020c01b840d0dea28e431989071232007c48b408b8152011203ec13701e2056203bc0ff0762118200fc61f0b1e2e4c0ec890480173abc092820f001603dc045801e80a3334409182f300ee121407b815502ed00b63a7802d0236014403e402d86de04dc69f80ed005a1234072405980d6016203bccd1024607da02cc49b03560162030c569038d016602c81d300c2254c03b84b1124a01bc66a895680c301640308cd5002e0d24346808c80c3018403dc18b035901860e9814f087a12c410a811b021e1ad400b80b100c21dfc3c2860d003a1cc4396844f084a03541cf83cb00aa0edc4fc807b07e5016648880591dc224640c580131582053c56f877f197a2a0c4854059808a01640a78cb9069604947578017016212cc56f860d003a1dfc3c28425197a1cb433486191b1a05ec08f843b089e114c1cf80e70116101a02cc0451dc20162058c1b51269016602c8a830f221e040c58adf002502a654187910f0201860da80fd1241005e140801700c202e40c588de80c3378c0304077835606d44a44067896202a402c4061802e0a0408488fc80b306d44a64045835606d44a84017850204ec05c818b002d00be0ff8a82802f0a0409d80b906c60cf40cf84d100ce228c0b282f7028201dc62c838900b2231c12583390af601143bf8787197a1b8c030814f01b202c400b82770c6600bc36440b1836222fa030c0450f0e1b8c3bf8cbd1146340c048874b060201842c58467050202e405b80b11d5904ee14081091bc628da08cc3390ee104260c5801281fb01144a740f98d1a0dc2077c6050e6d005e13b833d002d02de2578b11016d00be01782a081d719fc13c40db896210ac0a28cde80db1a6c03640cb8c9e132c24b40c1807626c205cc0131459019e0d888ba80b306c4464400d8b1e0032019c0130066067c4be40338066004c6f18041833e06ac47d403384de004e0208013036a00cc0338013036a010401989ff02f206d4009804100660164033c1ab1251016600981b5008200cc4ff83650402019a019c059035600ca025c23b028d00ce0c680db06ca3a64560814f096219ec6f18933126210ac24d8033009624ac054c145150501666f181ab125901060208013036201cc1244041802606d40d888dc802703040208013036a016405480eb01de06d405c40a98cf602a407c82fb0ebd02a633d80cb048101660608041002606d402c81e7015203be19f86911c410166077801300b206ac49d40598182083400980eb029e03bc02c842b02b61e5c39e84b10936135205cc4d1017103e65098683142903060608041036a004c07580ef035a02a2077c06b0081030602080c1002603ac03381ab123a24ec088893880cf0bec135806681d7010406083650402004c0d589088183004c0da804100d602a205cc193142502a60d5893480b306ac49c4041802606d4020805900e713341a0873f001e3b9a033c365044101660d8826c808306c4470401380b2004c054804080b3004c02080db0082004c0da805903a6019c0df814f035608ac258894f124201cc037c42b0171019e17c80f91d2a04ec0f840599b9a004a020c0130282004c1b9864f1af20d1473a401b828e3a047034013836a004c0d5801b1bc624646f18033031a2b041b28e990cf6012c07587910f020bd40a380fd1c0e073404f8605063a15dc32c4033831a0d941358cba8037006c6f182708037006c4a88041041a012c4a5893d15061e5c39e8059009624f454187930d52187c019405989362544259894f08561352019c4cd0066252421e89a50fae043c1db8d3f018a06140334041893612cc17c8921123607ac0888339129e10c402c893d02a6252c541861f0f221e4c3c086a90182197c302857700ce015c07e80411dfe0a92033c15312960be418a830b038225244d2810f1e120a8c077807080b30d7413b8eb103f22a24052861903ae19a4663823280370be407c8e95003604ec02c401b868a0be400d8e22802706d40d58109036222b44778067002623b2033c1110d7e2362009c17d00ce004c266843100e2003c03740c989920322084c1b102122292088c57b034d) (ReplayFast.packedGroup 6 0x99400e80170d22004200bc01700f6062c6f180fc802f098405b833904ca02942bd801d070219ec0838363050201bc00b8057000a0d640c5806702c612ec074814f098a03f456280a90342127c3bf82350d8232f4382858b153e07a430c82b5048a11c40c18da919e103a600180fc802f15ec088814f000601a410d809301fa1e2400b86ad08f602a2037c261016e0994052857b003a19ec083806f00ae04440a7800300d2086c07e8785002e3c3437980a904e603a2088c133051604ac0ac8039044a0202037c265003a19ec0c5806f01522b1407e406f84ea33ec037806901ce3742084c06900e6019a083c2650706007207fc4a300d503f6033819100d10316348801c806f00e401b81a481771afc1c7408f8cf60072045c035011306a40344083818a020c4c28089127202ec509808b035e2392045c0c5010626140478939011302240d48a128113022c041898501120312047c0bb00a1020e0478082800b001414740fb800a3ada07cc0051afd03de0028ee281e3001446240ef800a25fa075c005130d0396002898281c7001447540db800a289a06cc00513d9035600288e281a3001450b40cb800a2842062c0051435030600288f4817f001447840bd800a25e205cc00511a502de00289a2816300144af40ad800a24da054c00513b5029600289e2813300144ea4095800a2662047c005143612a404a8a19097a136c34e808e812b065c00188e4811f284c028819911c9022e002869d1435020e0c8893880fb1944329803080d3001448a405982c6078a028c10b0006053c0058052805b0a540168c9b07b231f2016c3dd18ad0056002813e8007378c085800513720054006800306c62b140b78e8b0cf600ae00283351386276c4f2860d093e01aa00ac00d000605bc0288005068238d433d82ef06c62b144b889db13ca12e456f835f0efe32f43348619024e04740dd4003800a003401a80030cf61a040ce827f000a339c0154003800a020c01a8335001a000c016815706a200544c3897905b609640e2807d047e264c302899901f636b424680f8802b067401a4003800a0034113813f005a0d4435f819d1006265c00a898712f209d416d80590af6071403e87110e2a05cc4c986050c16182437b86ab03da03ec2308d8b16920ebc2468441132201a42148d330ba208b430c852b0e320aec00181170dad020e002800d00a2236a03ec33506fa074423f8282801b042c0068de300f700144dc406b9d7a1972006c06b001a042c033c00512e100360ce800c8083058c19a827506121c5a006c0411cda0032020c005001a00d41a0869b1cba05bc726824b002225c40138005014e01044e14057800a270a020c35b02c60cd408a82750c3e1c5c33686c30d8e1b1435286e90df608bc0564035800a272a006c10b000a00ac33d800d131a25fc4cb8ac502de264c4cc8adf096e097a006c027000a058c015867b014e0d6c0068ac5145604fc12b8d0913e207ac2bd827d0d861b9c265871700690036002835b014e12e40b1802b0cf60cd435f804102de0bec0068adf0efe1b0465e871700ae28943338a2280af0d84109824b00ad0036002800d1469015e002835b02c61dfc3c586c1197a1b940c1810f03b61c340f589fb0cce27f2020c005005619ec19a8a2b027e28a412789f115be07ac2bd827d041500d61448a1c804f00144d5400d800a00ac33d8a33001a27da00ec005005500464f28005836a06ac0028a8b002200140d880731171004669c8005804e007401a818b004e015c002801d1cbe241c48b8057000a126c106814f01b6004448c403580ae00140ea8057008200440cf8903000a08340a7849b01b6397c0ca4027933a007602b8066802f0bcc09181b900f9004e21884cd02ce36d41e180c5086212bc12182290782125c061844501810046008801d0026134417380570d7e005a00ec01d00230044084401d8022004c0da819f1301004600880131af200d46e681b50356015c0098011129e10ac01a81d3029e12c4013801d129100d6008801311f9005612c825d12f5004600980570022131c1068005095e237c1b982150d6a3b0400a812d018636ec01a843f01c500d602b80050502347c20a84068023132c03d83730d6a3b040558011006a00a604e800e802301ec6e686b5042a00441b984cb02ca193c25786bf0196003c01481dd089217fc04e814903fa3b1a03dc01300ae237c033c6bf0009004602b80110009004e74681b1002604840338a8a8027004c35f88a300cf3994009c0130242015c002824900ce015c002849b04aa094421581190b161a44698406780ae001466a81ab1169004e3488cd506ce019c1a0801280cf015c00288a280af019c02b823d00ae019c03d81b1042101ee02b80670cf60bec03d8dfd033e087202bc0670106022c0d880ea8023015c07681bd011e004404a405783ca015c18a834702ea06dc65b408f899a03dc07681bd00aa023a045c06700f6020c0cf806b0445020e03381b103be01ec101819f00ce091a03dc0670356020a033c067011604d2033c0670242022c69d8067011601ea033c08b00ce05bc10f4067811613440c9806681173354045408d84c61e32045ceed11e5020e33f891880ef111c0b5402f8c3e00ba037c49f1d09019e0ca8d5e80b30cac02c406588ce02da019c033140101162658098800b)) (q (ReplayFast.packedGroup 6 0xa201dc073007d00c626280030031008e6818dd10e7e025c06e8bcd004604a400140278122024c6818068804b00947708027071d00be045802500a500b63488094805300b401d402581be00940d7807300a202e2012c0730069006672a80b88023024c012400f80223a740078011118203c466a801d033a1a44071400f8022003c6e680c7003a1a4405d400f818e00bc6e686b5003210540074019818e0dcc267802f095e0064327828503b9003e25786b5005207f4202800f00863b1a014c4af0d6a10640148044805f0e3c6e680c48023030400888ef005e23240d480df116d00be008819d11dd00960f582510391004672a80c08017312c621800b18890026012800900360042012c2070011005600c80148023009405240038006053a004c00900690016002801111fe015a004c03104b2094c0d4837b06ee01440348055120a241c2618e4f06de2a0405a890b1a7e053c48c810f005e23fc00481d704e6242404681f30b0a166c03e403180620144020403180a201340c58030808309740d489168063013c018825d03522402018c04f12d100b634f8007805a01bc0038335002e099c12580b703d601040bf8ee10212015c0b080930061010600b8267016e07ac016806f000e0cd4140824b00ce058c1ad869b01fa0d045628e350152001430687050dbe1bbc10482970122024c07381a500d100b6016806f00820d8410080fc8083005c1338007005a019c053835b02c602dc0f58335050209941258057000a0104383814f0b1603f43bd8d02805b005c13380b703d601bc00383350502092c0bf8ac11dc204240a78057000a0584251809306aa38fc67e81e10d721dfc37386f902e2039c1488a950cf607bc008861f050e0bec4f7400d832e019a003c02d00da011c006826704ca016403983651a8e0624000800680b3003401fc03f00cd011e016800d1a060634270402d801a03540cb802c801b011c00b800d029e1d3c6818097013637440768023086213141e1841d00be016a023c07b008e1a6c74c402d834600b202ac8f9033a2432027c19d03222432026c9cd04ae269a005c3cd001501061ab804080573354062400d844e003200cc14d0002072c00c81cb00a22302012c25b016d001e3cc80070145008601280670056008405b801b007f065c05c402b80ce065c07e8de3017100960bf8109004e01c400d80b7066e024c012402782fe3b84038402582fe042433d82d90386015c012807b00e23b7c5608017029e089c135869500d60042012c17f021219ec14682dd01721a44560801101fe053a010c07b0cf60b64033869b014a096c07e80590682005c6b880268017002c010810b01b5008672a8021121e00940d180be804b0264664843712d6009472d82fb0cfa0cfc73140258d3a0262010c021001600fc06d402180e625aa005c96b004a002c1ba8021005600fe06f896a804b25ac0158375004a037c0104025829e000c012402b86ea06a40158051121d00ae0d780be803700fc34886bf0022006c03d80690666013401f867b01fa2b040a7805715061e443c081470946197c015809f076215dc781404d8d7e3b8407e404b831600ca024c14701f9006e025803f00922b040a78edf002e006c33d8267014a337c008404b8d2200fa024c6bf01f9006e35f801b008f0d9407e401b8f221e043ca86e9008e32ec00b803f0d36029435f814105ea19ec07e878f0092163c00d80b08093050400b80f7049608dc0f4803f0d7e19ec034821b0aee012a023c6bf009a040407e403f9cbe007201dcdcf002d00e60d780348063082471f86de805b039403980ac80330e3c0e982e6802703642bd80828003062c016807f00e613240b384af08620284000867b0032125c00984450102384200cc07f095e00b400c84c9092619446878097013a01240b480c8802700b42cc8597086201fc25784c902ce08a40188496800300b4218807f095e002c21a84c902ce00040098229092e165c2cc8031888a00ec0188077019100b6016807f00e600540fd807f00e6005431480cd025e05ec00c84c908e2121c0618176805b01fc03980150c9e021a00cc00b00ca013c016830b00fe132400c81870e7e003a00cc30b00321cfc024402d801601fc03984c900aa00e4023802d077a10d410b8623003a159c35080d301c100b6016800b00fe01cc04280be805b01540238039007e00b40558cea807f015401c803f00c6007403f8073049a387a031c01d0c72190c03f8073001611dc098807501f62ea201fc055008e00e403f8073099200fc3118ceb0aca018c211841b016617cc07c80d6807f002c02a8039007e02ac03a8b9b019e2ed2055c4c90826330a042c1af01b501560058065009e00640d9404f80fe132408280f500aa12b4027814280eb01d405c40818b0608c401d407f8102002c03f408180160e3a032c00b00ca01fe0bf80718212068c05c406580160e3c079807f020601c4097806480ff002c6f0838e80ef0ecc11c403d810238ac1e1841c80173abc083812502ba056401c80ab00fe01dc04280af007a002c36a410795820494083811f021a002c04541078c76049475781071c7a137c24384131a99041e0058ac10115035e06b8ba481d308140ae406b89462a0c03587910c0a1aec0fa82a481a3020c0c780d0802f005c037c0b90346065c0844017804e) (q (ReplayFast.packedGroup 3 0x3417d801b0012003c140808f0052018460a80fd0042001400f401386822b140114011801a010401280fc801b003401a400f801a00d40008019001e006c6f180690322004c04780a5002202f40148ede80270bd400b8edf18b203ba007c00d0002023c05280cb01aa006c06c800f00d20174008804a801f0034065800101aa006c00980d9011e00fc56280d10f0e1b8c007803306c60bec110400f8036036419c802703350036000801d06ea1a8400a8663001e000c0444001834601a401c8041032e068c034803900e60074000814f011e03ac016807308da044c4b6846701c90006000800c808309ec01fce570d7e) (ReplayFast.packedGroup 2 0x42c0178001000e000c03481a31cba02e2001c001005e001c72e803b005d000600680010032000c0b68005001a0bec07480490019000e002800d05f6002400e800100d200fc001803100b6086401b8d0300f206ec1e18477007a18e41ff800a800b0034007828100560044009801d021e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18924 : (runProg 6 (evenMask 217) (s18924,get4 s18924 0) p18924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h102 h103 h108 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s18924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4231,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,Z5516,Z1107,Z1107⟩,⟨(R u102 Z1966 102),Z7264,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4576,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1307,(R (R Z6074 u44 44) u108 108),Z1307,Z1307⟩,⟨(R u45 Z2305 45),(R (R Z7750 u44 44) u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u62 Z3268 62)⟩,⟨⟨Z501,Z5069,Z501,Z501⟩,⟨(R u29 Z1474 29),(R (R Z6424 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2523 49),Z3582⟩,⟨⟨(R u16 Z729 16),Z5236,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1647,(R (R Z6645 u44 44) u108 108),Z1647,Z1647⟩,Z2764,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4266 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1145,Z5667,Z1145,Z1145⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z7547 u44 44) u108 108),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u102 Z293 102),Z4720,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1355,Z6132,Z1355,Z1355⟩,⟨(R u45 Z2336 45),Z7807,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3314 u126 126)⟩,⟨⟨Z543,Z5091,Z543,Z543⟩,⟨(R u93 Z1496 93),Z6476,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2555 113),Z3642⟩,⟨⟨(R u16 Z787 16),(R (R Z5316 u20 20) u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1727,Z6817,Z1727,Z1727⟩,(R u103 Z2823 103),Z4055⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4314,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z5956,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z7642,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4926,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1385,Z6202,Z1385,Z1385⟩,(R u109 Z2411 109),Z3460⟩,⟨⟨(R u16 Z570 16),Z5133,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1529 93),(R (R Z6542 u44 44) u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2604 113),Z3739⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5353 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1808 103),(R (R Z6867 u44 44) u108 108),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2852,(R (R Z4128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4454,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1229,Z6014,Z1229,Z1229⟩,⟨(R Z2186 u108 108),Z7696,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u65 Z446 65),Z4980,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,Z6366,Z1425,Z1425⟩,(R (R Z2487 u80 80) u108 108),Z3528⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5193 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1580 93),Z6596,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u124 Z2659 124),Z3816⟩,⟨⟨(R Z983 u84 84),(R (R Z5404 u20 20) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1847,Z6981,Z1847,Z1847⟩,Z2875,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4236,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1116,Z5577,Z1116,Z1116⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z7370 u44 44) u108 108),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,(R u62 Z2953 62)⟩,⟨⟨(R u1 Z195 1),Z4658,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1316,Z6082,Z1316,Z1316⟩,⟨(R u109 Z2316 109),Z7770,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u62 Z3279 62)⟩,⟨⟨Z505,(R (R Z5075 u20 20) u84 84),Z505,Z505⟩,⟨(R (R u29 Z1483 29) u61 61),Z6436,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2527 49),Z3594⟩,⟨⟨(R Z773 u80 80),Z5254,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1655 u80 80),Z6656,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2782 u126 126),Z3878⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4273 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1154,Z5733,Z1154,Z1154⟩,⟨(R u8 Z2049 8),Z7577,(R u8 Z2049 8),(R u8 Z2049 8)⟩,(R u124 Z3031 124)⟩,⟨⟨Z340,Z4907,Z340,Z340⟩,⟨Z1360,Z6148,Z1360,Z1360⟩,⟨(R u109 Z2359 109),(R (R Z7824 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3333⟩,⟨⟨Z547,Z5102,Z547,Z547⟩,⟨Z1500,Z6489,Z1500,Z1500⟩,Z2575,Z3707⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z5330 u20 20) u84 84),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u102 Z1749 102),(R (R Z6832 u44 44) u108 108),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2831,Z4071⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4332,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1200,Z5980,Z1200,Z1200⟩,⟨Z2133,Z7666,Z2133,Z2133⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R u8 Z365 8),Z4936,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1396,Z6228,Z1396,Z1396⟩,(R u109 Z2421 109),Z3465⟩,⟨⟨Z579,Z5141,Z579,Z579⟩,⟨(R Z1552 u126 126),Z6554,(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u113 Z2614 113),Z3760⟩,⟨⟨(R Z907 u20 20),(R (R Z5367 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1818,Z6882,Z1818,Z1818⟩,Z2856,Z4136⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4498,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6028,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2210 u44 44),(R (R Z7713 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3234 u61 61)⟩,⟨⟨Z478,Z5002,Z478,Z478⟩,⟨Z1440,Z6388,Z1440,Z1440⟩,(R u113 Z2508 113),Z3540⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5197 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z6604 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u124 Z2671 124),Z3823⟩,⟨⟨Z1042,Z5420,Z1042,Z1042⟩,⟨Z1856,Z7010,Z1856,Z1856⟩,Z2879,(R (R Z4192 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4252,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1133,Z5603,Z1133,Z1133⟩,⟨(R u103 Z2009 103),(R (R Z7382 u44 44) u108 108),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u124 Z2986 124)⟩,⟨⟨Z247,Z4680,Z247,Z247⟩,⟨Z1327,Z6104,Z1327,Z1327⟩,⟨(R u109 Z2321 109),(R (R Z7778 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z519,(R (R Z5081 u20 20) u84 84),Z519,Z519⟩,⟨(R u93 Z1487 93),Z6454,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2531 49),Z3614⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5272,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6680,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2802,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4295 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,Z5785,Z1167,Z1167⟩,⟨(R u103 (R u102 Z2059 102) 103),Z7604,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,Z3051⟩,⟨⟨(R u103 Z345 103),Z4915,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1368,Z6160,Z1368,Z1368⟩,⟨(R u45 Z2383 45),(R (R Z7829 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3352⟩,⟨⟨Z557,Z5111,Z557,Z557⟩,⟨(R u29 Z1505 29),Z6512,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2579 49),Z3716⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z5340 u20 20) u84 84),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u102 Z1756 102),(R (R Z6849 u44 44) u108 108),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2840,Z4099⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4384,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1205,Z5992,Z1205,Z1205⟩,⟨(R Z2158 u44 44),(R (R Z7670 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u8 Z369 8),(R (R Z4946 u20 20) u84 84),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1408,(R (R Z6268 u44 44) u108 108),Z1408,Z1408⟩,Z2435,Z3493⟩,⟨⟨Z599,Z5147,Z599,Z599⟩,⟨(R u29 Z1556 29),Z6572,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2626,Z3767⟩,⟨⟨(R Z930 u84 84),(R (R Z5375 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1824,Z6905,Z1824,Z1824⟩,Z2864,Z4148⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4532,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z6050,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R Z2236 u108 108),Z7726,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3258⟩,⟨⟨Z489,Z5016,Z489,Z489⟩,⟨(R u124 Z1446 124),Z6398,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2514 113),Z3564⟩,⟨⟨Z696,(R (R Z5203 u20 20) u84 84),Z696,Z696⟩,⟨(R u93 Z1594 93),Z6620,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2708 113),Z3827⟩,⟨⟨(R u93 Z1070 93),Z5459,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),Z7027,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2884,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4259 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1140,Z5639,Z1140,Z1140⟩,⟨(R u103 Z2022 103),(R (R Z7524 u44 44) u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2999⟩,⟨⟨(R u102 Z283 102),Z4707,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1347,Z6118,Z1347,Z1347⟩,⟨(R u45 Z2330 45),Z7795,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3307 124)⟩,⟨⟨Z533,(R (R Z5087 u20 20) u84 84),Z533,Z533⟩,⟨(R u93 Z1491 93),(R (R Z6466 u44 44) u108 108),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2551 113),Z3620⟩,⟨⟨(R u16 Z783 16),Z5306,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6723,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u103 Z2819 103),Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4299 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1180,Z5865,Z1180,Z1180⟩,⟨(R u102 Z2068 102),(R (R Z7614 u44 44) u108 108),(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u8 Z356 8),(R (R Z4921 u20 20) u84 84),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1380,Z6180,Z1380,Z1380⟩,(R u45 Z2395 45),Z3451⟩,⟨⟨Z562,Z5123,Z562,Z562⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6534,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2590 49),Z3724⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5347 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u39 39),(R (R Z6863 u44 44) u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2844,Z4119⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4427,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u8 Z1215 8),(R (R Z6002 u44 44) u108 108),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2182,Z7684,Z2182,Z2182⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4955,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1413,Z6354,Z1413,Z1413⟩,(R (R Z2483 u80 80) u108 108),Z3500⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5178,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1566 29),Z6580,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2651 u20 20),Z3795⟩,⟨⟨(R Z957 u20 20),(R (R Z5381 u20 20) u84 84),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1831,Z6972,Z1831,Z1831⟩,Z2870,Z4171⟩⟩,⟨⟨⟨Z176,Z4538,Z176,Z176⟩,⟨(R u93 Z1286 93),Z6062,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2240 u108 108),Z7742,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3263⟩,⟨⟨Z497,(R (R Z5057 u20 20) u84 84),Z497,Z497⟩,⟨(R u124 Z1455 124),Z6410,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2518 113),Z3574⟩,⟨⟨(R Z720 u80 80),Z5217,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1624,(R (R Z6636 u44 44) u108 108),Z1624,Z1624⟩,(R u62 Z2736 62),Z3861⟩,⟨⟨Z1091,Z5494,Z1091,Z1091⟩,⟨(R Z1869 u108 108),(R (R Z7130 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2890,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4233,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,Z5527,Z1108,Z1108⟩,⟨(R u102 Z1969 102),(R (R Z7277 u44 44) u108 108),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z191 u84 84),Z4588,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1309,(R (R Z6076 u44 44) u108 108),Z1309,Z1309⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7751 u44 44) u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3272⟩,⟨⟨Z502,Z5072,Z502,Z502⟩,⟨(R u29 Z1475 29),Z6428,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2524 49),Z3585⟩,⟨⟨Z750,Z5242,Z750,Z750⟩,⟨Z1650,(R (R Z6648 u44 44) u108 108),Z1650,Z1650⟩,(R u102 Z2772 102),Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4267 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,Z5698,Z1146,Z1146⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z7548 u44 44) u108 108),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z294 u72 72),Z4904,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1356,Z6136,Z1356,Z1356⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7811,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3318⟩,⟨⟨Z544,Z5092,Z544,Z544⟩,⟨(R u93 Z1497 93),Z6478,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2556 113),Z3644⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z5322 u20 20) u84 84),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R Z1735 u38 38),Z6821,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u103 Z2827 103),Z4056⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4316,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,Z5958,Z1195,Z1195⟩,⟨(R u109 Z2116 109),(R (R Z7645 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4931,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1386,(R (R Z6208 u44 44) u108 108),Z1386,Z1386⟩,(R u109 Z2412 109),Z3462⟩,⟨⟨(R u16 Z571 16),Z5134,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1531 93),(R (R Z6544 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2605 113),Z3756⟩,⟨⟨Z883,(R (R Z5358 u20 20) u84 84),Z883,Z883⟩,⟨(R u103 Z1809 103),(R (R Z6868 u44 44) u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2853,Z4130⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4467,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1231,Z6016,Z1231,Z1231⟩,⟨(R Z2188 u108 108),(R (R Z7698 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3211⟩,⟨⟨(R u65 Z447 65),Z4986,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1435 u20 20) u60 60),Z6368,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,(R u49 Z2505 49),Z3531⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5194 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),Z6597,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u124 Z2662 124),Z3817⟩,⟨⟨(R Z985 u84 84),(R (R Z5408 u20 20) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1848,Z6993,Z1848,Z1848⟩,Z2876,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4238,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1117,Z5591,Z1117,Z1117⟩,⟨(R u102 (R Z1974 u101 101) 102),Z7376,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,(R u62 Z2964 62)⟩,⟨⟨(R u65 Z221 65),Z4671,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z6086,Z1321,Z1321⟩,⟨(R u109 Z2317 109),Z7775,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u62 Z3280 62)⟩,⟨⟨Z509,(R (R Z5076 u20 20) u84 84),Z509,Z509⟩,⟨(R u93 Z1484 93),Z6440,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2528 49),Z3595⟩,⟨⟨(R Z774 u80 80),Z5262,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1656 u80 80),Z6660,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2787,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4275 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1155,Z5743,Z1155,Z1155⟩,⟨(R u8 Z2050 8),(R (R Z7581 u44 44) u108 108),(R u8 Z2050 8),(R u8 Z2050 8)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u103 Z341 103),Z4908,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1362,Z6152,Z1362,Z1362⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7825 u44 44) u108 108),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3335⟩,⟨⟨Z548,Z5103,Z548,Z548⟩,⟨(R u29 Z1501 29),Z6492,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2576 49),Z3708⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z5335 u20 20) u84 84),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u102 Z1750 102),Z6840,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u103 Z2832 103),Z4075⟩⟩,⟨⟨⟨Z88,Z4367,Z88,Z88⟩,⟨Z1201,Z5982,Z1201,Z1201⟩,⟨Z2136,(R (R Z7667 u44 44) u108 108),Z2136,Z2136⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R u8 Z366 8),(R (R Z4940 u20 20) u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1402,Z6248,Z1402,Z1402⟩,(R u109 (R u103 Z2422 103) 109),Z3488⟩,⟨⟨(R u16 Z582 16),Z5142,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1553,Z6556,Z1553,Z1553⟩,(R u113 Z2615 113),Z3762⟩,⟨⟨Z908,(R (R Z5368 u20 20) u84 84),Z908,Z908⟩,⟨Z1819,Z6889,Z1819,Z1819⟩,Z2858,Z4143⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4527,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z6030,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2211 u44 44),(R (R Z7714 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3235 u61 61)⟩,⟨⟨Z483,Z5007,Z483,Z483⟩,⟨Z1442,Z6392,Z1442,Z1442⟩,(R u113 Z2509 113),Z3545⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5198 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z6608,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2677 u84 84),Z3824⟩,⟨⟨(R u29 Z1044 29),Z5427,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1857,Z7011,Z1857,Z1857⟩,Z2880,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4254 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,Z5604,Z1134,Z1134⟩,⟨(R u103 Z2010 103),(R (R Z7494 u44 44) u108 108),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u8 Z261 8),Z4691,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1329,Z6108,Z1329,Z1329⟩,⟨(R u109 Z2323 109),(R (R Z7779 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3298⟩,⟨⟨Z522,(R (R Z5082 u20 20) u84 84),Z522,Z522⟩,⟨(R u93 Z1488 93),Z6456,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2532 49),Z3615⟩,⟨⟨(R u16 Z780 16),Z5293,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6693,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2809,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4296 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1169,Z5843,Z1169,Z1169⟩,⟨(R u103 Z2061 103),(R (R Z7605 u44 44) u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u103 Z346 103),Z4916,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1369,Z6164,Z1369,Z1369⟩,⟨(R u45 Z2385 45),(R (R Z7831 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3357⟩,⟨⟨Z558,Z5114,Z558,Z558⟩,⟨(R u29 Z1506 29),Z6516,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2587 49),Z3718⟩,⟨⟨(R u16 Z796 16),(R (R Z5341 u20 20) u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u102 Z1757 102),Z6855,(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2841,Z4103⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4402,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u8 Z1209 8),Z5996,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2159 u44 44),(R (R Z7672 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z4947 u20 20) u84 84),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1409,Z6272,Z1409,Z1409⟩,(R u16 Z2455 16),Z3495⟩,⟨⟨Z605,Z5172,Z605,Z605⟩,⟨(R u29 Z1557 29),(R (R Z6573 u44 44) u108 108),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2628,Z3774⟩,⟨⟨(R Z932 u84 84),(R (R Z5376 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1825,Z6947,Z1825,Z1825⟩,Z2866,Z4152⟩⟩,⟨⟨⟨Z141,Z4534,Z141,Z141⟩,⟨Z1254,Z6052,Z1254,Z1254⟩,⟨(R Z2237 u108 108),Z7733,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3259⟩,⟨⟨Z491,Z5047,Z491,Z491⟩,⟨(R u124 Z1449 124),Z6400,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2515 113),Z3566⟩,⟨⟨Z714,(R (R Z5204 u20 20) u84 84),Z714,Z714⟩,⟨(R u93 Z1595 93),Z6628,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2720 113),Z3829⟩,⟨⟨(R u93 Z1076 93),Z5460,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),Z7030,(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2885,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4260 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1142,Z5643,Z1142,Z1142⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R Z7532 u44 44) u108 108),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,Z3011⟩,⟨⟨Z290,Z4708,Z290,Z290⟩,⟨Z1348,Z6120,Z1348,Z1348⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7797 u44 44) u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u124 Z3308 124)⟩,⟨⟨Z539,Z5088,Z539,Z539⟩,⟨(R u93 Z1492 93),(R (R Z6468 u44 44) u108 108),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2552 113),Z3633⟩,⟨⟨(R u16 Z784 16),Z5309,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6724 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2820,Z3958⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4300 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1181,(R (R Z5926 u44 44) u108 108),Z1181,Z1181⟩,⟨Z2083,(R (R Z7615 u44 44) u108 108),Z2083,Z2083⟩,(R u124 Z3085 124)⟩,⟨⟨(R u8 Z357 8),Z4922,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1382,Z6184,Z1382,Z1382⟩,(R u45 Z2398 45),Z3452⟩,⟨⟨Z563,Z5126,Z563,Z563⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6536,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2591 49),Z3733⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5348 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,(R (R Z6864 u44 44) u108 108),Z1789,Z1789⟩,Z2845,Z4123⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4442,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1217 8),(R (R Z6004 u44 44) u108 108),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2183 u108 108),(R (R Z7690 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨(R u1 Z408 1),Z4961,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,Z6356,Z1414,Z1414⟩,(R (R Z2484 u80 80) u108 108),Z3503⟩,⟨⟨(R Z615 u108 108),Z5179,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1567 29),Z6584,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2652 u20 20) u60 60),Z3799⟩,⟨⟨(R Z959 u20 20),(R (R Z5398 u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1834,Z6974,Z1834,Z1834⟩,Z2872,Z4172⟩⟩,⟨⟨⟨Z182,Z4539,Z182,Z182⟩,⟨(R u93 Z1287 93),Z6066,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2297 45),Z7747,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3264⟩,⟨⟨Z498,Z5059,Z498,Z498⟩,⟨(R u124 Z1458 124),Z6412,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u113 Z2519 113),Z3575⟩,⟨⟨(R Z721 u80 80),Z5218,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u16 Z1626 16),(R (R Z6640 u44 44) u108 108),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u62 Z2749 62),Z3866⟩,⟨⟨Z1095,Z5499,Z1095,Z1095⟩,⟨(R Z1870 u108 108),Z7144,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u49 Z2895 49),Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4234,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1111,Z5537,Z1111,Z1111⟩,⟨(R u102 (R Z1971 u101 101) 102),Z7291,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,Z2946⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4651,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1310,Z6078,Z1310,Z1310⟩,⟨(R u109 Z2313 109),(R (R Z7753 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3274⟩,⟨⟨Z503,(R (R Z5073 u20 20) u84 84),Z503,Z503⟩,⟨(R u29 Z1477 29),Z6432,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2525 49),Z3589⟩,⟨⟨(R Z771 u80 80),Z5243,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1653 u80 80),(R (R Z6650 u44 44) u108 108),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2773,Z3876⟩⟩,⟨⟨⟨Z35,(R (R Z4270 u20 20) u84 84),Z35,Z35⟩,⟨Z1147,Z5701,Z1147,Z1147⟩,⟨Z2030,(R (R Z7549 u44 44) u108 108),Z2030,Z2030⟩,(R u124 Z3029 124)⟩,⟨⟨Z300,(R (R Z4905 u20 20) u84 84),Z300,Z300⟩,⟨Z1357,Z6140,Z1357,Z1357⟩,⟨(R u109 Z2356 109),Z7816,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3323⟩,⟨⟨Z545,Z5095,Z545,Z545⟩,⟨(R u93 Z1498 93),Z6480,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2557 113),Z3649⟩,⟨⟨(R u16 Z789 16),(R (R Z5328 u20 20) u84 84),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1736,(R (R Z6822 u44 44) u108 108),Z1736,Z1736⟩,Z2828,(R (R Z4058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4327,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,Z5964,Z1196,Z1196⟩,⟨(R u109 Z2121 109),(R (R Z7653 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R u8 Z363 8),Z4932,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1394,Z6218,Z1394,Z1394⟩,(R u109 (R u103 Z2419 103) 109),Z3463⟩,⟨⟨Z573,Z5137,Z573,Z573⟩,⟨(R u93 Z1532 93),Z6548,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2612 113),Z3758⟩,⟨⟨(R Z905 u20 20),(R (R Z5359 u20 20) u84 84),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u103 Z1810 103),Z6877,(R u103 Z1810 103),(R u103 Z1810 103)⟩,Z2854,Z4132⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4472,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1236,Z6020,Z1236,Z1236⟩,⟨Z2189,(R (R Z7705 u44 44) u108 108),Z2189,Z2189⟩,Z3216⟩,⟨⟨Z455,Z4987,Z455,Z455⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6376 u44 44) u108 108),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u113 Z2506 113),Z3536⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5195 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1582 93),Z6600,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u124 Z2665 124),Z3818⟩,⟨⟨(R Z986 u84 84),(R (R Z5411 u20 20) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1851,Z7001,Z1851,Z1851⟩,Z2877,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4250,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,Z5594,Z1119,Z1119⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z7378 u44 44) u108 108),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u62 Z2965 62)⟩,⟨⟨(R u65 Z232 65),Z4675,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1322,Z6088,Z1322,Z1322⟩,⟨(R u109 Z2318 109),(R (R Z7776 u44 44) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3295 124)⟩,⟨⟨Z510,(R (R Z5077 u20 20) u84 84),Z510,Z510⟩,⟨(R u93 Z1485 93),Z6444,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2529 49),Z3596⟩,⟨⟨Z776,Z5263,Z776,Z776⟩,⟨(R Z1657 u80 80),Z6673,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2792,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4276 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1158,Z5746,Z1158,Z1158⟩,⟨(R u103 (R u102 Z2057 102) 103),(R (R Z7590 u44 44) u108 108),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,(R u124 Z3034 124)⟩,⟨⟨Z343,Z4910,Z343,Z343⟩,⟨Z1363,Z6154,Z1363,Z1363⟩,⟨(R u109 Z2362 109),(R (R Z7826 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3337⟩,⟨⟨Z551,Z5104,Z551,Z551⟩,⟨(R u29 Z1502 29),Z6500,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2577 49),Z3710⟩,⟨⟨(R u16 Z793 16),(R (R Z5336 u20 20) u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u102 Z1751 102),(R (R Z6841 u44 44) u108 108),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u103 Z2833 103),Z4079⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4368,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1203,Z5984,Z1203,Z1203⟩,⟨Z2156,(R (R Z7668 u44 44) u108 108),Z2156,Z2156⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z4941 u20 20) u84 84),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1406,Z6256,Z1406,Z1406⟩,(R u109 (R u103 Z2423 103) 109),Z3489⟩,⟨⟨Z593,Z5143,Z593,Z593⟩,⟨(R u29 Z1554 29),Z6560,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2616 113),Z3763⟩,⟨⟨Z926,(R (R Z5369 u20 20) u84 84),Z926,Z926⟩,⟨Z1821,Z6893,Z1821,Z1821⟩,Z2859,Z4146⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4528,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1251 u72 72),Z6034,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2212 u44 44),(R (R Z7715 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3237 u61 61)⟩,⟨⟨Z486,Z5008,Z486,Z486⟩,⟨(R u124 Z1443 124),Z6396,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u113 Z2510 113),Z3547⟩,⟨⟨Z671,(R (R Z5201 u20 20) u84 84),Z671,Z671⟩,⟨(R u93 Z1592 93),Z6612,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2682 49),Z3825⟩,⟨⟨(R u29 Z1051 29),Z5438,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1860,Z7012,Z1860,Z1860⟩,Z2882,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4256 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1135,Z5607,Z1135,Z1135⟩,⟨(R u103 Z2013 103),(R (R Z7505 u44 44) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z2988 124)⟩,⟨⟨Z281,Z4694,Z281,Z281⟩,⟨Z1330,Z6114,Z1330,Z1330⟩,⟨(R u109 Z2324 109),(R (R Z7781 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3299⟩,⟨⟨Z531,(R (R Z5083 u20 20) u84 84),Z531,Z531⟩,⟨(R u93 Z1489 93),Z6460,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2549 113),Z3617⟩,⟨⟨(R u16 Z781 16),Z5298,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6712,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2810 u39 39),Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4297 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1170,Z5846,Z1170,Z1170⟩,⟨(R u103 Z2062 103),Z7611,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z347 u72 72),Z4917,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1370,Z6166,Z1370,Z1370⟩,⟨(R u45 Z2386 45),Z7845,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3417⟩,⟨⟨Z560,Z5116,Z560,Z560⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6520,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2588 49),Z3719⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5342 u20 20) u84 84),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1762,(R (R Z6856 u44 44) u108 108),Z1762,Z1762⟩,Z2842,Z4106⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4403,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1210,Z5998,Z1210,Z1210⟩,⟨(R Z2160 u44 44),Z7678,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u62 Z3169 62)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R (R Z4948 u20 20) u84 84),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1410,Z6350,Z1410,Z1410⟩,(R Z2456 u44 44),Z3496⟩,⟨⟨(R Z612 u80 80),Z5173,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z6574 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2649 u60 60),Z3793⟩,⟨⟨(R Z933 u84 84),(R (R Z5377 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1828,Z6963,Z1828,Z1828⟩,Z2867,Z4167⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4535,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u29 Z1255 29),Z6054,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u108 108),(R (R Z7734 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3260⟩,⟨⟨Z492,Z5050,Z492,Z492⟩,⟨Z1451,Z6402,Z1451,Z1451⟩,(R u113 Z2516 113),Z3570⟩,⟨⟨(R Z718 u80 80),(R (R Z5207 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,(R (R Z6632 u44 44) u108 108),Z1606,Z1606⟩,(R Z2731 u101 101),Z3830⟩,⟨⟨(R u93 Z1077 93),Z5468,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1867,(R (R Z7088 u44 44) u108 108),Z1867,Z1867⟩,Z2886,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4262 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1143,Z5658,Z1143,Z1143⟩,⟨(R u103 (R Z2025 u101 101) 103),Z7538,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,Z3012⟩,⟨⟨(R u102 Z291 102),Z4718,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1353,Z6122,Z1353,Z1353⟩,⟨(R u45 Z2333 45),(R (R Z7800 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 Z3309 124)⟩,⟨⟨Z541,Z5089,Z541,Z541⟩,⟨(R u93 Z1493 93),Z6472,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2553 113),Z3639⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z5313 u20 20) u84 84),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6747,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u103 Z2821 103),Z4051⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4310 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1184,Z5938,Z1184,Z1184⟩,⟨(R u45 Z2084 45),(R (R Z7617 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u8 Z359 8),Z4923,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1383,Z6188,Z1383,Z1383⟩,(R u109 Z2409 109),Z3455⟩,⟨⟨Z565,Z5127,Z565,Z565⟩,⟨(R u93 Z1527 93),Z6538,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2602 113),Z3735⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5351 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1796 103),(R (R Z6865 u44 44) u108 108),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2847,Z4124⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4447,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1221 8),Z6008,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2184 u108 108),Z7692,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u65 Z434 65),Z4968,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,Z6360,Z1416,Z1416⟩,(R Z2485 u80 80),Z3506⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5183,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1568 29),Z6588,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R Z2653 u20 20) u60 60),Z3811⟩,⟨⟨(R Z960 u20 20),(R (R Z5399 u20 20) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1837,Z6977,Z1837,Z1837⟩,Z2873,Z4174⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4551,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u93 Z1292 93),Z6068,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2298 45),(R (R Z7748 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u62 Z3266 62)⟩,⟨⟨Z499,Z5062,Z499,Z499⟩,⟨(R u29 Z1471 29),Z6416,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2521 113),Z3579⟩,⟨⟨Z722,Z5222,Z722,Z722⟩,⟨Z1628,(R (R Z6641 u44 44) u108 108),Z1628,Z1628⟩,(R Z2757 u38 38),Z3868⟩,⟨⟨Z1101,Z5502,Z1101,Z1101⟩,⟨(R u102 Z1962 102),Z7151,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u113 Z2921 113),Z4226⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4235,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z5538,Z1114,Z1114⟩,⟨(R u102 (R Z1972 u101 101) 102),Z7369,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,(R u62 Z2952 62)⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4655,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1311,Z6080,Z1311,Z1311⟩,⟨(R u109 Z2314 109),(R (R Z7769 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u62 Z3278 62)⟩,⟨⟨Z504,(R (R Z5074 u20 20) u84 84),Z504,Z504⟩,⟨(R u29 Z1478 29),Z6434,(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u49 Z2526 49),Z3591⟩,⟨⟨(R Z772 u80 80),Z5253,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1654,(R (R Z6652 u44 44) u108 108),Z1654,Z1654⟩,(R u102 Z2776 102),Z3877⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4272 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,Z5712,Z1148,Z1148⟩,⟨(R u8 Z2048 8),(R (R Z7551 u44 44) u108 108),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u8 Z308 8),Z4906,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1359,(R (R Z6144 u44 44) u108 108),Z1359,Z1359⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7822 u44 44) u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3328⟩,⟨⟨Z546,Z5097,Z546,Z546⟩,⟨(R u93 Z1499 93),Z6484,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2558 113),Z3651⟩,⟨⟨(R u16 Z790 16),(R (R Z5329 u20 20) u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1737 u38 38),Z6828,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u103 Z2830 103),(R (R Z4060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4328,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1198,Z5974,Z1198,Z1198⟩,⟨(R u109 Z2122 109),(R (R Z7660 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4933,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1395,Z6224,Z1395,Z1395⟩,(R u109 Z2420 109),Z3464⟩,⟨⟨(R u16 Z576 16),Z5138,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1534 93),Z6552,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2613 113),Z3759⟩,⟨⟨(R Z906 u20 20),(R (R Z5363 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1815,Z6880,Z1815,Z1815⟩,Z2855,Z4134⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4495,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1242,Z6024,Z1242,Z1242⟩,⟨Z2209,Z7711,Z2209,Z2209⟩,(R Z3233 u61 61)⟩,⟨⟨Z459,Z4998,Z459,Z459⟩,⟨(R (R Z1439 u20 20) u60 60),Z6382,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u113 Z2507 113),Z3538⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5196 u20 20) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),(R (R Z6601 u44 44) u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u124 Z2668 124),Z3820⟩,⟨⟨Z988,(R (R Z5414 u20 20) u84 84),Z988,Z988⟩,⟨Z1854,Z7008,Z1854,Z1854⟩,Z2878,(R (R Z4190 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4251,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1124,Z5597,Z1124,Z1124⟩,⟨(R u103 Z2008 103),(R (R Z7379 u44 44) u108 108),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z244 u101 101),Z4678,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1323,Z6096,Z1323,Z1323⟩,⟨(R u109 Z2320 109),(R (R Z7777 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3296 124)⟩,⟨⟨Z512,(R (R Z5078 u20 20) u84 84),Z512,Z512⟩,⟨(R u93 Z1486 93),Z6445,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2530 49),Z3613⟩,⟨⟨(R u16 Z778 16),Z5267,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1658 u80 80),Z6676,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2796,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4294 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1161,Z5749,Z1161,Z1161⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z7598 u44 44) u108 108),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u103 Z344 103),Z4911,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1366,Z6156,Z1366,Z1366⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z7827 u44 44) u108 108),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3339⟩,⟨⟨Z556,Z5110,Z556,Z556⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6508 u44 44) u108 108),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2578 49),Z3715⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z5339 u20 20) u84 84),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u102 Z1755 102),Z6848,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2835,Z4095⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4380,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1204 8),Z5990,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2157 u44 44),(R (R Z7669 u44 44) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R (R Z4942 u20 20) u84 84),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1407,Z6260,Z1407,Z1407⟩,(R u109 Z2424 109),Z3491⟩,⟨⟨Z594,Z5144,Z594,Z594⟩,⟨(R u29 Z1555 29),Z6564,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2617 113),Z3765⟩,⟨⟨Z927,(R (R Z5372 u20 20) u84 84),Z927,Z927⟩,⟨Z1822,Z6896,Z1822,Z1822⟩,Z2860,Z4147⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4531,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z6046,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2235,(R (R Z7717 u44 44) u108 108),Z2235,Z2235⟩,Z3246⟩,⟨⟨Z488,Z5011,Z488,Z488⟩,⟨Z1445,Z6397,Z1445,Z1445⟩,(R u113 Z2513 113),Z3563⟩,⟨⟨(R u16 Z682 16),(R (R Z5202 u20 20) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1593 93),Z6616,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2687 49),Z3826⟩,⟨⟨(R u29 Z1057 29),Z5449,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1863,(R (R Z7021 u44 44) u108 108),Z1863,Z1863⟩,Z2883,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4258 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1137,Z5633,Z1137,Z1137⟩,⟨(R u103 Z2021 103),Z7521,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2997 u126 126)⟩,⟨⟨(R u102 Z282 102),Z4706,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1332,Z6116,Z1332,Z1332⟩,⟨(R u109 (R Z2328 u101 101) 109),Z7790,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3300⟩,⟨⟨Z532,(R (R Z5084 u20 20) u84 84),Z532,Z532⟩,⟨(R u93 Z1490 93),Z6464,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2550 113),Z3619⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5303,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6719,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u103 Z2816 103),Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4298 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1172,Z5853,Z1172,Z1172⟩,⟨(R u103 Z2064 103),(R (R Z7613 u44 44) u108 108),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4920,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1375,Z6172,Z1375,Z1375⟩,(R u45 Z2394 45),Z3427⟩,⟨⟨Z561,Z5122,Z561,Z561⟩,⟨(R u29 Z1508 29),Z6524,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2589 49),Z3722⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5345 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z6857,Z1765,Z1765⟩,Z2843,Z4107⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4420,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u8 Z1211 8),(R (R Z6001 u44 44) u108 108),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z2162 u44 44),Z7681,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u62 Z3173 62)⟩,⟨⟨(R u8 Z372 8),(R (R Z4951 u20 20) u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1411,Z6352,Z1411,Z1411⟩,(R Z2482 u108 108),Z3498⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5174,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1565 29),(R (R Z6576 u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2650 u20 20) u60 60),Z3794⟩,⟨⟨Z936,(R (R Z5378 u20 20) u84 84),Z936,Z936⟩,⟨Z1830,Z6966,Z1830,Z1830⟩,Z2868,Z4170⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4536,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1281 93),Z6056,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2239 u108 108),(R (R Z7741 u44 44) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3261⟩,⟨⟨Z496,Z5053,Z496,Z496⟩,⟨(R u124 Z1452 124),Z6404,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2517 113),Z3572⟩,⟨⟨(R Z719 u80 80),Z5208,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u16 Z1623 16),(R (R Z6634 u44 44) u108 108),(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2734,Z3854⟩,⟨⟨(R u93 Z1082 93),Z5489,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),Z7110,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2889,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4263 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1144,Z5659,Z1144,Z1144⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R Z7539 u44 44) u108 108),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,Z3018⟩,⟨⟨(R u102 Z292 102),Z4719,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1354,Z6130,Z1354,Z1354⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7802 u44 44) u108 108),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3310⟩,⟨⟨Z542,Z5090,Z542,Z542⟩,⟨(R u93 Z1495 93),Z6474,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2554 113),Z3641⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z5314 u20 20) u84 84),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1712,Z6778,Z1712,Z1712⟩,Z2822,Z4052⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4312 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,Z5954,Z1190,Z1190⟩,⟨(R u109 Z2110 109),(R (R Z7636 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u8 Z360 8),Z4925,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1384,Z6192,Z1384,Z1384⟩,(R u109 (R u103 Z2410 103) 109),Z3456⟩,⟨⟨(R u16 Z566 16),Z5128,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1528 93),(R (R Z6541 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2603 113),Z3737⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5352 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1797 103),(R (R Z6866 u44 44) u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2851,(R (R Z4126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4451,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1223 u20 20),Z6012,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R Z2185 u108 108),Z7694,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u65 Z441 65),Z4974,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,Z6362,Z1419,Z1419⟩,(R (R Z2486 u80 80) u108 108),Z3527⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5186,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1569 29),Z6592,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2654 u20 20) u60 60),Z3813⟩,⟨⟨Z979,(R (R Z5403 u20 20) u84 84),Z979,Z979⟩,⟨Z1845,Z6979,Z1845,Z1845⟩,Z2874,Z4175⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4552,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1304,Z6070,Z1304,Z1304⟩,⟨(R u45 Z2301 45),(R (R Z7749 u44 44) u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u62 Z3267 62)⟩,⟨⟨Z500,Z5068,Z500,Z500⟩,⟨(R u29 Z1473 29),Z6420,(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2522,Z3581⟩,⟨⟨Z724,Z5230,Z724,Z724⟩,⟨Z1641,(R (R Z6644 u44 44) u108 108),Z1641,Z1641⟩,(R u102 Z2763 102),Z3873⟩,⟨⟨Z1102,Z5510,Z1102,Z1102⟩,⟨(R u102 Z1963 102),(R (R Z7157 u44 44) u108 108),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u113 Z2933 113),Z4227⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18924 ok18924)
