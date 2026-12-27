import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s34187 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 6494001593950499291158) (lf 57349)) (node (lf 10847144912193109418018) (lf 918839882200670272) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620096901296) (lf 918839882200645662) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15369543845) (lf 1044920335097200652) (lf 15369543845) (lf 15369543845))) (node (node (lf 13356032135) (lf 3359067) (lf 140748629475366) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 94568200896536) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13758980235) (lf 131955086458956) (lf 13758980235) (lf 13758980235)) (node (lf 1067481769849749676) (lf 792724804284579878) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 96766553849992) (lf 774702703288090648) (lf 9445831952908610863174) (lf 96766553849992)) (node (lf 134702591025317) (lf 900805692213149724) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 7527172397661583638574) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896947) (lf 1130538759554515012) (lf 7986896947) (lf 7986896947))) (node (node (lf 1677910025) (lf 131948911812638) (lf 1677910025) (lf 1677910025)) (node (lf 2056381) (lf 9371846795140289593372) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 8265060189303468556360) (lf 14832738461) (lf 14832738461)) (node (lf 14093889002892771967038) (lf 8707908112678497615880) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 1597575) (lf 3408175) (lf 10066984982) (lf 1597575)) (node (lf 11611234443) (lf 963882476215304259) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 963886874261880862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 137998239399950) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 3211625) (lf 1062946276331094064) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 7895981166252251250712) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939107644646129676) (lf 8855220876281263800364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735727) (lf 1130534359494672422) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 1144003925751349272) (lf 140753327095916) (lf 46732801187861)) (node (lf 65424633258023) (lf 123155772080156) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 7527136372163099492404) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1153059506604736582) (lf 2023543) (lf 2023543))) (node (node (lf 237595) (lf 15033172035) (lf 237595) (lf 237595)) (node (lf 532541) (lf 11677319198) (lf 532541) (lf 532541)) (node (lf 6510338129) (lf 9371954907919625748556) (lf 6510338129) (lf 6510338129)) (node (lf 70927023611969) (lf 9395896332) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 101166076067876) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 1080987068958376032) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15503794375) (lf 123156845821996) (lf 15503794375) (lf 15503794375)) (node (lf 16175145189) (lf 1130537656821645332) (lf 16175145189) (lf 16175145189))) (node (node (lf 13758472331) (lf 3277173) (lf 107764488110136) (lf 13758472331)) (node (lf 16174686383) (lf 7822230218754297856024) (lf 16174686383) (lf 16174686383)) (node (lf 130856783528134) (lf 8265042159511796252716) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856716849) (lf 1130533260654116912) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136348821) (lf 900805692213452828) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 7084333436405832597532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955020955674) (lf 7527136373262611120182) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 140204310192311) (lf 15973179502) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572064459407374) (lf 954857684640227372) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 918828887084204062) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 1130511267736879112) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 101164599672846) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 8707908128071660404772) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 8264843990133075312664) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 123157516910646) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194637) (lf 882795697320525860) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961448981879698046982) (lf 3383707) (lf 1098986069003206724) (lf 9961448981879698046982)) (node (lf 8929043885775664726162) (lf 7896125281440327368728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 7379508373079091216430) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107185) (lf 1130537659237564472) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84022336846697872777953286) (lf 98960543219742) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639129) (lf 7084369465202851627036) (lf 12416639129) (lf 12416639129)) (node (lf 1810525) (lf 8265042170506912530496) (lf 1810525) (lf 1810525)) (node (lf 140753864818872) (lf 6789068426640514777096) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1351843) (lf 819754092724666420) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 864790088797028382) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 1130493675819008012) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 91269397528596) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 90119) (lf 3309861) (lf 6789194535126662774806) (lf 90119)) (node (lf 100617059360903) (lf 1008911880586788928) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 1080969471201902622) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1071941932861472780) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205143286557491204) (lf 3490139) (lf 8707691961886615994416) (lf 9740205143286557491204)) (node (lf 105015240155303) (lf 105563317338136) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388921925) (lf 123159664394326) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 1130511269750145062) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1204243) (lf 819744752580083736) (lf 16375513168) (lf 1204243)) (node (lf 9002857885867424759956) (lf 1008892084880654364) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 7896125293534955274286) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16309182643) (lf 138001997496390) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825410069) (lf 139646432993310) (lf 3825410069) (lf 3825410069)) (node (lf 2056383) (lf 8855355975473992138780) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 8855392028460266979400) (lf 8523620447) (lf 8523620447)) (node (lf 140204310257855) (lf 6051207673089068548108) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335443) (lf 3244337) (lf 129752439291926) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1080976068271767619) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713432342661) (lf 1008923970718318622) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 1130493676355878932) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3359083) (lf 129754184122416) (lf 11476770955)) (node (lf 35737416622125) (lf 6641611576436974796824) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 8264952087519248678956) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943791) (lf 882802294390292528) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516071190675) (lf 107212852936732) (lf 9003074085033454960744) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 6641602571436743295004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999917328870719638) (lf 7527172400960118521908) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975031351) (lf 138004279394384) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269899) (lf 17046986878) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 13422362654) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668572) (lf 9371954912317672259668) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249067249) (lf 140746884644876) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 8707755005684329529380) (lf 11074084997)) (node (lf 97318390292621) (lf 1144046255204073539) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023044231) (lf 109962840309806) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 882790749182656534) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988677) (lf 3342711) (lf 1071957873766563896) (lf 11610988677)) (node (lf 16174817457) (lf 7084369463003828371480) (lf 16174817457) (lf 16174817457)) (node (lf 130856783495310) (lf 8855355984270085161004) (lf 130856783495310) (lf 130856783495310)) (node (lf 70926084186161) (lf 1153018270220419099) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7822230218758660702340) (lf 1008892084880957468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 7895990175650529263644) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 9371810780636921724982) (lf 2056413) (lf 2056413)) (node (lf 16577896633) (lf 16509747227) (lf 16577896633) (lf 16577896633))) (node (node (lf 4362330137) (lf 1080958476085649452) (lf 4362330137) (lf 4362330137)) (node (lf 4228309023) (lf 1080958476085461022) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 9127026696) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 9530114062) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 96768163708966) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 774702701744472088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 116561118134336) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 11006148635) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222795) (lf 3506559) (lf 134153572876356) (lf 11745222795)) (node (lf 64325255864371) (lf 8855392002071987912728) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 8855247898978539700270) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347177) (lf 107762542051396) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118207768879239) (lf 105564055535646) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526425) (lf 9371765730346996776988) (lf 12953526425) (lf 12953526425)) (node (lf 6510321693) (lf 8855355995265201438784) (lf 6510321693) (lf 6510321693)) (node (lf 8658002029) (lf 82472499068936) (lf 8658002029) (lf 8658002029))) (node (node (lf 1351717) (lf 963869282075697204) (lf 1351717) (lf 1351717)) (node (lf 8657575993) (lf 963869282075574302) (lf 8657575993) (lf 8657575993)) (node (lf 7315693605) (lf 1130500272888872972) (lf 7315693605) (lf 7315693605)) (node (lf 3195157) (lf 9932767252) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 9076590800270807924758) (lf 1106053)) (node (lf 1035923583015338118) (lf 1144019869408149568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663171) (lf 1008916274136809502) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 1130538755796418572) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004103) (lf 3473761) (lf 107763951239216) (lf 13490004103)) (node (lf 131403519221903) (lf 123155503644696) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710733) (lf 139654083887216) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503521126143666995246) (lf 137999850012710) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161191059) (lf 900803493190197272) (lf 1071984262045827152) (lf 14161191059)) (node (lf 1499191) (lf 95667980976156) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 8265096203806836424750) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852433461) (lf 1044943975603830854) (lf 7852433461) (lf 7852433461))) (node (node (lf 101715094462601) (lf 12080930868) (lf 101715094462601) (lf 101715094462601)) (node (lf 1400987) (lf 9371900838335818137628) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 9372026963314640552008) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099197104318) (lf 91268860657676) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 872488965) (lf 3424567) (lf 8707908120375079010326) (lf 872488965)) (node (lf 59926403964965) (lf 1008922871206674499) (lf 59926403964965) (lf 59926403964965)) (node (lf 7822338331541218279556) (lf 1144037459110920222) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621357445551800420) (lf 1130511268542185492) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1155085) (lf 3162479) (lf 8707908134668730171440) (lf 1155085)) (node (lf 1369129474381430828) (lf 7822203197156533583896) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1062970472097464460) (lf 8264961094718503436332) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114718383) (lf 96767425773616) (lf 17114718383) (lf 17114718383))) (node (node (lf 86321931657349) (lf 774704902311346204) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669479) (lf 7527046286976412385308) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 7822338320538517733428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 138004682096720) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386137229) (lf 810742501865848876) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 15033171998) (lf 12953559213) (lf 12953559213)) (node (lf 17181712606) (lf 9372026971011221946454) (lf 17181712606) (lf 17181712606)) (node (lf 141304358904001) (lf 6493929531958414721038) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 9445624768634053771300) (lf 13221601413)) (node (lf 97318390243469) (lf 6420169582758764707864) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 100067638165556) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 10403102742) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758734477) (lf 3375485) (lf 140749837434936) (lf 13758734477)) (node (lf 3691405331) (lf 7379562404179991855128) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192781) (lf 9371900847131911159852) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 1130511270958104632) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47830433718291) (lf 1144000075715338268) (lf 47830433718291) (lf 47830433718291)) (node (lf 11511056563710617616408) (lf 6715425576528734748700) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056415) (lf 9371846809433940754486) (lf 2056415) (lf 2056415)) (node (lf 17248985321) (lf 1071984265065775208) (lf 17248985321) (lf 17248985321))) (node (node (lf 6509797401) (lf 810743601377476654) (lf 6509797401) (lf 6509797401)) (node (lf 8523341855) (lf 864786790262095902) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1130533257969762312) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 134149948997646) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3342673) (lf 101166210285606) (lf 10134560903)) (node (lf 26941189349391) (lf 864774695634059288) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044945627757707400) (lf 139650862661696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823949) (lf 1062939682415673380) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1433743) (lf 702645109250031640) (lf 9003074065242245660740) (lf 1433743)) (node (lf 64325255864341) (lf 9371909843336049639448) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 7527091332868290822190) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731837160) (lf 16845930564) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 819738705199775878) (lf 112155286855710) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516147) (lf 7896071240443822080028) (lf 516147) (lf 516147)) (node (lf 761933) (lf 8855392024062220468288) (lf 761933) (lf 761933)) (node (lf 1711438234930348092) (lf 101164197019656) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 125906229502117) (lf 864791188510081078) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197744817) (lf 864791188308672542) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443580645) (lf 1130511268005314572) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 140747421515796) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 9445561710542689075222) (lf 1597573)) (node (lf 3154485291) (lf 1008916274136809539) (lf 3154485291) (lf 3154485291)) (node (lf 46734143692805) (lf 963882476215304222) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040927463) (lf 882790748645785614) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187370117) (lf 3195235) (lf 8707755012281399296048) (lf 110511187370117)) (node (lf 131403384938639) (lf 6641602569237720039448) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 7527055302971760164908) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735783) (lf 1130531060959739942) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 963853888912908312) (lf 129757942218856) (lf 1220629)) (node (lf 34638441930775) (lf 109961632350236) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104422856248672326) (lf 9371954891426951331886) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443547861) (lf 1130534361642156102) (lf 16443547861) (lf 16443547861))) (node (node (lf 101165338640532) (lf 13423370312) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548349) (lf 8855446047466539712540) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 8265105227498765598796) (lf 1827031) (lf 1827031)) (node (lf 8658083937) (lf 107761535320076) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 9445480653445977653284) (lf 1409392645)) (node (lf 59926403915789) (lf 1008923970718318659) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 105564659515436) (lf 1630279) (lf 1630279)) (node (lf 1621357445551784008) (lf 10403086356) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 9887797112474035109892) (lf 3375473) (lf 9003074054247129382960) (lf 9887797112474035109892)) (node (lf 106114751783085) (lf 9371729699350954491928) (lf 106114751783085) (lf 106114751783085)) (node (lf 13624729743) (lf 8265006130714777223212) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946257) (lf 1044931880975925296) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235077) (lf 819744752848519196) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 8855211860285916020764) (lf 105015642742935) (lf 105015642742935)) (node (lf 778323) (lf 8265105214304626065460) (lf 778323) (lf 778323)) (node (lf 17114783927) (lf 16846225512) (lf 17114783927) (lf 17114783927))) (node (node (lf 990895282651873420) (lf 900814488306475052) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 810742494416699422) (lf 12684992669) (lf 12684992669)) (node (lf 876647) (lf 1130494775062216712) (lf 876647) (lf 876647)) (node (lf 17248821441) (lf 90169483231246) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 130852890460196) (lf 7231862348606289805445)) (node (lf 130304007577741) (lf 7379400274593406222360) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 123157382692916) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 792723704772952100) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552966797) (lf 3473789) (lf 9445804923614265196600) (lf 112711552966797)) (node (lf 16308936883) (lf 8265006119719660945432) (lf 16308936883) (lf 16308936883)) (node (lf 1513271052884082760) (lf 9371954890327439704108) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 111225898279995991730552880) (lf 16845832248) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 30238650327059) (lf 94568939094046) (lf 30238650327059) (lf 30238650327059)) (node (lf 101717107974297) (lf 7896017197248293535772) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728667) (lf 8265105215404137693238) (lf 1728667) (lf 1728667)) (node (lf 140753999134952) (lf 1071986464089030764) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1297089471254331416) (lf 963865988708352046) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12819292335) (lf 963865983540641822) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 698136016963354636) (lf 1990819) (lf 1990819)) (node (lf 3227913) (lf 6051207677487115059220) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 1071947978161913894) (lf 11208351879)) (node (lf 61026184060943) (lf 963853888912605208) (lf 61026184060943) (lf 61026184060943)) (node (lf 7181279307) (lf 123158724870216) (lf 7181279307) (lf 7181279307)) (node (lf 1080994218402152652) (lf 1130537657895387172) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11879440521) (lf 107212584501272) (lf 129755660517446) (lf 11879440521)) (node (lf 101716973740197) (lf 783712100156686364) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879316) (lf 7896071250339426730030) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011597586608) (lf 1130533261996294212) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 963870385950048390) (lf 117653516083230) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 7527172387765978988572) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 9371909865326282195008) (lf 15101305037) (lf 15101305037)) (node (lf 70927023792239) (lf 127552476479496) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1026919682161262724) (lf 954863182198366262) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 9445602264933595545776) (lf 1008906378532012062) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676933) (lf 85221547048972) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 7305649325995941199894) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 91269531746326) (lf 90117)) (node (lf 10847144907794593103878) (lf 918841539252813888) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1597507) (lf 954868679756480542) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 1130531059214909452) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1122313) (lf 3391835) (lf 828759093828583472) (lf 1122313)) (node (lf 91277957943850287122169894) (lf 95667712540696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1925323) (lf 139651667968076) (lf 1925323) (lf 1925323)) (node (lf 1080994217999302828) (lf 1130500274633703462) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11812323468) (lf 783715955561054232) (lf 15570108496) (lf 11812323468)) (node (lf 134702322458773) (lf 918820090991067164) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330671253) (lf 7822320302841473335342) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 1153029267149291588) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825410071) (lf 131952334995486) (lf 3825410071) (lf 3825410071)) (node (lf 1564851) (lf 7822338307344378200092) (lf 1564851) (lf 1564851)) (node (lf 1008927826794610844) (lf 8855355999663247949896) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 14093884494345342271550) (lf 9003074032256896827400) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1204363) (lf 3457327) (lf 1044917583902015510) (lf 1204363)) (node (lf 15772000427) (lf 1008918473160097859) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 1008922871206674462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 10403037198) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 3228009) (lf 1071953475720052784) (lf 2885804043)) (node (lf 8781505959783715618958) (lf 8264916047727113371672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114897932) (lf 9371729710346070769708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194287) (lf 1130537658029604902) (lf 16175194287) (lf 16175194287))) (node (node (lf 83417800140907063963435012) (lf 1143997876692082712) (lf 140753461313646) (lf 83417800140907063963435012)) (node (lf 65424633159703) (lf 131951865233436) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068487) (lf 8265006135112823734324) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260759) (lf 1269840) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 253979) (lf 15033983072) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 12080021534) (lf 4094074925) (lf 4094074925)) (node (lf 6510321745) (lf 9372026965513663807564) (lf 6510321745) (lf 6510321745)) (node (lf 8657969249) (lf 1062926485121794060) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 107763145932836) (lf 4630814725)) (node (lf 90673421238057828838834188) (lf 1144037461594194016) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13490512007) (lf 131952938975276) (lf 13490512007) (lf 13490512007)) (node (lf 15638241481) (lf 738675561106538518) (lf 15638241481) (lf 15638241481))) (node (node (lf 95118293049483) (lf 3162487) (lf 108863999754296) (lf 95118293049483)) (node (lf 12953460909) (lf 8264952076524132401176) (lf 12953460909) (lf 12953460909)) (node (lf 122059348295822) (lf 8855337969871575646252) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722695761) (lf 1130534360165761072) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6641530511650192507012) (lf 918820090991370268) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 7379481341585722294300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 7822284278442500816950) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 16846274670) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2080612377) (lf 963864884029186092) (lf 2080612377) (lf 2080612377)) (node (lf 4362592287) (lf 954857684640038942) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1130512367248523272) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 882783597659455502) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3375437) (lf 9076870031144286797860) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 8855139800492854706200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 131953610063926) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584194605) (lf 1130511269615927332) (lf 7584194605) (lf 7584194605))) (node (node (lf 1215988393071165446) (lf 3408255) (lf 127556503011396) (lf 1215988393071165446)) (node (lf 1482805) (lf 8855355973274968883224) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 7527082325669036064814) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363561) (lf 891820488761327684) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615582834835) (lf 100066497314846) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703129) (lf 7379517370382741323804) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321749) (lf 7822338327135587500096) (lf 6510321749) (lf 6510321749)) (node (lf 2089211) (lf 81372987424776) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 864790088998453300) (lf 1368227) (lf 1368227)) (node (lf 4362592313) (lf 900818886352863262) (lf 4362592313) (lf 4362592313)) (node (lf 7047258181) (lf 747682759690207244) (lf 7047258181) (lf 7047258181)) (node (lf 3162383) (lf 101165002326036) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 96767089967126) (lf 155659)) (node (lf 127005875364007) (lf 1008911876090257472) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 1144019866924613662) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1130534357749841932) (lf 7047274567) (lf 7047274567))) (node (node (lf 1188989885655097350) (lf 3318163) (lf 8781478938181588418608) (lf 1188989885655097350)) (node (lf 97318524477583) (lf 109961363914776) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921869) (lf 131955757547606) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897071) (lf 891803996086911014) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1543675923) (lf 819738699561877528) (lf 16509747280) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 1080949679992324124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990909030104334484) (lf 8265060175009817395246) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9224480056519836713138) (lf 13288128539) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 11544059948) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 9371864809538799108124) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 9371900862525073948744) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099734106334) (lf 82472767504396) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3424565) (lf 130851950936086) (lf 1597587)) (node (lf 1417261) (lf 1080976073842098252) (lf 1417261) (lf 1417261)) (node (lf 125908377215173) (lf 1080981565829988382) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 1130500273425743892) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3195245) (lf 134152230699056) (lf 13624254603)) (node (lf 62125695688749) (lf 6715398552731947221016) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097464516) (lf 8855247897879028072492) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718439) (lf 1130511270421233712) (lf 17114718439) (lf 17114718439))) (node (node (lf 117108257235091) (lf 10940022812) (lf 9445795942803289505896) (lf 117108257235091)) (node (lf 101717107957927) (lf 6715389547731715719196) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 8265042163909842763828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798732086116386390102) (lf 129752774836304) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (node (lf 499757) (lf 13690830878) (lf 499757) (lf 499757)) (node (lf 15101313244) (lf 9372026969911710318676) (lf 15101313244) (lf 15101313244)) (node (lf 17249067233) (lf 9076870017950147264524) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 8781541981979301953572) (lf 13221568645)) (node (lf 130304007577771) (lf 702645106767003672) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466154191170060422) (lf 112161863598126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 1130511268676403222) (lf 7315742795) (lf 7315742795))) (node (node (lf 13758472325) (lf 3449251) (lf 127555697705016) (lf 13758472325)) (node (lf 1080969475564880044) (lf 7527091320773662916632) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1071978770662473870) (lf 9371864818334892130348) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722499121) (lf 1153018272033013808) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230220957683957892) (lf 1008913529384468508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772813337) (lf 8264925057125391384604) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 7527172402059630149686) (lf 1810587) (lf 1810587)) (node (lf 17249001705) (lf 16846340214) (lf 17249001705) (lf 17249001705))) (node (node (lf 6509813785) (lf 1080971124496269356) (lf 6509813785) (lf 6509813785)) (node (lf 8523341879) (lf 1144008871808172062) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 10402988040) (lf 1990887) (lf 1990887)) (node (lf 3416479) (lf 1071934784022380558) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 8707655927592038826022) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 783709901133430808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 127556839325892) (lf 117660629778496) (lf 127556839325892) (lf 127556839325892)) (node (lf 132507057873101) (lf 11007123492) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171595) (lf 3539327) (lf 135253084520516) (lf 1171595)) (node (lf 64324987412517) (lf 9371900836136794882072) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 9371756733043346669614) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856689) (lf 138001863278660) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782161559) (lf 105557613084702) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 7379562406379015110684) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6241820749) (lf 9371864829330008408128) (lf 6241820749) (lf 6241820749)) (node (lf 8657936445) (lf 8707538817509052563464) (lf 8657936445) (lf 8657936445))) (node (node (lf 10773348923200854310916) (lf 1008905279020490804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8657575985) (lf 1008905279020367902) (lf 8657575985) (lf 8657575985)) (node (lf 7852564517) (lf 828747552983023628) (lf 7852564517) (lf 7852564517)) (node (lf 3162391) (lf 1062930883168305172) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 9445525681745670045718) (lf 1138821)) (node (lf 1035927981061849222) (lf 1144019866924638272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 1080973869248479262) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 698140415144149006) (lf 7986798663) (lf 7986798663))) (node (node (lf 110511187370119) (lf 3490145) (lf 8707746005082144538672) (lf 110511187370119)) (node (lf 131403384971431) (lf 131951596797976) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 6641611587432091074604) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735787) (lf 11141341222) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 918817891968114712) (lf 1071986461069115472) (lf 12013723795)) (node (lf 31339772796967) (lf 98966515908636) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653250196) (lf 8265105211006091182126) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724904574675183108148) (lf 1130531063107223622) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101715094446217) (lf 12215148598) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056363) (lf 8265105201110486532124) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 8265096220299510841420) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 7305703363693911605260) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 9445795897723312766998) (lf 1409359877)) (node (lf 26941055082509) (lf 1080980469741125716) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412634141899923931268) (lf 1144046255204073502) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 891797948303196180) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217674763) (lf 3244399) (lf 8781695110963702595632) (lf 42334217674763)) (node (lf 1369155862660497452) (lf 7895990173451506008088) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8707854107422429315212) (lf 7527136367765052981292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9372026984762366017710) (lf 138000521101360) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339658901) (lf 783715955829489692) (lf 99516339658901) (lf 99516339658901)) (node (lf 100617327796375) (lf 7822194192156302082076) (lf 100617327796375) (lf 100617327796375)) (node (lf 778333) (lf 8855355988668131672116) (lf 778333) (lf 778333)) (node (lf 16577880247) (lf 138005084799056) (lf 16577880247) (lf 16577880247))) (node (node (lf 846763051944411276) (lf 819749701120606252) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 16107044894) (lf 12953559197) (lf 12953559197)) (node (lf 17181712604) (lf 9372026976508780085344) (lf 17181712604) (lf 17181712604)) (node (lf 141304358772929) (lf 8781325797102559870990) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 11006509092) (lf 11074183301)) (node (lf 130304007577765) (lf 6641530511643681980440) (lf 130304007577765) (lf 130304007577765)) (node (lf 40136939708425) (lf 105565196386356) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 16845553686) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049477) (lf 3391869) (lf 8781695115361749106744) (lf 95118293049477)) (node (lf 7717969971) (lf 7527136356769936703512) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192777) (lf 8265105209906579554348) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926083956785) (lf 1130512370469748792) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 30238650343447) (lf 1335326) (lf 30238650343447) (lf 30238650343447)) (node (lf 1405154423445291032) (lf 7379508363183486566428) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1826971) (lf 8265060179407863906358) (lf 1826971) (lf 1826971)) (node (lf 17248985273) (lf 1130534363923857512) (lf 17248985273) (lf 17248985273))) (node (node (lf 6510092317) (lf 819750800632234030) (lf 6510092317) (lf 6510092317)) (node (lf 12953575607) (lf 900815587817930782) (lf 12953575607) (lf 12953575607)) (node (lf 1925315) (lf 1130534357481406472) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 135249460641806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 107763280150566) (lf 11208302727)) (node (lf 61026184060971) (lf 900803493189894168) (lf 61026184060971) (lf 61026184060971)) (node (lf 127556839325832) (lf 112163608428616) (lf 127556839325832) (lf 127556839325832)) (node (lf 132507057823917) (lf 1130533259848810532) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222795) (lf 878287699444989976) (lf 13288210502) (lf 11745222795)) (node (lf 64324987297813) (lf 9372026936926361485336) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 8264961095818015064110) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 1044942876092203076) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 963853893275631750) (lf 112163272884254) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516139) (lf 8265006121918684200988) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 9371900858127027437632) (lf 6241755165) (lf 6241755165)) (node (lf 1711438234393477180) (lf 107761266884616) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 810742502000967812) (lf 918834390481076278) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 141300197728433) (lf 918834384642424862) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638241477) (lf 891789696731144204) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 6125057705276382412822) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 882787995705966614) (lf 1138823)) (node (lf 3020251147) (lf 1080973874818842696) (lf 3020251147) (lf 3020251147)) (node (lf 55531042086981) (lf 1008918473160097822) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577798375) (lf 1130511268139532302) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490135177) (lf 3309923) (lf 9445624775231123537968) (lf 13490135177)) (node (lf 7010555477762724118670) (lf 6715389545532692463640) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 7822203208151649861676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194343) (lf 1062940781927301158) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004497941) (lf 1008889885857701912) (lf 140753058660456) (lf 29139004497941)) (node (lf 31339772698647) (lf 112160655638556) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617996332616565440534) (lf 9372026949020989390894) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443547829) (lf 1130537660177088582) (lf 16443547829) (lf 16443547829))) (node (node (lf 828746454143238280) (lf 13691543628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 9371954881531346681884) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 8855401037858544992332) (lf 17114587351) (lf 17114587351)) (node (lf 8658083905) (lf 108861046964236) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 7305703376888051138596) (lf 2483134469)) (node (lf 90671650296583557193433100) (lf 1080981569252753494) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12027736542807803314182) (lf 109962706092076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175145191) (lf 16845537300) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797121270128132100) (lf 3408241) (lf 9445795912016963928112) (lf 9887797121270128132100)) (node (lf 11879702701) (lf 6715425574329711493144) (lf 11879702701) (lf 11879702701)) (node (lf 16040845511) (lf 8855301941074556616748) (lf 16040845511) (lf 16040845511)) (node (lf 62129856946225) (lf 1130531061630828592) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136316053) (lf 819740898585133084) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 9371720694350722990108) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 8855446060660679245876) (lf 778315) (lf 778315)) (node (lf 16577781975) (lf 15838576667) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414155484147122316) (lf 918828892922937388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864795044384964764) (lf 819749693805658142) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843843) (lf 1130500272620437512) (lf 843843) (lf 843843)) (node (lf 141303419248833) (lf 747675608838094862) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1105927) (lf 3227975) (lf 134151425392676) (lf 1105927)) (node (lf 130304812884133) (lf 7526974227183351070744) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874309) (lf 131953475846196) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 1130500274499485732) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980775231620) (lf 3506557) (lf 108864805060676) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 8855301930079440338968) (lf 12282388627) (lf 12282388627)) (node (lf 1513271053890756684) (lf 9372026947921477763116) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 111225898279994892218925104) (lf 1130531062167699512) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47830836371475) (lf 94562496643102) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639157) (lf 8264952078723155656732) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 8855446061760190873654) (lf 2056395) (lf 2056395)) (node (lf 140753999134904) (lf 1130534364192292972) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1297089473536032792) (lf 1008901984982138926) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17114325175) (lf 1008901980485435422) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1130484879725854732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 6789077440436839301140) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 1153012772662542374) (lf 13355835527)) (node (lf 25841409253391) (lf 1008889885857398808) (lf 25841409253391) (lf 25841409253391)) (node (lf 5167996939) (lf 131954818023496) (lf 5167996939) (lf 5167996939)) (node (lf 1080994218402152620) (lf 1153011673150554139) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11879424137) (lf 10939990040) (lf 130855172161606) (lf 11879424137)) (node (lf 101716973740181) (lf 810733698323562524) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726246480931749908) (lf 8265006131814288850990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1990771) (lf 1071964473856475204) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 123156241842206) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 7822320292945868685340) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 8855446067257749012544) (lf 15101304989) (lf 15101304989)) (node (lf 14093889002893308969054) (lf 129751499767816) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 8412526040113556504708) (lf 1080963977066709046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 1080963973643681822) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 137998105182220) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 90170020102166) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 8781397859094644441110) (lf 286725)) (node (lf 10847144912192639614982) (lf 954868679756505152) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 963875879145439262) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1062934733606715404) (lf 1892455) (lf 1892455))) (node (node (lf 1188963496369373188) (lf 3440987) (lf 101166881374256) (lf 1188963496369373188)) (node (lf 91277957943850287122169870) (lf 98966247473176) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663115) (lf 123159530176596) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 1130504672680280102) (lf 1957999) (lf 1957999))) (node (node (lf 11812323464) (lf 810737553325326360) (lf 15838576720) (lf 11812323464)) (node (lf 6936804533563976614036) (lf 954848888546902044) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007206549) (lf 8265042160611307880494) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880275) (lf 1153059506470518852) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 131948912074782) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 7896125283639350624284) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 9371864833728054919240) (lf 1826911) (lf 1826911)) (node (lf 141304358953199) (lf 9076870015751124008968) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1335435) (lf 3178801) (lf 1062931982679932950) (lf 1335435)) (node (lf 11745452171) (lf 1008918479804039244) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 1080980466318344222) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 16845488142) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033287691) (lf 3309929) (lf 1153018270220681264) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 8855211858086892765208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 7527082324569524437036) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718443) (lf 1153012772662198299) (lf 17114718443) (lf 17114718443))) (node (node (lf 83418980732527781374738436) (lf 89620666892316) (lf 140753863966836) (lf 83418980732527781374738436)) (node (lf 93694038668630720082395158) (lf 139648446742556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 8855301945472603127860) (lf 135804116066455) (lf 135804116066455)) (node (lf 65428660084791) (lf 2056272) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1286299) (lf 16107462768) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 12214255646) (lf 4094074909) (lf 4094074909)) (node (lf 8657838161) (lf 8265105231896812109908) (lf 8657838161) (lf 8657838161)) (node (lf 8657969217) (lf 127552744914956) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 108862657576996) (lf 9463472261)) (node (lf 90673421238059478307602444) (lf 1144037459110920259) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503909063) (lf 100067235512366) (lf 15503909063) (lf 15503909063)) (node (lf 16175145161) (lf 747682760361295894) (lf 16175145161) (lf 16175145161))) (node (node (lf 112710479093899) (lf 3211639) (lf 12348686392) (lf 112710479093899)) (node (lf 132504104607917) (lf 8855247886883911794712) (lf 132504104607917) (lf 132504104607917)) (node (lf 130855441318030) (lf 7822338316140471222316) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722695729) (lf 1130537658700693552) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7822122132367603810436) (lf 918841536836894748) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651826838) (lf 7527055294175667142684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 8265006136212335362102) (lf 1810643) (lf 1810643)) (node (lf 17249001717) (lf 16375513115) (lf 17249001717) (lf 17249001717))) (node (node (lf 4362330141) (lf 1008900880973979692) (lf 4362330141) (lf 4362330141)) (node (lf 8523358271) (lf 963864884028997662) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 85221278613512) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 107761669537806) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 6789194543922755797030) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 9371648634557661675544) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 109964048269376) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 891802896575283236) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1215997189164187654) (lf 3441023) (lf 129755526299716) (lf 1215997189164187654)) (node (lf 31339638579237) (lf 9371864807339775852568) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309199059) (lf 7896017207143898185774) (lf 16309199059) (lf 16309199059)) (node (lf 132507192074417) (lf 1130512371275055172) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118207768879251) (lf 100060054863902) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526453) (lf 7527091322972686172188) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 7896125303430559924288) (lf 6510321741) (lf 6510321741)) (node (lf 2056435) (lf 6789077433839769534472) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 918833285130903604) (lf 1400995) (lf 1400995)) (node (lf 4362575929) (lf 918833285130780702) (lf 4362575929) (lf 4362575929)) (node (lf 7047258149) (lf 1130494775330652172) (lf 7047258149) (lf 7047258149)) (node (lf 3244303) (lf 882786896194338836) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 8707655918795945803798) (lf 548883)) (node (lf 819750800901554310) (lf 1080969474624847936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1614019) (lf 918844280247222302) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1098963530625744908) (lf 7047274535) (lf 7047274535))) (node (node (lf 1188989885655097348) (lf 3375457) (lf 9076626843361478115376) (lf 1188989885655097348)) (node (lf 131403519221927) (lf 112160387203096) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710789) (lf 131956428636256) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574767) (lf 1130512369261789222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 864780748853870616) (lf 17180917840) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1144000075715035164) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 8855355985369596788782) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007157) (lf 13288824902) (lf 2007157) (lf 2007157))) (node (node (lf 3825410057) (lf 13087637548) (lf 3825410057) (lf 3825410057)) (node (lf 1466523) (lf 8265096193911231774748) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 8855446071655795523656) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106302) (lf 7305649320498383061004) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 135249997512726) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 1144026463994478659) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111747289221) (lf 1144031961552699422) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1130504671472320532) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3244397) (lf 135251742343216) (lf 11476787339)) (node (lf 62126769446959) (lf 7084333434206809341976) (lf 62126769446959) (lf 62126769446959)) (node (lf 990904631520952460) (lf 7084369473998944649260) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773452463) (lf 891809493645049904) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 13087506460) (lf 9445831973799331790956) (lf 99516339626131)) (node (lf 105015777091751) (lf 7084324429206577840156) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108003719927611542) (lf 8855337974269622157364) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13798700558169410289718) (lf 138004547862608) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1946329101) (lf 783720904101576748) (lf 1946329101) (lf 1946329101)) (node (lf 499741) (lf 14227767326) (lf 499741) (lf 499741)) (node (lf 140752589668572) (lf 8855446079352376918102) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249067201) (lf 6051207674188580175886) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 9002902910864219226148) (lf 10000375941)) (node (lf 130303739125925) (lf 85772107743256) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 123156980039726) (lf 1646665) (lf 1646665)) (node (lf 13355938164705535279146) (lf 1130512368188047382) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 11611119757) (lf 3187075) (lf 129754720993336) (lf 11611119757)) (node (lf 1466419) (lf 8264961083723387158552) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 8265096202707324796972) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084153425) (lf 1153059505128341552) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7822230220957885309060) (lf 1080949679992365084) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558553) (lf 8855220867485170778140) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827027) (lf 8265042165009354391606) (lf 1827027) (lf 1827027)) (node (lf 17249001657) (lf 17181925504) (lf 17249001657) (lf 17249001657))) (node (node (lf 6510092319) (lf 1144008874291871788) (lf 6510092319) (lf 6510092319)) (node (lf 4228243487) (lf 810743593928343582) (lf 4228243487) (lf 4228243487)) (node (lf 1892547) (lf 16845438984) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 127552879132686) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 9076590809066900946982) (lf 4765048839)) (node (lf 1433647) (lf 810731499300306968) (lf 1433647) (lf 1433647)) (node (lf 110514207752328) (lf 123158187999296) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507057873069) (lf 16845668388) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745222791) (lf 1597475) (lf 140750642741316) (lf 11745222791)) (node (lf 31339638464533) (lf 8265105198911463276568) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309182611) (lf 7084369475098456277038) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347121) (lf 13153894427) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 118209782145171) (lf 109955994902558) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 7527136358968959959068) (lf 499755) (lf 499755)) (node (lf 761941) (lf 7896161332227578953792) (lf 761941) (lf 761941)) (node (lf 1711438234930479196) (lf 96766150443016) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 10773348927598900822020) (lf 1080962877555081268) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 96718788228421268288241712) (lf 1080962874132037662) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6778560549) (lf 1130504670935449612) (lf 6778560549) (lf 6778560549)) (node (lf 3326231) (lf 127553281785876) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 101165136543766) (lf 1204357)) (node (lf 8486322024707295297670) (lf 918844286085726280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 1144024264971190302) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 738675560569667598) (lf 7986798631) (lf 7986798631))) (node (node (lf 10268778629) (lf 3514795) (lf 9445615768031868780592) (lf 10268778629)) (node (lf 131403384971407) (lf 139648178307096) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 6715398563727063498796) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 16845684774) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161207443) (lf 918841536568459288) (lf 1153051255569743952) (lf 14161207443)) (node (lf 31339772796951) (lf 100066027552796) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 8855401021365870575662) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 1130533262130511942) (lf 16443662549) (lf 16443662549))) (node (node (lf 828746454143238280) (lf 12886237248) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056347) (lf 8855401011470265925660) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 8855392030659290234956) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 792710505600253964) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 59926672416805) (lf 1080980466318344259) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670170696942895236) (lf 95669054717996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760200) (lf 1130512368053829652) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42334217674757) (lf 3285391) (lf 9445777897618454413360) (lf 42334217674757)) (node (lf 1369155863667154990) (lf 8264925054926368129048) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1062970472097415308) (lf 7822284272944942678060) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 11812429872) (lf 1974385) (lf 1974385))) (node (node (lf 117108525703317) (lf 783712101566103580) (lf 117108525703317) (lf 117108525703317)) (node (lf 135801968418983) (lf 7895981168451274506268) (lf 135801968418983) (lf 135801968418983)) (node (lf 761931) (lf 9371864822732938641460) (lf 761931) (lf 761931)) (node (lf 17114783975) (lf 138005219033168) (lf 17114783975) (lf 17114783975))) (node (node (lf 990878240020267148) (lf 819749694678155308) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 17046683678) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 1130480481410842632) (lf 843877) (lf 843877)) (node (lf 17248952545) (lf 6125057700878335901710) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 127554355527716) (lf 13221666949)) (node (lf 103915728511117) (lf 6715317487938654404632) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874311) (lf 109963242962996) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 747687708499165220) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093893) (lf 3416479) (lf 9003074058645175894072) (lf 112710479093893)) (node (lf 12282405043) (lf 7822284261949826400280) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755400) (lf 8855401020266358947884) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 111225898279995991999184944) (lf 138001057972280) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 47830836387863) (lf 548894) (lf 47830836387863) (lf 47830836387863)) (node (lf 1405158271937314840) (lf 7527082315773431414812) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728715) (lf 9371864823832450269238) (lf 1728715) (lf 1728715)) (node (lf 16443580601) (lf 1130538761970434152) (lf 16443580601) (lf 16443580601))) (node (node (lf 6510092313) (lf 864786790463569966) (lf 6510092313) (lf 6510092313)) (node (lf 12953575599) (lf 918829986595848222) (lf 12953575599) (lf 12953575599)) (node (lf 1925283) (lf 1130537656016338952) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 140747018862606) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 108862791794726) (lf 13355786375)) (node (lf 26941189316623) (lf 918817891967811608) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839309448) (lf 116561655005256) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507057627309) (lf 1071946881670430756) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9597722761) (lf 89620398456856) (lf 1062958370958999622) (lf 9597722761)) (node (lf 93091568025198314593337364) (lf 10469228572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879364) (lf 8855256906177794457646) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153054011731837104) (lf 1130531062973005892) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 963870386017198226) (lf 116559171977246) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 417835) (lf 8855301932278463594524) (lf 417835) (lf 417835)) (node (lf 761885) (lf 8265105220901695832128) (lf 761885) (lf 761885)) (node (lf 1711431637323710524) (lf 108860778528776) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1026919682631049378) (lf 918834384642531382) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197695665) (lf 954863182198259742) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638241445) (lf 891797947766325260) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 6493992586751244533782) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 107762206408726) (lf 1204359)) (node (lf 7181033515) (lf 1144024264971190339) (lf 7181033515) (lf 7181033515)) (node (lf 46734412128261) (lf 1080976068271767582) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257863) (lf 1130512367651176462) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803497552822404) (lf 3342691) (lf 11811815472) (lf 900803497552822404)) (node (lf 8781505959783715651750) (lf 7084324427007554584600) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827885064449117683724) (lf 7895990184446622285868) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192058031) (lf 1130533259983028262) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 1008913529116033048) (lf 134156257230956) (lf 46731190542357)) (node (lf 65424767508519) (lf 116558702215196) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 7822239241346715402292) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 1130538759688732742) (lf 16443416757) (lf 16443416757))) (node (node (lf 101165338640520) (lf 13691805772) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575917) (lf 9372026939125384740892) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 9371909871923351961676) (lf 2089183) (lf 2089183)) (node (lf 70927023743073) (lf 8707754992490189996044) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 96768029491236) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 1080987066810892384) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821732469624815622) (lf 112161729380396) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404873) (lf 1130531059751780372) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10537246859) (lf 3457393) (lf 9445804919216218685488) (lf 10537246859)) (node (lf 12953460911) (lf 7084360455804573614104) (lf 12953460911) (lf 12953460911)) (node (lf 14966907023) (lf 9371810775139363586092) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913489) (lf 1062946276330831899) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 864780749122306076) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 6641611578635998052380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778267) (lf 9371954894725486215220) (lf 778267) (lf 778267)) (node (lf 16577781943) (lf 15838961772) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080563215) (lf 918828887084392492) (lf 2080563215) (lf 2080563215)) (node (lf 1564735) (lf 864785690750451742) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 1130504670667014152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564758318907584) (lf 91268994875406) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 135250937036836) (lf 1006706695)) (node (lf 130303739076749) (lf 7822122132363240767512) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120437257) (lf 105565330604086) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722712141) (lf 828752501791981604) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1171471) (lf 3539325) (lf 13153992772) (lf 1171471)) (node (lf 16308953267) (lf 9371810764144247308312) (lf 16308953267) (lf 16308953267)) (node (lf 1513271053890756680) (lf 6715425586424339398702) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507192107241) (lf 1130533261190987832) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47830836371463) (lf 95668450738206) (lf 47830836371463) (lf 47830836371463)) (node (lf 106115288719513) (lf 8855247889082935050268) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663131) (lf 9371954895824997842998) (lf 1663131) (lf 1663131)) (node (lf 135256306679992) (lf 1130537662727225452) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 303139) (lf 1080959579020197934) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 1080959575597105182) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 698140415009931276) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 7305649324896429572116) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 127554489745446) (lf 11208417415)) (node (lf 61026049810447) (lf 1080947480969068568) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679563) (lf 139651399532616) (lf 1679563) (lf 1679563)) (node (lf 8855504637150434525356) (lf 1153011674963247140) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96766553849992) (lf 13087473688) (lf 140750776959046) (lf 96766553849992)) (node (lf 103916265447589) (lf 819740897712521244) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262509764628) (lf 8855301942174068244526) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986913395) (lf 1130534361507938372) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677910037) (lf 123151745310750) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 8265042150715703230492) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 9371954901322555981888) (lf 14832804045) (lf 14832804045)) (node (lf 14093889002893308969022) (lf 134149546344456) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 1368103) (lf 1144014371850010678) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151792) (lf 1144014369366392862) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443547845) (lf 10403020812) (lf 16443547845) (lf 16443547845)) (node (lf 3211553) (lf 8560027923010472411158) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 548869) (lf 3260709) (lf 9445480645749396258838) (lf 548869)) (node (lf 88859811120685952352403462) (lf 963875879145463872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 1008911876090232862) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1130533258238197772) (lf 7449944167) (lf 7449944167))) (node (node (lf 1188989884648439812) (lf 3473755) (lf 8560118009296671146032) (lf 1188989884648439812)) (node (lf 97318524510375) (lf 100065759117336) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 131955623329876) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 882796796832153638) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11812307080) (lf 810731500307120152) (lf 15972810832) (lf 11812307080)) (node (lf 9002857885867424759972) (lf 963856087935860764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 7822338317239982850094) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 108862053679174) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677893641) (lf 139648916504606) (lf 1677893641) (lf 1677893641)) (node (lf 1564827) (lf 8265060165114212745244) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 8265096218100487585864) (lf 6510338135) (lf 6510338135)) (node (lf 141304358887615) (lf 6051198665889813790732) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597579) (lf 3211569) (lf 127553416003606) (lf 1597579)) (node (lf 15772016811) (lf 1080976071694614604) (lf 15772016811) (lf 15772016811)) (node (lf 117111747322053) (lf 1144030862041055262) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 1130531059349127182) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 3342697) (lf 127555160834096) (lf 9597722763)) (node (lf 1450033) (lf 9371720692151699734552) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 7822230229749414133804) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 1130504673351368752) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321931657363) (lf 85766403506204) (lf 8781713156148537688168) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 6420241642551826022428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 9371810779537410097204) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975162455) (lf 127553751547984) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269907) (lf 16107724912) (lf 1269907) (lf 1269907)) (node (lf 499765) (lf 12885426206) (lf 499765) (lf 499765)) (node (lf 12987084341976450695248) (lf 8855446078252865290324) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8657838145) (lf 129751768203276) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 8560181053094384680996) (lf 10000343173)) (node (lf 97318390292645) (lf 1144046257687216240) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430036103) (lf 105564793733166) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110461640) (lf 792718756635082774) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10537246853) (lf 3252619) (lf 1044936275599687736) (lf 10537246853)) (node (lf 16174686381) (lf 9371756720948718764056) (lf 16174686381) (lf 16174686381)) (node (lf 130856783528078) (lf 8265060173910305767468) (lf 130856783528078) (lf 130856783528078)) (node (lf 70926084186193) (lf 1130538758212337712) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7822230220957885309074) (lf 963856087936163868) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515577) (lf 7822203199355556839452) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 8855301946572114755638) (lf 1810635) (lf 1810635)) (node (lf 16577896681) (lf 16846323828) (lf 16577896681) (lf 16577896681))) (node (node (lf 6509813789) (lf 1080958479508570156) (lf 6509813789) (lf 6509813789)) (node (lf 4228309039) (lf 1008900880973791262) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 137997836746760) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 108861181181966) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3440973) (lf 792724799251415078) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 10200793112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 112163071557696) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 1130512369127571492) (lf 7315497005) (lf 7315497005))) (node (node (lf 1215997190170861574) (lf 3473791) (lf 130855037943876) (lf 1215997190170861574)) (node (lf 31339638579221) (lf 8265096191712208519192) (lf 31339638579221) (lf 31339638579221)) (node (lf 14295916691) (lf 8264952088618760306734) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363505) (lf 107757508788251) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 100615582834823) (lf 105557411520542) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 8264961085922410414108) (lf 12416622745) (lf 12416622745)) (node (lf 794717) (lf 8265060184905422045248) (lf 794717) (lf 794717)) (node (lf 2056427) (lf 675614716265152520) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 954862082686738484) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 954862082686615582) (lf 4362543153) (lf 4362543153)) (node (lf 7315693637) (lf 792718755963994124) (lf 7315693637) (lf 7315693637)) (node (lf 3326223) (lf 107762072190996) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 8781442895090918227990) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 1080969471201927232) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630403) (lf 963880277192015902) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 1107970729880502284) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268778631) (lf 3408225) (lf 9445561724836340236336) (lf 10268778631)) (node (lf 131404458762415) (lf 117657945423896) (lf 131404458762415) (lf 131404458762415)) (node (lf 42336231399437) (lf 139653010145376) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324271) (lf 91269867634726) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013707411) (lf 864774695835664408) (lf 1062977062656868432) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 94568469331996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 9371864819434403758126) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852679253) (lf 16845946950) (lf 7852679253) (lf 7852679253))) (node (node (lf 84122774184073) (lf 11678277678) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 8855392004271011168284) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 9371954905720602493000) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099733975230) (lf 90169349013516) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1089541) (lf 3408183) (lf 140747555733526) (lf 1089541)) (node (lf 24741897609229) (lf 963886874261880899) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172896167502018) (lf 1080987063388209182) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282160193960349040712) (lf 882790749048438804) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 140749300564016) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 7527055291976643887128) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062962225558880396) (lf 7379517379178834346028) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 1130512369932877872) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670547) (lf 774708756574732316) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 7379472334386467536924) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 9371846808334429126708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114783987) (lf 130852286480464) (lf 17114783987) (lf 17114783987))) (node (node (lf 85837127663780156267462668) (lf 878297596391964716) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 14362001438) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668572) (lf 9371954913417183887446) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358904033) (lf 6124994650483552600078) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 9076689887159191650340) (lf 11074117765)) (node (lf 103915728511141) (lf 6346382606463792283672) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 131953073193006) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040960235) (lf 85222218137622) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758603405) (lf 3219847) (lf 134152767569976) (lf 13758603405)) (node (lf 3691421747) (lf 8855256894083166552088) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 8855392013067104190508) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084153393) (lf 882806692436803640) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1237015) (lf 1080949679992627228) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 9371729701549977747484) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 8855337975369133785142) (lf 1827019) (lf 1827019)) (node (lf 16577798329) (lf 1130533264412213352) (lf 16577798329) (lf 16577798329))) (node (node (lf 4362313753) (lf 1144008871808360492) (lf 4362313753) (lf 4362313753)) (node (lf 8523341871) (lf 819750793317302302) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 1130531058946473992) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 129751902421006) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9445525690541763067942) (lf 9597689991)) (node (lf 26941189349415) (lf 819738698689265688) (lf 26941189349415) (lf 26941189349415)) (node (lf 1044945627757707400) (lf 131954281152576) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307900154029) (lf 1130531060825522212) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171591) (lf 734172511369134104) (lf 8707908145663846449220) (lf 1171591)) (node (lf 64325255864357) (lf 8855401009271242670104) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 7379517380278345973806) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 13154607172) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118209782145159) (lf 109955995164702) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 7822284264148849655836) (lf 499739) (lf 499739)) (node (lf 6241820701) (lf 8265096213702441074752) (lf 6241820701) (lf 6241820701)) (node (lf 1711438234930479164) (lf 9445525674049088651272) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 99517413499013) (lf 1144013272338382900) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744825) (lf 1144013269854748702) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 882790748511567884) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 129752305074196) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 8707691947592964833302) (lf 1335429)) (node (lf 1400875) (lf 918844288233209928) (lf 1400875) (lf 1400875)) (node (lf 42336097181701) (lf 954875276826345502) (lf 42336097181701) (lf 42336097181701)) (node (lf 6912794663) (lf 747682759824424974) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004101) (lf 3162467) (lf 108863462883376) (lf 13490004101)) (node (lf 131404458746023) (lf 6420241640352802766872) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 7084333445201925619756) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192090799) (lf 1044926383417786406) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 954846689523949592) (lf 1153055653616320592) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 105563585773596) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426780905495) (lf 8855446057362144362542) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 1071965573368102982) (lf 16443662517) (lf 16443662517))) (node (node (lf 84122707067016) (lf 13087801408) (lf 84122707067016) (lf 84122707067016)) (node (lf 9224227824150015983770) (lf 9371909845535072895004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 9371900864724097204300) (lf 17114603743) (lf 17114603743)) (node (lf 8658083953) (lf 96766418878476) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 91270471270436) (lf 4630585349)) (node (lf 59926672416781) (lf 1144030862041055299) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670172895966150788) (lf 98967589650476) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621357445551800392) (lf 85222083919892) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 42334217805837) (lf 3342703) (lf 8781713125362212110384) (lf 42334217805837)) (node (lf 1369155863667154988) (lf 8855220865286147522584) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16040681671) (lf 7896071249239915102252) (lf 16040681671) (lf 16040681671)) (node (lf 62129856946281) (lf 16845766704) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190661) (lf 810733699330375708) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418967) (lf 8264916049926136627228) (lf 135801968418967) (lf 135801968418967)) (node (lf 761883) (lf 8265096207105371308084) (lf 761883) (lf 761883)) (node (lf 17114783959) (lf 15570526312) (lf 17114783959) (lf 17114783959))) (node (node (lf 990895282651873428) (lf 864785690951942188) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 783720896249823262) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 1130493675550572552) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 7305649321597894688782) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 129753378816036) (lf 13221798021)) (node (lf 130304812916909) (lf 7084252369413516525592) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453641) (lf 112162266251316) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 1130494776941264932) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835717) (lf 3441021) (lf 9445795916415010439224) (lf 112711552835717)) (node (lf 12148170899) (lf 7896071238244798824472) (lf 12148170899) (lf 12148170899)) (node (lf 1513262256791060552) (lf 8855446056262632734764) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 111225898279995991998988336) (lf 12349300792) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 47832447000599) (lf 1597470) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719541) (lf 7822230220953321111580) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 8265096208204882935862) (lf 2056403) (lf 2056403)) (node (lf 17248886969) (lf 1071986461069115419) (lf 17248886969) (lf 17248886969))) (node (node (lf 1297071879068287000) (lf 954858789453594670) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 17114341567) (lf 954858784151683102) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 1130538755527983112) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 9445795893325266255886) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 11140726822) (lf 10134610055)) (node (lf 61026184060967) (lf 954846689523646488) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 117661166649416) (lf 1663051) (lf 1663051)) (node (lf 130307497500845) (lf 1130534359360454692) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879440525) (lf 83567380250648) (lf 127556637229126) (lf 11879440525)) (node (lf 93091568025196665124454420) (lf 774704900767727644) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544200348022960848916) (lf 7527136368864564609070) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153054011731804336) (lf 1062957274601717828) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 963870386017198214) (lf 116553870237726) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11584834534455200006170) (lf 9371810766343270563868) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305045) (lf 8855401031261475225664) (lf 15101305045) (lf 15101305045)) (node (lf 2089087) (lf 9127460872) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284114751620) (lf 954863187500105782) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 869299194305118384) (lf 963870381587218462) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 1130512367516958732) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 7231862349700968775702) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3359023) (lf 108861718052886) (lf 1335431)) (node (lf 11745468587) (lf 954875276826345539) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943860034904130) (lf 1144026463994478622) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257831) (lf 85221681266702) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3178857) (lf 1044931877553176624) (lf 1138699)) (node (lf 8781442908838841073806) (lf 7527046284777389129752) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947084) (lf 8264925065921484406828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114734831) (lf 1071947981182058534) (lf 17114734831) (lf 17114734831))) (node (node (lf 46732801155093) (lf 1080947480969371672) (lf 135255768875116) (lf 46732801155093)) (node (lf 65424767508503) (lf 117658213859356) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 8264961099116549947444) (lf 135804116164807) (lf 135804116164807)) (node (lf 1103514964915290292) (lf 1153030366660919366) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101165338624136) (lf 15033720928) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362575901) (lf 11543085086) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 8855446073854818779212) (lf 1843297) (lf 1843297)) (node (lf 70927023743041) (lf 9445624755439914237964) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 7305739405685070168100) (lf 2483200005)) (node (lf 90673421184014633310388236) (lf 1080987063388209219) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430052551) (lf 116559775957036) (lf 14430052551) (lf 14430052551)) (node (lf 15638257865) (lf 1130533258775068692) (lf 15638257865) (lf 15638257865))) (node (node (lf 11610988683) (lf 3482023) (lf 9445840948013237714992) (lf 11610988683)) (node (lf 132504104607919) (lf 7527082313574408159256) (lf 132504104607919) (lf 132504104607919)) (node (lf 16040648847) (lf 7527172396562072010796) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913457) (lf 1062946279485440048) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670533) (lf 864776894858919964) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 6715398554930970476572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 7379562420672666271798) (lf 680011) (lf 680011)) (node (lf 16577650871) (lf 16846258284) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112399) (lf 918841537910636588) (lf 4228112399) (lf 4228112399)) (node (lf 4362592311) (lf 900814488306286622) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 882790748243132424) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 792711605111881742) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 140748495257636) (lf 1543577607)) (node (lf 130304812884109) (lf 7895909108658213191704) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729259970569) (lf 109963377180726) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 1130504672546062372) (lf 7315742797) (lf 7315742797))) (node (node (lf 25840603750407) (lf 3359103) (lf 1062957271447371844) (lf 25840603750407)) (node (lf 16308920467) (lf 7822338305145354944536) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078755400) (lf 7084360467899201519662) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363565) (lf 1130534360702631992) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 47832447049751) (lf 98966985670686) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 9371756723147742019612) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956932425629850) (lf 7527172407557188288576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140753999036600) (lf 1130538762373087342) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 319523) (lf 1144009973803499566) (lf 319523) (lf 319523)) (node (lf 1144019871287656622) (lf 1144009971319816222) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7315726437) (lf 738675560435449868) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 90169885884436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 129753513033766) (lf 13355901063)) (node (lf 61026049777679) (lf 1143997876691779608) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 123158993305676) (lf 15772262603) (lf 15772262603)) (node (lf 1080994218401956012) (lf 1153059504323035172) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9530605704) (lf 774708756306296856) (lf 9445795924111591833670) (lf 9530605704)) (node (lf 101716973625493) (lf 864776894657314844) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 9371810776238875213870) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679219) (lf 1130537660042870852) (lf 7852679219) (lf 7852679219))) (node (node (lf 13745439023113) (lf 123158389325854) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 8855337961075482624028) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 9372026958916594040896) (lf 14832803997) (lf 14832803997)) (node (lf 14093889002893308837950) (lf 140746616209416) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 10846928735012479320070) (lf 900825483422752832) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231119024) (lf 900825483422728222) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 16845471756) (lf 16443547813) (lf 16443547813)) (node (lf 3244321) (lf 8781388851895389683734) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p34187 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x81294ac40d00a24a5294dc47d098d02360ef808ca53319243345275880e0c8c21e927f24ea217a94bc40f0bde01442319295894e10ca949c60f08754a460b5819ca51f1cbc2ed528d8b3a1e4a945c4630c8d226646788990b794a260f1821291872334461522183be0184046c6152441022e045800101194a1e1988212a50b185c8ff528381e20412940c227072d482625f810490a34824428527f83be185c102527d8c3e46e2908c1df030a0c6c908808aa4f709d41015279908a218490c5277851a46c212ac2e306a5092612a8249072d49d64458814a4e7153c25551f784ee080a297c40f08ca47da296c52d0a9a14ba8a4c4e30a55145e2069148887b184c28b843ca4e3222c3ed526f80e202721a2c62700ea112a1a1c34307060d1201fc1dd007d49b60ef831d040a480431b526b90221f9646387e4a4d300540088170861f1cdc39c817486170c3c1bd830aa4cf166421f8526a4cb15dc931c5930b5545e60409178a4c304d42bf850c918b16542d7472b8b7a1cac44c88cf1189497e2ce869f0f1546161ee918482ef1e9c3cd8c8e82eb05dc00e8174a36b1ce48da525d83c2013c0f9525b88fa130a92cc10d0285495e3da85b08d0715dc2d5467f8d06170433f52558482494e46c881d917e2072928c60b0c69493e10c8284a49b18040fd44ff89fe157a925c3d9067949260868172a48f16fc2e086b2a48b1ee42d85243a2c200b2920d10722061adc8825145a28a0a12915c845114d206e915881aa47f17e48b541eb83ba00ec11c81eaa47b04340a4523b8b32157a84fd0a121461adc84f5239859e47d61bb91f511a148ae46a88e2825f04bc91552378af24772251c3d5094548ce2a19232a46b16542d592338a8e13022d9c40d0aee15e421b45b18b66150c2d8523191d6210e1bb884d108548be193922d91ca20c64658830a45715fc89841b9834a06e23c3c78724530f543595227894e19e2912c4e50e15488e0f28221005947fe03191fea4430c74102521f87aa0fda90ec0ef0209215e3ea87c18f82215c21d521b803e176a90cc6170877101c21d428f851e1e1c3595217880e01b421e48c1900e22d645a88c0a42b0b541cb521383c618942ed5211840a483e8a387d4a41b18940398210a417021c401c8032413233c3eb5207914620a64638828a40b18cc901c2032403451c44f4825919a2092436d1ed10d947fe203843b010e215c46687d49dc3118422a8dc29c833b841768e40a3fb01bc26151fb89ea47e646b8877919621da8fbc04b08691c162ed87650e0a157a8fac8e1107147ce1e083eca3e30e843b751ef8ace1db2210c405084147b64668856a3d7152c2ae84aca3d30c7462f51e783ba07aa52ccb6b1602072452c4fdb830e06040c68fdaa3cb01bc03a84c2a3c70e9c3b751e1880a178c22d8420a3bf1f8440251dd8b2a16aa01fc2ed0bca00fc0f6483386a620344668832a3b704340a251d98afa109c25651d787ae1d8c39787ad0f1d47561d586670ee5128e10f82b90541127624e85350945474e2b185a6a3a315c4330913ea39f0f5c3c84db39b6635f43cb8d7a9b671e943cd8db2829b120c3b3859d0d4a1e441c28658828f051c00a814c8803078402485ff060207e21ffc40106f20ffa8e6c0550861472e89b888ca3930ae48b251c787ba1e4a8e2c5f50c8d470e35f86070c6d47062f281eaa37f016c8dec1e3042146e60f191b8a377078c3158210a3730cbc10951b786c21d7a8dac3db0f1946ce1a0852b05aa138c0a551b183c6187c10851af8afa12c28d6c71d0eb946ae16a833ea35301540a44835a33a20d23c9c7630f2520de45a8836841b078c10651a7881a078402b802ca34b138c2af44a58bf2129421b51a38afa157a3f4c8cf0fd122c646688b0a3434674450519f8c02015c2194855911621528cec8cf1005202e08783968f931f2440540af835202ba144c289050e0e5a8cdc579233311f4256519786fa0a828cac02302f1464e3148212a323044c0b8518f821a05c28c6c3b9036d462e24080ae827f04fc097802ca31304ac09c802c836f15fc0db51878afa142a8bac1a522e946163b1859d0d621e4210ac1e30c5608528c1c3b307f9460642987e1918e1f828bfc369152945ce0d29172915b231c456517d8af212b28bdc8cf10a145e6315821290f3238443c517791aa206a43fd13b111d21f644a887e8f9b1f3443e51758b0245ce1d981b8a2e321544458808a2df0ec48af47f18b021fc23c6c7630f1945b642888cf114145ae327867a917b22f436b51699056232c46b48df843e0a72469c7d111b51f2e46986630f9622ec36d48bd91be238445c47cf8f9e22f28abc3a922ad459e89b88d0a2cb0ec41fb516386c644ca8b0c1e503ce0e5a8afc21f04cd1fbe46a87eea2bb45441f6515b89c2147289ed13d0db545663318240a2af15d43318772a2ab0b548a9c21f076a0e5a8a8d13b1091453e1db8133226145362ba8770a29704ec0cf51498bfa10d28a3c8cd1019212e47583ed0fa71f4c42548978f82225c2de51458f02239c411c8bf1045207e470881ea2870434016514189c6143289fc6d70ee644f645d913b91aa234a3fac8e10fe944e647487fb912a1fea89bc8e111bd44d61bd833ea2670ebc1fb47f1834a03641dc81b88fa31f443f841b7834a04d40db5131834a06da897c4830981) (ReplayFast.packedGroup 6 0x4c3e36e8646a61b31e463984d118f509ae135801500e205cc04a826aa61745b49835201a4024c1a96ec06725b94c263068202a60f178c319486d8c46112a2dbc60b0da210ec43684dc84d716dc038826b208149ae0338275040649ac0735135a26a0fe2951c49523c14a563b087030ebd49e681b927920b949b694a9218a0c3178431c504d8bf210ca459c60b0da222ca81ac6d10d9641827dbc54d0aaa130a7daca6111c23edc7da903d1f7240dc93690569f6f17cc81d90351f6e41241f3827500ce1b2c95186050c221854323904b209e1b8c3a390510ed24132982c0bd00594c0e3dc83fea5c7238c89d9156a5a715ec1db81b8a58f1eac2d852758af606d28c9c0e524d6080a470d04508aa41522dbc07120a602740c788e1020616dc0f1919311aa131431291bd251209b40b1927514c23ee4822905d00d2184c21d885b0fca039404f8999005949d6976840d005a030424284330862130c2fe854d0a1916de82985b724ea3ee481b9045207a4b1603492b9a432185c13a929590c2205c101527594c245547dc9037208a40f482b806924db185c1f382750d964a8a902d1dd0b2a4bda470c07111c223548e0c4c523170a348acc6252379238603880fb013a063c1a390530b6e131497681b511c2224c2f985f1061629847ef8f8f20b606b41788b5294c34114227904291c33f7c7c79055208a06b422a8b188b6f414c96688cf0b6d22ce21d91ed113e18da42fc7b707fd205656c8a7b038a29822dbcfb920aa40dc82e8067011a1834033881510be16dc8228455087516de8a3889f102222cc306844b0c4616dc82c48d58c56112a467c61d089523368ee8595252916de35e827f0b6d232e306926c918f183490248bf8bbe4b4a454c60d25c5227603092c691370eac8ac489580ba4b72449c6192315222e35d92c4911301b493a443d880e10f2443c06d25710a3e373828e909b07748e041ed83ba07b20d7c1a1035d107e202841e884b101421241c183460702103c1df040d07fe0ef81fe8407077c101420183be08023f9c84d0fe520fe44a883e90d722544494845912a21aa3e3c8450f8d1f9e42287e68f8b222c3e2485f9116217a434c8bf10d120ae465882a907b235441e47c391aa1f0a432c8d510c91936470864c91032384440482d91c220b2437c8c710dd1ffe46387fe8fbf233c3ef47bf919a1efa326c8a90c9916f644e85bc910b226c2de4541910a1502441c8870a8122064408540907f22242a0483d910615021bbc83d06ed20ee41f83768f8720ec1bb400f8f86003a3dfc7bf001d1f163e2800e8f8f1f1c00753018ba219ea953c1a5254d4a4e0349292a4ff01b493f4345881e0d12926c1e1249948360f1920ca44b1d9491241eb8bd207aa92fc76324bd48660369218a39b10348e651c987aa47228e7c763239d129620684a4a37301f48dc52ff8c3e471208bc1a7022d1c2e3b2870a84530794114478b8ec61e2a3c7c7630f1d1e463b18790841f078c10741b3834a06ca0dac1a5036906ee0d281ba83f707840fd41f983c207e20fac1e103e907de0f081f6886310342184437881a10da32cc7670cb1112e207844a85c3079c17041f383c207ca8a6c3ad229910ce2068432885f1034217519380fa464a96ac59d25a94b3631392cca4fb01f493e4215810208528cfc40d233d3ed6034806d1f694bf61c58385067d084601685cd04214bee3f1884ea5f301c4135c19101390996132837d04d54bde2a384c6a57f078c95f52f58d6e18ba14bc54106ee0a5c44445b78d2216dc31852f38d7e18c2978c73f0a554bbe0788102a5db150c94ac547098545562fc929490830f648aa4297912a2102109c07303c648343128293052e084a943c073250d205e4228816a5d706f405080e28427084c195c32b072d480e0ef91c304ee480a974c47d096148160ef82770d7e4812973d2010c65471e2cd91c6a5cb01cc04e52e3811a480431a519383c60cec8c9528783c64a1a970c88f10eb235443a45038a0613fa211c405084508160ef8204a53b077c306929c90af182c42b52df8c1610ea8bcc1e322f147de0ef91f6a2f30cbc8bc52dd8c1a49ea96dc5e30c0e1afc31952878c524a1a96cc6510abd1f6e452888b0fb6021a915c64f0cf11f763ee922b0c654b5e91587dca5ab1ac48e352d38d8a18ca958c19325614b4640b85bd108a2272967c4bd0abd4b36207807f0a4a112a965c57d0a19203640688cd0faa0212964c73f256d462e37286469157233c45544c988fa157a21ac40d0be6012c21a84330afa078c1088213013a191c8c584c925921d6c28686e90aaa139c25880c100594b263a887150bb61a5c33586f489930cec0cc44c5898a153c26452c7863a20cc04647e3919a1f8a459c8c711654b1611b85e709324a62961c82505654a8e0ef92a28b5f165c2d752c1837a039a95fc0f1042120e6470883906ed4af61eb87b107f949ee0ef927a8fdb21143f652bb8bde193c36e867ca5730c6c93f52b783c645e295ac73f0685144e0c7809c8a1f143c2a28512a4f3023493c8816a5670ec413052b1808e0272957c73f0a59462e20685f3086610d4095802d044a0304074918aa55b103421a52ab88760394954c7e510b54a9e2bf81b4a54b15542a78526a547080c15a8825904a2032950c37d05354a7e0de8ba88fd723343f5529d8636)) (q (ReplayFast.packedGroup 6 0x72c0df81c70006002c05280a3066649241a883971fbe0e6409282e709e20a5a459c5a520be01a421d8613253d1f9e039861f237a09b403482a70fce4a4c42d87e501ca028460742b5817200e415a81508fd701cc8e047e7a07a462c82c42b580d2414c226843900e6470415a45078a0e10da15ad03d11664152109c439098905862e486788173054405c8ff51fe61f9c7338e6520a61b442f1803900e6113415a9287209e182431788a1113e45ec3f187eb04d63e3402284c50c4a4834109928904da0c441978ff900ca06f4070809f0006002c8f08161090e124c0be90491fba097c0d880da856b1b44039844d207e18dc1f388a310520ad4136827922b2412a7ffc657015208a23f3d0530072054431586d10bc601cc2268fff208245e49438ffb237a417413686091fee1f9c3174fff8da211341f38637114620a443782b5056e136426e82790456121c24985a520b2415c82f8ffd8dbe19fa7fbc06525813fce0a88ff31feb411423390549fe7054405c803920a601cc226903d231603ec82c8f8f0d7a09ac24a80e29fb31224440403980723ee23e3c8a7260d00e681b8151089a1f1c9628039207923862f380a1007a08dc05d918108411f1e81b81510f8e23827d6c7570b61238601c815120a611344704c5f8aee4772470d03d0c724152430c49323c1038e99684d881734114232904280733ee481b803910c2054422690532432216c43787e510b21f7c03388e101f63e3c050803d092a02e407181c709ad2386234904290c3054401c87c788ce411201cc0391f7104261ed83968073317c0a89053089a40dc82281df11c2019c203921910b621843f287c7007203ec975403980e2064407d8f8f014205cc924810900723f7a3e3d037243247b444f806720aa410431b863524f21b342f0905f0e8a416a01cc0390f8d3e262ef86c30c5d3e1e2fc843698bf317c81b406b80d64a7262fc15108ca11348299055208618342f18635114245ec1358c0f81f63e3a45bd2dd0da2480231cd2dd0da2451c31c48a7913e47b490c47ed8bc618d221ac579095505460a88073086a027402288d52649136e2f0863484d700f495142078da218da0a8cfb902a210d413584db040e31dc3f6415182a24c8413588b71ff1081e81b826b086a136c0a89321181e01a482980fb0c2e486442c885b10c245ec3f2881718be3f64262861911261b942e088a70622081c13686b30b3a1ce41ed878f0eae0d0a62fcf890142039413f8fff112617742f98ff7007a4c42607cc771ff105460a8826b1f5a22de26d8c5e82a309ac26d8151181e22dc62fc43518ed303e21a84db18ee10d407d815109b609ac7fc8ff31f1201a490c80a110b61f940718a8b038607249768b1922e631924b6c4d90c66121c7fa415189b610d4135905300ea0274017804b008a011c62f80651fb206f4607896f02a225b4050817d1f0d3f660de8a7298ef2a2c63b81551751317e7fe8ff71f123f6405084952625229e63b815718bd1f9e3f388a6801f003c0724fb5809617cc21948e18c1a185c823487184ea464a26dc43520a621c426d8fb890e34ca402592e489b710d47da905304d64ccc4709329009617cc21984871ff601940de931b207a040c8aa903720ae09d436584db0b4a1d5c82f44db81ce136c3f38870a637414c98d88e0a6674ca4025931d80ea02727dad053265209ac21a933320824c7408191551f694c76829931d11c14cce1a283431ff640dc820831b030606f453752b9876644c294fc74b20b91fb603487ed1fe510d621a8fb89feb1774219443584d610d494f8ffa916f3fcc0338ff90fdb4ae47fa4435a0a64ca47dc87ed116e064c21a527783c600b221ad277008a414c47085f3086641048aa84c524b618644498553086a3ed2998c4cd18394cae0f18625251200b4993c2db022d22de3f69277008a09ac829819911c217cc95684330afa3edc3aa850c8fdb49dc8aa804504d6414c03a8345119e2354436844b0c0a1fb40c985170eb91fb60bd8fdf1ff640dc08581bd20aa019482b905d20b21b0c324832304fe1a440b087ed116d4c4e99592a292db038c4b6800f8fca003a93bd2771f714bee2a785aaa4ef414c97d932126264ca413584c5011e040c93b9327206d4cbe146920ca65b21bc42952fba62609ac8298ffb00ca410c82a8f8f25d600f497d92a2a657460405c532994c201d4467904308b64152989d3131f7110d60398434a6274c4c2f99321098a224c0815315886610c42fe850c8c73227c31bc6390b6a18da989d313262a09ac0478103098a4c9c8c59036a64f019c822921910b61f949754fd99f1206b47ec52eb9f1e4bac7fd5325a382040a991c5f925d1145e2838516a62709ac98a8075068a21b422585bf009610cc23e84c70b2a012c956931325624a9c1b4932318222c040e98bfea64706f47fd532180ea233a98fc61909894c5698f807300ea007c02593150be64ab4219857d081a414c99084c50c32191c36e84b10aaa19542ed87150a1a064c7da9040a6434c7c03a931d26294c7e0819315119e4c762f9931b9126131298ad053262a01d447053159f72414c98a88e0a633120405753179cca399c2af5315809609ac225834511aa16fc9569313256240dc7ef92a706c23fec0de93150646417298acafd035a3e3a989c1990a0e1d72988c4950841) (ReplayFast.packedGroup 6 0xfda670c0cd03664e9413342f799c2296417b93951b1d0bde16183b1038e159c5c081b7019a362c0d98119026604c469783a70e2234043ca877111ae20ac68183f7070a0f4c1308d5103d20b3c17b4d03868e0d7417a82cf1aa134061d883fd070a099c9b7826099df44f43b64ce194b24e5c6968d8d058647241d883ff07ee1e541c283d31b0233bc68281c70ace2d0c0db87f1019a340c68081b304c2198408c813303d2338416783a70e224e843b94d8187fe1e542c883d10d1a1e04471913b1b02071c58c93a70cb6033473453a79b020ec41fb838507060ffc3ca91ef0e1a478c06681b31cd24e96130813126df17ec0fc4d8187620fdc1c183ff0f2a4dbc6c087f101a22df473483ad0aea4e4e32d8772a6df15c433087730eda0eb41d3870d16fa34ac8f1c133061136361b48a589b130ec415c936e9a9f138c2944d2d94b24e4c52c939707621e541b487b71b1a0b0c0e383f716fe0e141e981b7019a099c1308d4f1b1206cc32d81e9023204cc69682cf074e1c449d091e2a74711142ed53a191ae20ac17b539f819a06ca9cec2c527371edc9ccc36907fd4e5e52c93958f724e4e1b4939185860ffa9c3c7970f014dee09d8308a69f1a3445e4a5994b22a2a5bcc8db10d6169a539d13b23dd29660bd81c90386072c5398a5916f24dec5be80cd058605ec3db83fd070a0b0c9a7537b858605ec3dd83fd070a4d3c0668b18a69f040c083826100de4d7a6b0c67501a2099a5bccb790fe22c625bccd6116f24d3c6c04d61a6f635849c3934f16fd4e1e2c883d1270e4d6458c5387858615842bd87970cc24e1c3c088e322761dcc1d38b530f724e3e1b283fea70f1a143468b43094703c42514d6196fa36349ac80cd0a86151c2b0857f0366361c08c87970cc235846c687970b220f44161817b07ee47241c283d31a0a099c1308d4d0d1a014c2fd81530f0219e4474864f0ff6070406e80fd013a01d42654d61868e0d7c1b28d4d1a560b3c1d3871122d21dca52cca59270e15ec6b0537b85864dec6c7938d87ae4e2e3d683fca71301fc8c7537b85864dec5c0934f819a4d3a45ec8bd0f014e1e539935914b129ce1d883b914b329649c381cf038a29ca9c3cad103862ffa9c2d25304794dce39482cf26e54e0e1e9835f07f545a68b482f4a7030e2c131537f89c614229bec38504c54dee1eb87b307f94de60a09130a6ef20fc474537590ee13d29b9d2310f054dc615e936f87aa0ff29b6c3d505414dae394877ea59f4b3c24d5369874615ac05b9367824206ba9b2c5770b594d8e8b3877ea6c3187c107535f8092027243ec87d11d14d7642288daa6b73f340de9026a6b303340dc535784c24d561118678a2670f4c1ab9132a6a7014c0f95351979202dc58541f58bea07d29a7c57b22e54d362bd81b8a6970f4c1ae83faa69317d402481f6a643119c9904353a5520bbc1a9534780ba02128a1c18b0082200e401808a907701dc8a145b58b6a080a411c10f05c10ac611582b0850b0a14411883a856b18342f282b4910f221c18d883286a301e41a85345907220641205343809e07da9a0c83911a21dba945c5f325154c463009310a5d7014c975533f80a617fc18181f8a67b21ec28c533b80a210c291dc5e524754ce63008057086d4cde8208086a66b0f4c8b15041a4e24102999c82905654ca63058459006a17943ee46578cae08a2992c5e50c0e1afc01c923aa63700c402e8086a6270c040fc531180ae4ab23eec7dd010d4c2e13f93088a2f015428b52cf90d2220a25cc4b9259d47de30891f6a5d717d4962c2ff03f14aa617792a8a583121c95fc5ed08414aa62f581eca547183c94fc03123fd20d616a834086a720d41a9529d810e483c10152938c3e0d6c107527988c610ca924c86f09b14836033920ca47700ec11991e68083010417681eca41b0284438520790ee1502900c5ff03f146868d08636a08f010c228904703d9470616a83d90681464e1599181a40e18da8b6c5430a55417606884aea0b3059408b504f8bea07da01cd19d0071412e7fc92aca08f46744509250a083229431b503f89c648ea7fcc57d25d13fde2a685aa9feb229c3194ff385da00fc41a83549fbf4a248de81f9108207da7eec60103f139a61d883f71ccb0e141334c0fa4621df24b6c60103ed22de12881f691671254639485d8b324a6a42cc133105f0edc3f5c58122611f9e30688b6896b20bc19344af895e151c25a47e58c2e01b413b926c8b4718ac95f44f18cea1bca26ed19908fa135e2a184c0887b182c22a843b10b647b4437889f12d90d4614c915885cf4c2c13542b58da218ba14bc35d07ed000e0018fb8837f121c33c415187a60fe2092c243103a20ea073c2d50609039631491bc8173089c2ed40a5a2da18da01cc8a10c5d000e01c8003250e02e4034807302a2113415a861f24fa41748de8ffb04da3fdc954843c8017154c2ae84c2800702e48298439007201cc0a8844d056a187c82091bd0006002c81e83e7098a029482f85b107fe1b4c3518d7a814b01a4371874b20ba184c21d885b10de137426b86cb090e415c051c5ef2455002e21c87ea800700e403982b50c3e4a2418891bd07b209b40a88469208641047368e6b1cd202e40349053087211342d085a30fce40f41f3809b098a0a4c459885910b621743f487e5106e3fdc07380e51ff6))) (q (q (ReplayFast.packedGroup 6 0x10347954ddf9bbe50d47024ebf8aba152c2584ddf846608dc7384dd986fe0e44133855d0a963afc6f384b11bbd1f061bf839104ce15740d3854b03521f0475f8de71bb2396411c8ddf288a12ca6efce590472069c0d49433093251147544dd986fe0e44133943e8f830dfc1c88267287e0e1c1bf839104ce50dc3e0829b1dee15740d3854b0352376411b9443135e00b420684b32866126474382751c3137666f18dd91bbe09d411a89aea8873bdc11b837f0722099c4c5543f834e06a4a1f47c19dee0dfc1c88267286e15742a584b1097e069c0d49443046e50cc7958497081a469c7478f07005a414c30b806d0b8e07ac2198801089a1f02a21c1a70352510c6ef823528663caca22c40d131600b2a21c1a7035207848d3802d1e562672a20d20f010d50fe0fb81e10b8a00b2a19c1a7035226ec4df802c9e573cac24b84931bdd3cae6fc84991dd13bde1bf839104ce069c0d48e051dee00b40f08e710466262a77bc37f0722099c702855d0a9610342598ef7286639c411989bf092a3caaa1bc1a70352078c01685c5286e3814a1e81f71ce150f6119898ca86f152c2ae840d096650f4a1b403980722132a1ec54b0aba10342598235137e50f46f784931bf150f62068499092e3ba2a1dc84d287346744508630a86f17142069437046e26fc24c81f71cc150de0fb8dde935f069c0d489af135a00b2a1ac2351bbd50ce2e281f6a86319ac33885daa85f17e42fb8508a85b1d9c32a855e86db0894150424581aa06ea11fc24506da08faa15c5890b16302aa14c0ef088e13129a6c3b701624d32a05c7a528154e862b687110eea47e45d4c4e109f12b46155868d216d2a2e0e581cd15a10bde5458ba905ee4e8463254278e720f6ca12c59d0f1d508e099830aa843150c2a393daa83f0e74154940c891314fc24484f6a83b1c3427c541b8b32111c265541987ba0a8e39b859b0f1d0a7e1518385053d505e2cc81650a55505609a92a69a5f0edc697541381e21a8c16082a0a8231ea439b925ea81f1cdc96a51d58aca2de48ea42f795162ea417b81c518c9503610c8240a81302c407f4b6b8d42502217bc2f717522a2ca028b6aa8174ea43b953bd829e03740e053b7826a142a5bfc79511892dae5b58b2f073a0f0c92b8b7f0cc61e949de93b70ee54ef692b93bd16fd50261ee8790a7db15ec8a74b19819e06d2545ca8b16324fb29f7c3d5053916b62c985aca7db0da49f683ff0f6e31ea9f6c2c918f54fa62758116a7af0da49f653458a8a14aa89cc59107a21ca489c530d875e0d8c1fd513f80f208326c3c2ab0432199405b82409aa34adc2624d29a59a235419f4d05a7ae235a660c68d195f0f442c8878097030b9441c4b1995162ea417b924506d232bc3ca87ad163233045c08d291a0a0eac1ea82bd18fa0df46c388e3227635426c3c59107a24fbc3c04d518cc61dcc8ab856716f9353624280ae99830da41d98c4918fb0f5415e83f6963332bc3d68b19076606dc8ba8c3b18fa0aac66085670ada361a657c369195e0f5c1fd83b31631341668281c7168532be1b483ff057a32bc6244d2f826606ca657ccaf0ac20da41ff82a7163245d463e8cc1879a16443468d2f19821e6465f8d4b8cc222f626888bc9a5f1a3435a866307561e5c986913e9a5717ec0fb4caf86d20ffc15e82a7189232bc58c4d299982071c5974b819702071c6c74b1998f2071c58c4caf879a0ecc8ba9131269604cc6948d4d1aa232bc6a5858b0f3a198c9f44d29837230ec05883cd034608643318d2907460b3c9a24d29879a34ac6978d290b161e749f4c4d1269d4da61ea93e88fe70ea49b487110fe623749f254078ae21dcaa02c57b23b9500e10c9344a69f0aac9a747078e0e208a9fec3af07f544e60af878322720702545cba927fa1ee454548199072206411e4a8b9516072c63c53fda7fa2ea454581cb27ee31e2a00c36507f54ffe2ce91cea7fb2ea454581c316314fee1d99382a7f30b241ff53f78af623129fac2c910bd4fce3d69184893f127c29d85a6a7e30ecc08c81b2a7df1a1407882a0a7db0ecc1fd5175819e45d215fc3d5057e0ff29f5c4d10b4d4fa615e9162a7cf08641558240a7cb199c2b88774a7c715c48ea53e188fa12aa9efc2cf0e22362a9eec7a90d4246d29edc6a301e2131a9ecc57b0b5f1eac2d753d790ee13e29d9c485276519ce104924a8cdb19cc33685daa7ab025408353d3878a1dfa17bc2f717510a5e1e98296a7a3034473453cf86d24c0a9e6c3d707620b0c9c5538f8f6e4e3a9e5c3a70e221dc29e4c87d0a394e9e34691d0a57b0b1495e42f785ee4e9c63253c7877203340d9812702624d642a3808f005a488c67080f9015d4f1634f86f4a78715e42d553b581924ed29e0c21f057603c435883dd05414efe3ca85b0a77b234489b85b10f562e042c887810d0a1a345a193bb81e248129dcc68d0f014ede2b091dca76b02fc01653b381d602ba9d8c2d506114ebe2a784b0a75b122427a53a7838a4e9c58c53ab8bf24ab29d4c83f11b54e9e52c93a0a74b45743b853a1839a31e29cfc661272f0fb48a88772a72b4d7424d522da45a1dfa8b4c13b0a191ebe3d785b09b1b0ee49cf4d8b874e45a43b84d818bfa10ca52cc3b914b134b689b87809a07139c08b4d01841203b414d4a598af64d6217bc3b114b20b0c17b83d706d2) (ReplayFast.packedGroup 6 0x37744448e091e5648442f08deb0e9238326fcc60d02fe016c04387d5228e4c246fc827723fe3ab26fcc60d23fe3c5a42dc17f00b63ae47008e971ea200c4a2141bf82fe51c403c94731c1e06fc7888e011d2e10ee0189284837f51cca38931b1c1e3cf4327817f00b6397430591ff087650dc018885b0bf2379c6fc886f0da206fc26c4e5da8e605fc02d8ead1e0e1b44a3b4e0f9cba3c9c22c8f06911338046ee8de31c1e1164444531b8d6a05fca39805b010651dc98d80311c02116423982f6a63705fc02d947328e201e435a947728d24c6c9428e96a8ef3c446fa8f070062118499b54698c1611648ff4e4f9c9e116498dc4571e4d393e78884611e0d038670f8e4f1bf23a3c98d8031014209d4070531b81164c6ca3454759d1e09d470f547382fe01eca38c08301f951be221846ca8c7013ca31546d80ae4d1aa35c0f101fd51a60c08ddca8cf05ac0cc54658dd6187c719546180de5182a31c5fb04ba07daa30c0f501f205faa2fc0f9098551760249346a8b7069c0d485d30baa00b2a2cc5c90cf54d1e1298d2a81c303843ea520f84ea061418d9347241e07faa2bc1a70352078c040802ca8ab17b4021920ba416479a989c18501151f8e03080868b7701f4197820c82b34c4c0fc82ff0a1903860ef87e3228e080c0ff80e10b7605643df4e5d88ae3972a29c1c5163551460e38c00a897177c31947db9b7e1f6c774544798da4e865909333838a2ec298bceb11e5e47dc747530f8aea0eb43b952c3921a070c4b451bb810246ea78fc45725453c0e13b92c323ed3a6e2f78e378c324c3a719c5ef0c8d37be306920c90e3019c438494584ea263a0bfc17f128a0d440814a03805a103c261497fa4764ccc402494582fe0e441c385a31eb1245620784c08f8f0d840b594468b6f047c9d0417f820e0e441c3897f02fe0a747ac840f034e06a42db898f005916de0d2809517422c440e18a8282ff040c0bf8eb5020e38dc48a837f072209842db87c71289255e0d2895692ff040c2db837f072224541308e37020e3ad40bf8def0f8e3ad40838e37122a0dfc1c88261140615742a58e9b04ee3954119897f095a38cc7434e9b8aba152c73a823312fe12b477d8e33892a30f26f7c945140637bc72a82771ce937be119897f1bde3a5c7438e9f08b64c926f7c2771df63d4422d86d10c1a0b9a501cde304ee38224a2c55d0aa6152c2ac84bf1bea4c5c788823324761b4440288091052215415b826b07d63b8c78f89450dbe271a4bfc04b1d3525ce72a82751c2925160d381a9081a012c01645b78b6e10e471b81071eb21f1c4a2897308aa113c779497392e6025c17b4973834e06a44b9802c928b069c0d4804b005a25144b9c2f7034a026c4abc8fb129724ac0e18952928b115479b47c782fe193c1bf8391122a09842f7944a8cfb175434045b786fe0e4448a82611c6e3ad40bf855d0a9610342e285d3095a19f435a85b71bde378c22786170fca382495d87c71c0116de1bf8391122a09840bf855d0a9610342568e371d6a174c2e2867d081a10e42ae855309824aec36f89451d0e3bcc781806d08aa16942db4945892a267248ace370352069c8d3855d0a9612b40f08107009200b45018eb502fe069448a8def089e0bdc496c09b125a255c0e188fc923b24744a581c312fd24560d481a703c2012401691a70bf6245402481a5128a07e417f8e2f035a24b24a2c37f070e0fdc76783e7132d24560d28495089e25144b98a170136070c48a4a03881e041c1bf81a5070e37d47718495128a25cc0d681c3038a38cc48a8a0303260fda71bc10702fe069c0d28387035238dc0f085fb009200b40fc892d12ae070c0e288fd22c6265a71bcdf9020e3ad41c8837f04c2414c1198e371d37069c0d4898b131a00b271bc1a5008e3a6c71b47df88723d6205dc7df017551362f7944ca89f1b0426c544d8c9e512e36e867aa88b078ca2245a3a376168c15054499dde117479154478e7e0d02a22c5ef071a156432785db0eaa1d3c3855443810e483c8fb480d80c220348fb543f8dba19e2a1ec5ef02c2191aa1bc031006e37baa1accb9165a071c5de5433a3be02ea6e2c35b061136fe6df845f08c23ba26dfcdc508b636fa994c46f05ed4aae2e886808fb71f6c983527780c64ca27acc55d0aa61302795c06d118d01a603492aa9def193c90946358c1218d226fc1c709bd25ee4bd81c51411361636e922a8ef31de46c24ebf889e0bda3e4c5c90d0116f63e485bc98a30c7462848038d6e18c2108c80303d505fe75a82111e79021602f817f01091f0605080ba84230dfc1c882670422041c6fe8237034a012c02387c11c5e3a6e0d68b0e8f83152c2ae804b096608dc3e047dd80c61b142ef84590c161f72738c4bf0201397623084bf1e2132ae3308caa9c871084428c851010d3816365905291c312644704ddf8e2e0c22457c8af10aa10826ecc32f24d126be0d3817b031605fc72e8e43065e05c2412c27905651f0624c8c3c8c2309dc308806105662094101421186fe0e44133943f0f820dfc1c88267034e0e1c0d48dd91d7e377ca198211053a078c016840d1e563814a1e8e708423377ca1981a7035226bc77b92771eb209dc74d81e3042149de4d794330aba069c2a981a9092e3cbc2608277081e49dc7474ef7935e069c0d48e051c1209dc6f181e3005a)) (q (ReplayFast.packedGroup 6 0x376699184ac9b9703346974d85819e505263bc739068131266ff8dfd0abd280e2bc85a8864344dc3c0877d0a7a0c8441c49db898e151c2d449af85860ff24b9c71d22d1255e1da9381060d1e2e35587350f15251639b878a8a07015428193aa926716040dc48958d4a176a428c3dd0d421e323efc735251d141e02a85068fab177c97a45b5a642166423385f30a5e3ed42be84e30991137e2f9846324f2020495688cf04bb15f423e903e84074b9c10140d7838a359a02dc05b1b96518479e84df01ae01d400540d7889a09742ae81a70aa6152c0d4817f22aa16ac2ac840f28ae00b426380d71dde0e1c1c8829b08b63cdc75a8e231d261b7413a89db09a6277206bc38707220a6c0d280d713b625740e389328ab33c34777844f1e45137e26f82f704ba15740d385530352026c4ab8a0289bf0e442a983870ab201d4048807300e2023c14d8529189231dc7238e4504ea384a12ec011008a05fa0dfc06d09bd038607a84c281af51d4758405d808617b48f3405b9e7a06fc02d844d0bde38dc7ac80d7037e3cf42ae83910aa60e1c207945700ba05fc03d829b112a131a02ec05b089a3cf48aa944880b715742a9805b0982016c3ef8f3d037e03842f7864f0dba0174041841308da0bda02ed2271dc5016e0708eb501ae06fc79e840f28ae4a5c02d805d0b6a3bbc20794570352069c01681e104ba00dc04387d5228e47dc25f8d8484bb097474345b580c23a4a02ec40f01ae515c2da806100ba385a2dac387081e035ca2b839105363ad40d481a700b600b40f0945b01c206fc79e9297135e1b742da8e19128a3a1a2dac1e1037e3cf494b840f01ae515c75a8037010e1f5c3ea917b228e09744288487257e10844b985b490a306fc79e85ef0cf109760d281a91caa214412e945480b703840df8f3d252e103c06b94571d6a0e441c3805b00f60a6c44a9463135d225600f861d081e17bc44a49af9b0a26bc7749317006e51026c2c1a5035239d477d803528aa021c11587d701b645ec96049af834a06a436089af0456036c243885123ee492440848519caa3a1c01a8851257d26be7818e5528aa3a1a070d47301ae3ad43ef817f01c226bc02d8f3d037e17bc6fa8031010e1f548a3800b00f23a2c8fb8d851e2d038602d80211e0e515c03f807b01c126be243817f010637644d78ddd80f6040244ac64f0dba1acc44a85da935f05fc02d87df1d6a06fc79e8df51d3600c404387d910de26ba6ecd1eb0fbe06fc2318f0c935f513c78b47df8fbe00c46fe87df006a39aca318f3c8fbf1f7c4d78f3d037e17bc32786dd0cf2034433d4dbf8042486a4d7c17f0872002c03c92851d2522562a98387071a1564397878f0ea21c2a12ec4871bd5035e75a825d01ae3d623edc1d3039a292a31cc1c714ad035e79e81bf0022035c0bf44df8c2e49b212ec01102fe06fc12e80511dde0144a248061009e00bc79e80870fae1f548bd914723ee137c2108e6b1e82121ca2a822b2575137e0278f3d0bda39d406bc5ef0c9e1b7433c80d70cf509760df801102fe013c12e8e9300a218e426f8eef1cd63b5c2f69142808317b402044df8022187400c8f3d07220e1c26f4639802205fc0268e3889bf51142d1425d802205fc0289448837f020c79e81bf04ba11348aa8dbf04ba06fc79e844d22aa3bcc22e8f2684bb3cdc0df8f3d034a06a412e84df005e00dc01a8de71c11137e12e8e01037e137c31c8dd9081e515c0288ee88c7306fc70084df081e1f6ca2b8051009a013c7548efb0d7e18e23edce0104ba137c44a81a703521f6c8d390531e5e3ac474785e511111f6e3ed8ea8912b016c040807b1d62225474744df89be097470089af1bb33a3c0308eb1097e225670f9441112926be26f841304ba1f6c758488980c2231a3edc0831e5e181c35f8e8f00c21f6a26fce01081e515c0df804d009e178c26f825d0106482479792db1d61137e00888a1114a45ec8ce92710846022c71c84df135d18e67308e2f0bca3bec3038633114222948ce9271007e022c0428ecf02f6376472444df823e07b212ec25d037e014404182b588ea0bda12ec6391c02103c0df8f3d034e06a4a2b825d090e129c15a84df010e1f5c3ea917b228e37e48f08e611d0e078444a802d00f6378a26fc1a70352016c030802d03c2395215ac1bf0c72097479e84a7090e38042079457056a137c04342b59e7a129c24387d724e245ec4528df923c20ad474344df834e06940d4805b00c200b47408e871256254c36891e110a621bc26f425d9c02103c31c81bf034e06940d480db04560974426880924e2021c045805b02f6255c016425d9e7a06a40d280db04ba08ac20794571cb2395436880610c1a3c0c0438e750faa49c48a388a5112a4c1c70746399c02103c0df8f3d034a06a4000802f006e00d46ee94570da2383425380db0456097472a8f03111218e4707c4bf1bc53836a318e609c0338040df4e0981b609748294e019c02020c79e847322a9380604193289bf3121c2538eb123c23aa26eec1a5035237726f5c22b01b5379e2538ee8911306940d48efb111239d26f1c1a5035238644448e149bbb00bc01b80351d523964444c4a704ba036a42dc60d00c2480a0dfc17f28e651c403c81bf1c9e216c6f18e8b25463a7a42dc17f28e201e40df94731c9e216c03b805b0c1a37e40188de71bea) (q (ReplayFast.packedGroup 6 0xbbc172934087f30f4c1fc42f587360bd2a72c05304c14b4606a81b48403077c9688200a9c70e843b954dd8e625372a70c73109d2149aa6fc7310e7619b2a6ec73b28611c163138704a9b70f241e88d5ca9b308641d187c28eeb0e9c3ba40138026008c0a454d7a2761dbca6ad1770f860bac11e5319a2d6193ca614f1184320eac8bb87c305ca483a66bccd70cc23c4266bd31919ad534e130864f29a317ec33c54cf8e721e4a908c3db242153361a58326a9971eb49c147098e1213ac17052f78a864bdaa64c4ed0e15362e388856d023e362a3c1c58d0f05531e21f8472a98b0e9c74343f986be0fe2a5bc375059a52daa61c5bf0d6553060ab94b4a97f0b6c1a054bd8b1e36ba984c3db261152ee30e85daa9730dec1a05469a8d233cc1e58d18a84b1eb43c7513587a61eb439c91348caf0f6c39c87ad28490a5614a8656a6e70f1c346858d26e552de19f81fd050552d61e58729245e37aaa59c261296317eca5554af84120a6aa56c5f503f1489638a9224850f0a1c97e54ab809207e2a54c7970d1a4362936c73f02d649b2a53c5f504c93ad630f8eb4a94b1c643b04fdd80ae3f72a51c0b1095d480638c85da809f099c131804f24015286027804d06091ab61ce823c8d4f1a9c356549f873a0902a4ec3b72931526ea4180490609526609993431a5d4d7624e935d27c54c6e98d8c6ca633199c6cf40c5844a031498c54978bea17c4185549582ae054c6144d519aa20a7a8c3c427230d524e2fb867aa92328243cd8a42a91f08946a6548d83ca078c14e548b8f9e1b52a44d2530edd520e182948303ed1e0e394878284170b5438d871704154a063b39280a90f1aa435785daa90b0134027830aa897512c15051a58afa469232bc0ad0cad09162c083b704894f2e2cc93caa747131c262848327454f262c687291bd613840ab93c8a687520c9a18304a9070c142ff8308a9030edc09e830b009e06caa3fc307072e07a410b823ca8fb0c1c2fd8f16a8f7105427a853f09353a4e3ca8e92a8eb51d43b94321879e207c190545587ae5152a3cc3c7107151de2be84aaa8eb14cc3c054738e361c5c34a5471888a1302a34c3c7079e3572a30c3d723c1516e1e683cf1861515ea2080e506810c5618a8838a8ab1ec48f0544f915a228aa25c6af25120a6a339c1670ce5512631286b29e4f13a439887171e4d511633686598cb2176aa21c6b10549510616a833ca86f0ed409e80d30365505e4689407a26e37aa9f2c5430a8e132a9e5c47d0995303e1898c0ea78f10fc9dcc59909814ede1c58260a4f318a493c48958b3a1e2c44a8790981f0f1c18e827b181d4ebe16a8739067d4e4e150829b0c4a4e060399288a6f3163472741418afe05029b5c69f23c54c1e2cc83db0e824c1a9acc571092e1dca9a7c58125d14ca63d491e0a5eb0b5491388410eca4bd2991c7a514794c6e548834d18c123064608712a62f0b5c0868304a6170e843b853098e821e4a983c69f0f254bd616a884107b21d9c10552e78b32235296dc71d02760c2a960c64508e54afe33a8264844f089c32c52bb887e11b28f0c69f23c14abe2ce929aa54710fc2625297a56e14b2947c41509394a2e0f38efaa50b44ec9c9527b8a864eba93cc079237949b61a191bb255d49363b38223072d489e1da81f10e360c1a90dc685098d0c861908282a4231e5439c9424a41f198c10c823c9dd30364774520383e21c6c18551e38f5246d28f0c59d0f21471e2719260a34f1a149465153834e0b5c8a94245827a09128b4c79527c5450e0f48304a08f04b409e802c9f6b25b42874f5987820f0c5ed4f518c4a3d0603e91bc9e6f0e2c1be839101712bb6576815f14f53cbe094802c9e572b346ac815517f13c9e16c870a9e2f0c1c1848a4180a607da51eca3d1482176a788c663198d3c362b88575170d3c1e39b91c68cb3120c32c4efb85ae00b2779c6450de13ba62c081ba9dc70a7475a82a09daf014423a40b9a2c202e41cb4ecf87860efc5fc4eb9809e413a756c3c11d593ad603c92889d6319143d486f69d5b0efc6794ea9881a103c235473d8e7a0c3248ac41112290836039820c85f30be41cb4141828206ea74fc2ff04c91ab635685da9bf315fc6fc4e978d3e1bc2749c73924bd3a3e39c92d49d172074a0f48b7809e22da707c3b71c1d3a1e33094068d3725b40fb804908e9082e2ed869b04160cfa39ec38b04d11c3e38788988d371ccc39e85da8d2b1a5434d85da9d0320741204e75876e44c2735c599098d1a7621f852c8d2f1a5c34e85da9cc30f3c9a74e5d9b964f1a4edc59513b53966030920e8a6b1834a2544898a6a122272ac5ed208d0b9e22d82e68fcf116c3f34dc58e3a3712727c3cf2771376623e8dd89c13161c8ad47d58c0e1f5226fce0909bd39262f086348b6f0e9c2db4e4789d6505a722c4e3276d021601980849c730edc8f14d61858e358271bc061261538be033927a9beb16446fa4deb879637aa501c59514051e2e2ce878a9c4715e49744e1f80864afa70cc56d2795385e30e928a9c2b0eac9f24e1387724d62707c57f26f138361d981b68a0f17f42834e09881e515a4b6c05712d938062348fb491ab020446a4dff80ae49326fed19f22aa09826fcd1310372029c09f4dc585aa05046e24df587a21dfa6f5c58d26d5379e399873d2861378e2cb83db0f1d) (ReplayFast.packedGroup 6 0xc3416383f505821b9c1ad80ad017a033c07b83b725ee1314207954d034a0f7c8b0953508863192056c3b701fe06e491983df01590c36ab186590eae0c3408380c7019e041425f8e0f08e610c4a9982f6861b19643ab87532ac61bcc08380cd018e02f406794630cfa0414077830ca75f0d6c9d751cf8792473a786c5671e1937161db8dc481e703cca47540b85be5322113c6a9044d0e461c8805b0cb60dfc1334d298742502a670c3b919c124a603f8d28861b55841db904725160c3247cc3cb19d9196632c82c72a1a558a479c8f31252074447c48f3838e072c479490d961a074453f46598cb21b9c96d8107020a03bc0759485018e1edca4288fd121a51cc17d5485aab2299c0e88af48cb3521416492db0cb203bc07580f70c720edc0d981b90a862454823890d921a254a32cd48505921bbc37692db098a4bdc07f840f2abe110c31c83b7017a031c067953505f6171c32c555fa90a03fc16492db0f52557c3ca8c6598ca55960ea9527839a299a632cc711872319463385892a21521608280eb01de041ca42840f2ac60edc06380cf05f64a2c3a886f32a4e4d0aab1c7b725b618e2a42c107098a03ac07787b725b65214aaf92330cfa18e473a90472ac317142e98680a90b1edc08384c501d603bc96d86f30ea25214aafc0cf0c715216a4280db11fa0beaa93c67d208e549aa95c40f03c654aaa99d53328a255767b9845b1ef1556e88490e908ba3df2537ca6f03a22bf2aacc1c703962932aabc3ab0ee124360e6890caaab131c24280daa5b70d9ca9e92da9f6b04ec38e8fb50d35554e2c4858b176954861bc834092d354844b4405983de016296dc7b70fb51a6e1b392da8037006c00880da8cb3103c220869b08ea1964283830485af04a416b55518b12162c2c38c2caa9f0f7c1cb554d8aa2156c26354fb8b3214a22a6c54d29f5552e03f844aaa9318ac2ed465983ce1962aa3c05108655516735844a8cb30e2c16c86588e7b1cf421854458bb6088ca2255438ee644ec1e2884907d955062df844aaa7f0e0c1bc8306aa7b04cc0cf553b80c2232aa9cc5510ab6130290fc3af243d05061db8140a64b1184992553788be437247ec8fd03aa265aa9ad047226154cea9990e308a643daa99c45908be436aa98c5650ac6341aa97c5fb0d0154b698884aea9bb103c31394dd08950b5e27582d6aa5718aca184fa3846a08cc7d155298be217d4183522d827a10c2194c3cb245a0ca239ec0570e7904f61db813d00a206ca955c5c325550bee1db928b06120c1c0f09046815b0edc0d2807b081e06cc0dc82fb0a920e5c8b080ad208d549ea5080daaa4b2f143338c18aa47032c0165059879a311a33ec5c70cf90b5e16b90588f9316fc3e447db8fb607340e98af492d325a40e3893caa4307340e98924aa3f263c154898aaa3b0de43c9551b812a036c08147db8fb62e9aa28d0f3220611647bb4aff95fe51445b64aff839a074c58147db838e2c5a31cc7db0c721f6c53881d115fd1f6e0ea87da8c73072c31c550b8bf210ba797c0471e5e027217ed50b174d016609b805885f30bf417c41098ec60b54084473d876a014402a873caa33181c319417f80f6189c0bf95190895545e16b9516aa33147c25c55178252045aa8ac07700f25102a89c46b0bf21a02a88c4cd23a93bee8b08efb072d24ce0678932921b072c4864f979f2e08e481e550f894a11d2a86c0cd020d542e5d082a9173d53ee2aa84caa917161c8ea45198b0e1462a34ca9d27c62b4a9fdc57f1c25480600e80110295473e2c7815f0381409638a92009e2311f406891ae935f4f9c40d8e4e8d9b0f042c8879f055e0e6c10c8e4f11c623ac8bb94d90fa61ab417283ec864f0f141e18c30850b316478883d7191a4fec142917523060b0c33f8cd707ae0ecc1fd859d0f1e0a8c9eb874f02ea3cac81890330d9a4092142cf1107ae26bc78891850b3a473c1eb93fb191a1e3c390868529fa0da41ff82a729d22ec45908c611882313416783c704320c9c14249af876226ba9fdd4271e233c4462c5319a916239a788cc8f1e220ecca7d93fb191a3c441d9937128d24c62a84d1372a0f1e5c7275319976231846208c4d03464c62a82c2c323054fee9fd8f10a9ef0e9ca7b54fb819a0b0c0d99183070a09849c3c26700a64dba788cc5916423c449cc94fa9e23323c78882c3057a3234a3494e9176231046268c612633164434682cf29b2238c9c34f1198b253a498c834729fa4d2c1ff83b1054e0af46468c8f1762310462683d10b223c443cb88e31c9d540e8c4819eaa032f1c0e18aa2a6334c64a7fc35f07fd4c6664782c3057a53f41ae9319191953f659094fb9522070c5d8531998823134331931886ef199405b823e864f0e942ba86631072206446882ef0ee90a161558219074a068c1e382cf06ee0a1441881bd064d53e672794f7a2ce3a1aa7ad1670ee553ce16794d8866b059c104834285130cd41444f2b95da3caa722c57f1c8952562bf81b89bff37fc0fd85fb09552bb6a4a8aeca9e3318462c834918d953be06994ed826206ca170c2e1072d53ae0a781c0a6cf0e942b79366a9d306840d18b08a9cf17dc38f52d18b0204c4968484b909637aaa54c3a1069238648a8d15123e54dee38e937aa683057ca5a53198f2e52a498c90d69dd30ee4774478387961e0a117c3a3045e))))) (q (q (q (ReplayFast.packedGroup 6 0x51140f081e504c20ed41dc896929e10396020861b089a191c03a809d26421cfc39892cd081e0094363874f0e96039428f8697097e03ac92b819907fe1bd436994310bb600b43b381270b0605fa369c67d23321b262c0869b92d2267a34bc1030a3f11349908523081e224c07c851f274516d6226851f90aa264a072c0410c36191c03a809d2642148c28f87370e7e103c3a787470e96143c20b91c70a123ed409593db0a92152c072889301f24bda072c10307fe03ac1dd83df24850096020861b089a191c363874f0e964ab4219857d01ca16d434d869700ea4ba437594dd004a0ffc404469b8cea3c4234bc74b0e8e4404020861b0c8e10cc956840d0d8e4d2436982ef0bd63e7c01d857d09de4aa440388b50e261bec34b869b013a007c6df943108fe12c234bc991186e50c411c90fe8b6b0394226804108661d2c2da86970da516d622680410866034422680e5008210cc25386c70e9e1d2c07d80c107fe16d440486c921fd20260208433255a15f4206874700ea4c8404e873f228246247da8733932626541a489908b6b426c7658ecd0b691b4e73f8e7d0b6a4142072c44d0da60392364c2350d911b4e0208433094e1b1c3a7874b22421a5c82f86d3046a03ec85746d381f6034485783ff0d930f9c61c469781a24d22072c44d008210cc956857d0c36191c07286eb25d103963a5861b0082113432384331f52103435a90af01ca420403686970dba19d489193491e0608cc82f4697889a0104825843281cb078c039938101ca1ccc6f386970de91b1e3a7874b21a1192e128896c8c2f094475c43e98c2e485a0a2c499007a22bc4454041828a17bc3a5804107d2192c89086d32151192e36386cb215d0fa688286c9213901063a5874f0bde17cc02081450c9620243b580fb0b6212bc4ab83e92189255e26984cf18fd0fa688280fb221a12bc7d083e90932319a404d0ed21ca1b1c86e464b8be617bc3a3874b291e1d2c3a786430bde17cc0a2876b101217d43a389572ab6192c22e86c71efd255e82b8f7b223a00d422990f9259a40a40c2835306220c6c95b907e9013433486886c721891dae32182f68833238c89d930e828b19043218c7b0e961d1c2f785f3028a523a118c1c5176505164ab8419082a20243a385f50e96190c32085ef0be601046378c81028a3df4229823102f61dac63188550f4e280c6464855a1fa4b3495b902f063642023b5c3110e721dac64883530f36417a118cf4518c62a4c39c823124e605da0a2c641008231bc404874f0e8e17d40a2953f0616190c023905b1e8a2154631505b8c82010463787470e9e17d40a294231646416c0e98c8ca0b717cc2f7874b24e5255e2fa8641028a255c34d8c8692af1d2c3a3874f0bea19042f78041028a202463785dd1e8a318c39c82d5244e3244621879b2242199c4ab4f45869a2a4a42ac09d00e201cca2041458c82316c42a87470e961d3c32085ef008231bc7a2905b18c60d240a2505b8c820104637874b0e8e1d3c2f7873919221e6c82d82ef0289416e2fa905e9e8b19040208c6f0be61d1c28787211e8a0d241a78c6315261cfc39c813519163244591858d0f3645348b393d29e8b1d3c3a390ce90ab1d2c3a38641008231bc64387110ed6318c1a488098e961d1c3a785ef02891dae39c8c910f3644920a2c14521991b26364910c8c971da488644258766525220bc5550a8e14221aacccf0cce365218cc07323790c5696488d4828b43443b490ce808317cc2f786410bea190c3a787470e96105c501874b0e8e1d3c32185f50c8217bc2f984170bba0104243948f062a05142128956862b449488e87a30d92198c85582c318810516277948f0e2213cc18a90d120be121c1f0804303da201c404883710aa387c0a28354862b1e5c3d194c8828b05ec7f882311efa011c04e801d22ea0512118c453030a43f4966902e80831d2c3a3874f0c8617d432085ef0be6105c64690f1190e010489287112982316a020c74b0e8e17bc2f986410e9e190c2fa841718f6523c20c84870e421e6464883d70e721cdc6318c8b00821c449fe8c5a808313842c385670bde17d42ee911d1e8a416c867876b00822014456831909f221cc44083150c9608c4334431982320bb4a4b8c5a862b21e4704831906290106270804103da017427c82cf046221cc43c883906323822878c57d0a121554a3b44258ed2415c21290cc92af417c89290d1084b010c95491710849105e2d89533225a43c4643948f082e448482f912521a2199c1778c4312ae316a20bcc7b082e32342668799192254d43b49108aa6b1ce463183e1223a415c86692a905de201c62d88370d360c3c5d9835502a640a2a99d12d0cc2448488e9057219a1e5c3d182ef2993323c62c83d727f944b66408c7f0f46448482f912521a2198c1778c3d18ae255e1618956a1e343c4388912d2982315a896d5330cc244b463c87a3224143c6a6490f12a6731ec896c415291d43c6330912d21e21e8c20a8c78a993320463f87a3224953061d7953f07f5523e87490ed0ed243927becf7b1efe1da47be52738af249cc2d4542f87a60d7c1fb487f8aea169c43f914ca5b350bc33c876725b151ce16794c0a5b70abc1f6523186920fb2682c2192462393a632ce190e22341203cc079236119661e881c0861b551426240ad8f2a558c3d492db0cb2) (ReplayFast.packedGroup 6 0x10e40fd8767070215240f0811903e23be4a3185fb0d0219e46f881bb0456094c7558fa91dea54e435a86df1e0a0fa43b181ad16490fa63cd9181056d07c608c8ee11dd63b540fd87670eca1d8c0f0865b037e3bd430585df0d8618cc44f8725133231cc63d8667092e30ec6f882510de607c431492131e020fa474441f183f615242ab85ff03e2144463a8efe8e4b06fc799465f86a2130a1f4d1ed228e101c0ef927f07d21c9439488970cbe320a0dfc1fb03c217d40df84390ece1d944cc85db051b1864a9c41bf8bea3b8477581fb0ece1d940f08fa90fda1ae43658efd1d56186414681bf1d111fb632289a70fd93f564308f249f531d9c3b2863b0c8a26642ed4f9f9e7e518c6244f8fa42654e27bec0fb1daa10e40fd88b704a217d42378c730cce30ea770cee11e493d161fb83e718ce199c15b480d807a2032770ced508721d9c77084931e8a17d479f86790dba54e27aec7e51eb53d1679981fb05ed3cce21c846a828f03340a34ee19daa26740fd8c7308721d9c3b281e108d617d43f64ea98c8a3aa276dc1771db518a68f687670eca26642ed862924323a2263acc750e22315276dcc710f3231b2762c33f23d13a8e74c872107120e3c76d833f063a318a146c7670ec60a34a24489d80a64b123f6c63f0bb507ee22687ed113a467c0fd8ea308ae114c7754ea39b8e113c6e041fb8fda113444e919f03f6370c772845d1e1122767518ed50df6186c30f8fdd05c6113498887ed1d8a4bac7a58dcd1db23a540c6889c9dab156c2a484ad28c612aa766cf0f1b9a115c7924ec58a92155c38e850c9d473a8c3f681fb1b9e3c4c22b8f289d4707ec3f684599dc2371c22c8f088fdb1fb4037855103f6156c2614d619126467a3f6c44d009202740fd85490aae1fb47ee89732621200e7878f3908aa3c923f6cef11e1e113c79241fb889a156c2a487ed1006373471e81fb28ba03ec258919f100d20261c9838103e607e42fd826683f711343f688031b9a38f4403844d0fda200c6e68e3d009201d404e8e4b081e10e43b383930ab60e541c08551071215242ab81e112da18047ee86fb0a5e467c31b87050c4604ec6b088df0a1a10040fd8d1d1d6e202474a8e7d84ee313a71ec04900ea0274725839307020e240f08ef512da18047ee86fb0a5e467c6e586370c4604ec0688d611d323d4c71e8e0311263aec14e82771e521b040d68b4c90071fb4725844d10063bd48cf8893106f392c0f086010c6e3a6441b896c9127156c2a4946d0c9612c2401c7ed089a118444981e11dd6180437d86370c463a4479886fb0c0a39f431888030d7e3acc73fd46d1e7d39f6030919f090e25b411588a1113e22ac8a38e7d0d6f192435b86689cfb10e4796946d115d224e3f6844d1dd63f74988871d112531166e98db907260e2414e8c451b75396635f80671e051fb63f68f391c9707842fa8832988b09dc6224e21914620a41f382b69bcf41040454ddb8d8618cc45088a522f649c46df8e31010a392a6dfc03710c118de3b38765081e552219dced11dea3b943048f010c6e229493893131c96149419d4d1d8da21af4761433b8eca1d8c314833b0e8533d692488a2917f1b446e348b58df61c4c2f088931d8a11841034713916a118431986d10e2522d67598f090c464bcc79848af9d664b748fb8f311e1212fc71048938bc23cca445c63325ae1f8a42ac6231e2520de37d86231ea608ac0308ebb1e061b0479448338ece1d9420794ba902b00c40198dda9027104c40486b70d7a3cb20dfc7670ec61acc13681be901b126421048099e1e3bc47a186230df5200e2ef8802900f3bc43f6c45b1e4913c631c881509e207240e18b7289e3301c0e78b0883f70e4c1c4829d071e0cfc79a8eb31d223b54798831d0d7e09dc67a84f1235a07ea3d0c73b0a4d1dae78784511de11c4e35e8eaf0c463b0a37dc7670eca078420686010bb51b4e20787670eca078436985db0c0a188c3f691c31df91b4e2fd85ff0da6183474e8ea30d8a4182369c8bf09b63d7234bc60b0c1a3a322dac5e30bc23bfa2aec06d0405148e03382750405147e11a8f8e8a271e849e944df876606ca253c6190dc6191a101c60d0405097e3b5861b0c8d09561eb942483ff11f48d141b180e2011c289419b8d823c0a072c83324fd02ae3a586c7004a039402a804b0e9e004430d80aa831708d461b40ab831611340558439259a112c0cd873f10aa2a1a055cf7f015643f20c5cf7f03163fc2072c0250d8e1d3c3a3874b0362011c024817f26421cfc185850f01ca43b422691251fe2417c42a82ef09e634720bfc0e521f900963a5802502fe06c67bf90ed08ba44320bfc74b0c361d1c02086c7004a05fc2268647255a10cc2be8f7f224a3d3487e84df259a42048178185063606c497481ff0c96417c01a835283ff0c6c0c28061215e1bd425f8fd504ea39640ff80351026417c41b8255295906c625386eb0dba3ea48579123006220320bfcf7f0157115c88640258e96009405580e5a1da113c88640ab8082186c22686470d8e1d3c3a580e521fa103c03a9321259a0274398873f0e6e148c0cc80ab0b6a1a52055c0fb07fe4e0407a954d0dea4a6c186829f2746157405583df22c206c412f951a81cb1d2c87e80410c36113432386c70e9e1d2c99087310e7e03941638103058e103c25f925707fe)) (q (ReplayFast.packedGroup 6 0x31ea071c62d0106001437d844108e50296002860100ae15242ab8158807b227428640378d861ae47a94005807a05148dd808105fe078401e81450c6e17740f88e4b000a3c940fd80a51dea3aec01b849308421b2c07140a583e2001479281fb0d86029479281f10d86078401e81450c6e177472580051daa06fc0fd82030676142431942039e4a001475581f10d86078401e81450c6e17748dd826d256e07ec8bc83311e0218248c98ddb045631d20a2c1f1007a392c0028f2503f6051410186c30bbe094c7558e890a46018470d88c7097e3bf2129cf2503e207ec002803d1c96051410186c31b7e45ec45085350da63a0a0a2c1f1007a392c0028f2503f60514101cef51d3200dc2f3849300c2390a0a2c1f1000a3c940fd87670ec61b0c2ef82531d1214d4101889f04da451c0a284971be222dc07b85bf0bfe386c77f8e371dfa1acc37387691e09094e0fd800503e23c9436180a5814a36fa0fac60d0da2222a0f8cf3f028a00f4725840f000a3c9476a81fb0eca0784a3185fb03e20a44314866d0c6e188c0fa84951c06382c6f48de50bc622220fac1e1007a17ec31b8ed503e2392c00281fb1dea1444755885b1d11077e13b8724828b0014041803d1c9611d476a81fb18e500f600280831e4a3b540df81fb1dca00f423781451e2a518c4598df6828b06fc772803d1e4a0014041846f1daa07ec2498c72807b00140df8ee5006e020c7928ed503f61d9c3b281e10bea051478a85e70926108442988ad007a08ac0a38f190c32176c2368a16828f1ae494c403d837e3b9479281451e2a124c002803703f6179c210884f228e17d420287670eca07840fa904f0032176c30d861f03be3c747468f1b24420c0476940059e4a3b540df81fb03c200142fa8e4b1dca00f40a28f15092654e43b387650c32176c1f48a2a828b06fc7258ee50bea3c9476a81fb0ece1d943b181e128c60a442da8df70dd23c6424a8f2107d2176c30d863d0ef23c7201ec1bf000a392c01e8eaf1e4a3b5435a86cb05223c5201ec005037e392c6e1934904563b942fa8f251daa07ec3b3855b0aa21d8c0f081f1116e3c546fb85e70926203442988ad007a1ad435c82531e3100f63b3876525323c6430c86e51456176a002cf25037e07ec0028ee51b863c4c01e8f1509261b0c0a28df701c609aa0a2c0fb1e4a06fc7728f13007a3c540fd8eaf028a37dc0a38e8d0fce03d470e414789b654e20a2c6c30bc6051447081471e320d4470e403d837e3b942f18f251daa07eca3182910c5237dc35a822b007a1254135885322f61f8445087c11c3a051c1a895191e31051e34b82e6800b00140a3841f0a223cfc2078f251daa1d9c3b281e128c617ec14885db0d6a181431182e71c15144620787670eca078477c8efd0bf6188c2ed441f9e4a3b540fd81e10d7a107c77c85fb03e218a431b8eab04563a2413b9192883f181c79286bd03f6178c31788a122f609ac2ad85510a92155c7cf4147800a103c7928ed50ece0e4c3b2838903c23d3c77a94630bf607c470186370bb63aec24a8e990c463d4c14e827718950016002841f1e72051c7784509914620a4288414780ea1a448dd814705ff462c145c28b2a99051e348814703c218dc2ff8f46828f078434886370bfe155c2a485091e4a124c3618ed51e8607ec2ad85510a92155c1a886b709e638ec75b8e2511c23124387819305fe051c92e470f9d6e0e041c48ed907ee0f9c63346b7a3761a8c6ca46919e4a07ec74a860d09261b0c348441f9e4a3b540fd8dc10926107a348ccf51f11107e23a8c72800b3c940fd80051b9e3704303841f1b761a446da86b704d51a4634280f72a99107e79280051b82124c35c86850cb63b5415386f31901001679286b90d0a196c76a81fb1e72001415386f3083e13662498c80883f0a9c2ef86b90d0a0e4c1c4841f01ea0a8470d91bb0a463a2220fc2a70cb60e4c1c082671be2125c11b8cc8800b3ce43038f250d7219240fd8eb7000a1f5444f88a3116221bc20f8e1b01ee37c424b84d8883f1a44136827f23763a22128c0f91cd5001612885ff1e723c9424986070bbe07ec7a38005083e1ade8bd8896800b101430385df0c9207ec3ea88a122f61c3c002886084a33ce40248f250d721a1432d840f1daa07ec3b3876503c2176c0fb86b704a23aac37984930882360a35bc04903ee08ac2ef8f2503f634ac6f884970faa513c35b4d2b809207dc11586070bbe3c940fd84930d6e22ac44bc8a11f11077e30286190c36187c78c8f1d1d1a192437e81df112d080e030820298eb0bfc9a9480984da09dc8dd8db88e4b018494e46298ece54ba2dac767287d136e2ad85510cbd0fa63228a1685231d9ca6842538c321acc14884c283e31d9c2fd82530d0106fe76a81fb1dc23bac0f88e31267e06fc77a860b0b6a0fa46f894631df21b0c319889f114647b441484db1d56144444e82ff0b7e4d4c11582b304da486496f91bf1d111446755838107123d1476844db9dc20fa46f894631efa3be21f4cee1037e3bd40f88e31267e3bfc0298eeb1daa10e41f48eab268e3be424b86c319021da478286e72a710fa605881bf1dc207c4718933f00a607ec153880905fe0fa411582371a563be20dfcee11daa07ec3b381e10bea06fc77c8fa90cf10fa67688eff1dd63bd430586d11c42136a0f8cee11daa) (q (ReplayFast.packedGroup 6 0x441402185ed046a479c402882907d60ada196c40d2086439486e8235131a41744ce84cd24ae268a195c2331f4d06fe0df90dd08a2440a0dfc455089e438a0a3c44d0b9a171420681470c8e269c19586c12481051e15386f30d6a23b41538403081a1bd43da87510eae1d2c4d1832b065a410c87281bf21ba17a411a82b3099a051c4558826865b183c2279053220a4424862910b008617b432492a90dfa16f2195d107089e439a180c40f081a0c047b98f75089e3dda180c40f081a0c0422b845d21b50c06207840d21ba114c87942ff8b2a2452173c5950abd0afe2ba9395261d0a4604d846c851b0ebc1fe426b91a64c3a129c0451dad080e7d09053046642720fdc1cb038e298a0f8cb89183a07146b441eb865a0caa0efc6cb1c5e16e433441bf84da09e413b8fc500f241ca044c0732561017e02f80888337018c01a920a82b317943194089806a0614044414587660afa071c3ab0cc6159c3b940e1846600ec24b81eb23be1f02052c6f304ca330a043c09b05ed015e02b8087203e06f47e3408788aa4d6a02bd021037a3f2201ec7db288d00de32794c30cf100ce0218422800b3c9400286fb0066189c0714033806600dc02b862d000a46b47ee4033806e00cc00286010a92155c200803c806f00cc0028601081a1d9c3b2852f1f1e00da042c5ab0f7900de0028601006614bca9c80052672224c30080330a5e015c01b86fb1fba25b40fd85510ec6155c31085271e1e3cfc75b8e951e9619d4368806d1916232c64887291db20d6c63140838e52447a02bc033000a015c2348f3880af00cc04180051fba015c98880870ab61544052813b010902961c0838f0e3a0c22043c0052622467c01986010aae100444e92ca810b47f404e4083800a104c2328e3c806700dc00286010106038444e8145010a00cc725883728da3d3a019c0050df618140fd8f151e2638d4a3686190c3e00cc7578f1903be3a32042c145000a1804070889d1fba0c0404180370df618144b6822b081a07ec3b38765010e3c5478d8e3528da17840198eaf0da207d43898e8d11462294909882924e23c641598825010a09b470e8e4d065e44fa043c0e1000a021c44980a52671021e0f080050c0218dc74a80050df6188c68e8fdd028a078430086370aa210342a487670ab60e5438280e10602020c01b860503f601840ac808724e2229445a4145800a020c01b896d04561bec0fd8dd11b8651b472586231b76373c68e8dd31012464a070c083000a1bec300840d0ece156c1ca8551071215241c781e1028a03846e18dbd0c6e1c143118db9067e375c18e8c4481c30514041800512da08ac37d8601081a07ec3b3876501c2187c31592131e263abc7698f191a3a38848e140e1828a020c002896d04561bec07088371e263abc746861900c2066c78c40e1828a020c01b80050df618140fd81bf28c603846fb8eaf1da63a3401886d10e4a018446582771e3a188478c40e18c5a001437d860512da08ac300840d03f61d9c2ad83950aa215240f087050c46347407081f11d4e3b7c0ef8e8483e33a5403088cb1d8e3c0c7af41bf800a25b411586fb1e2a3b0474e8623102601847818f5a828b00dc73f8004810700dc00286fb0872020c6b0864b28da374470381451e3e3d6a0a2c61908e5020e21c8767000a10343b286011f1e001437d8083028a36ec45f86c11b9e18646e94145810600dc0fd81450da21b040f88f5b1d42518c21d81be83e3001437d81fb0c323d3c74c94630876380a0a2c037000a1bec30281fb1d82518c94f8de8810700dc00286fb010607c40a28ec11d76518c30c8de91e3e3b0a0a2c1fb000a1bec04181f1006e18140a286190c423d3ca3180e123fd05160a28037000a18044b681fb0ece1d940f087e51eb63d4c3f6919f0cea31ea0f8c439051a373a041c1fb010607c46dd8db90fca374a0f8c03703f6018c0a29041010e00c40df94631eba3b020dfcde90fca382a0a2c0371d3a3a84a318f1f1bc9020e3168037000a1bec0fd86210106018c0a28e9d28c6038499b4145800a018c37d8621006e056403181fb028a1f8a0acc62d000a18040fd803301c2518c88f8e3f1196227476e414583f6215a070c0050c0207ec0188815113a0512041c0050df618847ee81fb1b72375c03688cb1b7a0c046ea88a71c9100de00286fb0c0a18040fd855b0aa2078432d8037010605640708dcf0d86177c0df8dc3098218947fa8db8837f36ec1c983890c6e188c6dc86f31ba60a7473e40e1800a25b432d83930702020c13381bf0ab6154407041bf800a25b423280d1233d056600281bf0df5020e00286fb037e00146b0855b0aa2020ca2f847281c71884a9c4083800a224c99c8fdd0c0210343b3855b072a15442a481e102b100de32d80050df63f74300840d0ece156c1ca85510a920784041803701c63584449863d267211cc0acc0a50e0a46b20a2ce031bca3844a9d8dec81c7001437d80e31c96188c37940e3800a1bec14680050c0210343b281e10d2a1bca01bc083000a1bec0718037106e056414684730289056636586b91d76186476140378106001437d8d6102b21ae40f884730c4600da0f8c6191e8505660028893267202946b080e30df6180420681e102b206fe725828c82b3020c3b3855b072a15442a484730c6e1c147518f5481c71b0c071814583f6) (ReplayFast.packedGroup 6 0x157600c8045071e155c0f1808900e64be408b93b4895700641c982a70702001413080450aae1b7c2ae84ab0c4a46e40448073017e4caa2aec76301a200da255ce89000a398c2f282a707260e24136829b097e3b943b5855c889f1b442278dc118761dac25586df188512ae03a82a707260e242d18efd000a398c74482771cb21a5c70d80f51be1113e0028e6308c200d4661884d0dbe467477e88a10c0e056201cc71300723bd440380051cc63be411a8393054e0e041318c3a807315242ad84ab054e1c4c0028f3f0bce1da43018605089e1b1401c90530c52010ca1d4039889e001422d80391cd9113e00c800507260a9c1c082630ece1d947378f29046a124c3658cbf199226ec22786f310aa176a302c0190a92156c255800507260a9c1c082630ece1d9430285db0ef239bc7948235092626ea3bcc1e30c1a201c748849314291da63a98f4c80731b142f38043046a00e2389c7571e991c3e11b8de08e0b09dc34b46fb85de3152372c389071e1c8476246d381f612c2281c4b10a06466235bc01907b2087c16a884122a606a41c894a1005a5454a574697846625fa31ec63d286a2cdc0e28bc68d23006406095228cd3006406393048caf3f6c7b0817d1ec9192e5338a89038a2932324c0190bf63bda24cc64909323e842498f988933125c24c90dc8c9344147d3849521c9035e57f8c1b01ae2e1a31ec63d038e0734596463d95ee074c5de45d38ba62bdc0e88a688ba7071c0e58a4e80430d648e04019804200622e2c21f05760a8217fc4d3004f0c34727401980320bfc47e89a28033008417f89a311e6009c16180190ba61714066917509be19e4734889d04c9144e1e985128c5f0d5c8d5461b8b12393a012c3d50572237a00cc019273a009a00cc027058a1edc01383b105fe171400c83ff07fa0d941c281f9004a175e06682608b9b1e649f1451386ae20d226bc3cf1a0910463318e60881f0f5c3c6440d81e20a7a1a8cb7901c50a4632286f6804f0a4401385d30b8a104420684d70bad0a4614882ff134601b447942918a26009a0dfc3b3052d009e2e985c50d020bfc4d1862f037e0a44013840e85230a441a841bf8c5e009c2e685c5037e5584323840f8f6e186a0dfc5d30b8a1a040df862f221e103c87a840d21be11444cc41bf8cb6009c31e81bf0f6e1bd231ec2c9037d18ce11c8233214118be206840f08da009c26280f5004e103c919840d08da0bfc4d1809b22e623ca314c00520a608d475945bd872616f230dc2c90de9135e0138411081e135a15bc2b70cf105fe2b684e1023e3192013c0271d5205fa307c7b70bff0d8c9fc4151875e05422f1c3ab0bc353d465745df81a2466a2ebc67b095516f6002826285c3026c082429189a6133451540278ba6173401386b3052205fc17f89a3081e1034236846b013623f41d98c7d0eae4dc2148c17f081a103c496846c80570ecc1fb402785fe268c01088fd004200ac3d683d70cae1d8c2e985d7004e461447981a50766460c1fd82c306ca08a4170402180420a4417b45b987ae1eb49eb45b590d222422acc7a7261514d606682c704c9144e208840d0b02033c256451185924e3a284ce9f1cd1136e0678140893b4c3c8b38cae82a30d5c0a8446f8b022c62220ce870cc22364434849c88770b541ed8c7688470ebc1b1930d07fe0e0c1619482883f0e849d24403874e457470c44018136067a1f4c6450df10d4650b84d114350cee1ed93ae865f1624289430da396169a148c40f081a0a4217fd2570b2a174c2e6840f0822130c17f80f1258e1aca180c2b922dd0ade3f8867a83ef1c7c3b041bf837e28ac33389ca837f198433189be82ff008417b4147a13240ec11c8f9281cb0e141fb406d85924e6a012c8f312390086180844d0b9a17142078021003202740a381f903ee05fc0df864706ce0094861840f065e0f9c87e87b7132d0096226801900420c0404e817b028e05fc0df85c503f217341b3806d089e0014207840d004a15647ef9076804b113400c8021060202740bd814702fe06fc2e281f906ce01b422790c502fe0064010844d060217142e681bf0c8e051c0fb81f9013a05ec1b3806d089e0b8c072831d22160cbc012406d8b8a00640fc81f70b9a191c35a822b05c60014010840d1dde43047ef907300da3c0c07290e7063a1b7425390eb0e8e523a0dfc40d037e103420782b682ff103c206817f037e0ade86d82b721ed05fe00c85c5028e07dc22685cd081e103432382c702fe425a0a3c44d060217342e2840f081a051c86d833b21ee191c18690970dde03ec37590fd24ae43cc7cd84af0b4a1254512430d889a17142e6840f028e0cec87b8647208a0084180841106a208cc11a8f9b21f203d436e830c86a30a9c35a840f208a103486d85ed00861734010898d23ce201441482b304da46f483a827704ea43ec7e386dd01ea099219dc40f028e1034198d0db056f116c8794147881a06fc22685c50b9a191c0a38301089a17340108411081a05fc07c86e5061905fe84e844f2121051e0108301089a17342e2840f082210340a382b70c8e1ba436e817f065e26341988233067603d4186433b9f42113c7cc4331881e10345309052865f495c4d187a70f32265c4d5832d87624af215bc40d037d051e20681bf028e11342e685c5081e103432384a70d6a05fc196844f20a6)))) (q (q (ReplayFast.packedGroup 6 0x78c31685fd0c6e200a001c159000600d4018403fa2ce37d2018c009000a3d3476c8e6d1d2a066c3728204800700c47a6803f0dda00240ac82f700320e4c2ad8549100e012c02b81b10a2e000c04e80f901f602bc25884310866171c8c44003800a15442ab807500de14a40fa800280af012c2ad854900ad00fe004800502b23d34018806103620e241c083f70d6a019c0358ed907ce396c7418e2b0bca1834a1c803e80d700141c78381060a0e2462e8c53067e1d1405d406787021524898800907120fdc7a680670f6a1f6c636406786220e042a49131000a0e3c182838907ee3b641a48b130f6a074ca78406187120e041fb838f067a018476c8e950636394a030c5510a9231745d281cd0b563182018c0091e9a00c41c085490aa20e243b183f7010900c60ac80091e9a0184035803103623b6474a8e3b007e20048a38067063a08163a28f4a80cf3a54306820500ce03e4712406b80621d9c76c8e951ca601ac407917b233a00fc71d85171de2010c02e822b29263f5479f4061800a39b400481591e9a094431687631db2077c3ae92cd1e1e3954778804b24de05ec0c780611c763fcc1f092370f790946004815905e20bdc1c7800507020c1c3b3855b0a921d8c403804b04a2188c35981df05760acc91f86d28567201c82682b284a318b42ad875d04a20d12178c00903eb3b640ef8e951e1e394c0c1888682b300247a68f390ea2056401881df83be3b620accf391e9a056437781f50e9600243a882f1071e00141c08307071e0e2419f8ed91d2a31447a542f1800a0e3c1c083070726156c1c485490c3e03ec9c094650c8e09a41a085f3036212cc05d82b39e7e0a2e1458cab19490a2e33386631a6507d66e68f3902b23d3400486ef0ea23c94018819b1d9a117470b8ef0833700141c78381060e3b6437d8f4682b33ce47a6800902b21d4400283930702066c2f782631d6e001476c8e6d03ea08d479f41f5986e077e1778f4683371d2c0ac800507260e041c4838f094e066c0f185cf291a0cfc32386e90f6e098c0ef951f1329077e3998ea6833720cc253953882b300141c0838f0ea20c1a05dc0050176397c73c82f11c5102ee72082ef05e638b2052c3ab178101ce30f9380805f4cbc01740398ba6540459b400985ee1c4c79c8f4d00123adc01c803501f2553202bc0fb00ad018ea6c884880733adc2a885490ec60fd43738084806b37342308f24805f0a2c8dd40098e263d343b385490aae0a9c01c844f005e012c01a85f922aa4eac826867b090e1ad436f800901121d4c28640098ab615442a48557189200140318e6d007608cc0398e9904ee3c0c15980090176209a039c7051d29018e0028f531cee3a842f2923b0c1a50e202bc4b100c100d617b802f0ab615448f28f4d0e2600e401780350096156c2a4838f0aae4be4958811700c212c434880f500ae254a030c5490aae4c5201ac04b054e113c2a8855725f23ce40308e95006a5534436874d0a5501862a88557250e14ac46a4035854e0e4c1c484bf0de60a7407a80351a3a1b1479640358ab6152425881f51992328413b8f5b1e62125c7054031800a39b2017c0390e263d34002803100c201cc01a9053206a39bc7398db71cce018c3ee802f087900d6052845902b2228444f919d23da2134000803525be370a0acc2071e5a3c24362860b02b102967948f4f1b9e3c4c2f48457033501ce153844f0ece17e433d86df2a710186153844f000a1d9c03085f922aa19ec35a86df00e6414c6db8e671bc23c7c73b40738466380c6da92771bed0186153800500e6077c0308e731e9e3c54368927680c3077c0fa8051000a08d43658e6f1cce018c21e403180721c4c7a68005006201840ef80a51cde08d47a741df800a36dc11a8dd0814b0a9c7a68713007200c403084ab00e718a479640618062001403080a520a63cb46e385e5006a1b14426919d114218c43048072814b0184153844f0062373436882a708c2330c90486f280c3018401880051cde3ca47a78dcf0d9617a401a91e7100220148a388ad10520acc136845b090e4a647a984bf1c4e077c052445b80320144153844f070210cc21885c708b6389c03d80a71bf2036a22dc26d04ea02968dd8e9880c300c4153844f0ab6152425881f500c23ca47a78e030d96125c6648e710de5018601880610da207d41538005014a11846e641f5800a07d43878e7283eb08d41198e06814b39c4052406188720a9c00290531e5a371c6fd86c524761a5c400826d228e01848dd8e9080c301844574031854e113c00287670eca17e48aa867b0d021ad436f952b08b600c48298dfb1e621c147484031854e0e4c1c4829d006200146dc8e571d424c946f24031800a183429181f51b6e39dc6f0846104ee00c439241f58bca08cc0fa8db48a4730ec61a846104ee374a22dc0051cde373c7018f531d3208cc308444f800a0e4c1c0826122aa16f201cc0390e263ce201cc0391e4901ce3a68f3480733d3401c8073010f116c17b40738da2001473185e5089e08cc6f880731d12021c6e081f588c200d40fa40879d12001473185e5100e148c07a8e1a80e70014731844f046637c42558dc1008a01cc04e8807010d12ae23082f6889f001473186d1089e3704230803523422132227c393054e0e04002844f04c21b442558efd0aba3a2407a8e591c35) (ReplayFast.packedGroup 6 0x1e5c4d447df87ae48a23eeca0d0f4616c450447d7807650cc8f3476988961312389c2cf26811b7e38986df0ed11b4e00b80290da51da649281c911dd1c4e961893c8da7052c3b442f586920b3c17a45e78d620a72147c555096e149a134c43f0bcd015e1f8837903ca078402b8269019a0966369899480af096438985d50b9e0a3c1c483870b8e131497b80ff00ae17a23c3c36124d91c4e1f8837901ee07940f082690f0e1c4c49547878baa171c3f886788e674c646574713835617542e3867912d248dc4bd470f8f3237aa2d4d3450b511b9e26782f68dbf073c36f46d3925607144a94323a0260c8c85f4605859e362a2acc5670ab10fbe13f827920cd0c6e2c48780860b0864346832084e709cc1b283ff060a1ccc1ea87b71316263c15589a4860b1ccc1e9827306f2079c0f08365060e0c1430283ef03c60c6c3a283fe8c0b007c0148171279e04cc3b5431b8da60c6c302900886370c8c18d90648da7423418d901084e7262c39983d713521ccc1ea898f07de254c139899087df1ccc1e9899284e709cc0d183a70e660ef41678219108623743eb85670f32555a139c7d70e660f5c1f786d304e64e640e5892084e71b4c1f787d70e6609cc9cc83d50396240a139c7d70f321b4c2c583ef0ace1ccc1e983bd003e00a4373877f195e1c3c9cc817104e6072c4844273874e078c167827320de0c8c80942738346078c0f0827704e640e4803884302a6237447f82350ee51c3e36983ef0e1e1f5a373c6d307de1f5c373870fa732072c48246e791c644ec39983d30dce26cc2e6939913e624248ba81d112711b9e47181a30e660ef416794d92732072c47f46d387de1f5c2b3873307aa0f4c1eb83bd03c607844ac895f130e258c4ae83ab0e2216243cc82cf043225d436986e711a21dcc32d870f0f02238ca6c8e7b046a3b22387c6850de91b9e89b88390f023b2413b8ea48da725744c389590baa173c2e3867b0d66260c373868d0cc63d5a1f7c73307aa0f5c2ea85cf0b8e1edc3c3867b07de25644c1898712ba0aac38943ef8e661edc3ca87d70ace0f541eb858b07de27344d889ad138e0e9c72788e322761dcc74389bb22ea071c38743ef8baa171c3db867b0b9e1ccc3c387d707aa0f5c1f789ef13a21b4c56889ec87df0eac2c581a30f6e1e54386873307aa0f4c1eb83bd0e221f741f789d713ee28cc16784d68fbb0eac4fe8a4713be0b3c0718779843247d21f7c5d50b8e1edc33d85cf0e661e1c1ea83d307de27ec3bc8ad113a50fbe2c581a30e660fbc3db879507aa0ef42e785c70dce277407188d1226e1dfc6f5872113b2138c93386470eb91b9e16783ab077a0e241c3821929b2135c41c88e311a237ac373825d14751f5e382899e8e671ccc1b48705133e23ec0e589528e671ccc1c083f68f831f044e3866113751f561b283f68ed71dac49547c18cce198c51347798cc627ea399c7790e660ff43bcc7791316198c3db89a48e674e6438283b30e651de602d916107661de2399c99f0e6623ea3bcc92b0e0a1dae4cf81c712a51da6382894b0ed223ec1b4869a8ed3067c47d473383a224aa392c7251ee206247b14725831a061c7f146579fb6195c0c18f6886e7236446e881d0fa6527c1b983ec8e271a3433190b68e1f198c49747058e0a49144ca470592a60714a02892a8df7164c9e146e98b664772373c9c727c6289a353c7290d4d1b960b592b48dbf071447a46d38cc627b2353c2cf29991a5603b807f25d919b62cc843f24b5197e16a8359061119262b6883c8c6f15aca3d4635855247ca314c56b082a1282312d3ad11010bee011801d05f5184621f94fa8c17087c14d915f0c92098212dc6ab0d4a017a126c24d04b60e5a303c7970f4a31c218fd2a90dfa2004461872c86370c7c18d906c8c0b404418e9000813316748eb40938132024c01645e98cf219ec12c91988bcf3edc93345db8e7e05ac29645d3814e013400c455d8aba168e3d387a318dd157664687a518d9148e1d78c7c8a2f1ce46f144298e7246da06ac42901aa12b2265c4e10b0e146a255c16302ce1a4222dc59d09061a942634019803220ea17dc01905f5116600c9444887b0064945438f8032540a19ec0191df50c5600c8f2e85e7006482342f180324092159c01929bd082e00c820a84a30064a43420780321a9a102c019274507d600c869483bf006444a40b9803202e20cdc0191e6d062e00c92f482b300643ef413f803219b205dc0192311021600c943080df006409f406b80324ed2033c0191cb9018600c922280bf00642ed402d803200b202ec59b1289015e025807508ca112c297825d086500d63688de6806703dc0dc403189c200be2b68c648013012c2184003805e000c0ac862d001200c43ae83150ab6154432f855b0aa2132c0789278806300640f187670ab61d942a885fd0c6e484c260402f8062000c0f18159001200147368ed91de200cc31b80350fae228402b92cd1ca6017c6e6802f1d6e081c7924057800a39b42f286351e9500d60028e6d008617948bd919d1c3e01740f6803503bd00ce0028e6d0bca1d947878e5524a20b8c0ef88a122f646740198e1f00ba13bc38f80358bee199c79f403182b2201c0048159000600c43868005071e0e0418381e31cda077c02b86370bf23cfc01a802f1d6e113c0c540578c5a200a018cf47100e)) (q (ReplayFast.packedGroup 6 0x11ca45ac58524ae2612459c43f119922c61d085710cc21e949ca8e86914b491445248af8e0a21ec28d48ada7c6199c453c8d910d21282452c58512d5228e43d887509ed1f062c781a30816102432487c0913f10fc95293c68f8321ec3e048878af616aa404c73724cd161692b8809246e16542c24843880a102c20485711102218c46884a127c619844e44585a77e16140d1840b081216ac2b0857b1102227c4689245141e1f8449f45858b6216142c785ab0a8a151c44385911085221e3d98887140d227e9228a009113026c0cb4887a78e1e149334809838a2022437c119033d20260d1840b0812477491b85b10ac215ec4a192570f56253c4a886611011216e04d80fe9087491450948098b2234a23f1c5750ae2250a3f0c661261d1f7633082be8faf4dd42a047c18816101c0aa851a8f230ebc90a476b910e16642bf81a509c6149c9338447000640fc2418485002d1c16204840b10791b7e32284748da701ec46746339f4618ca364c127071d1ade03a846725611a6e1ce92da8d2716242c58c268d23089405740c3805a050c0a480c3292919f61dc81b88cd30f7415d88de881f1eb420745e9917222ec89b913b28e9176646081ec8bab17dc328805e802f005c43745d3802e216a2e7c0171085171e00b86928957005c40444a9802e174a049c0170125116600b84aa84b7005c12d43f3802e1ada1c7c0170cd10c5600b86908033005c00c42f3802e1162178c017071d0ace00b831484e7005c1794259802e0bc2128c0170565082e00b820a841f005c1284207802e081a102c017040907d600b81f483bf005c0ef418b802e062a0acc01702b104fe00b813e8177005c05d4085802e0212037c01700dd01ae00b806a80cf005c033405f802e017a016c0170059079e1ee83db041d07965648a9b05522aaa0f1c3cf2289078634f86f680af033c08340178e0a005c3f1876b04e6033400b81e503c24acc1394029876e24ca00fc3870aa61e4200bc5d50b8e015c00b88ad0cf60b0c2f44017803e015c2e380170052078c164825903ce2224956889501ee3fe212cc1e3059200a400f80570b8e005c0f3843283c700a402b879507e6078c2ec83af0cf9078e02b802907e61e540f141e78f2a222434f8ef28053007c02b87950b8e005c2d988c4803f079c92b81e70592096402b87950b9e007c01488890d3e478492f9411284e1bc41bc81790e9e19142259233098a03e407b819d03721b7a0f3c25900ae1e5434d847d14060fc49f09477095e17a4254854b01f6079c1d786d28d37096402b87950bd217641d787050cfb0a143d189a48bd31e542d883f28bb3015c16187c11e7a079c3f089a48953228c2ea85cf0b8e1764521879714790fce2ea85cf0b8e176445393231411096612c82c70586015c3ca85d50b9e171c2ec85e90cf2229c2bc93230fb9096612c867d095217a416483f28bd317542e385e887e7033c02b879514061a6a12cc0570f2a17542e3867d1406466433d82c90d91028605087d680af0fcc02b825927ee1f8a445c81d11b2538a3f1c99512a607344cf425984b20fce02b88ad054e0af416189a51316263c4a983ab0432078c4cd8e8711a2236489b881d1982226c4d480b7111624aa0f1ca0322ea1daa02bc8ad03c6015a1f8c0cf269d078e0f188ad054e17542e382bd05860fcc1f89175134a262c4c7867b113e24ac33183ab04324ba498780b124a9078e45687e303c60af416183f3134a266c4c587c112a6263c1d58e871e7a23440f39137198226a20f1c8ad00af0964457876303c6015c45241e3915a096445781e3059522bea0287bc83c703c40f148ad859222b4457895304b207349fb899e915f22b44a981cd0f6a267a456c2c9132922ae1d593e30cce4e120f1c1e303ca0f74a2148a78f4e1e8c50648a5834a0ee48b0488991125242451c7a30f32291a44fc5490a96458244bc6851a59225634f92ae9127159c5bc8e1891230b3c3e1488b834a0ecc0f348898f4e1e64508486f85e221ba443c4e30b3211143d0486f8afe01bc8a043398dee193c37c406586720ccc1cb400f80ca0284007486185b64fa242dc047036200b4088852a90af20949a485f503c24c8430e84670c8e3c9c22c48558ade048427c44e589ca07fa429c0412949213e333935c81571d6c0558760909b01249724843834e01ac1c848418cc2105415f483b823206ba325c64b10762bd40e78ba69077070c0e48b168d33026c0ce46938f52478c1b087390d261a64178875a8c6718cc7ca420b86b6082a41bcdcb19c10a3e2a7828e849b001412640d58b020352419c34b28e5204e15588128fcb0b1c3f245ad8aee16b230dc79d0c351b961b086e485f7005417d462f87a618ba413c57726fd10ee1ad843a8cb3164432c419b870a066a28bc7ab0a2d20962fa94aa8b7b0e042de40e38f46038a11cc3a329a908be11c822e902b09fc607437186e252da366c1a30d99082e1ec820a840b1664102473daa161cf222cc1f508b1204e1d5920e83170d6c0c5480f9c1e48b217cc00505f120361b3937a87270d7c89a419b8726066a404c25d001606a40d384470d2200b421691ea900f0b74385480589c61842401c3d70f5a0a8a3f6c3c320b11f9e16d816324951f9606892be83cf07940f3876307ae0e5a3f1c5d50b8e19e22ebc3b90bad179e1ee85e68fc3) (q (ReplayFast.packedGroup 6 0x4da449b83a70ee601b435c894e8faf00844a485892a0e01b44a747af8302251c4a88355100624fa1aac927004207344a4418186aa249c1aa8867127e1f5c01089490b0e06040d1887312a223043d787dd06d223440a7815f0e4224ec1e9834106f600844a49383052e1edc161894f01c624c2439c35510ce24fc1eb81a30fae00844a48587030221cc0a7815f12760d743ee872106820dec3d6934a90e70d543eb80211292161c457486786aa00844a481cd06aa249a3ebc3550042159c4a447c1880a102445394e286ab1f5c0c083551c1a4634a0a87c1030f00842b381868f8302c40108405081610243e08a2312fa27140d1858f0cce220443184a08f8302c420584090b0e21cc0d181cd1102218c432451982c6059c1c7435583021f5c1aa85188a6700843e08a310ad6288a28cc5190ac214cc29b8567229e219a28cc519004225f4099811910f61e9c3cc896b0b72262228cc977004214644be48ad804210142058d2f036627ac1dc8711138a228e27a91f91c29146628c88731a5e25ac4b087a7109d21ce05880cd10871014204896b12b625c43d388ac8a331014205840708124ae426f8543016203344ad89710cce1284431886910f2236428c85cd0e4209544c4435583021f5c1aa47c18ac6159450f43558b1e068c0108405081610241aa914f026634bc6e585610162031c44087dd115e218c4688721029e057c4218865039a27143e08a2290cb101420489b70f822802421c513084627d48b489b486ab163c0d1840508161024433856710ca220445783b310e623440af835509ee1c1408c89e113ca06cc9c1806d016203343ca884286ab0ecc0bd89e70b0a0e9c4fc934b037e1e5416482c31d0e0d543b94867804228c438289ea8faf060401085811b0a45d48a7846f10ce25f43eb8a3113d6068c38248678232219c4b587a710f7102c4bb802f12c1219e2c3886583460734502870513c5213e2b688c48faf00842c7897c8e0b101420584090ada1c443eb41818042060448d88f10ace008448d85870816101c20487050e42213c28c47058042246c203840b0e0a146443d858708123d2441e47058042246c38287950f321e8c491925f123d1c16382890b0042246c2c3840b080e219428d815f11ed1c1638289230042246c47b81cd121e0ecca65486588161024427c87b107a068c47b47058042246c202840b080e1ca44858705122e231448383b706b6213c0a784cb10f621d427b84f502321c349d8484f8042246c28987b28e0b008448d87050f67243c0e688f68e0b008448d8dc5120e0e9c2c3840b08120ecc47b81a307a220fc46088e911b622349c187810ee6169c3db86b9123d06063d98155124e1c143d9818102aa1eec0aa88650766055c8ba897712ca25c42bf93fb22e6256c058840527061edc42784d1130921963cc87a310ce26223ddc1d512d51ece0c087050f761ecc203840b0b0e146c43d886503aa1014204897712d615fc2b3917527f645cc4b8895b01621f0633384a08f77249c3d9c5870346159c4574705804225244be81a30392163c0aa8a0b0766008449987bb1445061e2b88a22830300843e0897d0e0a10143d98eed0e0a1ecc2778515080e061c785852f030237220c3c7050f66101c45a81818ac6101420584070302061c45184ca916b3c2c2328dc88a5f01d4aa0852e914b01d443647b38ac61634202840b118222bc43987b28fc7158c202840b09be04643cc84f725c2169a382c7c100421014204897d124e26242c381d50ac625ac8ba89710fc6229424d86670cc21c12452c02112fa1344433d45513091f8e202840b080e218c433887910ee146c3d9c17d09ed0afe164918280434914452896b0b6222944638a1303460afc503858d0fc6243c3d9840b08121e543da8a0f0ada192446287af0fba22d447189e3029e1c844f88e4f00422752463c8a5118e068c4b548c7914a25ac3d9856d057e2294503858f115e057c28b89f09183102c204858d110122e62b684f68fc722944b587b3057e22943e08a068fbb102c20388c08f7715c445747b3a48a229462f8a048f5f16344574705930a0cb44ad4585943e383448942bfa80a48dc4528585057e1ebc38287dd127d1c1691b82bf0f5e1ecc51689510b0a1c1450e47b38f6616c23d7c7af0b621eec3d98a488f5f229450787af14250afe15f9245114a495c50742bfa46e1f8c45c82bf118d1f764ff8a010e0b133c2d887950fb90afe91b85850e0a16c44b882f70f2a0afa382c5910e0a238c3fb83d10b22164c8ee85b10a8a1e543bf8caf0e421a1429593bd2409231e45c8585080a102c20489411286133c49385910cc24b3a45cc1a10346249a457c40b080e22ba0d4c47d207e138c0d481a7117205a42238d4e917302ec016842d0a152296a029257117247742bc88a514512316202840b1c32230e38891fa9173501492b88b9130a07144a748c18e0a4cf245fd20709ed22e645c88b1880a102445848b98b0a1b9a45ac40b081216349bb8dea8fbb101420487dc857f198415f48a58b0a1e9445287e30f4a0e842c28405081207144a089431d0e19842679394857f101420484cf057d2296202840912de25c449384cf0fb9161620584090b0a229445a92c7131216c491b89710ae219848ee85450af6249c0e781a111ee34a404d858d12f222de21f92670e96) (ReplayFast.packedGroup 6 0x6942c080d908fa140a084c35b07b61d041dc81a5286e042441a822102de05b40164905920a3912483c54522d924166c091c68cef19dc337805e849f4dbc12748f9878a0f3c47c44b9897253ea478c63f0c86017a385c4450e7614b2274c4e90e1519f625c8530829305a447840d387721514275867d2262034c0a449039ac6386469045638ac6159460b49018e22305a47fcba117462e94a548bac91fb0bdc26991d291f7138c2be897291ef1e6460548f5899a474a479c6a11e0d23c60b2802c91df1e6453f48ed8f3223863d18c3291bf0b149c748d38f463022467c5891125232e89b88c7801a0bda462c26104ca17bc9aa48c18a7200ba45fc7990f462bca302c34b0c0922e630d88b589a20c32458d1cb0c351d6e1cf839b16b1097e2e1930081571d6c055825f0ec10c86346821906422342457c50708e922b61dc94ee8e572fa43888c208db31cac34586090db1229e1b491c8913f455c44cd2531135221634681e290f7186c439d1671c3112ce3ba885e849f3f742594247848e093c1cb48678262034c26f4865822246a2431c56d29c5210e08b802c801f0f0c4214007800e003a100c00704011efe00387be90bf001c44247c5800e22623bac0070f891cae003872a8a6f15b43888774847344eca7191f10a6e08e2429c3cf29e5213e3cc87a31b61210e1df8bf685e71ea4179483d87664e32305c3d70f5a500216ed15f04c2182c16e824c900f16243d18d4a8fd30ecc9c547e38f5a4e623c7c3650055077e2ce878f0e5e077a3eec36724051f5e3dc8a028f83191446742f3a4be1a7c397878b027e0bcc32086f08f771eac8c247b385721e861b2921e8e3f1edc1fc4705871e53b2010c5f304b5001e0038021038e255204cc59d0132077c429878e8c1f201c02f45858e761cc402f454d8162196c974454186be217a20bc47d23b1102e05b93e6835315f40d440d58b02069423e85990cda03542af80eb01de13ac01644098b3211143d0852d277a1532010c021134106ee1dc80cd0375101e21f840581364b021b7c4e30cda11f48c384a923b10d5622394fa83b7109c20b84ac830f47e427d413d8bfa10dc09e871e8303026c083412382660b5c697838f02d2023c0cb400d8efe1e043908685113d001e0c083550a82001c006812303b6061c1b78d8d12010dbe0ed846f030e244c2b387990b12102c20384090b9a475446884cd1102244421f8f0a830f11bc2b387990b12102c20481870346073444088d106de0e641dc83b30ee626dc3338a0086df1e640c385670812102c2c481a3107a238c6578685110222342d388d110c607342379131036606dc2a380b1019a21941b78a1f137a213c07189e50c1e28a21b7c5cd099a4f1c4dc418788de159c3cc836f036602c4066818710850dbe23783b3076e1f5c4b0884f12ed076e3cc85890232076c202836f109e22bc0d188f702662582299c38f1a99101609a87b286df28140e6897683b704642b387990b12102c2049175030e068c44088af111a23442c285a70b9a13440ed836f122e01b451a436f9c8a0dba0edd1750a0e01540ed91c706df4fec48041dba2ea10dc99c89c10bf20b0c06682648247003409181cb030f159c202840922ea061c0ed84de830f45d42b384050812061c0edc0b1019a25c44ad8667114e17320c3d17512e245cc2bf81190f32162420389770fc621ec45784cd10ee0dbc17b88d7087e4d646f9412383961eea006c799001a27a44278a2f12f207340e58a071c1a2462006c589001a28842b3840b081225e40d181cb110224644688dcb0b9a270a006c979039a45d450340078a820d5401088b11236001c50580210f3621cc5118187001a048c45694151461048e01080b1019a1f743e0400d804204cc09a8866800f00841aa85411162246c006800707c238344be8a31034616440ed91750ffa14cc3f48705024522c601088b1141622d44e2897d004210142058409034616448ba8a23030e199c4408863094202c48b984df0afe046429948b5804222c450587f112fa068c2c893fb019a4fc4299c021080a102c2048a310a6622fa458c021039225f2457c40b081215b4903887b880a102c45c47dd8cce27123ebc57f0ace4fec0da80b110851ec61eb87b1057d15061aa8181004215043eb87dd1472200c50547dd8fba281c2dc8919039625e23eec8030fba504450747dd9006159c20584090f4625ac0d1858b1102223446885a701c613444db87f114011f5e0108405080e1f7451c87d71446504451f88b10cc2133c50c8809087e155427493b921b643e42fc825a8faf008443d8a3f0f521f5c151487b804225f43d288730392246a439c0211b0a2164433ca31109e27aa3eec1cd0fba219c4bc94111309219e26888b08fbb07343d3856712f21cdc4b8876b12ee231401489608faf0de4499454186aa1f745168021148a159c202840b08121f5c50989890346162c441854110d221dc433917309be15fc08c84f7146d219e0108a450ace101420480b1019a128433389ce8faf00843eb8a4490bb4f8c15491508fbb0084522835522ea284c3ebc1cd13110d561aa8795004225243d387990f4624fc4a89461129d0d5601089490ace0d523d7c68501e221721aac02112921ebc2c4840b08120d5449f892703460f4441f888111d2236c0e5888d0f0223c42d387d7126a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x504a013c027100601c2284c50914ea071c52d450983a2072c5814339859e14f4a3c4071867214240388aaf03962f52284c339127d01c60388339151901c63cc8027067207440e58b030b1201c460e861b11c623a489d886b183a159c0718bc10b4e257439e4071804e0b2419c81d103962c0c1d98071182e4e3c38f8be50c0a2fca19cc55b06722ae40e58bde8673156c42283390cfa1e7426885890a12475454b4509908a156c0138a6b038e294419c867d0f3a13442c493fb156214244498aa8908b156c0e583390cfa1e742688589108a21768ea8bb6908b072c2ad802703a22be41d983390cfa1e7416193fb285e2f5c5e786050a122f3233ecab703962f722adc845067222fc19c88450ab62bcc2688a7f0b1619f48ea8aa68cfb21142ad833915e6134453f858b004e52149fd8aeb0a12224c563455b8f3221142ad84d10c361a3447387cf10ba2a042c4855b0c3623a44358845290a0ce401393fb12ba0bdc38288f50a120e9c560455b879e16244229485034a0ce40138a7d1172133417b895d122623443fa91370f021dfc34287210ab619f24aec43f07660b0c70980cd020e24e491984df0122011c075924704e607e449748b9867221142c488b923aa2a9245cc339108a1624013948527f62ba428488931589142606684df1c26151c161943706ca1424096802b006e0e149d9895d0059211645c8974893f15944358845093d25d60e58bb491731e642c4856511720ce44b9c1cb176525961d6870491e31344346896488d70e9c382433986722a0c0e5833917410e260e881cb15f10ce601387b705924e3c19c9485034a0afc1c28389077a256c49282c907fe299c8bf8a8127c611ac4684339804e1edc164938f0396521415f8385077a256c19c82f7099a24b45da85650b12169c446913711e21e02235c5890fea44dc6578df50d0a23c4390846b0cfb166421f93c7254648cc33e497194ca071c53f467d8aaa0374a75867c92df13342d3496b984e2fbc3028bfc8ef71624186877a92d31e643d18d1a83eb07d437a49678f46368a4a5c2bf070a4e3c4ad412f87a61cfc4a540718b320ecc212812f071e03bc038810492b70ecc06685d7270e137a4a5c35f29721c7a490c3b107d30b0ca174339887e19141f483392a2524669f18bc88f230eb448c43ef8f220fbc7df82771f7524661d38afa92274f8c55248f18d0a1bdca1490a52362252a467c4cd09a236423c8d0a320f209d47e5473d983a134c60647058f2e53e2253c6e3094d112639d844883b715f40ed46bb802a1c12353c7a512b51a7636586ba8c170f4c3c844e58eca139229ac3cb0a6900d623080348bf324646d9452f8786244a232c4650a5d0be61d7860a8573472410f83d505720e441d882f886e70e741b9453582ae1a9a1f9c3b507e5009eab2802680ef0f041e283c317bd009e013895915a5009e013807708d7133417b4077804e16842d28639087e01dc54481cb18022f4460584d1079e302400688cf0c8a4b04471846b22764ce449093e30bf214d45de40778b3210fca70873710121a74952826909d64f1c03b86a511e21cf4075802c92bf2b4c2688ada92b71984a7144b3a76609ca0a0c0cd0281107620e841b0965247e9f18cac91630aa4552485d8cca256a013d565004d1c0645891d28c6b0e7431a410987422172013c6391512072c5e88c010aca257c084942b18160f3c4678701004e3022467d3fb0ed62ef4390936327c51c0631c8c0323aa233c5de8be10db30ee406682c70366040c07580ef04e5042660085650b32145439b94110ed6300c4b4853b0a7214f436c83b91c2603340d98119005e2f84084891e8db3300460486610eee259c5de867f04324f8c1d582ab12ca447c46888d90d0a1a2443487cf0f26126c1de841b10721c0436c49698e6e47544498bbd17c20ee470980cd0212247c0d9495f9512072c4af88f692cb0eac15591d092c71a144b0c477098d002e005873b04d1257e0e587a3282230224aec0ef2835256e15586d692b3072c60049558cc2336a4a9d53f1e4e1c6c02f49518e9a14b24a7c7950e9a155a4a5c27720f524860258436801710fc005892084c7467c6fe8262924310fc2cc92a312723edc490494989c6499a4a3c765027e16f2308c1490c21251632786190dba1aca17cc2f904c1250e2f794a6822f0e2c08b80609283166c984493f95ca24f60e58c1e92770884057407180e201d46a741a98b3206a249cc43f25d921860b68860926f2b140e58bec88e3067c2838470926b1e8c3cc8c9080831cec020864682c316fc0b0493186be1d348dc9296894f491c25346c5a13e1aec88786bf22251aee35d86c52221202e0d3880a925f4d5c132492d8f322ed2495c74f0df1249e3cc8bde83ef4a540fb49258f322a52491d3ab23312486a1686b288931124038852c923f151448393890a4d1c2613385fb04c1034e27180d28aaf155c2cc9267123e000c1cb45578aae1c241cb455b8ab64f1c001491f8e12149c295844723212476023925892331e9c48c491b887211b248cc7990f4635fa48bcd431a82105469f473d88d6012c23945fd8b362daa217c42f0bfa1cf248ac4e30a4e01fc8a44913878a0efc5fe491188a24372487c04b00aa065a485c055029524262f98436804310fc9e392bb004211ca06cc0d91dd11d0603b918e81b3) (ReplayFast.packedGroup 6 0x234446c883905ca2074562934d283d102e2b886610d1a102c54e85e314e1102e34686610ae20e8435385e111b22074a02840a916322c453e8af327b21cd2458c8b1258e2b72458c6610ae20e8435388d9103a501420581c5258e2992205ca690816292a428c85111622b6a428c2ad05562a7239acadb038a298a350c6a110a21cd4771498582ea404a4bac7ad126125ce3d68284861f4614a0792d50e9a0c3c39c867f1e564c6c80b414d829a05624b8c5910e0925ae2bb850c92bf0edc73a812d071e06e2448c3a71121256e4ac8add0f4a2bca4acc7970f362b6a4a7c5710d4d24fe0ea8958927b030c0e58baa926f24dc5aa811f170524de08d811d1a6105163d481448a13030c49e80c303aa072c2848c008bfb459c07145098396030c49b87990b12016c2848c190bfa2fcc6f5883302ae1ca44728be50f9a383c8ad8c168bfb0ecc60e83e91782038c46891370c3617f45ea4937927e1e640ea8937127f030c49f4937926e030c4a781cb0a2230024a7c05b0186072c60c8c0117ca0ecc1648833285e2fca4a5c225005924de28480c381861e9c0aac15501861e8c4b9493187664dc2496d1b506763d4421d48f78f4630aa479c3af270523863cc8b9c8fd30f5c39c938306be52e20aac7e911e61ec4061805b11c23a4c0ba81550b4a4082019d1e106f2497c34f859d098a44bc91981590c8200cc37b48f38fd2515431c415582ae05545f8414585aa0f6c39c835b10a20512473c1570e52456a3f4c0c3039624b231dc43925d9127e2cf8eda877b072c47b42c5858a252a061c1d501850cb61568b3883170d5c07340c380b6072c061832d180a161c0c5896b09a2302434f8c050f52478c0ba8bf102ae40ba196c18b05f2016c0c5832d0b0e072ca2a83bd291613445d943bd8aca2ee44738bc8865b0be40e58bc5077a1ec4615866509a24f8c46b88db10ee21ac2b285a7093e14e405884df084a0464610872b09f1030e061818b00b60be43f4832d0c75239e2688b79298918ee0e581d10aca0ef4585858709a22de431d48b987624e323f4c3d705861fa242ec2c300550fe61d882c30f5a0fe20c5c1d5031518be1d9942e82e7144c317807d02e50a861af91c8831725d40c5805b10ba0a842c485651172134447081cb0b4e2fc416ed40711190a8642e82a1031616242b288b909a2072c2d3888d226e186c5e880f105ba25aa470c1cb180922e60e58c0890bb0a840c581cb10ba16242b2805b1172134447085a7111a44dc30d8deb179e225c8ea8bba91c3016c5d748b998c630ac6f587291066055c47289370f9a383c7048c2490bb072c150818b07d20ecc2c48565176613442d3888d226e186c2fe84d110b9225e45c88e687d30ecc1f4467d912e223a150c2a10cf9225e89d87e08543016caa8818b077a18e42b281cb03a22c2c26885a7111a223c89b913b0542186c57c82bd226618ee3c88e868bfb0af4a1743bd83a2072c583418b8186072c02d82c90bfa0ecc3db938f0e3e460c1c283bd2aa2256c5d781cb176a072c31d91d527c61334468818b05ed18ee5dc8833177517f616481cb03a2016c3db938f07fe0d7c5838b0d15f620cc57e455781de120e048810087e703bc241436da7c62cb2150c1cb1bd62bf214fc2c90a81062e44b8290828b1d7c1a0833f0c763d02038c18b072a0fca02dc027151a072c0138baa80a7104c2364027804e0db4533402786da009c0e6807100a61e5402d8adb0f3a506456e405b804e0f543ca82a3117d014e013940f00e207341b680270b3e016c31c895f15b61ef433080530cfe4452029c2bb019a0ee4029897d22be172432780f1053e4e0407e405b804e0f54038836d057a016c0d2802b0766460c1af836511ce05148bf802707a20f5415e802b23061d342c593e311a21fd489b8caf0d0a03c42048931053d05160d18aa7154a2a6454d83d1074e0b3c74388d11072085c4a7405b857a0f540e3858b0b3e25c453183d10cc2016c01c80e311a21fd489b8caf1bea1a1439080f108120a7c150837d26e224c463e405b80b60f5410f8d89076247243d9874d285e155a038c1cd06da009c03887950bfa1e5447081450f322b72470c79912e101c601388f300e1120e048810480e301c40e6858b06da009c2418add153a17344689137195e1a148ea84cd11c22a2a241c071004e1edc2414071804e01c431c94211c25260e3d38adc92ff199c5e444838582166435193db0dee1bd424186410d0125f61dc80cd0576457c33c897b8772087c066870892f3087c2eb480b8d460b040788d5086db07541b680c383962e9a029c3d9034a0ee410f80cd0576062c2eb82dd0366001402980ed1016030a4bbc0e901da00b22e2c0f105bb0f640d283b9043e033415d82dd0b8923de3d388f687e70d6c1f9496ba3aa2ef24aec04501390db601383d5057a0db41d9918300561e54401942f0f6e0d943a688e703961dac4b5858912ba318c5f686051849257626891d5173d239e15e821f12b5238607892a29173033415c48458d0a10321b6c80306da21143cc81cb11c121161b68803004e0af42cf81d103962c34585858909a2198442291d50071211602d83d50762087c3d98d89239250bc4a7467d83a2072c586436d8f6e009c6c4836c8ab713448ea436d857a0f5407886a306da14f60818105008a036a038c3d5043e)) (q (ReplayFast.packedGroup 6 0x25ca00fc01f0f5a007c1648284803f05340598259003e02c415385050576335c620855d18da316463f8c8d06e65312282c0b302f60b2c22dc0cd09e1053600f80f7029a1904205c7a908b6056492f414d8f52007c16382c101623a5c153865b0dc2478c6208c59176231343f6881f074e068ca01401f803e02cc0a682bb05070a9c20585050cc20a0a282cc1b0392359a205cd7b039230ba187d55d1eed053600f80b3029a335c0bd830e84b32084636414d8596007e12c86ef003e19040a6925e84b3007c34f87a90de1007e153865b0816007a02ec097012200b200fc01f0cfe1b8402e817b23c60daa02ec95b0cfe1bb437087c900ba096433f86e10dda256c02e86eb0f9203fc01e941523c200cc077837908961aeca8781b8803f196c153801f08170aec16380b3050715746368c5918fe31341e083a1069e0a0a00fc01f0816140663681c91761007e33f86ed0dc21f2400f805d033e096604d808f01f21da200fc67f0dda1b8400f86eb0f921d8c47381350776171c3af8761252a1c1c28282590a021754329855f0f120e5a473c7610bee07da326cc6d0c9a32320a1c011028514c62cc81490a6122ee99f81f9012a067a457c07d033922a6161829691171634473486f85821a8c206485f818202ea425c2db0256340a41bc2a9189920861a78c58903f31641678c60900321bc0d741e384320aac0f180dd281226ba3c1c3d102be1ca491787828f7f0d8494847758752361a385c2ab28051ab63ca82848d1710b4256454d83922faa11dc6ad0a9a08ea31bc3ed23e60f1468c45738b2252f2281c59d01e215ca06ac599019e069423e80d50a0515ce358929a8a330d342b943e3899e18da059c0b318fd0cce15d821f106d03ce1ac81d8816731b45d880b312b61a2c64680f3043e0aec41b803c81e71ddc3de85f90cfe335c01e83e321760f141d085710d4e17849cb88d10d0a44dc6fa872101e634bc168914e81e70d1ca788335050e0f640788fd7054a06f4819851902d6058c19980f310b624a401693e5026206d2345c0b3191a16441d0870518991796077802c8ae70f1442543e3855e31021b8c3610a32067218bc2cf06924d02189c1490e150bee00c819c816702cc63642d384420522168c0f725ed0a06a0a81350a320662059c95b01660a043308c8c8503323c64693c117621e941e1864d074215c49cb81c5050253c46e58b2085030d1c1d0864d16421ce474388d90f9e384c1dc8067019a150c0d982810d0a474436a84cf0c5a0bdc457875c850715c49cb428187b6533a059c0b3191d07b614090ba8167323405981ed23090a061f390d683db2ec4620895b016607b466b879507864b543a687450ae2538c46e81c50fa61a6ca788b211a5e0beca9e9481017a0876047802c83db3a3c05941d985aa5272059c0b30cfe335c3d2898c81bf026ca9e40b38166313205ac0b10d120bda059c79506e23ab44ad867f19ae0f8c0598bc7055a0e843ca857129c623743e991f311b220749f38813016e02d40ec87fd0ffe46743ec81ed2552179467784cf0116037c04d8c7881bf3e0c3a88f808167310415687950ae207140d183a129c623743e991f311b22074468821d103e08649f38813107202c405a80b303ba15cc18b82d105a60c4c88f828305021d2c3a2868b01be1efc3ba880110be4aa42f291288ae7347c6978b6687c70ab4756839b0ae2538c46c88dd103a1f4c8f9834919624f9c409822f03462fe21b8d42719ae1e541b881ab0ae618f40e280b717b6222ca0f43718f2a335c33f895b0e72447c1b082cb0c9a42241f283e306e215c4a7188d111522d2c673882102660edc16a8095290522a632688a919521e4e2ce87929153207c75e83db0432263c41c437187b631046268bb1234e0dc2410c361169654f46734371855a0f0c0d1839b0432264441088bb249e0a0c1b886d70daa037c40c84cf0bca22a24c8c39b22ee1f0c17286ac931f469c1b84851843221424c6c2cb0c9a42ea4c5c09b22951e4e1ed91ab106a3d443c94689899e4a3a32ec129026e00b2326c2ad1899088611093b2843b11e4344865d043a19324c4ccb9016e2dca4c3c15f0cfe40ca4b1c3ad0bc125861d383ad14a5256e20592451521220e34285e08c53220c434862889174d6424593a888172a4492b840a9163199c45893e292b3505c9f148b19d162362428c8ab17022342205ca910e6a102a3ddc3ad0b1a1c1239aca590c95102e548840b15c62b4c54f8a750742198c3d281c514b615ec39a8aaf03461e942ca87bb01e21a0c9318ae515be2b842c8856d09c217844b18d288e6b198c2ca86830b5e2b7c572856d0bc71a342f0440b9522102c2f18adb154a29f439a8ab70af62dfc2bd8a7d0cce0e842b893e311a2068c2ca87bb01e21a0c9318af315d22bbc2c885e109c21a144b088808bc72a4420586610bc62a7455683ab14e215c43dd80f115ba256c38dc5e10d0a48122f1c6611522102c2b883a10f4a1a9c46c88db103a1f4442885e314d229ac52582af016e06bc1b9823f02320d1c0f482ed01e229b418587170e36083c90245e38ae219840e28a5103461e941d085950f7603c43418a6514ba16442f0868525ee131c93184770bc6297a428d4051521178e2708d288817214445883cf12b2102c56d8aa514fa1cd448983a10cce086445581090346) (q (ReplayFast.packedGroup 6 0x130a109c25d180507661c48053179a073466f81d900da33a20ecc053179a073466f8389038e2cf470681d919ca45d467195310766162c26885b919d61e742d3888d226e37ac66e88a90f12324a0ecc053179a073466f838900da014c5e681c7167a073466f838919d207643ce85b919d507660298bcd039a337c0e38b3d07120da40ec80cd00ce219c169819c83b3014c5e68389038e2cf40e68cdf0b7233ac1e88ce922ea338c2c58c9327c61c2c46588d0816b03440c04053871202d46e58053038e2c4205ac77b05f201b44b48053038e162c2b383671f6a02d45938b4d169e2d1c1d5866301c60f4438585e111a20bdc34287f5226e21e404d819d029e00340e08b4901ba084c26540b58ef60be4036896900a6162c2b3836710b204cc09181d908020bdc05a835105ba3284a888d0c85bb159c269870b0b4e0b7464a435192d2346c68788cf06a102d664e870b1a29014e3bd82f906ce249c5ef806d17ba014c6e5892105862be45e780b517b237ac471913b261e1f8432d93d117a902d61d782c322c60e0c4068bd705f22f7c4908bcf0796372c57c806d17ba16241b38f27016a2f5433588d111b644dc43588f5001a2f4a05ac3cb05860344734865b0cee4c3c46891370f021a142cc847d28e1014e3bd806d17ba0be45ef8589124e159c1b38fb5176e2f5c1d5866301c6234446b88d911b621e443b88690fa202d457c870b17a6026c3f68401033a2f6408c814f09c2132c27b843900a51fb61b38401023206bc05b866d17a902d60368bdd06ce216409984df17aa100405a477b86ce1dec3f681cd038e33fc5a08dcb10b2048c0ec8c9719ee33e41fa8cec8fdb1dec1b38bd117be074c57c8dcb10b2048c0ec8bb717aa2f641fa8bce8ef70d9c3bd858b039a071c5a083b71b96216464b8cf70f1233f499487e5870652623c4c7a30ab51dee5e881d30f4e2be46978dcb10b2453c0918bb717aa2f642c391d509a213345ee8bd30d3e0b447584021813600823b0c90908e51c2e2b380e309a62de2376c2c922c60e0c1b183af29311b8601580fb2932065434a843c8cdb026c1b184010cda0bee09b80eb05f51416a4d914a87130e245e681cb1551035606a8ee887131b8428283890f321c2a282c6e10a220e245358ab70b161bb402d8aaf1566159426881c705f2294455c91d50b4e2a5c44683e9226e1412385c2f915711bb61c48a6b038e45d45284389927a00a41c446eb83962f42370c6ad155a073453546ad927a1a9e2cf8673805213c2338cb27055e2d321a8c58706a2328a335c7a30fc118de0d68fea8abb0aac2ae45f9911a223c89b913b1bd6247c6a045cd8e521dea1b7c4452795097612e800306de20122aec5890d1a199445e454d81a219d4a9687e48a0b37ac555432d85520cb2280c61b18c637ac5ca44b58e5237ac43e8e0887eb17348b3870e85d72cec6f58b2a853b2de4353417787460f340bb40c5a5a211bc499812706f619cc06242838b22057c3948328845b0b3c1e394d90969066e0cd829c829b0f442c881a30f021784471822d0f85018e04a81931085007e62c814d05d6018c16482bd003e45d41618501050a11f41fa8283193e2f1c59b857519b20e9c3468cc10bc2238c32d87ef227638646668039235e02c407d8800850714040a682eb00c60af400f9175054e0a0c8ab88d1226e14145d88cc1191d141603182bd18990a0e33194e916962c245cd945b0432164434682830f01140603182c9191905360a6806285d7018c16486ac850708f447142599e22139433b406380c631b211ec3a729ad08ee40e88d922ad07de23e857d235e48fc8cc41db82c652fa059c42703b64762031c23d003e2fac03181c50fe22d6a031c063047a2fac00f81c516b6033c2c0828304b22b0c6c292d101e20fc48cc885b2755018e11e801f00c632a43f8823d01662faa031c2a7047a2fac1e1823b0742018c69d8663272e15b40fb8d3685cb4ecc2f280fe83b711fc257949303b50a0e03182ca82ef0864331817705ca08bc385423d8476007c01e80cf0b0224cc237837b06f2046411e94f104b20a0c5488e190e2215b43e388d7191221dc27084fb05d3104c8cc423d807a0ba4193823c85070a0c00f40c5805a03a4062423d803e0a9c11d840304790a0e12c803d05063212174c01f05d21fc401e42e980c6007c28182ca847b32146c28501152108ee031855c8473160406a41f7803e0a9c9cb857516b636142a68ac2816707145ad406398b231b403182c1003e0b1c15383a1064e31045d881a301660d1c12c8a91007a033c2c08d8507e2376437586ed03ed05de40c82e9047902ce626821902ee100c31b8c85108e21242be883922ee44ec11c823b0cb60bac1f8914d1641018e62c82c1189a0b1c62080b31762068c9b5806285073614548406398da0f04a78881f00c618d211ed489047902ce00f879501660fc401e40b38dc219c433581590f1a0de4499803c803f007c28280b305860af46208c5918fe31346468c8f07461c142c88bb08167316400f85050bf202cc15382830576335c6208c6d18fe323c12c83a30ec10a0e282828301651da611c88488ec315c4aa1450585820b2416382a70ec2310462c8c7f176231343f68505074e4f8c0d188508ec3007c2eac2c91db5171e00a801102f114166208c6d18fe0424626414d8592) (ReplayFast.packedGroup 6 0xb8c9b480530016071c2c5850105f6201c59185fd1c9d201e99a82a7075e0b5417193690016138402983cd06ca071c2c58b392a0e1a3447188e9100e21d44358b310b4e134c17b8401013604640ce84f709f21164209870d28fa12ba17dc2e326d2014c1b28b3b173a202426082f70162100404d82fb10b5140628a81c710fa226441d8b6911a244dc2804899838e162c25a8809173a225617b80e30982234405887f510b603748e7487d967612d4595485d834e139c26444b582be12d2428c7ad1259210e57b8e0d177920ee0718c628fcb2234447913722764f8c5f98c191bd6307a3e5c91918391e66047843d29351cbe3d48b6a8db3255466546ada29a555c57b4225844a03a424080c1015d017602e8105020e03b418a46399766038c5cf4523800a0c1a259c7991305122e1b2852287131d34495424388ae43da120d5291e2d05164a5944a81cf002c0ec80e70a22039c0a281c70d5a293407386ad0ace0be445f8e0f028a0f340d183650b0e090412185a709a22ba42c385670b4e13441d784e111ea0bdc1c482c310ba03341f98385096606ca1c4c913154a234446b82190756199c44088770916122408c872e84870be445f888d111e44dc89d824326f237ac4898921159d090e17c8a94848345d42b388bf075e161c5728ae326f2238c474913b10d6038c2d38a9f09a60b0c06682f704420fcc0f2c2730365051635681450a2229f20a2c2f914fe23bc9bc88e311d244ec4358145149607943f08a7483cb292c1b28389261e0b0c068865b1cd1051617c88ef0b0e45d42b393eb14e9039e35685870a2a167c31c86731c1e159c3e581cd15a62b5427087e501ce16943cc8add028a05d4564815f2041039e2c386ad0c72167c33985670f9607345698e0f15aa13843f281a3076e20ec56e86d9153a08641d593e323aa199c46888d711b2122c89b888110ee207412082431bd612240f281e902320d6c073483b839a14543d4814502ea2b240af902e8fcb07347078ad5076e11c456d84d10f12169c54e888f019a21d40d98119025a13dc110841504e62a2c077805d01fd1f2e3568a66853b1e9c268829c8d5b521435682f922ea1422370c5c30b7e1d0a34cc58715ca1e24553468b8afa11f407780eb062a1a2c01644c98ec61674264455d984a038c5e144718f4e1e8c56d44118f322bc209dc799172d02b61eb828c80170494288800b024a07645d781cb038e02b45478dcb163d02b65d781c703960f340d183af08220d8c09d80ad19aa2e5442c81331a5e366c0588804815b2ebc0e581c7082204ec2388b350ace0be4056447186c60ebc3f28d2f018e02f48a7813306c60ebc3704411879a2a845778a5f22ea2b843d1855d05f22bc209dc795261a0f5c42740ad86a22e5a013c1f7098d002e09281d9015a002c243806d004d002e243802706c60ebc20881c7032a200c09d82c307ee0e0c4068b23090e009c0ca81c70d32162c592861b11c623a489d886b0cc247bc3868b1d001623d417b413b890e009c1b181950822071c4018699079a162c0d183af08e22ce45ce93e30756086446888db107244dc43582cd02762e3c47a88c688e3121c0138363032a10440e388030d32162c2b28fb508e22cec59986610c36238c474913b10d61db447a870d00160bda238c4d1090e009c0ca81c70d320f342c5855d0556202417b87cb013610fc005862d08e1201610c866c88232ecc243802706c610449c883af05860fdc1eb81950f2a2bd43f088d1226e186c5da4411890e009c1b18195075e200c4768411104220141e383cf0f0e2ff2410cbc917960eb440cc5890e0920160d088ed0aca086405b83a90982246446d87d1107619b23bdc81d0ee919b69f183ab0cce1cba208caf7161a23c458540ad824a0764056877b00da071c2088795261a0f5c40288590d3110460e3880308222c6c1b1819488230b5c400885911f6071c2c5841116722cec5998cc111d221ac33688fc882321640e3858b0cda0bdc4048b230b16134c20848098e162e72402c79912cd1a663d188e08a0b0414081808f06290c4e0a78698832b0b5c0998d2f017a031c1c78149011e06520f7cb2b18c61c2c5b140ad824a07643bd8bab06c60b5c1d780ad03dd04ee09d850483df0d8c1d78f27100a0b0c0688e6907ee19dc1c2826103de08841894805900623b447d88590cda0bdc5d9870109a62ed42c4861b11c623a489d886b22ae474c5e147cb8f96038a380c4d3161a2c142c4870090030b0c06881070442087604a821c8bff0e0c78b40ad8bfe0b241fb8385015a0254047802d062a4eca3f6c4010136060408287c1895206723bdc12500b645d4a4244c184320aac44c80e2824b07643bd84c1024a1f040e687ed03a62c1c6e58d2f178a02c43d388b08fdb030c53c47c183b21dec2608125039a3062092cc051aca05540d183cd06ce071c5b883b70266372c6978cb7016208641d586670e5e385438694231c7207a416681248e5f234446c8839103a0b348a1824282ab055456b44c18ef6016c09187da810b1ea423e88950d3e167492f878b01de130439787c1010a1bc23cec58107e2033c491477b80521f6a335c0d1058e06042a645558f4e234a1c4ca4b22ae29a2005c43f0016026c23680ef01d64ce432e830a86a3198c1d585e2804320242aa802085bb034413242d381d6)))) (q (q (ReplayFast.packedGroup 6 0x14e4098c8c327c500d62668565082a23d429d849a805f13f40e68baa803304d472292a700a202f448281491111003e0e687db003200bc09a84fd00d204f460c8be902624f8c0db92a7001e2fdc46e837906fa02c41a487d311621a6c5ec8035185504f63ed802f036e0de400c9329053a1f6c0178135254e02c4197813d11622f7214ec7db005e06dc1be8379003204c401a8bb3027b161c2ad832e806b1ea416086a0805f073427e856300321f6c034803518325494395802f0b42133414e82f70f52191404d9121027a4492017c06909fa00d42b18be90a3a2364434872b2a4a3064610836d0a7614e424d802f0826105408c82f7013611d40cf875522110db603484fd006a1f6c00c851d11ba1f4c46d886b11b21f3c39595251832308447a82f701360db43d48645222e445409ec475255604f21b6d52500d22fa41ce8c2b055e1b5c280868506da2fda01ac019065e15643d4817b00d2522c26682f7013619147bf911b085200d485782c111fd156627e867f065e161c2b1806923aa1344612891917da1c4433384e111a2235c43b8f3b0c4914061df9230865f13f45d542818cfe307439e8663013611d40cf8755223900663ed84fd039a140400c8135254e02c40db837d06f204c45d588b127c6234489b828128262f62140d41317be1c3c5e7413186c20a0200cc1cd09fa1f6c03485230a3a234489b8879003202c406380bd0262305c6138c2111620cbc3878bd70e420cd45fa4131816214040e687db2aa213f409882f701361914239843908861b240cb819f1756053c8bc88b1099621bc5ec4019839a147446e87d30ac655441ce801905ee04c44b78c16826323d45d540198136216c0c080eb01e20a9c03b83ed068e067c0ce81310031148e447913b0a3b4f8c2ac890117c914060e684fd0b3e1ef433f8501183a199c89045018cfe198c89044fd81261f6a260c7111c3247e427e42e597ae38640ec409392660df4237812725a2033c6c293b305ca024c3ce44b180d2038c3b8855d0e222fb2245c163109512265f68bef0c360762042d41101090fd622c819c87b7058c016435582d20d521b6c3db0e724a3219ac361066a0f640ed802c865b04d42bf92610a161c64aa342eb8cc232ca09cc139085a143a099c13306da4f8ca62806d167104ce5988b6d01c601b45c440cb865a19c2034c5670266014c034859f019624f402d82eb14d229e453a84f10b0e0b8c07382c123aa133417b80f10d460fcc97b895e85d704cc065805b127a01a45348a7d14f229d4268948a819704cc02986a6812f032c04b80fe84370bac59a4133843634bc06380bd02650d8e2c3870a826704cc1db83670f3254f214ecc0518560a7460c43138b0e1e2217dc70b05ed086e02987da8383171c00d919501b5014e17180530916039a0d6c22500b90556291947e80a70d8c03482e326d2014c00585150b0e0554707813310b2137c07986ed01620be406f81c105ee1f9426093310b4d055617193690016014c1b183af00d20be40368fb504360b541e99335054e0bec1d58219035a2c2c61981550626238c3f7913b261e1ab432d870d0cbe3c5c18381190c02528c0d7431385c6014c1e782d50016161c18d877f0d0a1c8423e833f106a46ec7a08459246616fc2e4867b096106b62c380e30982234446b88d9226e21dc40e950710262c3461381e9035a1384a0e830685f7161c0348bc91796541c47182ff22760bdc356809b0e1a3c5c18382410c0211d210dcfb500da0be417193690016014c1b1806903822ecc2c380e311a244dca838bb48383161c5e48bcb17762f0ca83872909c2239417f87cd05ee0c4c28e415587561f2c60e88d90cce4d44740406985c6162c0e381cb039a01a40aa81c101ce2a7452b83dd00522b4c3c4932915b507060aa81cd0b1607040148e0f043632d46b193e301be236c17b886b12dd086e1b381c11a5e02c48a785430266055401483b700d207342c581a305c60bec079812301be0bdc385821b0e5e014c1e6880518cd086e2c5821b1ad213841fa40df86ce037a1fac58b27c61e244688c630fea21e48e7815f01ba18ec28d42fb82aa073461c41c18fb6055617c8068824b162c385889480d307340e5858b03460b8c17d8501076e00a4707806901ce2a745698add15aa016ca34815511a2235c27084b523aa220443b8ac909120b541ad80f102324d0ca4d80fe80d3140470782fb0052073403480f30246049465a8d631a860fd46b641258a020bec034812301e60f4469780b1229e151c2a18367026600a41db81cd03460b8c0e085f9024a12d46a0880527b6014a092c2e327b604922fcc1c10b16086c2fc84b50b4e351c2688d40843735943c48d76838332b425a8cb680d334bc05883670266383c01483b7039a162c0d18cbd1ad635cc079812327c635246bc88d111b60f240af84e10fea21e443588050cda0704265851d11ea086c30980688b6b089428280ed062a4f5401645018fb60bee17183af06ca140417d83651c1e0ebc2c581a305c604cc376885909be02c49b480f30802014c00582f7079a16d417f8c63096a333c4028d948b6b02c42da8dab098233422dac0b10b6a0864260866d1b4516d636c8ccb19b623d42da868885f70ebc171836505f6140663e80e685f701b40e382e326d23ed402982fb171e2ccc1a88b9085f7) (ReplayFast.packedGroup 6 0xe3c1b4858b038e2ce459d8e1911a244dca838caf037e2c9a092c12518f90ea61be936c871f01a40e38b28826304c418dc06d001d04c604b8bc90262003c8ba8bc1076601a45dc83690b7231f45e58bb70b1211aa098c097001e01a45dc8af702420e940d08e19006223445e2913703de200c5dd8bcb059e0f2c2c4950710720c6c0988bb686db2304449429daaa60a72195c32b1f2e08dc28f432ba0ae0cac854432fa1ca3fbc279911c86271f040cf430581361f0420040db81360b8408380a701b6013402881972576171a0dfc2bd18fa1a14092c37d024904c615e8130812f003c04b8803001e01b404b800f037e45d418980690f0e0c140d1858b065e0e8c1b68c4f190e318c1e68219247238621b6c0e30f122344641950918950cbe62d878918ad0c165d98bab2aa61e220dfc00f012e06fc0f7c3690f7e05ac39f86e50bb60f4ca33809b012a076c97391b2837f07bc0d181bf001e0da418283d1065e071c58e83f516290cbe2c5800f057a1fb40e3829c860b07bc0df800f060a0af40e381a3169e2e445b483cd07e90c160f7800f06d21fb42c581c710120bda0f7c1bf0746025c00781ef0f0e2ed431c8bb3174a2e8446882ab060907be1b482bd0fda0bdc5da85890e162eca0dfc00f06d2159c03481bf03de07641978351038e2d72197c1c716bd07be2c58369057a1fb41c741bf8ace003c0348bed17de1e44258858911a21c2c89b8be309120af43f641318d0a085c092c0f126d902962c482ff05ed025e007806d024a162c05280970aca04c48ea8c87034607bc2708c8a826304942c58789012d04960528125012e003c2dc81ab0aca0f840bd955106264f8c3c488d1186630ac4c08c2517ba44dc27081d7079e1dfc18d81310ffa1c8c393868f08361f12052c069012e06fc052431387660a061b48c7c837f162c034878918b504960348097024a06fc2c581c705021e245c74281838e162c0d187890aca47540f784e1172907be9f188d11fb204c20dfc1bf0b0e2c1c3f98c20837f06fc3c48b0a837f1fcc3c48c24824b02942c581c70f122d72052cbe90b0e1e245f64097801e01b4007809722ea159c05281251b360ecc8ba85b906d2367463e83511a110496034800f03de45d42b383b3024a36542dc83691b2e31f41a88d06824b003c2dc84e10b16068c0079175024a06fc64183d11c3200c44688119226e220495c84df063611dc2a180f72435049600783b322ea0da463e812518c633c41a88d54824b12d46d181251a1d07be8ba85671a660ecc8ba85b906d234d463e835103b10296007809722ea159c0348be5014a305c60c871109c212c4018858711ae0464449887709ea104c14041e3857a4a0a063c68d03c5025e007806d001e01a41b48313018e07bc1e9836d0ace071c2c58369012e2e0c5c88b8f06a20bec1978b46812f0da470c88d10fea0ea4200809b02320674018814f02c62e145cb86590296037404b43a98b160a7617d8b2283df003c034829d07521eb49cc82bd038e162c0d181ef07920fd45c7870b16f50fd616783a31c32234441c821916210ea60e3858b03de0bec5ce8b8f096a2e52063c313001e0da403480c707ae1eb49cc83fb06f60ea439c91b50fd20cfc0b3918a8753162c14e838f838e2d743858b52818f0c4c2b3800f00d2031c0e3858b06d22d545af8b5d06a21c2c0ec8b53065f0af404d83f50301031e03481c7018d0c4e0078369065e0f4c189836d8e721eb48da93990fd24d2c0b3837b23160cfa189c31307460cbc00783690ace01a4aa8836d05ee100404d8119033a058c0a5804d0962234489b838f0062309461381072a0e0af45eb438f985630b40c09507057a2f621b6c36d0627003c1b4856700d22bec5f48be706260ea427084b10802026c46888d70232067443c887709ee053c209891b09950cbe007856700d20a7418983a305ee12c446b8877065e14e42c38b0718421cac42a432f865e1c2c1c7436daaa20cbc1b6838f98563094090803086db5544385432f8e162c2a189cbe917da0d8c5f1429d86d2100404d9201033a04340bc40c796be2d5c5ac84b516a1003e063800f1871031e3ed84fd062600640078c690626031c14e93e30cce236446d886910d600d420382f68627031c3ed829d0aca003c9f1866711a2236443c886906260cbc1b6809b0c8a11d42098473087231a409a92a7032e02c40a784a10a7e146c635436d865e544417b432f8b0e162c6024313853a4f8c46d886b11b221a433380c7001e01a401a82f70136191423a841318a6159409884e118d5031e0078c6f0fb613f41898019001e0a74333867f0b3e13449f188d911b621a44358c69006a031c17b4313853a003c635831318dd0a7600784fd18cd003e0e6800e818f031c010c59b087e538401040c78f7a4452007c00f173d00be047946e801f07343ed802f0aca01a45d180c70136003c0cb819d023204d41a38361175a4f7c5d2400f801e05a43ed8165071e05ac063809b00d200bc5d193e311ba1f4c1ce8ba50a020a9c083413d86922e92063c0690fb613f4007802f17460bdc0638011011e05a4482819702322eb42b284150981031e017800f0fb604f405880c7017a1b241c78149032e4fa443080f501f60e0c1c5939311622e8209ec7db282a2eb43ed802f0aca13f40348415027a5054291413d91ea)) (q (ReplayFast.packedGroup 6 0xe1404c836d04c60e0c1c783a3009f023c10680bb0a1e1c6445d804f04c200dc07a83ef17410e8e10d806d001a0b0c1b68369004215a40cf8119071a223c2d3438da2761fbc1d6930f035e196c0588e6884370e8c0e3802082b31674068857d1e22086c6ec866f0d16056494d86ab04b609641c69224878f19f447a43a3974e074c010438f876a20321b6c73d099a1344609435d91f233fc1e38d4886670b0c05a40ab8f0a14aa010c00d00420b1c055831b80ce543217ac6751e221532141c6751e2219aa055c02100da1f6a010c00d00420b0c1d882831646008400683b1058602ac141c067019a06cc43380fd024e09f604c85e481570a0c17a82e3001a008416187e3015609f42c583a7060b1c14592427d961a1e4440c40ab801a008416187e309a2159417a827d169e02aca624283801a008417a82e306d20b0c3f183050636159c1d38b250d1a178432d8e6901a22c6a13dc68d059e068c9b9828304f644e218dc2c30ace2c0c586879101a2186c734928511c50c16006802105860ec41b483f7070e1f8c17a827d03be2cfc5a78b450ace0e9c2c480d1030239a45a1865b06361dcc5a388d1226e09743878b4885eb2c4c006802103be2c54006802105860da41d883f70706203413e800b0fc60bd4268856503b20c1459284b516390c16586868d0b990bd613e81d9001a00840ef82c30fc60bd45b48b6501a2159c0c080a485eb008413e81d905ea008400683b105860da43f183f707060c145c58b550016203425a8b82860b003401082c307620da41fb838507060264068880104ce09840838103003a196ca5880dd0cba002c8e783090fee1c3453942f5801a0ec41618afb1606458c17c80d1070606044068701160109f600688a7004100d6275861080430c143ed803504fa31bc2c5800d019a372c199918d077206cc6298119004213444498c688043162c4818cf71ac62344018831b226e35946af8cc1004235aa13ec305001a1f6c0668dcb231a0ee40d9803518a604646008c09180613441b640358fb6003406683b90366049c08c918d1b9622b40338305039a00d413e8c251c321c4401888d7185620ac17a87bf18c509f600688ad019a372c199918d077206cc093811900ce073401a827d09a20db45d6427d97aa305c01882ad295230643df8bf2806b07340068be517ce2fb4330894f11b2236c434886b013200d401682f701de216a138c7f5079a068c16791cf107209c413e86d686a30e849cf431b89a6224a182c00d0fe21f6a17fc2bb25dd0bee2b684c085df1e5c1a842c5a90a53f2019c7a900650a762b693de848f0e6c28040199b0a0062002c005048d08863db82c4843715f442e40f39b9603ca0f1c3b318f9077e1d888a8837f162c2b94177857625ea09cc2bb12f104ce2b3895a8263076467340e785c6039a005c2e30015038e0bd850881b705ec49e40c3890e030a04cc0bf0441017639d8408805f1e5c9d3400f8bd61762006c00f005e003470680990136017416482e1020e0c141ae80da80bb003404c809b001e0174706802f00d219fc0f180e3038e162c5948b3116722c9c33084d1074e1c1488a87ad1675038e02e800f001a38340178af717822edc0df88208133003c03682f7001e00340df805d001e0034706802f013201a407181c70b162ca45988b3b167219841d385e10e0a1a1459380f10539038e02e800f001a3834017809915ee2f045e58bc90fc21334055c58916f102662b48565166100be02e800f001a02ac0e38069177215f41b4806d1792026423e802f17962efc2c484d310fe431438682ef027237fc82940ab80ba003c0068e0d005e000c59781a901562cd2017c369084e100420b802f10bd02ae28a805d001e0034706836901322cec1f0884300da2ce42b3858b09a60bfc2d38b27111a0af489b85b50916086a02ec05d038e02aa04cc3d7013102ae0078369001a02ac02e8e0d00d2026c0368401033a04ac098867f01c61f8c3d682a7057a2c8c0d1866321ae2c4c0bb8b1081c7077c1d5800f001a3834055809b00da0da40ce8401025604c42b3814f00ba0f8403480e316ba2e24099866711a223642f087f5103a1a1432c80dd10b60a7408280b1169a0a9ca0640e38756198c07183510bc2234434287f50cb20374588829d87aa0af48cb828083bf00340078e0d164904c621380b308da01fc18a40ab801e01b4007800d02620f5c1b487ad01561c640ef413180ba071c007800d1c1a0a7202ec31b00b9025e3458504804f11f42be885d0d16009a02ec05d001e0f5c098800c80bb2ecc04b800f001a0da45da8589057a1e243858bab05ee0894200812b00b9025e04b8bb50b120e8c17d809b1742198c06342fb8b120bea0dfc3d702630da404cc7ad0131025e0348ba2801b003c0368097001a2f0c2c58069194e003c66783a7026245d466283b306d216e463e8cd10e0a326a098c097001a2f0c0e38b32801b0c6c04b8131037e0e3c00785b906d2162c8ba83c91992336c70c83d111a2236c89b886b11ea330c2008119001a00c466a43c9812e04c42c581bf001e0da41d98c7d22ea0e3c1e583c910f632621e5c0970262162c0df800f22ea0e3c2dc8ccb07931344449438f80d230da0dfc131038e003c0df8803012e04c41c783690b162ce459a88930062134c08c8401165d06fe00780970262) (q (ReplayFast.packedGroup 6 0x541a0acc6eb155904ee56a81cb1805038e5568a71153a0bbc56d40db801a302c0e58adc8017016c00540d981a20c0206ac6af06dd022e56b825d15a9004e12e81a7072a1a2c255400d801a004c02d859f001619cc027400d80b6002c006808b039a0754536408b80b6002c006801317c2072c55e40278b023ba40d280d10ec6167423e808b23b20362006c00d00261f6a006c05b009e24cc1bc802703aa0734005800d03b21ea41518a78801b009c0e681d500b6013c3f8800d0016004c2378119019e1d8c53e806f016708e453c406f80b6002c027803106c6036c05982f6804f016c027802701aa005e39b859b034a1d8c27191a50a4e11fc2408915002e01bc311951d0fd5035602d804f010a009c39b859b00b6013c00582e301aa160406781a507e2022c8cc87eb247e547206ac02700b6013c2c0876301a9009e02d804f019e038c2ce8159010a009a071c05b009e002c009846f0232030c0e58c050062300a061c05b01b600c456b408ba3322194264400d80b600345344013a7e64f343d6801280d3016c045401380b6003403483d70ec616749ff942704aa1a9406181a50766004c1cb87070fd6013a061c05b001a5212009c3b31ffe08a421280130365022e8ba804e80b7016c061893480b7075c045806d00b645d4138408b8186022c427808b0186075c036841101c645d40e8813a81870cb40e381d7018645d4401808b05ca074419940c383ae200c04581c7065a0c3406183338f462bba196d45503ad071e0eb8803011601b42dc81c6861b1e8c6cd41c785ca071c47b42e58f462e520ebc5a303ae127a15cc93309e1075e3d3941118d6022e3d181d70116071c5d9408b83ae022c591428186f654820ebc1d7011609c6036948483af1f6c045c1d7011609c48ba847103961552138c08b03ae1e8c138828103962b8a140c0c3152509c653e80c31839075e04589350b72168c045c08b03ae09c48ba83bd096509c60eb808b01c624920ebc06d0116127a0dbc7111145022e04287a701161ec41388a8881171e9c2b3828102f606ac2d281d70ffe1f640db844d0136022c7bb41b78b4a161c3ca87b117fe300428a859d0d3e4784179803324be1e2c1bc8bbd08960d140db8667002203bc601843101fe131c2708415016211dc773862885031ec43ca92110d3e47840198379036e0ae43ca878b24be169414042b9836e026c22186450dbe1aec7c386f08503145417b92cd068a112c00880ef0862102c32082811ece408c22f901a850306f40af89171f8509ee0b1932684e3030c49f421b865a50520fdc2c110de03c435184c505c22352099c13303b2014e02781cb03aa07442b3805322ea00a45f04053809e002c2cf84f115f6014c07341d983b2021402741d98266013c0e581d503b245d45d341d98266072c005859f121a13c441982c90a8229ba029c05301a20ae2099c1d9009e45d409941d980162a24005952681b729dc0e68ad4810729a40e68a9c809f002c02d80db151e020c10d804f12ea04ce0059484809f013c0e3821b01060f5c005805b01b6039c09981d9157e2b14529866107661eb49c1950502ea261c55d41d981b6002c546821b0016013c041813303b20f5c06d87ad2a0a19fc54984d10cc244520ecc1c701b607ec5288a5b09a21984a6283a711a223643d687cf04e20e8a099c08328aa086a041c00b00b6036c547821b01b6002c17283a9076604cc15e893103c650bc3a68365112e19fc0ec8ac715760a2c04141d984360d1c02780db001645fc06d828082670b9400580db0266013c2c580e704f62afc5638ac503b213441868cc084f70b9400580db0266086c0278333155e2b9457183a705de09ec54f892115950cce17280db00160ccc1b6869915e50db600580db009e0e9c2c5836d0e0a2a4a1b6c0db15050cce1d482e50436013c06d800b12424fec066833309be04641b6803115d50db606d81330b160db445a937887530b9402781c70016036c099821b0b1607ec5328a5b078e0ea452987b300a50ea615e8661298a0e9c46885e1226e1a146f58a5501e20ea4a1743c781ce29444b0870485cb013c10d80db00160b243db83ff271e0d7c542834705c90e8ea138a5486db2b3c25a8ae886672ae455584b515610b968bf82818e262a1a10dc00b01b6013c0e68a88809f002c06d8a66804319fc850400b8042071c006821b05860ec41b483f7070a013c06882670cb60ccc3f1806d050200840058c13182a2f4c2c484191c9d002e006821b05860ec41b483f7070a013c06882670cb609843f1806d0502077c010930f11a244dc17284d3020e30cc5fd80951bd6002c9b742e58042003410d82c307620da41fb8385009e0344133865b05024c3c46d886b04c215a4400801526de002c2c385a6849f15f416183b106d20fdc1c1838f070a0344130880108fa0054127404f801a086c16180a5009d08360cc819d011e02ea052c3690fd9013e01081c7001a086c16187e300da0bdc1b6804f014a14ec2c486931866210460f40a5801a086c16183b10fc601b4140804f06da00841068bb3014a234446d913710d6541c8e98bd6814b15a405282e4841b30cc61383c7183d013e006821b07620b0c1b483f7070a098c036836d01320e0c3f1828103be0e3c027819d05e205a4aa8821b06d2003416183b100da077c3f1828107ee) (ReplayFast.packedGroup 6 0x4a410e827d020116961d093968b47024c161803c8b43026c047821d05ae21b22cfc0d1095e3c440c08427a6220b7212dc3b50fba096c16c83671bbd0c7e04791bc811b11a402592ac80030c7437e831f0e5a0004464881701190bae5f682eb16ba07146929245084d16761c294b30509002e0058f588b17002c40f4589801619322c3c00b106d007e005801e8ae7002c4ad4569801626222b3c00b15d915960058f2a8ac7002ca78432780160c9a2aec00b29d1156e00594da8ab3002c66b455580164c6a2a6c00b28b514fe0058ece8a77002c6ac4539801629ea291c00b1545147e0058c9e8a3b002c5ed450980162ad2282c00b1b4914060058cf289fb002c5b344fb8016347a27ac00b1aa513ce0058d4489ab002c6ae44d38016364a268c00b184513360058ae68997002c6ab44c9801635ba260c00b1a2112d60058da88967002c66944b1801630a2255c00b172512860058d98893f002c6ba449b801636b2248c00b1b5d123e0058c10891b002c58444898016306a243c00b17f112060058bea88ff002c603447b801630ba23cc00b15b111de0058d6688e3002c654446d80162b0a235c00b1a6d10b60058d388853002c6914427801634ea20ec00b1a79106e0058acc8833002c658441780162f1a208c00b198d102e0058cb88813002c666440780162a421fdc00b19110fd60058c4c87df002c62043d180162dca1e5c00b17350f260058b7c878f002c5c343c580162d6a1dec00b17190ea60058c8e8747002c6424397801631fa1cac00b19190dde0058c7886e7002c26a436f8016342a1b6c00b16950d8e0058d12866b002c68b4333801633ea196c00b1b3d0c5e0058b98861f002c6ad430d801635f2182c00b18610c060058da085ff002c68c42fb80163362176c00b1b1d0bae00594051a750ba65ba81c916150b9610f94d322bd0b8e3b2876700bd0aa66a48b611a82351c5f8859112c90a161bc8e6484e315ec73a425d81a2041a12ac4cf23a107562ba81a103a908e60c382298016020c9d04213801630a4618937917b5076605b815c836f0aa4a01415d80162c820adc00b18b102de005933281074b1c0418bb500d207140ad408380d2056c0ae8083038a16343cf83c50aea198c8ab88d1226e4de43c08685246e48140788bcd016e2f520aec1c50b2a48dc341925702ba30743f98c2482bb495c5f6415b964a056c5ac8b0724ae2e54331879f073a1b345a491dd01e2158438d415b873a163491b825523ba15842d887950b2a1a0c91b858d073a495c109815b02ba03c49028685195e238c89d894f163505768ee856105de2c420adc1a3246e16344a68b89171e199c9f184e10bc2234446d883f0d0a1fd489b847908f648146fa80dd0e4e1c8c32c815d02b610740db406983b201a4041c1c5175d01a60ec8069038a2ed2034c22903b248dc3cf858d078a0e7c03481c517821c143f08bb704722342034c25d073e16343cf81c504e2317c8ee856100d22f540418c1680d31e7c2c6839f0342198438287e117ae236c09084e10fa206bc0348d2884e32f943828bcd04bb0aec8ee80f125da48141708105011e21b2099c57502421384099422983b2495c11841d984521d6c58381d9246e2e120eccb970b22495c5ca879f23ba158433087050bc207645a4422984522c3457d839b246e163412ad25716162c0c3cf83c5129e1c144688af9047344dc0ec8780845348dc2c79257042608a458d925704721e943cd8b9c847315c41cd82390cc203c49028883164908e692b8b9d16720aec18b8c6301320bfc07891dd0192041417092ed068a0cd2114d2570b1e084c1148b8917162d143cf950711c644ec70c8c5f170508a692b858f04262c441cd858f060a495c591421396be2d745aa879b07421c142b88661167a17840ecc685277502de46d87d111b22074157839d016e0ddc0d782ed06e5075e0688e2283a70b1c0e941d58242138470c88d111b622043e8806926cd074e035810683a330940e28b8e839b002c6548e191999072e0058ca9080633320e3c30f038e440c22e90e2838f1184a9b4187801631b20acc00b176102ae2cd80aa827721cc6fa41338e22061a073c8e32276038e4818e19298a35c206dc00b18c2323c4ac8c7e8187505c3b840b399fa02cca7b8cf6816733b46f58cfe81171e943cd8c32810721cc727406f80163182034c56d0e22123c24881870a6d016e2b6871110ea44ec32484fb091a14da029c66305d5013e0058da71b521c146c9400d850a002e00681d3039a07540058a4b00b6013c499838108de014c005800d03aa0734059405380b6013c005800d03aa07341f0859f026629f42788029019e11bc3f88a6d023201bc041400d80165214034800d00b6013c499837906fa504c02d804f0fe2014c0e58bbd00522f84237811912660e04067808b04723012045c1cb1812016c005804f00620d8c09d841705ed014e02d804f12660df41bc800d2826016c005804f0fe2020c5388029157a11bc08c893307020df41cc83790b02033c06d800d0ace2b6c33185e10d0a03c411c847d233203fc15280c323b210b4972400d80d2002c073805b001a014c55e400d80b6002c02787f1001a04cc23781190b02033c0d280e30116072c1098c0481c7016c02782e905f50036005815901b60034a15856701c6072c6048bbd0bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x1eac5da802f1741017e267866104b1010629f8333079a11fa01bd453175500c60188577006900c68ee8034800b0e3c01a80f901f6026c04a808f0b620f2449d821d000a02ec2bb84e70a1a142c3a98719033210cc0b18e22800b03ec07c8035071e026c04a82c7057600dc01a80f901f60f2449d821d072204a408c838d0136019c04a82bb0586388c21880050f0e08a424c8d631aca00c46904005812a026c07d80351c4610c407c83c9127608741c8810d021e044409481a70b620e3c1c68067058e0aec16182a704560f7c00280e300d201dc2c9852b0e4201043a287310e76180c02f9205249a1a141cc813d0efa2ed40e881c51715074617b81c504aa2e7209ec8e311d644ec3e983ed03a2253c09e8be5038a2d5209ec247027a071458a41d185d638640e840e381f603e401a83c9127608741c8810f034e043415d82c3071e0f7c00280950136388c2188111025216c41c6808f058e0d7463882570b2614ac39080410e8a1cc439d860300be4814926868507321df4471913b01c6240c74382ea872303e401a808f013603ec1c88199012a0f2449d814904ad0f262a392fa878f1a3462343918b62026c047874d0322092c12bc8cd10da4812125c90723b900de9d5919b006e48120b1c2570496026c1c6800301f203ec15d82c30722151c2a581628723095c125809b071a000c01a80f901f60aec16185ab0a9e154c0b1c93b043a058c089954e871f4b1c01a438da77e00d21bbc1c90ae50cb63d5859726c907c61bb83e1065a50140f84377865a49146b44345a7da00a42b9411f85d6047c5c7433580d6250a18dc31b08160ab428f4331875e1f5218dc2ab055e0cca18bc2ab07dd0c4e057821c861f1d44a9f42f58cc60eac1df82af069a4e5a176c79702fd0b7e07a831285674e04457928885130af41fa42838f5a0ea2131c1a70fce0a240ed42618bee0c1a12dc3650019096689e930e84a316fca2c424f8af24f82126c6d90cc6199c6d1420d8cc62cc20ffc6610cc62f020efc97f1839074e59c8667171106a63d6800c82631404302813082d3011c02284de82cb163444240db87f6036c1f7411784520daa010c559004103260c383ef055e0e5201ac035009f013c18d803c816b02644c584010cba04dc221876128dd013e00f8dcb009d01660648058809f00f401ac04f0b320b0c1d8803507ee0e1404c80a5016a06640ce808f056606a205ac149012a0324a72819e809f0b0c1d8803507ee0f5c18d8c7d016a01b4027848d08f6147425883050f761222027c06d05860ec401a83f707ae0c6c63e81df016a06fc027830f09ea135427e89650a01013e16183b1006a0fdc1eb81bf014a01b41ff8795063631f405a8165075205a46fa88e32276045c16183ff0f2a37d447287cd11c60ec41fb838504c6057c8ad806d0586013c1d6815c809f3c3489d83b107ee0f5c1ff87950ee2013c386850f02320e3418b8705078d05a639484ab0942259424d416585fe0d8c394836d066a0dbc17f803f0fc103961b38238806b00d4072836706d20c6c11c413f8d3a1b1436086d1224d04ae246847b0fc2122208bc4ab09421f8424d4035806a05a40c8816500d603940834035806a03961b3801e806b039408280ef006a074c27585cf020e033405a819729f6045c2228946806b039405a8099020e041406480cd01de00b42e780350b7a065c08bc4eb0256160c25c403581ca041408380c9013203bc016803522aa030c0e382f681cb166405a80990136023c04a821d25620b5c27593e9022e53ec295801f06f60b7c2228263027e14ac3a4850f01c904fe09f83888353026404a81490332026410e8095029202d4033820d0b0606a4275808f0b9e174ca7d82510b7a157c25b86f50e961bca0d4c0b5013202540a4820d08620874275852b01cb0e540ad839706ee0e8c4ab8661082a1c4486f90e10e06539a061c0411c8d02d604c80d1016a09340478095043a03942e185d105be06a4061814927d216142e940c388fa0264126821d01ca13b43b280d10b460e4405a82f5018606a42af808f05be018c2e885cb0126112c919823907621f7c1fb41a9843a13b42e180950a864664956812b0e2a1432072c0b50b460344072867724f607fa072c24d012a02d406185a301a2024c2df80e52332113c95681a9049e08e20fcc37b276d018e0c8806281cb026423e824d012a151412c80d10b46030c2df81f9012608e41d8826106d2039212cc4450a6218849dc424d8b4609720ffc0d10722096433b80d1084e12ba05ac5a30169030e2d180d1020e026406885a3020603bc07885a7076a0e44049847d0136025410e859f087a196c06181ff275612b426e85450ac21a1474d951702c64be498b824d04b6108c1eb879505060bb41a2833085db0f24247896305d90d1622a89108507440c87b8ebf21c5096e12d83de83ff026406885a3020603bc04a843d071d030e04c821d013603442d18103072212f4061857d09ce466422781fe8187026406885a3020603bc04d821d05ae0d1499080f10b4e10e42cf865b012a10f414183b5012611f423284ad0a8a1584a8b814f02c64be4184870d0ebe1e540ec81870fc616d406184e10a3623443b6451ba26e21e428d858f042611ea061c3bd0996030c25a45b5896212ac248836309360eb42f140c3875a030a2d3c099026e) (ReplayFast.packedGroup 6 0x6409ed4110159006605b8337067a200c19087870082158c00c815b10061e1c05b8563027900660e58019058d04f609e8258867b161c1f740b7816e0d9c9638803067a0edc15c8231846215ca1a0c395129e02b42ac886309a50cf640192c7016e0d9c27843379006061a05bd2c70642200c96380b7030d0c8e1d6877922ad02de96380b7032a0572190c803062b08c420342cb8f56129a0bcd24524ae18fc32185b10e961d4404d8757033a100408687ed000a19fc16580ef0136477405982270d2a183c0bc41ff98ce501401b407f8b621e5404d819d0802043408c87ed000a0f249639257022211d403f933900aa141c01684370eba1494370859523ba03aca028337098e158407f814b060e1a140588245073207fc135cb250bc22bd20ffc26b035d02b6056839483e71f5c2b941df83fe077a09fc13f0d8a0c540f9423b8476204a18ac6c50d7a1b0c85b412198d22c5c0908c528617067c3928572802b005400e809c856b434c86386c1210d06167b681852015071e0e382b485d3402c81086c120550b4617482d121050ba636886bf21910b9e36584d885af023c90e42d18d7a422a163c3e10c790b0e3de85892782032215dc1750aca40c2056c0ad0f4a061a08ec03509e102b608e86b50f2a0aec05642bd83862c3a056c0ad00190aee08e823785f2007a08ec7970751046e08d811d194d051e0a382371f1a08d47ce4237846608dc82442a986b6082c18542a18486101a14cc41b069211b2088c47302220bda14ac41505ed04f6331813c837306e428e828907aa1e3a0dcc4170372121c1558e0f09a20eac2b6816305f20c120dcc8f30f2a0b541ab841704320aac70784d10d6a0ecc0d29175091215642b688ab27c607a446b88d903160c1c43b881d10d2046438683e311362ea417b80b1096210fc0dc8549246624e414a860a8527280c2b94259a8220e5212bc32320dd09262c985a88487061c1a7815a8463061c115c1c902b108962ba836d0ada15c42608d8506dd062e1d7818a833715a423b413b87420eac205411387ba081c0cd4063811e018a088d4510222044c7ba41159766324409d8c86807f0af408a803e81730b8c05c41158f7253fa01fc2bd0a820af431782a1044a0454390815d07de0e541d483ad0aea198c3cb8773007e0562112c739022907ce85886b9216504561af8114824b07cc92e8049020d045615e8125057a0ffc15e822b04620f640158c7d06f60dfc1c0833f06820a641218225022a092416242558902070c1e2424988b2076c10e80fc822b040c18a8115048f15e423e82e684871ee41214245848a198c3308c3c848b32043338c4284870f6415e8c7d07620e643ca868500561edc2ac8f0d02b21ac42f083a884630f64680422b85264bf2108c0050595047e175811b023d07c62bb903e8003185400041d5869a0d3c27d41d18852132430284f2834f181427e41658a1204c426041638cc61e5c1908772827b0f0410c87690c6904ce002916482531644a83411388aa3de2088c4610485043e122879c806300c458181cf180103be2a28ff680c350dc1da80cd036604b413e806081c703e497688a525ed02ee17b84cf016b0ba40e781c3181101de0c1818d1ed500c60e4803080d30724244406180ee03fa018c1c316d900160188a59000a0182018c03101f203ec161801f00d2016403bc3b50132384c0d9827300ea4bb2034c005080d00c600282c300621cd400f4031800a00c452c80618586192a018c3b501320014161845b006101660c381cf02b900c607f80ef03ca13c2002c00500b200d403082c3006a016452c8005016608a403b923700d216c43ca803105760a9c9638361033e0674086814b00aa11d43168c670cc231c4623868d0e660f3c36a87910bd102ce8ee8545116e16c203bc059006a0aec8ee923700d216c43ca8a59089a00c4002817b058e0b0c1148077033a065c3ab874d258e11d463880b32672015425284370d1a0aa49238c6b05a21ca47c2911f20c608447d54077858600d402c91dd14b208a42a58549013248dc03485b10f2a00c400282c705760a9c0a785c70d2a00b4089810d033e0d1c3ab92c708ea0f7c209824901fe037405982a918d601dc05a8375296902d60b28076816733e40598cde80ef349c6b98b7702663862034c059006a29640188005058e0b0c03482eb0b621e5491b81f100ee1d5ca6380831aee35c45ba8c090b1e075203bc19f033a04340a580552576020c6374069806a0164002806186ce48dc05a405980b20b1c1618c6f00b200d452c82c700bf08c45914059806a00c400282bb05860a9c52c82f70b62477404c805900c22c5c3ca923700d2234446c913710d201dc267805f0cc218b40e38c69239a542c31b868880ef1e5467b8cc10f5635aa034c3ad1d0e01dc481406180b247742d8809905ee2964018800505760a9c0e283c30ac21e5491b8069168a2e0c0308cc10f562e2a030c3a111c623ac89d87d31c3247cc5aa834700c101a61d084cf0cc23a1c9cb88d9068e1f3c0cf86db239a18b40e3405994b22bd415382c305ee16c45d382bb00d21eac8ee854b0a9215142d88795013248dc52c800500b2020c03bc36700c3067c0ce86950cb901660188c1705762f5404c800505860a9c1aa87bf07be2fcca548be5076a10bc02c82d700c20cf2034c39f099e)) (q (ReplayFast.packedGroup 6 0x9de2ac867f063642ea12ac25504f209da13fc7e111b2207401a8775081509e6747873906c21e4a13bc255002e08e212ac777033605740e7847f038611e211fc67f0ab242ea11ec29105c212fc202422784da0a243d041ab8356089a11dc1ab0589089e1138237838605620b1c2ab02c508ae8ba80cd1189089e27e81530919069e2038255034e0ef40e18bac834f02b40d380ad03861814243420b8ba2208c92641f3a12a426c0ea8f6e83d307cc20341d9872a06e691b857283372a5420387ab0525065610c82ab113d062e1bc92a080330064279834b085105ce16c87170481045608a82ea82ab1d2c088406980d215ca096d405003d00ee2d2856d03922eb2007c2190d1a32bc471913b22ee068c1e783ab05de08f4409889b0f861dbc2b6803b0dfe003a095caa5057a2f22079c623097e112c00dc01b01fd0216922801e80b30164042827904ea4012042cfaf04ee3eca02cd001201e09fc7d8404192da10d4a31917c805f1b9c017401f803e010402c80f303b2021202cc0590ae608ac042c00507de001402c82c70ab20e5400f8041032a02142b683ab0ee6236440e812d01e6055413693e7033604ac177885106021dd41e54155803e010409680f3000a01641638559010a06542b683ab0ee6236c3e888d9103a19fc15382890666066c1e881af047e04640f48227055104b60028059058e156404281950ada0eac3b988d9103a19fc79e801f00820b54153812d05120ccc27883d9076e4a041ad820b02a904b616282c7072a007c002812d037211fa096c01f076e001402c82c70ab202140ca856d07561dcc46c881d072a204c0f4826d11ae21dc468913700820b54177821106ae062c1838119025a1c345d48173002e0a720b9c1730e721242020c1590476010411b8059032a021400f82a7030e0b042aa8397116202c4697803c85830eac2b68219079a068c08491f3083e211c3868839059a0ddc1b38e3901ad010602082c107e9010611b8187046e001402c823b032a021400f839d072a13bc0208555007a0e5c69780df01621b9c14a8440847700141f7423780b20654042801f000a0a241648395025608dc1f782310ada0bbc18042318ad60bbc1d44205903a23649f1412b872a06e40958489091a105c3bd88d880b308c41ca823b040a101c164805885a3071428e423b803e21641188395059200f2118c0050462198c1f740398cc600e2118c231010a06540028205036e007c11d856d0ee6234489b82f9053b056466083a8847709b435a821084630a2401e82058052007a0cac01f000a08ec00b819505120b241ca80271f6a007c70782c4836f0eb41d58b0e832b08ec00f8005032a08140db819586ce3ed40ca82308477007c00282d1047608140db423b803e0be4144801f06ca0ebc14e8395010a00142a680271c1e1c747da855d047607a418382cd05a60bec19183ca85a705642ae81bf00720eac26b40278812134425a83ab12e20bbc2699175004d08ee11d8b0f091a0f2c409881b198108ee11d8038853b007c14e8e0f07450b467da83a2853b001400f82c905390b1e1648186853b0a7416384c8853b0a74163cfb509e10a7626881c5077908c61de84c9038a1342042c085015a007c164803d06ce34bc07d953c836f06dc2664205803e383c27841b7899207242684085815a0b240db80ad010a08c20dbc5d50159064e06e820483230da403140838b2a0b4a031c06724ae0d840db806306ce06440418193068e16c407787950ea6086c4b58120843735fc6bb82eb18121c4c6a341218c0e04846298c5d053a31a20dbd2c700cd064603381910b621d3412540cb838a032a031c067032615ec898837b24ea02f4077806280cf0d8403341b58a1e138c9658e0080cf0da401e8367003e01bc1b48187077e056c1cd858b0326019c23783ef072e199c10d8545226206d41bc837d016203d40ac9393034606dc1fa421b8326086c0d9837b06fa4ecc031421b86ce056c03383ef032611bc1cb86670136086c1d1853711b2207400f8369030e02c407a80bd283e018c1fa838307164e4a15ac44d08410a8e22683728533117c17b425988ba0bda112c45705ed079622a82f683ab114c17b41d188a20bda0e5c2d1056906ee3d282f4835351540d4416d800a0cd20a6c3b703c9043e26d810e81471b740514143800a0b72008c0110d7504f600285d6811b17cc04640d3800a173a05bc3ab0299007600e8142802f4b1c00b406b8a72073c2464041827614fc1a088dd0fa603241f6401983aa0a6200bd40f003200d400b40278ada15d41de401780820e8400580b7004e120429c851d069e01ac9838395015a0ab40e791f30806123442484d12276005c4a7848880d7009c29c80b70902010400c859b0e6e121c0358795039e181424684d10afe452448a918f037501ae0138487008214e405b84810032007c2cd82a3070e504405681cf0c0a123426880cd0afe138c00b92d90509009e0208019016e200c1bb802709e1010600c80b7003e166c401873708fe10a4a088395015a00d423c8041128201ac26487111c32235c46c887710d2070c1e8802708ee19841f182f701a6499a035d14909c624540b6852700d612fc0814041900611e405b873703a21dac2784019816e200c19087870ac6010419b833d07420064112851f027a4e5c33182588033) (q (ReplayFast.packedGroup 6 0x11e4046849e80cf06640338196812f122c04b415580064bba0a5c367087a527209bc0030f7a03241dc80cd0fe203cc17290d88247048c18a412d800615944c2412b8ae20e5405683508247048c01a812b1db6036a091c1230257024c01e4123825600d44058187010600f4091856282571ef40568035021b032400190ae80a3000c04d83710301012e001804b00a1042619383c307820efc28e93dd090d040606e83a503420b3ca5a87291bd60ca447181fd102a44ec14d91570a3d03fe1a7848081f3137c212923c818303040b5829323b903063df800301f203043c383d90f8d030601a80170b320e2c16d821d090a03ac9d980c1098603ec9ed91bb0dc903ee05687bd019208fa07cc00307a61efc0c883f706f61f1a028c051020d03de168833281e703341dc813902ee22740d940ed87460a541cb40e986de0a5426040afa122429c043909c811b13240bf8428811700cc17980030f52497c8f0808b278a0e0c1bc874f0e8e51f2019c08d015e005c00187a9047a00cc16b878b089502d60e483eb175a12c40bf8480815f02343d88314811b0234a2a84f0811b005c03682388117000c0f04041a042000c80586e300821eb43d582c280831b8c001900b0116010404687bd072a0f5401f86cb2052028c8b580f1043e0344241944a811b0104001900b0116394437180af014645ac078820f0b2a139406885df011a0402057c00320161b8c81480af0d964074249824f19010106001900b0116394c72886e30c321d5c05986b3128a195481486cb072a16543f681d90082320424b84931f16407402884690b6610dc27f865680830e54a0290290006402c0eb8041025608d47fd40b38f5a1eac2c440afa042000c80590290d9611a47b486e300061d5c3f69015031a0762045c5dd0be617d42f7901d1ff640a424980430d960a8c99682b4810b30f414a8c3e81070e5c1f783f51db6042203fc077097e01fc0228075013a01dc25f800321523f3c0c890cd07ce020c0ac8187037a0ffc81487510362143c19783a2810742a486683e71e7e01dc25b84bb26423cf40f885b101de4c0c3a8874b0a5631a40d8832e80ff000c0814077a20a439475f90f880cb000c25f804c80a7000c083404d8de604fc1ca403ba1ca44640e890f880530de49be401fa1ba3ddc0ea90f2803703c40c54005875625c2001c01b000a02146358003000a006c5d740038392000a002c01f24ae007c8ee8005007619fc00f9405041a00a400180850a8a013402991050dce00c2029c01f1166499c21f80f902a9013601d801f280a043201dc6fb003d00a600f94050006021405a401b853a04b404280030036072458b81c30005006e00d804d0006001400f812d16162c3c57d86630b6e317c5d6401b810a2e9c026801f003600ec16a851701162bd4002801f0052383c13883b725a6077c5d6811901f613842b694e311ae21dc27c84f70e1a104c1838617038d00ee28a800302f605d400d8005003e0a9c01d857b0052383c96981df0cfe2eb407d856d0b5e14bc04580770b4900ee1d0851502f605d45858afd0f4a0d340ab851920321eac586401b80060a9c1a3835b074200ec707801b15fa2c3404585188077000c002801f054e2eb42b680530af600a42d781df0a5e022c01d405396162c3c0dd8afc809b01340e78002809b02145d3401b865a007a001c01f246e15cc059801b003e16c43ca83c9009a04b4042800524ae0d8410883bb00a6000c07c80e901da0bc415e400387b203fc348809b043a000c1314053803e03ec62f82bc809b04b400f8085000a0a9c31685b10f2a1bbc10883d900fe03dc07d851706c21d2c3df8287033a0c2c0ed83bb0cfe08a4026814b00a61a0c79e855100ca0a943428c6f174e1ccc638407f810a007c2d886ef04220f6400f83c90b620d843a5828703b651ac07c8312803702cc2b9801b011e03ec07c801f000a03bc1e4807f043a197413d407f86b20b540578691070a0df4a4d818f28ad006e2b980b3003e0d141ac801f033a059c185865d0792020c1ac801f033a0c2c09b816b2296006c079846300fd03ce00f817908e9006e46a801f000a006c225859501e6189c07583db0685006e03d801a81c706bc0e2856f175902ce00f94050ae607fc07180b3003d04860908c6e81c707fc071801f0ae63eb400f808524ae08440319265038e4ceca3541ff81c615cc10d801f0b6206440ff8757038e317c218421b81c6007c2b9809b0b62070414c801f0b6210ac3ca8347010a007c92b83670f56045c090821a8533007c04d85b103fe1ba40e041ff8b8e243c0e0c757038d06de7bd90e505324462086c0050581038e00f857301c60434059c09b01650436096801f24ae005c042821124c616c41e485610f2a03c47358685000a19fc042801f048a07fc0868085000a2e9c63881b70bc104361d0826b038a2ecc373910481c715cc00280e301f6067409681c081c715cc086809b003e038c8ee410d8ae6021400f92570422067418585c7021a25dc07f40f381fe03ccaaa42c180a6074e0ef81c503a50af60ce830b038e0434485429d841a1ed400f420d8b62007a0e9c1d3161e19941064053810a00140298cbb0cc6199c640411b82362c3a149c5430a8a4bc2148cbad038607245b74009a67600240834289810a4cd213bc0ad04ee0e5213cc33d030d) (ReplayFast.packedGroup 6 0xcc056875723720184036835b0e9e4adc091852d27820324096406d80c24a4c00d40618eae00cc056800300da01842c490ae80db1d5c01980ad021901860308049003600cc97f813909e10186024836b00360824069821f0c3e190c17181eb077213c202bc01b0c3e00cc05680030b12191c2f981f280930124078804900f2006a024c01b0c3e000c024831f0209012601483610052006c01f861f006602b41ca8003006a3a3c17080c90f7a03ec71990bb0cc6031431e4041882e10640af84b28053006c0398eb500b1006e00d8029104a018417c8061003600a4412800300660cc41ea913300ae00d4024836507fe010404e91c524de129c224856500d9010600d8029104a01841b2800306620e0c02b83b507fe1d44184874b226600d442b8091231e14b42b2804100db00cc1ca800305d1018602b801b00522094036806109e101b601a8056805300cc03680c700521d5c0064029818e020c02b806d0762006c0198003239204cc2ce802901ea03444a2943d08ce1312063c06d00060cc41b2830f07fd020e02b93cd00db015c08e803300060ee406687f11189018e01982550f79015e001808300da015c3ab908480af006c001806d006602b404186c700c6015c84793990eaa0d7c1b2812d034e01bc0da891d04ad01b600d934900da015c00180c7273200cc05680830d8e018c06b8393002e103c2b28175289a40ca06bc033072a0c5c045815c818f00cc1ca831700c6057402b801b26921eb4036808b806602b40ac80f707e9020e031815d00ae00cc056839501160c5c06b87ad01060fbc0ac83f507520eb42ba8235018e1782041c15d01e600cc056808302b203de1d480c7093903ce00d9349006638141ca406d8cb601b206bc003273208ea045c0630066022c2f782510c8e006c04d82c48117006c9a4806d00364d24001903d00c6057402b8033015a0e5485d906b0ea21d2c3d690b9223e0fbc0ac83a90bd61bf430a831d075a15d42f082ef0d0e0802031c0570066000c8ba83b30ab219fca178063068e0ffc0f1874b223e020c835831d00dd020e0198395062e0fd2031c03300ae45d433f8559072a018c18b80830eae24c41fa408383c60fd2031c033015a000c85d87572111015e00d8033015a000c06480570246005c01e808300c604b42b281750eae4022031c0330036015c01e80830192000c0319084810715542b18095011e34bc05e814a80af00f400d805707e2160406780330bde094433d86470ca211a425640578622006c9a480030066032481e80ad0ab219fc07d8e0121760cec84987570ea2010c84490b904860d4a027c1750aca00cc0568003025a1d5c0c290088037006c02780330eae096a027c04f003600cc0018757010609dc01e800300ad020e00d804f010604742f783b9019a035c04540838006020c1dc80cd04ca035e97581b281070d1c001825d02ba00cc1ca80830016035c07b82ad0255020e0ae8033015a0e54199847704fe13c2027c003081a1ac40ac801b009e0d1c3168033015a0e541d480c7195e238c89d875701061ccc987815d126204da041c033072a19840368083072d013e1a3862d006602b41ca80030cb617bc0ac804f0752031c3998caf11c644ec987815d01e60adc09b944d0ca64fba063c0031089013e2f780330e9e000c02786691d3648ac1038755281606b2027c0330006094412f81128037013c001801b28c6041a00dc04f0bde00cc001801b018e19fc02b803c818f00f4045c033056e088c09e401b8066000c00d83b1006a08ac162401b80060ffc027865b0035013e001804f02b201b408483ff0116006e1f7801b0505022e0a1808a803705642c88033015a0e5400183ab018e0fd400d8c7c8213013c036818702121d440c3806d000600f418a9423033e056c09a83a30e2243541f390b8821300cc056800303d901b601983950cc2198c1cb814307dd013e001806d009e17d4520830a809f0564045804f0629022e00180351cd215cc06681c302b9020e001806d820e034475c405980060412019c033006a01b2019c03300b2022c091835b05aa0c54a4e803c806701b40b3803300b2061c0ac8edb0246068c08483ef02b60fd413c80030f0e08e40498125072e020c81e822f116101b618a8059a8aa0164036800302b2101c0b7814f02a604bc037416f8a220ea40ac829f00de068c0b383f500da101c02c87b7000605bc37b86410dea08dc0ad815d044245d41f792ab10a61fdc0c9865880b3016414f806e80b31edc001816f00da0fec37b81670622159c0ba805905fe1ca41ff874f205901663db800302de1bdc0b3831126c201b40ba856703d20fec320805901ba05641d486590ff220c43e685351116056c1d188df06ca0ebc146871d0bfd05be342816f053e4fd41a3836502b201bc1d4858b0f060fea0b7c167000605dc1e9871f06be1cfc1bd8281067e05bc8ac417782ee05e432787b70006063446f8365051a1a043e485fb12a50636036857302f21b7432781670f6e000c0c686810bee0ffc1a387590e42056403783ef07ea056c0d18153045905a60018447097e04140b4809c831b01b42b9822102d505e603681770ae605ac3db80030df2190415f838307fe0e243aa84e903e905de8ba806d058905ae11b815c82cf202c0b380c103f6059e01f831482af072415c8572811b)))) (q (q (ReplayFast.packedGroup 6 0x5c1dc82b927f61714046800b016a055c03480ff025500660028003117200149e08017002205ec006801902ea159401980030b120dac804400d802205ec0198003001a006c0158589004e00742aa8039002e1594804401d804e007421d807d0675009e00e800500520504013802b019a00d499c801b006600342c480ad00061ef484a855701d900760028029019a00740a64039803600440bd8123002e05d2015c03906b6006c019800d0b1200ac091403980360034008817b0066000c3de801701660d6c2b28175201500a601e801b86ca000c014803306620e0c899803b004e007400283b50022006c9138039006a0a140b086790ba205640e1815d029a06cc70983030a8a150c02085290e861d72020c00300ea377201dc365000a000c019833100720a140138385076a1c2433c8651245644cc008817b007603f43a0830a807700440bd926902ea4f1c9374039800a03340124035804e00141da8033000609940fc8261125d00ae00b801102f600cc05694270259009e013800501a20074008817b000613c4417810f0aae09ca013d175004b05740ac80218386004200ec09900090036113806d000b00440bd8033072a001432d855907e200e2002c011001a0014067816a800b0554002400d804e0014001801d07aa0cc4002801b00660e54001867f027e1abc013801d07aa003401f80f1002205ec012802b0e9a04140819393015214f4010803505761664134828f02d2130a010c01b00660e54001867f027e1a14002801d007e02b4010858b07520fbc0ac83970ae202da01ac033072a000c36890a88057001463e801c804b001401f800303164e04082400d8066000c146800c803b00cc33f801d003602b41ca800308fe11dc3de830d027615c485d80252255009e002801b0066000c35885030cfe0132002c005001f00740c34005802205ac1f78033000645d41d985590cfe50bc002800f107a0bfa007c033015a0dbc9f188d1226e1fd4008851d0a02054c2b883ab02f6006c1ca80030bc2256432c8df50d0a0d8c06e872125461dac0748165101e424c35f90ee800b000c01991750cfe15641f780ad072a0aac85d87ad02b200140078300800b0564001803322ea1564056867f072a0fbc15590bb0f5a0ecca178027000a1352013c003006645d42ac80ad0cfe0e541f782ab21761eb41d9942f002205ec1028153201a49a40158e0f0462009a015c033072a0aac10c801102f603e4058889a80530be40d4401d82b20724008c01b006602b41ca8003002200a423c802b003a148c157819b0eee1ef485e90b50d7a429200ec0290ae61fc400e402b805215cc00e87f10d0a00a40088479074200742b980cf0a7200cc05683950a46198c0cd85e10ada07dc2664029803a024c00d8033072a000c01480350cfe04fa014c035006619fc2ac86850022000c014802b2112004400e8033015a0e540c3839707ca474437380df00a2158a015c033068e061c0ac8397078604aa014c0330192004600e8033000645d41d985730022383401a85590cfe0da401583850052049c01d801d22ea15cc00180a48077006c21881b70076023c10e80650a6500a61d980030fc6004426f80bd005205240334029876600cc8ba803500060a5c05680da803b0074014803d02ba000c0f787e3075200d400187e3007e00cc05683950082084c9718416808315d4001829707320a2401a803f07ea00cc056839500060bbc094897111c6104489d8097039900a600e815d00660e5429c819b0aea13c41e9803f06be142417781330a45009635f85e0803b0074012819b03d21ddc091402582ba000c0128029007a1f8c01a83d526d231f41be83fb00de0ea401980ad072a000c6f5858d11c623a489d87fb22ae105c02084710202473a014c36901c9009601a815d000600f43f18028803b057400b801d006a0094014c033072a0fbc1fa806f07520eb42ba8162804b0574012801702460da4014826d01160acc07880d4805300cc00b812306d231f41cc815d004a09b405681590752022c786930f0ab616442f082b311a21a143fa805c804b00cc1ca8663006a0fba00ec033002e048c2ae815d015a000c29c85730336106c1d685750ab600a429183b101a2007401285e1195e196c4718267050a085c448833108d9009601983950d0a1a340128508805315d41d685730a7200cc05683950cc6058c2f087af0a1100762ba83ad033614e40198017024602b41ca801d0cb61784342868d0946142200ec57301a2005c09183b100060364142821507fa04cc2dd89508037012400d861f0066000c027802907a600fc1af91bd1e8200ac030801d001a187c7a0831900ae07a2030c1510e96144a02bc7570cad013e02b8049009e0a84030801b0c3e00cc05680030d8e018c84780c909e20ee406680710fe20b940f3878c80e3013c02b803300920a840018061015a423c06484f10b8a048a031c033015a012402782a10d8e015c96a87bc80af012402782a100c200cc00185892109013e00d861f0066000c0279361063246f48dd8f4108761ef41f98056809f012400d803300da032403887510f7a005c203806300e6013a031c06105aa018c1db824080e300cc03680c900c2012400d861f015a000c2788ecb211e0edc2aa817305aa0f64a9480b880db000c03893c102450186024801b0c3e) (ReplayFast.packedGroup 6 0x3fb404e8319204e0114136810b000e3e9200bc00f01ba012c02c801b002201d430e88572642005c018805d00521adc3a7875700e2191c00a8fe1009a010403585c1248e05c415480208053012c06e805900ba187400793210062013c00d801100ee02349728e33008a011c2578028811b41c40c1900280ef012c06e806d00b2017430e93210062013c42b801b0022000c03b9069206e41c40428f91008a476c0c48fe0810b17b4119809080ef0174007801b00224b947198045095e025a036c04b01ba000c839806d020901c693e874f0eae01aa036c62b0102000c848801b00da438c368884d2086027418c804504da1a5c7cc406d8036000c97291b1008a4bba025c00f000601bc00f8071003601b4042907325fe187c97290431c66011403b80e100950216036801f0036000c037800f1d7e41d497f861f25ca191c7198045008e17c44a184af028e0212036c01f0036000c037800f21ba41dc97f861f25ca01b43238e33008a011c31985f1128612bc042c50f0109020e7e28fc71d7e3f22025cfa11f323afc7cd404980060234041804b00a208cc024804b010e17b404940518006429c04390908097025482a4049811e438a01ed11b21da021c8864037806e06247f680871fcd00c6024805080530a4404b8031052a3f940be901a8043047c3738936800b00a4002401983123fa2002c67f007a009c002802f001a0064017804b0136008400d8098813701843a5852b00f900660138161000a00bc006804b0cfe00f4aa58019013315cc033c0310522019c04bc0bb00610016025800500dd012e025904c800b028c0024095810e410a047c08f20e5024e87190551f9a024624a80a0811f021c306920d1f8902367d09103213a3f246f790768117440c84e8fc925ba41da041cf99010e3e92033c29521b9007e00f80671ee63afc7ba407d80064c84369810480f300ac0054067803e089412c90da80931d4402440558da21b2c88c4037a182021c8654019801600d402a80370066019c00c81c680cf00943a5806700aa063c014800b003a00d401b92bb2879015602a803300310156005801d006a0154a8594c7033e01ce3ab802480ab067c0e08024806f015425240238302029c0824021800600240e3401b805e006600d80570136000c00680090046040c25f8037001e0064010813f00bf126464040218136025404781610cfe112c723827c8033016c007809b0036008c01b8003020612fc010856100ae003400480250f2a019401f8191011e1c84966801925de03ac057865d000604540e583e718e20f1c02f40378006008c081801b01364c84075821d001e030a011c00f0136023c00d807310da018404a8023029214ac39080190232009405585a10d0a02c401085610f2a0194006803f00ae017c01b81150cc20e844a7826b11b61f44071405f98de319c5d38b1718e219844b14023801e015c0398025017e3ff405480230036026c047886d01824adc0c882df0c461a140588003001a00243ca8065007e025403c85e70d52051402f895300fa01fc12681df03a60a2c0738cae80fb01f464082eb18862c8c3f98c8680bf00fc039805700ca00947fe934900fa017c637407d8006091485491190da2441203cc0251ffa1e5412290a905fa032c6378c39188e065458b407383220b7c01d403f800600fa00dc0570136000c0068009003601ba038d097213a3afc848406f80de437486d81e521c501be03790f303a2440a037cebf010e43da036d0531d7e4112002d235000901ae124800480d3091c002406784960012032c8870009018e8cd800480c303bc002405da80a001202dd2c70009015e9e1800480a316b4002404fa48a0012026c9db0009012641380048083280c002403fa79e001201eca59000900ee9028004807323340024035a4ca0012019c593000900be2ca8004805715dc00240298f6a0012013c7b9000900962d88004804316ac002401d8af2001200dc0050b62233491a80f1059500660cc8191032d004e91b8004802306e4002400fa4ae0012006c6830009002e8ee800580660014006800f0762002c1ea803f004a069406691750052137a005c00d001e002c28e8005002205ec01980ad038624840ae93fb02c9002e002800f001a00440bd8033001645d40098921034d004e00c8033015a004a005c00f001600140088033015a0e5400d801d02ba0fa49fd8021074e009c4b884d50c0a12d2013c011006602b427a860509a50086006815a803b008400dc00b0a9a001400783b100320034008817b006602b41ca8003060a1204244868d074e3a1c38288d1226e20b43be872100360574a1784870356069c167834b06722524192826f005d006e019800d001e120400c8005002202b41f4876b090e18145d64019802200640e48019001a0014008817b006602b40e1815d034a0ee406693fb126606cc046811907d2009c00d801d02620f54014c20b12f9009e0068011006602b4216853b0c0a141200ec00b003206fc0d1800d002200cc05683950036138400e8cc12792238c27d805b09e90076005800d002200cc056817f0839006e005800d002200cc05684b508d620cc2654019801600340028011006602b41ca8305096212041768833175a121c00c892108fd0066002801102f64fec035400b801a0014008817b006602b400c83f904aa)) (q (ReplayFast.packedGroup 4 0x21c7e24007802a001a00bc00500aa017a00ac017002a01bc03a801b26bd001e00381fd002a005c0378075003603744ae8048802b005c003800f000600648e280212642145401287510e961d5c00a90ad215640f40009084802b003c00b801501ba00a401d801301460b9c03f4029801e006400b8021264214548e28007208600943a8874b0eae43a487580012181008606e80388033037430e931e802b037401c8021002e006400a8fe88043001c001909d04ea005c00d801103fa0374881808b0c1a2044414805d24d621c4009809f0a7a072415840198036004401287570312431200bc0dd00b10056023801b2639001e06e80030096005c83b810500ba18ac04088d5001e000c00d884d0022001c97280710062191c7198015008a011c0b694970656046c7f44007a1ba006c426905300860774315808111aa006404491791fd2027418c9021008a09b408580071f410066881801b002201747918f25218a008481085250a42442c03486090052011401a91db003100a68298003213a440c86e85ed1f42080c91d80a1233a126445080050c621b3c01e40218036060c008401780960374036808700b2006c008801720fa014446a884d00ba41540218021219602147d28045006a00dc0c191db204d0086426905503ba18ac03a808922f2) (q (ReplayFast.packedGroup 3 0x1741b383610e9a00247238116801300fc003836106ce016c03c805d068e003c090400780061fb40004005800a000c03987ec800300bc0008003001a015c0044005800a00040098e00800b0004029800b0056007499d40018006001401280610002007c082805300fa002c019801d0e961d5c29584a906150006008801b004a001400380030106040c03e8857008a1d4428a8fb925ca1d2c3ab8fd11f7a3f4c0008fc08023009407a8063001e006c008807900ba009c033400580de071c003800f0006005484e8fc9220603d425f802500c6441c00286bf00bd00560e38007001e014400a80f5004a018c00b40159f9a) (ReplayFast.packedGroup 1 0x2f00ca013c325803f0006006c0008181000e04140128023000a0444129807b005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34187 : (runProg 6 (evenMask 217) (s34187,get4 s34187 0) p34187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h79 h80 h84 h103 h104 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s34187 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z7320,(R u1 Z3 1)⟩,⟨(R Z958 u20 20),Z4519,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1658 u80 80),(R Z5259 u79 79),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2558 113),Z6078,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3733,(R (R Z7617 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1169,(R (R Z4937 u20 20) u84 84),Z1169,Z1169⟩,⟨(R u109 Z1906 109),(R (R Z5386 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2785 u126 126),Z6402,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4063,Z7795,(R (R u72 Z402 72) u104 104)⟩,⟨Z1348,(R Z5063 u79 79),Z1348,Z1348⟩,⟨Z2172,Z5542,Z2172,Z2172⟩,⟨(R u49 Z2908 49),Z6564,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4237 u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1488 93),Z5156,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),Z5756,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3235 u61 61),Z6869,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3538,(R (R (R Z7370 u44 44) u104 104) u108 108),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4599,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1735,(R Z5292 u79 79),Z1735,Z1735⟩,⟨(R u113 Z2612 113),(R Z6140 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,(R Z7662 u104 104),(R u1 Z195 1)⟩,⟨Z1198,Z4960,Z1198,Z1198⟩,⟨Z1949,Z5427,Z1949,Z1949⟩,⟨Z2822,Z6436,Z2822,Z2822⟩⟩,⟨⟨Z478,Z4118,(R (R Z7826 u44 44) u108 108),Z478⟩,⟨Z1375,(R (R Z5083 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2230,Z5599,Z2230,Z2230⟩,⟨Z2999,Z6600,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4295 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5194 u20 20) u79 79) u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u16 Z2444 16),Z5810,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3274,(R (R (R Z7009 u44 44) u104 104) u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R (R Z7515 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1119,Z4696,Z1119,Z1119⟩,⟨(R u103 Z1797 103),(R (R Z5322 u20 20) u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2665 124),Z6224,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u72 Z277 72),Z3847,(R (R Z7690 u44 44) u108 108),(R u72 Z277 72)⟩,⟨(R u72 Z1237 72),Z4984,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5468,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2850,Z6476,Z2850,Z2850⟩⟩,⟨⟨Z504,Z4151,Z504,Z504⟩,⟨Z1409,Z5104,Z1409,Z1409⟩,⟨(R (R u45 Z2312 45) u61 61),Z5654,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3044,(R (R Z6638 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z750,Z4343,Z750,Z750⟩,⟨(R u29 Z1555 29),(R Z5213 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z5992,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3318,(R (R Z7121 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,Z7552,(R u1 Z91 1)⟩,⟨Z1142,Z4916,Z1142,Z1142⟩,⟨Z1837,(R (R Z5358 u20 20) u84 84),Z1837,Z1837⟩,⟨(R u62 Z2748 62),Z6362,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z321 u8 8),Z3881,(R Z7745 u104 104),(R Z321 u8 8)⟩,⟨Z1304,Z5023,Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z5511,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2870,Z6524,Z2870,Z2870⟩⟩,⟨⟨Z533,(R Z4203 u79 79),Z533,Z533⟩,⟨(R u124 Z1449 124),Z5127,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2329,Z5712,Z2329,Z2329⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6753,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4423,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,(R Z5236 u79 79),Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6048,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R (R Z7220 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z7332,(R u1 Z8 1)⟩,⟨Z979,Z4534,Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5264 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),Z6086,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3739,Z7638,(R Z165 u20 20)⟩,⟨Z1179,(R (R Z4941 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1925,(R (R Z5403 u20 20) u84 84),Z1925,Z1925⟩,⟨Z2791,Z6412,Z2791,Z2791⟩⟩,⟨⟨Z406,Z4074,(R (R (R Z7800 u44 44) u104 104) u108 108),Z406⟩,⟨Z1356,(R Z5068 u79 79),Z1356,Z1356⟩,⟨(R Z2183 u108 108),Z5553,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2939 113),(R Z6572 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4251 u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1492 93),Z5161,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),Z5770,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3256,Z6918,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R (R Z7378 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1091,Z4607,Z1091,Z1091⟩,⟨Z1751,(R Z5298 u79 79),Z1751,Z1751⟩,⟨(R u113 Z2616 113),Z6180,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3801,(R (R Z7668 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1203,Z4966,Z1203,Z1203⟩,⟨Z1970,Z5438,Z1970,Z1970⟩,⟨(R u103 Z2829 103),Z6454,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z488,(R Z4124 u79 79),Z7834,Z488⟩,⟨Z1386,Z5089,Z1386,Z1386⟩,⟨(R Z2237 u108 108),Z5608,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3018,(R Z6608 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4310 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),(R (R (R Z5198 u20 20) u79 79) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2482 u104 104) u108 108),Z5846,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u124 Z3295 124),(R (R Z7021 u44 44) u108 108),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7534,(R u65 Z64 65)⟩,⟨Z1124,Z4719,Z1124,Z1124⟩,⟨Z1811,(R (R Z5330 u20 20) u84 84),Z1811,Z1811⟩,⟨(R u49 Z2682 49),Z6254,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3857,(R Z7708 u104 104),(R u72 Z285 72)⟩,⟨(R u72 Z1247 72),Z4991,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5477,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2855,Z6489,Z2855,Z2855⟩⟩,⟨⟨Z509,Z4171,Z509,Z509⟩,⟨Z1414,Z5109,Z1414,Z1414⟩,⟨(R u109 Z2316 109),Z5662,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3082 124),(R (R Z6645 u44 44) u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4355,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1565 29),(R Z5218 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R (R Z6001 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3328,(R (R (R Z7145 u44 44) u104 104) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R (R Z7571 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z1146,(R Z4922 u79 79),Z1146,Z1146⟩,⟨Z1860,(R (R Z5366 u20 20) u84 84),Z1860,Z1860⟩,⟨Z2757,(R (R Z6373 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z329 72),Z3885,(R (R Z7751 u44 44) u108 108),(R u72 Z329 72)⟩,⟨Z1311,Z5038,Z1311,Z1311⟩,⟨(R u109 Z2121 109),Z5517,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2877,(R Z6538 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z547,(R Z4210 u79 79),Z547,Z547⟩,⟨(R u124 Z1458 124),Z5137,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2333 45),Z5721,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u62 Z3169 62),(R (R Z6772 u44 44) u108 108),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z883,Z4447,Z883,Z883⟩,⟨(R u16 Z1625 16),(R Z5241 u79 79),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2529 49),Z6056,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3413,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,Z7341,(R u65 Z19 65)⟩,⟨(R Z985 u84 84),Z4550,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5272 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),Z6096,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3761,(R (R Z7645 u44 44) u108 108),(R u72 Z174 72)⟩,⟨Z1184,(R (R Z4947 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1934,(R (R Z5414 u20 20) u84 84),Z1934,Z1934⟩,⟨(R Z2810 u39 39),(R Z6420 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z441 65),Z4083,(R Z7804 u104 104),(R u65 Z441 65)⟩,⟨Z1360,(R (R Z5074 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2187,Z5567,Z2187,Z2187⟩,⟨(R u62 Z2965 62),Z6578,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z599,(R (R Z4262 u20 20) u84 84),Z599,Z599⟩,⟨(R u93 Z1496 93),Z5177,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),Z5785,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3261,(R (R Z6964 u44 44) u108 108),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z7383,(R u1 Z36 1)⟩,⟨Z1102,Z4655,Z1102,Z1102⟩,⟨Z1760,(R Z5306 u79 79),Z1760,Z1760⟩,⟨(R (R Z2650 u20 20) u60 60),Z6196,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z247,Z3818,Z7673,Z247⟩,⟨(R (R Z1222 u8 8) u20 20),Z4972,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z1974 u104 104),Z5449,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2833 103),(R Z6462 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z496,Z4131,Z496,Z496⟩,⟨Z1395,Z5093,Z1395,Z1395⟩,⟨Z2241,Z5618,Z2241,Z2241⟩,⟨(R u124 Z3028 124),(R Z6616 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z714,Z4318,Z714,Z714⟩,⟨(R u93 Z1528 93),(R (R (R Z5203 u20 20) u79 79) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z5859,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3299,Z7056,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,Z7538,(R u65 Z68 65)⟩,⟨Z1133,Z4907,Z1133,Z1133⟩,⟨Z1821,(R (R Z5340 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2713 113),(R (R Z6266 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3873,(R (R Z7717 u44 44) u108 108),(R u72 Z289 72)⟩,⟨(R u29 Z1266 29),Z5002,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2044,Z5493,Z2044,Z2044⟩,⟨Z2859,Z6496,Z2859,Z2859⟩⟩,⟨⟨Z516,Z4187,Z516,Z516⟩,⟨(R Z1436 u60 60),Z5115,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2320 109),Z5671,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3089 124),Z6658,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4370,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1569 29),(R Z5224 u79 79),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z6012,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R (R Z7155 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R (R Z7581 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1151,(R Z4926 u79 79),Z1151,Z1151⟩,⟨(R Z1868 u108 108),(R (R Z5372 u20 20) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2772,Z6382,Z2772,Z2772⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4051,Z7760,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1323,Z5046,Z1323,Z1323⟩,⟨Z2145,Z5523,Z2145,Z2145⟩,⟨(R Z2887 u104 104),(R (R Z6544 u44 44) u108 108),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4219 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1473 29),Z5142,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5734,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R (R Z6832 u44 44) u108 108),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z927,Z4471,Z927,Z927⟩,⟨Z1641,(R Z5247 u79 79),Z1641,Z1641⟩,⟨(R u113 Z2550 113),Z6064,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,(R (R Z7277 u44 44) u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,Z7352,(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z4571,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1727,(R Z5279 u79 79),Z1727,Z1727⟩,⟨(R u113 Z2602 113),Z6130,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z182,Z3767,Z7655,Z182⟩,⟨Z1193,Z4953,Z1193,Z1193⟩,⟨Z1943,Z5422,Z1943,Z1943⟩,⟨Z2818,Z6428,Z2818,Z2818⟩⟩,⟨⟨Z459,Z4099,(R (R Z7818 u44 44) u108 108),Z459⟩,⟨Z1366,(R (R Z5078 u20 20) u84 84),Z1366,Z1366⟩,⟨(R Z2210 u44 44),Z5580,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z2986 124),Z6588,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4276 u20 20) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1500,Z5183,Z1500,Z1500⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5802,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u62 Z3267 62),(R (R Z6994 u44 44) u108 108),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,Z7500,(R u1 Z40 1)⟩,⟨Z1114,Z4675,Z1114,Z1114⟩,⟨Z1765,(R (R Z5316 u20 20) u84 84),Z1765,Z1765⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6206 u44 44) u108 108),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R Z269 u8 8),Z3826,Z7679,(R Z269 u8 8)⟩,⟨Z1229,Z4978,Z1229,Z1229⟩,⟨(R u103 Z2016 103),Z5459,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2843,Z6470,Z2843,Z2843⟩⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,⟨Z1403,Z5098,Z1403,Z1403⟩,⟨(R u45 Z2302 45),Z5638,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3032 124),(R (R Z6632 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4331,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5209 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2495 49),Z5980,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u124 Z3309 124),(R (R Z7088 u44 44) u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨Z87,Z3644,(R (R Z7548 u44 44) u108 108),Z87⟩,⟨Z1137,Z4911,Z1137,Z1137⟩,⟨Z1828,(R (R Z5347 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2731,Z6354,Z2731,Z2731⟩⟩,⟨⟨Z293,Z3877,Z7729,Z293⟩,⟨(R u93 Z1287 93),Z5007,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5502,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2865,(R (R Z6508 u44 44) u108 108),Z2865,Z2865⟩⟩,⟨⟨Z524,(R Z4194 u79 79),Z524,Z524⟩,⟨Z1442,Z5121,Z1442,Z1442⟩,⟨(R u109 Z2324 109),Z5693,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6674,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4398,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u93 Z1590 93),(R Z5229 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6030,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3353,Z7174,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z7608 u104 104),(R u65 Z126 65)⟩,⟨Z1158,(R Z4931 u79 79),Z1158,Z1158⟩,⟨(R u45 Z1879 45),(R (R Z5377 u20 20) u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2781 u126 126),Z6392,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u72 Z385 72),(R Z4056 u79 79),(R (R Z7777 u44 44) u108 108),(R u72 Z385 72)⟩,⟨Z1335,(R Z5059 u79 79),Z1335,Z1335⟩,⟨(R Z2159 u44 44),Z5536,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2892 u104 104),Z6552,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4231 u79 79),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),Z5148,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),Z5742,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3216,(R (R Z6863 u44 44) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R Z933 u84 84),Z4487,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1654,(R Z5253 u79 79),Z1654,Z1654⟩,⟨(R u113 Z2554 113),(R Z6070 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3463,Z7311,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R (R Z7325 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R Z959 u20 20),Z4520,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1659,(R Z5261 u79 79),Z1659,Z1659⟩,⟨Z2574,Z6080,Z2574,Z2574⟩⟩,⟨⟨Z141,Z3735,(R Z7635 u104 104),Z141⟩,⟨Z1170,(R (R Z4938 u20 20) u84 84),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5389 u20 20) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2786 u126 126),Z6404,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4066,(R (R (R Z7797 u44 44) u104 104) u108 108),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1353,(R Z5064 u79 79),Z1353,Z1353⟩,⟨Z2180,Z5544,Z2180,Z2180⟩,⟨(R u113 Z2921 113),Z6566,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4238 u79 79),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1489 93),Z5158,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2381 u126 126),Z5757,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R Z3237 u61 61),Z6875,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3540,(R Z7371 u104 104),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z4603,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1736,(R Z5293 u79 79),Z1736,Z1736⟩,⟨(R u113 Z2613 113),(R (R Z6142 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3795,(R Z7663 u104 104),(R u1 Z206 1)⟩,⟨Z1199,Z4961,Z1199,Z1199⟩,⟨Z1950,Z5430,Z1950,Z1950⟩,⟨(R u103 Z2823 103),Z6440,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z480,Z4119,(R (R Z7829 u44 44) u108 108),Z480⟩,⟨Z1380,(R (R Z5084 u20 20) u84 84),Z1380,Z1380⟩,⟨Z2232,Z5603,Z2232,Z2232⟩,⟨Z3011,(R (R (R Z6602 u44 44) u104 104) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4296 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),(R (R (R Z5195 u20 20) u79 79) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2450 16),Z5813,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R u62 Z3278 62),(R Z7011 u104 104),(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R (R Z7524 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1120,Z4706,Z1120,Z1120⟩,⟨(R u103 Z1798 103),(R (R Z5323 u20 20) u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 Z2668 124),Z6238,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z281,Z3850,(R (R Z7698 u44 44) u108 108),Z281⟩,⟨(R u72 Z1241 72),Z4986,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5469,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2852,Z6480,Z2852,Z2852⟩⟩,⟨⟨Z506,Z4155,Z506,Z506⟩,⟨Z1410,Z5105,Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z5656,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,(R (R Z6640 u44 44) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u16 Z778 16),Z4347,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1556 29),(R Z5215 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),Z5996,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3321,(R Z7129 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3671,Z7562,(R u1 Z92 1)⟩,⟨Z1143,Z4917,Z1143,Z1143⟩,⟨Z1847,(R (R Z5359 u20 20) u84 84),Z1847,Z1847⟩,⟨(R u62 Z2749 62),Z6364,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3882,(R (R Z7748 u44 44) u108 108),(R (R Z322 u8 8) u39 39)⟩,⟨Z1307,Z5025,Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z5512,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2871,Z6534,Z2871,Z2871⟩⟩,⟨⟨Z541,(R Z4206 u79 79),Z541,Z541⟩,⟨Z1451,Z5128,Z1451,Z1451⟩,⟨(R u45 Z2330 45),Z5718,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6757 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4427,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1612 16),(R Z5237 u79 79),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2525 49),Z6050,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3382,(R (R Z7241 u44 44) u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R (R Z7336 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z980,Z4535,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5267 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z6088,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3756,Z7639,(R (R Z166 u8 8) u20 20)⟩,⟨Z1180,(R (R Z4942 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1928,(R (R Z5404 u20 20) u84 84),Z1928,Z1928⟩,⟨Z2794,Z6414,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z408 1),Z4075,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u1 Z408 1)⟩,⟨Z1357,(R Z5069 u79 79),Z1357,Z1357⟩,⟨(R Z2184 u108 108),Z5554,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2942,(R (R Z6573 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z579,(R (R Z4254 u20 20) u84 84),Z579,Z579⟩,⟨(R u93 Z1493 93),Z5164,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z5773,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3258,(R (R Z6925 u44 44) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R (R Z7379 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1095,Z4608,Z1095,Z1095⟩,⟨Z1752,(R Z5299 u79 79),Z1752,Z1752⟩,⟨(R u113 Z2617 113),Z6188,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3811,(R (R Z7670 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1205,Z4967,Z1205,Z1205⟩,⟨(R Z1971 u104 104),Z5439,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2830 103),Z6456,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z489,(R (R Z4126 u20 20) u84 84),Z7836,Z489⟩,⟨Z1388,Z5090,Z1388,Z1388⟩,⟨(R Z2238 u108 108),Z5612,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3020 u60 60),(R Z6610 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z671,(R (R Z4312 u20 20) u84 84),Z671,Z671⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z5199 u20 20) u79 79) u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z5849,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨(R u124 Z3296 124),Z7032,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,Z7535,(R u65 Z65 65)⟩,⟨Z1125,(R Z4904 u79 79),Z1125,Z1125⟩,⟨Z1815,(R (R Z5331 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2687 49),Z6256,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3861,(R (R Z7712 u44 44) u108 108),(R u72 Z286 72)⟩,⟨(R Z1249 u84 84),Z4993,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 Z2029 103),Z5480,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2856,Z6490,Z2856,Z2856⟩⟩,⟨⟨Z510,Z4172,Z510,Z510⟩,⟨Z1416,Z5110,Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z5663,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3083 124),(R (R Z6648 u44 44) u108 108),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4356,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1566 29),(R Z5221 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R (R Z6002 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3331,(R Z7148 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,Z7573,(R u1 Z102 1)⟩,⟨Z1147,(R Z4923 u79 79),Z1147,Z1147⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5367 u20 20) u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2763,(R (R Z6374 u44 44) u108 108),Z2763,Z2763⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3886,(R (R Z7752 u44 44) u108 108),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1316,Z5041,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z5520,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2879,(R Z6540 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z548,(R Z4211 u79 79),Z548,Z548⟩,⟨(R Z1460 u84 84),Z5138,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2334 45),Z5724,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u62 Z3173 62),Z6774,(R u62 Z3173 62),(R u62 Z3173 62)⟩⟩,⟨⟨(R Z906 u20 20),Z4451,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u16 Z1626 16),(R Z5242 u79 79),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2531 49),Z6058,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3422,(R Z7267 u104 104),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,Z7342,(R u65 Z20 65)⟩,⟨(R Z986 u84 84),Z4551,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,(R Z5273 u79 79),Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z6106,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z176,Z3762,Z7647,Z176⟩,⟨Z1187,(R (R Z4948 u20 20) u84 84),Z1187,Z1187⟩,⟨Z1936,Z5418,Z1936,Z1936⟩,⟨Z2815,(R (R Z6422 u44 44) u108 108),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z446 65),Z4087,(R Z7808 u104 104),(R u65 Z446 65)⟩,⟨Z1362,(R (R Z5075 u20 20) u84 84),Z1362,Z1362⟩,⟨(R Z2188 u108 108),Z5572,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2970 u60 60),Z6580,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z605,(R (R Z4266 u20 20) u84 84),Z605,Z605⟩,⟨(R u93 Z1497 93),Z5178,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z5797,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,Z6973,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,Z7391,(R u1 Z37 1)⟩,⟨Z1107,Z4658,Z1107,Z1107⟩,⟨Z1761,(R Z5309 u79 79),Z1761,Z1761⟩,⟨(R Z2651 u20 20),Z6198,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z257,Z3821,Z7674,Z257⟩,⟨(R (R Z1224 u8 8) u20 20),Z4973,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1975,Z5455,Z1975,Z1975⟩,⟨Z2835,(R Z6464 u104 104),Z2835,Z2835⟩⟩,⟨⟨Z497,Z4134,Z497,Z497⟩,⟨Z1400,Z5095,Z1400,Z1400⟩,⟨(R u45 Z2297 45),Z5621,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3029 124),(R Z6620 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4322,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),(R (R (R Z5204 u20 20) u79 79) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z5865,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3300,Z7064,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R (R (R Z7539 u44 44) u104 104) u108 108),(R u65 Z69 65)⟩,⟨Z1134,Z4908,Z1134,Z1134⟩,⟨Z1822,(R (R Z5341 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2714 113),(R (R Z6268 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z290,Z3874,Z7719,Z290⟩,⟨(R u29 Z1267 29),Z5003,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2047,Z5494,Z2047,Z2047⟩,⟨Z2860,Z6500,Z2860,Z2860⟩⟩,⟨⟨Z518,(R (R (R Z4190 u20 20) u79 79) u84 84),Z518,Z518⟩,⟨(R (R Z1437 u20 20) u60 60),Z5117,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z5675,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3091 124),Z6660,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4374,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1580 93),(R Z5225 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2516 113),Z6016,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,(R (R Z7156 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R (R Z7590 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1152,(R Z4927 u79 79),Z1152,Z1152⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5373 u20 20) u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2773,Z6384,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z342 103),Z4052,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u103 Z342 103)⟩,⟨Z1327,Z5053,Z1327,Z1327⟩,⟨Z2156,Z5527,Z2156,Z2156⟩,⟨(R Z2889 u104 104),Z6546,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4220 u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1474 29),Z5143,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),Z5737,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z6841 u44 44) u108 108),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R Z930 u84 84),Z4478,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1647,(R Z5249 u79 79),Z1647,Z1647⟩,⟨(R u113 Z2551 113),Z6065,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3458,Z7307,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R Z7354 u104 104),(R u65 Z24 65)⟩,⟨(R u29 Z1050 29),Z4576,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1729,(R Z5280 u79 79),Z1729,Z1729⟩,⟨(R u113 Z2603 113),Z6132,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3773,Z7659,(R u72 Z185 72)⟩,⟨Z1195,Z4954,Z1195,Z1195⟩,⟨Z1945,Z5424,Z1945,Z1945⟩,⟨(R u103 Z2819 103),Z6430,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z471,Z4103,(R (R Z7822 u44 44) u108 108),Z471⟩,⟨Z1368,(R (R Z5079 u20 20) u84 84),Z1368,Z1368⟩,⟨(R Z2211 u44 44),Z5583,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z2987 124),Z6592,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4278 u20 20) u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1501 29),Z5186,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),Z5803,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u62 Z3268 62),(R (R Z7002 u44 44) u108 108),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,Z7503,(R u1 Z41 1)⟩,⟨Z1116,Z4678,Z1116,Z1116⟩,⟨(R Z1788 u39 39),(R (R Z5317 u20 20) u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2659 124),(R (R Z6208 u44 44) u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z270 u8 8),Z3827,Z7681,(R Z270 u8 8)⟩,⟨(R u72 Z1230 72),Z4979,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 Z2020 103),Z5460,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2844,Z6472,Z2844,Z2844⟩⟩,⟨⟨Z501,Z4143,Z501,Z501⟩,⟨Z1406,Z5101,Z1406,Z1406⟩,⟨(R u45 Z2303 45),Z5643,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3033 124),(R (R Z6633 u44 44) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z722,Z4334,Z722,Z722⟩,⟨(R Z1552 u126 126),(R Z5210 u79 79),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2497 49),Z5984,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3310,(R Z7099 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R (R Z7549 u44 44) u108 108),Z88⟩,⟨Z1139,Z4912,Z1139,Z1139⟩,⟨Z1830,(R (R Z5348 u20 20) u84 84),Z1830,Z1830⟩,⟨Z2734,Z6356,Z2734,Z2734⟩⟩,⟨⟨Z298,Z3878,(R (R Z7734 u44 44) u108 108),Z298⟩,⟨(R u93 Z1292 93),Z5008,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5505,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2866,Z6512,Z2866,Z2866⟩⟩,⟨⟨Z525,(R Z4195 u79 79),Z525,Z525⟩,⟨(R u124 Z1443 124),Z5122,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2325 109),Z5698,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6676,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4402,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1592 93),(R Z5230 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6036,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,Z7177,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R Z7611 u104 104),(R u65 Z127 65)⟩,⟨Z1160,(R Z4932 u79 79),Z1160,Z1160⟩,⟨(R u45 Z1880 45),(R (R Z5378 u20 20) u84 84),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2782 u126 126),Z6397,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4058 u20 20) u84 84),(R (R Z7778 u44 44) u108 108),(R u72 Z391 72)⟩,⟨Z1336,(R Z5060 u79 79),Z1336,Z1336⟩,⟨Z2161,Z5537,Z2161,Z2161⟩,⟨Z2893,Z6554,Z2893,Z2893⟩⟩,⟨⟨Z565,(R Z4234 u79 79),Z565,Z565⟩,⟨(R u93 Z1485 93),Z5150,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),Z5743,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3232 u61 61),(R (R Z6864 u44 44) u108 108),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z934,Z4498,Z934,Z934⟩,⟨(R Z1655 u80 80),(R Z5254 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R Z6072 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,(R (R Z7313 u44 44) u108 108),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,Z7328,(R u1 Z6 1)⟩,⟨(R Z960 u20 20),Z4527,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5262 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z6082,Z2575,Z2575⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3737,(R (R Z7636 u44 44) u108 108),(R (R Z162 u8 8) u20 20)⟩,⟨Z1172,(R (R Z4939 u20 20) u84 84),Z1172,Z1172⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5398 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,Z6408,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z4070,(R (R (R Z7798 u44 44) u104 104) u108 108),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1354,(R Z5066 u79 79),Z1354,Z1354⟩,⟨Z2181,Z5546,Z2181,Z2181⟩,⟨(R u113 Z2933 113),Z6568,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z573,(R Z4239 u79 79),Z573,Z573⟩,⟨(R u93 Z1490 93),Z5159,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z5760,Z2382,Z2382⟩,⟨Z3242,Z6879,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,(R Z7372 u104 104),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4604,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1737,(R Z5294 u79 79),Z1737,Z1737⟩,⟨(R u113 Z2614 113),(R (R Z6144 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3799,(R Z7666 u104 104),(R u1 Z207 1)⟩,⟨Z1200,Z4962,Z1200,Z1200⟩,⟨Z1967,Z5434,Z1967,Z1967⟩,⟨(R u103 Z2827 103),Z6445,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z481,(R Z4122 u79 79),(R (R Z7831 u44 44) u108 108),Z481⟩,⟨Z1381,(R (R Z5087 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2235,Z5604,Z2235,Z2235⟩,⟨Z3015,(R (R (R Z6604 u44 44) u104 104) u108 108),Z3015,Z3015⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4298 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),(R (R (R Z5196 u20 20) u79 79) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u16 Z2455 16),Z5838,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u62 Z3279 62),(R (R Z7016 u44 44) u108 108),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R (R Z7532 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1121,Z4707,Z1121,Z1121⟩,⟨(R u103 Z1808 103),(R (R Z5328 u20 20) u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2671 124),Z6242,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z282,Z3852,(R (R (R Z7705 u44 44) u104 104) u108 108),Z282⟩,⟨Z1242,Z4987,Z1242,Z1242⟩,⟨(R (R u103 Z2026 103) u104 104),Z5474,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2853,Z6484,Z2853,Z2853⟩⟩,⟨⟨Z507,Z4156,Z507,Z507⟩,⟨Z1411,Z5106,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z5658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3079 124),(R (R Z6641 u44 44) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4351,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1557 29),(R Z5216 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),(R Z5998 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3325,(R (R Z7130 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,Z7567,(R u1 Z99 1)⟩,⟨Z1144,Z4920,Z1144,Z1144⟩,⟨Z1848,(R (R Z5363 u20 20) u84 84),Z1848,Z1848⟩,⟨Z2750,Z6366,Z2750,Z2750⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3883,(R (R Z7749 u44 44) u108 108),(R (R Z323 u8 8) u39 39)⟩,⟨Z1309,Z5028,Z1309,Z1309⟩,⟨(R u109 Z2115 109),Z5515,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2873,Z6536,Z2873,Z2873⟩⟩,⟨⟨Z542,(R Z4207 u79 79),Z542,Z542⟩,⟨(R u124 Z1452 124),Z5129,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2331 45),Z5719,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6768,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4435,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1618 16),(R Z5238 u79 79),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2526 49),Z6052,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3385,(R Z7249 u104 104),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,Z7338,(R u1 Z16 1)⟩,⟨(R Z983 u84 84),Z4538,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5268 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),Z6090,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3758,Z7641,(R (R Z167 u8 8) u20 20)⟩,⟨Z1181,(R (R Z4943 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1930,(R (R Z5408 u20 20) u84 84),Z1930,Z1930⟩,⟨Z2796,Z6416,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z434 65),Z4078,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u65 Z434 65)⟩,⟨Z1358,(R Z5072 u79 79),Z1358,Z1358⟩,⟨(R Z2185 u108 108),Z5555,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2946,(R (R Z6574 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4256 u20 20) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1494 93),Z5173,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z5779,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3259,Z6950,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R (R Z7381 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1099,Z4619,Z1099,Z1099⟩,⟨Z1756,(R Z5302 u79 79),Z1756,Z1756⟩,⟨Z2628,Z6192,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R (R Z7671 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1210,Z4968,Z1210,Z1210⟩,⟨(R Z1972 u104 104),Z5443,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2831,Z6458,Z2831,Z2831⟩⟩,⟨⟨Z491,(R (R Z4128 u20 20) u84 84),Z7847,Z491⟩,⟨Z1391,Z5091,Z1391,Z1391⟩,⟨(R Z2239 u108 108),Z5613,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3023 u60 60),(R Z6612 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4314,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z5201 u20 20) u79 79) u84 84),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5853,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨(R u124 Z3297 124),Z7054,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7536,(R u65 Z66 65)⟩,⟨Z1128,(R (R Z4905 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1818,(R (R Z5335 u20 20) u84 84),Z1818,Z1818⟩,⟨(R Z2705 u61 61),Z6260,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u72 Z287 72),Z3866,(R (R Z7713 u44 44) u108 108),(R u72 Z287 72)⟩,⟨Z1254,Z4997,Z1254,Z1254⟩,⟨Z2041,Z5489,Z2041,Z2041⟩,⟨Z2857,Z6492,Z2857,Z2857⟩⟩,⟨⟨Z511,Z4173,Z511,Z511⟩,⟨Z1419,Z5111,Z1419,Z1419⟩,⟨(R u109 Z2318 109),Z5667,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3085 124),(R (R Z6652 u44 44) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 Z787 16),Z4366,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1567 29),(R Z5222 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2513 113),(R (R Z6004 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,(R (R Z7152 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,Z7576,(R u1 Z104 1)⟩,⟨Z1148,(R Z4924 u79 79),Z1148,Z1148⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5368 u20 20) u84 84),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2764,(R (R Z6376 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z3910 u20 20) u84 84),(R (R Z7753 u44 44) u108 108),(R u72 Z332 72)⟩,⟨Z1321,Z5042,Z1321,Z1321⟩,⟨(R u109 Z2128 109),Z5521,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2881,(R (R Z6541 u44 44) u108 108),Z2881,Z2881⟩⟩,⟨⟨Z554,(R Z4213 u79 79),Z554,Z554⟩,⟨(R u29 Z1470 29),Z5139,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5732,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u62 (R Z3179 u61 61) 62),(R (R Z6822 u44 44) u108 108),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R Z907 u20 20),Z4454,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1628,(R Z5243 u79 79),Z1628,Z1628⟩,⟨(R u49 Z2532 49),Z6060,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3430,(R (R Z7272 u44 44) u108 108),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R (R Z7346 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z988,Z4554,Z988,Z988⟩,⟨Z1723,(R Z5276 u79 79),Z1723,Z1723⟩,⟨(R u49 Z2590 49),Z6114,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3763,Z7651,(R u72 Z178 72)⟩,⟨Z1190,(R (R Z4951 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1937,Z5419,Z1937,Z1937⟩,⟨(R u103 Z2816 103),(R (R Z6424 u44 44) u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4088,(R Z7811 u104 104),(R u65 Z447 65)⟩,⟨Z1363,(R (R Z5076 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2189,Z5573,Z2189,Z2189⟩,⟨(R u124 Z2975 124),Z6584,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4270 u20 20) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),Z5179,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5798,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3264,(R Z6974 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,Z7492,(R u1 Z38 1)⟩,⟨Z1108,Z4659,Z1108,Z1108⟩,⟨Z1762,(R (R Z5313 u20 20) u84 84),Z1762,Z1762⟩,⟨(R (R Z2652 u20 20) u60 60),Z6200,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z266,Z3823,Z7677,Z266⟩,⟨(R (R Z1226 u8 8) u20 20),Z4974,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z1976 u104 104),Z5457,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2840,(R (R Z6466 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z498,Z4135,Z498,Z498⟩,⟨Z1401,Z5096,Z1401,Z1401⟩,⟨(R u45 Z2299 45),Z5624,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3030 124),(R Z6624 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4323,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z5207 u20 20) u79 79) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z5956,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u124 Z3307 124),Z7082,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R (R Z7546 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z1135,Z4909,Z1135,Z1135⟩,⟨Z1824,(R (R Z5342 u20 20) u84 84),Z1824,Z1824⟩,⟨(R u113 Z2719 113),Z6350,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z291,Z3875,Z7724,Z291⟩,⟨(R u93 Z1281 93),Z5005,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2051 u39 39),Z5495,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2862,(R Z6504 u104 104),Z2862,Z2862⟩⟩,⟨⟨Z519,(R (R (R Z4191 u20 20) u79 79) u84 84),Z519,Z519⟩,⟨(R (R Z1439 u20 20) u60 60),Z5118,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),Z5679,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3093 124),Z6668,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4379,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1581 93),(R Z5226 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2517 113),Z6020,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3351,(R (R Z7157 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R (R Z7598 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1154,(R Z4928 u79 79),Z1154,Z1154⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5375 u20 20) u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2776,Z6386,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z380 72),(R Z4054 u79 79),(R Z7771 u104 104),(R u72 Z380 72)⟩,⟨Z1330,(R (R (R Z5057 u20 20) u79 79) u84 84),Z1330,Z1330⟩,⟨(R Z2157 u44 44),Z5528,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2890 u104 104),Z6548,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4226 u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1477 29),Z5144,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5738,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6849 u44 44) u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z931 u84 84),Z4479,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1650,(R Z5251 u79 79),Z1650,Z1650⟩,⟨(R u113 Z2552 113),Z6066,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,Z7308,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R (R Z7355 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u29 Z1057 29),Z4587,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1730,(R Z5281 u79 79),Z1730,Z1730⟩,⟨(R u113 Z2604 113),Z6136,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3774,(R (R (R Z7660 u44 44) u104 104) u108 108),(R Z191 u84 84)⟩,⟨Z1196,Z4955,Z1196,Z1196⟩,⟨Z1947,Z5425,Z1947,Z1947⟩,⟨Z2820,Z6432,Z2820,Z2820⟩⟩,⟨⟨Z472,Z4104,(R (R Z7824 u44 44) u108 108),Z472⟩,⟨Z1369,(R (R Z5081 u20 20) u84 84),Z1369,Z1369⟩,⟨(R Z2212 u44 44),Z5591,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z2988 124),Z6596,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4280 u20 20) u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z5189,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5806,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3272,Z7004,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R (R Z7505 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z1117,Z4694,Z1117,Z1117⟩,⟨Z1789,(R (R Z5318 u20 20) u84 84),Z1789,Z1789⟩,⟨Z2660,Z6212,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z275 72),Z3829,Z7684,(R u72 Z275 72)⟩,⟨(R u72 Z1235 72),Z4980,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u103 Z2021 103),Z5463,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2846,Z6473,Z2846,Z2846⟩⟩,⟨⟨Z502,Z4146,Z502,Z502⟩,⟨Z1407,Z5102,Z1407,Z1407⟩,⟨(R u45 Z2305 45),Z5646,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3034 124),(R (R Z6634 u44 44) u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4335,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1553,(R Z5211 u79 79),Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z5988,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3314 u126 126),(R (R Z7100 u44 44) u108 108),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R (R Z7550 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z1140,Z4914,Z1140,Z1140⟩,⟨Z1831,(R (R Z5352 u20 20) u84 84),Z1831,Z1831⟩,⟨Z2737,Z6358,Z2737,Z2737⟩⟩,⟨⟨Z300,Z3879,(R (R (R Z7741 u44 44) u104 104) u108 108),Z300⟩,⟨(R u93 Z1293 93),Z5011,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5509,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2867,Z6516,Z2867,Z2867⟩⟩,⟨⟨Z530,(R Z4198 u79 79),Z530,Z530⟩,⟨Z1445,Z5123,Z1445,Z1445⟩,⟨(R u109 Z2326 109),Z5701,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6680,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4406,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R Z5231 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,Z6038,Z2522,Z2522⟩,⟨Z3359,Z7206,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R (R Z7612 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1164,(R Z4933 u79 79),Z1164,Z1164⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5381 u20 20) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2783,Z6398,Z2783,Z2783⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R Z4060 u20 20) u84 84),(R (R Z7781 u44 44) u108 108),(R (R u72 Z400 72) u80 80)⟩,⟨Z1344,(R Z5061 u79 79),Z1344,Z1344⟩,⟨(R Z2162 u44 44),Z5538,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u49 Z2895 49),Z6556,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4235 u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1486 93),Z5152,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),Z5746,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3233 u61 61),(R (R Z6866 u44 44) u108 108),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z936,Z4510,Z936,Z936⟩,⟨(R Z1656 u80 80),(R Z5257 u79 79),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2556 113),(R (R Z6074 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3470,Z7314,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3493,Z7331,(R u1 Z7 1)⟩,⟨Z962,Z4531,Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5263 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),Z6084,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3738,Z7637,(R (R Z164 u8 8) u20 20)⟩,⟨Z1175,(R (R Z4940 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1924,(R (R Z5399 u20 20) u84 84),Z1924,Z1924⟩,⟨Z2789,Z6410,Z2789,Z2789⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z4071,(R (R (R Z7799 u44 44) u104 104) u108 108),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1355,(R Z5067 u79 79),Z1355,Z1355⟩,⟨Z2182,Z5552,Z2182,Z2182⟩,⟨(R u113 Z2934 113),(R Z6570 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4250 u79 79),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1491 93),Z5160,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z5769,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3246,Z6903,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R (R Z7377 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z4606,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1749,(R Z5297 u79 79),Z1749,Z1749⟩,⟨(R u113 Z2615 113),Z6148,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R (R Z7667 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1201,Z4965,Z1201,Z1201⟩,⟨Z1969,Z5436,Z1969,Z1969⟩,⟨Z2828,Z6452,Z2828,Z2828⟩⟩,⟨⟨Z486,(R Z4123 u79 79),Z7833,Z486⟩,⟨Z1383,Z5088,Z1383,Z1383⟩,⟨(R Z2236 u108 108),Z5607,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3016,(R Z6606 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4300 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z5197 u20 20) u79 79) u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2456 u44 44),Z5843,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨(R u62 Z3280 62),(R (R Z7017 u44 44) u108 108),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z7533,(R u65 Z63 65)⟩,⟨Z1122,Z4718,Z1122,Z1122⟩,⟨(R u103 Z1809 103),(R (R Z5329 u20 20) u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2677 u84 84),Z6246,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u72 Z284 72),Z3854,(R Z7706 u104 104),(R u72 Z284 72)⟩,⟨(R u72 Z1243 72),Z4990,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5476,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2854,Z6488,Z2854,Z2854⟩⟩,⟨⟨Z508,Z4167,Z508,Z508⟩,⟨Z1413,Z5108,Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z5659,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3080 124),(R (R Z6644 u44 44) u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z781 16),Z4354,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1564 29),(R Z5217 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z6000 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3327,(R (R Z7138 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,(R Z7570 u104 104),(R u1 Z100 1)⟩,⟨Z1145,(R (R (R Z4921 u20 20) u79 79) u84 84),Z1145,Z1145⟩,⟨Z1854,(R (R Z5364 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u62 Z2754 62),Z6368,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3884,(R (R Z7750 u44 44) u108 108),(R (R Z325 u8 8) u39 39)⟩,⟨Z1310,Z5037,Z1310,Z1310⟩,⟨(R u109 Z2116 109),Z5516,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2875,(R Z6537 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z546,(R Z4209 u79 79),Z546,Z546⟩,⟨(R u124 Z1455 124),Z5133,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5720,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6771 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4443,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1623 16),(R Z5240 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2528 49),Z6054,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3390,(R (R Z7250 u44 44) u108 108),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,Z7339,(R u1 Z18 1)⟩,⟨(R Z984 u84 84),Z4539,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5271 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),Z6094,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3759,Z7642,(R u72 Z172 72)⟩,⟨Z1183,(R (R Z4946 u20 20) u84 84),Z1183,Z1183⟩,⟨Z1931,(R (R Z5411 u20 20) u84 84),Z1931,Z1931⟩,⟨Z2802,(R Z6418 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z440 65),Z4079,(R Z7803 u104 104),(R u65 Z440 65)⟩,⟨Z1359,(R (R Z5073 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2186 u108 108),Z5558,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u62 Z2952 62),(R (R Z6576 u44 44) u108 108),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z593,(R (R Z4258 u20 20) u84 84),Z593,Z593⟩,⟨(R u93 Z1495 93),Z5174,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z5782,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3260,(R (R Z6952 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z35,Z3574,(R (R Z7382 u44 44) u108 108),Z35⟩,⟨Z1101,Z4651,Z1101,Z1101⟩,⟨Z1759,(R Z5303 u79 79),Z1759,Z1759⟩,⟨(R Z2649 u60 60),Z6194,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z244,Z3816,(R (R Z7672 u44 44) u108 108),Z244⟩,⟨Z1216,Z4970,Z1216,Z1216⟩,⟨(R Z1973 u104 104),Z5444,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2832 103),Z6460,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z492,Z4130,Z492,Z492⟩,⟨Z1394,Z5092,Z1394,Z1394⟩,⟨(R Z2240 u108 108),Z5616,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3026 124),(R Z6614 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z696,Z4316,Z696,Z696⟩,⟨(R u93 Z1527 93),(R (R (R Z5202 u20 20) u79 79) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5856,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3298,Z7055,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,Z7537,(R u65 Z67 65)⟩,⟨Z1132,Z4906,Z1132,Z1132⟩,⟨Z1819,(R (R Z5336 u20 20) u84 84),Z1819,Z1819⟩,⟨(R u113 Z2708 113),(R Z6262 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3868,(R (R Z7715 u44 44) u108 108),(R u72 Z288 72)⟩,⟨(R u29 Z1255 29),Z4998,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2042,Z5490,Z2042,Z2042⟩,⟨Z2858,Z6494,Z2858,Z2858⟩⟩,⟨⟨Z512,Z4175,Z512,Z512⟩,⟨Z1425,Z5114,Z1425,Z1425⟩,⟨(R u109 Z2319 109),Z5668,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3087 124),Z6656,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4367,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1568 29),(R Z5223 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z6008,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,(R (R Z7153 u44 44) u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,Z7577,(R u65 Z115 65)⟩,⟨Z1149,(R Z4925 u79 79),Z1149,Z1149⟩,⟨(R Z1867 u104 104),(R (R Z5369 u20 20) u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2770,Z6380,Z2770,Z2770⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4050,Z7754,(R u103 (R u72 Z333 72) 103)⟩,⟨Z1322,Z5043,Z1322,Z1322⟩,⟨Z2136,Z5522,Z2136,Z2136⟩,⟨Z2884,(R (R Z6542 u44 44) u108 108),Z2884,Z2884⟩⟩,⟨⟨Z558,(R Z4215 u79 79),Z558,Z558⟩,⟨(R u29 Z1471 29),Z5141,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2336 45),Z5733,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z6828,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨Z926,Z4466,Z926,Z926⟩,⟨Z1639,(R Z5246 u79 79),Z1639,Z1639⟩,⟨(R u113 Z2549 113),Z6062,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,(R (R Z7273 u44 44) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,Z7348,(R u65 Z22 65)⟩,⟨Z1042,Z4556,Z1042,Z1042⟩,⟨Z1725,(R Z5278 u79 79),Z1725,Z1725⟩,⟨(R u49 Z2591 49),Z6118,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3765,(R (R Z7653 u44 44) u108 108),(R u72 Z180 72)⟩,⟨Z1192,Z4952,Z1192,Z1192⟩,⟨Z1940,Z5420,Z1940,Z1940⟩,⟨Z2817,Z6426,Z2817,Z2817⟩⟩,⟨⟨Z455,Z4095,(R Z7816 u104 104),Z455⟩,⟨Z1364,(R (R Z5077 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2209,Z5577,Z2209,Z2209⟩,⟨(R u124 Z2976 124),Z6586,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4272 u20 20) u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1499 93),Z5182,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z5801,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u62 Z3266 62),(R (R Z6975 u44 44) u108 108),(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R (R Z7494 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1111,Z4671,Z1111,Z1111⟩,⟨Z1763,(R (R Z5314 u20 20) u84 84),Z1763,Z1763⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6202 u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z267,Z3825,Z7678,Z267⟩,⟨(R (R Z1227 u8 8) u20 20),Z4975,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 Z2015 103),Z5458,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2841,(R (R Z6468 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z499,Z4139,Z499,Z499⟩,⟨Z1402,Z5097,Z1402,Z1402⟩,⟨(R u45 Z2301 45),Z5633,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3031 124),(R (R Z6630 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4327,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5208 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2491 49),Z5976,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u124 Z3308 124),Z7086,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R (R Z7547 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1136,Z4910,Z1136,Z1136⟩,⟨Z1825,(R (R Z5343 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u113 Z2720 113),Z6352,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z292,Z3876,Z7726,Z292⟩,⟨(R u93 Z1286 93),Z5006,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5499,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2864,(R (R Z6506 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z522,(R (R (R Z4192 u20 20) u79 79) u84 84),Z522,Z522⟩,⟨Z1440,Z5120,Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z5688,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3096 124),Z6673,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4394,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u93 Z1583 93),(R Z5228 u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2518 113),Z6024,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3352,Z7166,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R (R (R Z7605 u44 44) u104 104) u108 108),(R u65 Z125 65)⟩,⟨Z1155,(R Z4930 u79 79),Z1155,Z1155⟩,⟨Z1871,(R (R Z5376 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2779,Z6388,Z2779,Z2779⟩⟩,⟨⟨(R u72 Z382 72),(R Z4055 u79 79),(R (R Z7776 u44 44) u108 108),(R u72 Z382 72)⟩,⟨Z1332,(R Z5058 u79 79),Z1332,Z1332⟩,⟨(R Z2158 u44 44),Z5533,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2891 u104 104),Z6550,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4227 u79 79),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5147,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2356 109),Z5739,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3211,(R (R (R Z6856 u44 44) u104 104) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z932 u84 84),Z4486,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1653 u80 80),(R Z5252 u79 79),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2553 113),Z6068,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,Z7310,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3536,(R (R Z7363 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z4595,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1733,(R Z5284 u79 79),Z1733,Z1733⟩,⟨(R u113 Z2605 113),(R Z6138 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,Z3793,(R Z7661 u104 104),Z194⟩,⟨Z1197,Z4957,Z1197,Z1197⟩,⟨Z1948,Z5426,Z1948,Z1948⟩,⟨(R u103 Z2821 103),Z6434,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z475,Z4107,(R (R Z7825 u44 44) u108 108),Z475⟩,⟨Z1370,(R (R Z5082 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2229,Z5593,Z2229,Z2229⟩,⟨(R Z2997 u126 126),Z6598,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4294 u20 20) u84 84),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),(R (R (R Z5193 u20 20) u79 79) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z5807,Z2435,Z2435⟩,⟨Z3273,Z7008,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,Z7513,(R u1 Z43 1)⟩,⟨Z1118,Z4695,Z1118,Z1118⟩,⟨(R u103 Z1796 103),(R (R Z5320 u20 20) u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2662 124),Z6216,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z276 72),Z3830,Z7687,(R u72 Z276 72)⟩,⟨Z1236,Z4982,Z1236,Z1236⟩,⟨(R u103 Z2022 103),Z5464,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2847,Z6474,Z2847,Z2847⟩⟩,⟨⟨Z503,Z4147,Z503,Z503⟩,⟨Z1408,Z5103,Z1408,Z1408⟩,⟨(R u45 Z2306 45),Z5653,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3035 124),(R (R Z6636 u44 44) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z732 16),Z4336,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u29 Z1554 29),(R Z5212 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z5990,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3317,(R Z7110 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R (R Z7551 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z1141,Z4915,Z1141,Z1141⟩,⟨Z1834,(R (R Z5353 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u62 Z2742 62),Z6360,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z317,Z3880,(R Z7743 u104 104),Z317⟩,⟨(R u93 Z1299 93),Z5022,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2056 u8 8),Z5510,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2868,Z6520,Z2868,Z2868⟩⟩,⟨⟨Z531,(R Z4202 u79 79),Z531,Z531⟩,⟨(R u124 Z1446 124),Z5126,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2328 109),Z5708,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6696,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4418,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u79 79),(R Z5234 u79 79),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2523 49),Z6046,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3373,(R (R Z7208 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R (R Z7613 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1167,(R Z4936 u79 79),Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R (R Z5385 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2784 u126 126),Z6400,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4062,Z7790,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1347,(R Z5062 u79 79),Z1347,Z1347⟩,⟨Z2171,Z5541,Z2171,Z2171⟩,⟨(R u49 Z2902 49),Z6560,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z567,(R Z4236 u79 79),Z567,Z567⟩,⟨(R u93 Z1487 93),Z5153,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z5749,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3234 u61 61),(R (R Z6868 u44 44) u108 108),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R Z957 u20 20),Z4515,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1657 u80 80),(R Z5258 u79 79),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z6076 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3471,Z7316,Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34187 ok34187)
