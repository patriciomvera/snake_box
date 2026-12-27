import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s41907 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 1130537661385048152) (lf 57349)) (node (lf 15772000427) (lf 1144024269602144328) (lf 1044925280483311652) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 1134999473396236328) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 698140414741495816) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11342520455) (lf 3342691) (lf 7969885227341442498568) (lf 11342520455)) (node (lf 1466419) (lf 95660598870044) (lf 108863999754308) (lf 1466419)) (node (lf 65426915254343) (lf 810743596881182766) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194665) (lf 1130494775464869902) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801187861) (lf 92369915805726) (lf 1044936278150021134) (lf 46732801187861)) (node (lf 516147) (lf 116554675683356) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1080962874132250676) (lf 1728715) (lf 1728715)) (node (lf 135805189939383) (lf 1107970730551590934) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274414894044026257412) (lf 1144008874291871788) (lf 7969741119849947774998) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 117653516173342) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 9372081006510169096264) (lf 7315693637) (lf 7315693637)) (node (lf 3547567) (lf 16845832260) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3178821) (lf 1108015261108060268) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 1144026463994478659) (lf 1107975676206120996) (lf 90673421238059478307651596)) (node (lf 44535523156041) (lf 6715398563727063498796) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091597) (lf 972862740790706184) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1155085) (lf 3342703) (lf 7969669056758351577100) (lf 1155085)) (node (lf 11363716799950764785684) (lf 1134999473395925020) (lf 972886377069330500) (lf 11363716799950764785684)) (node (lf 119311441649815) (lf 9298059828740921819182) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175169768) (lf 1071941932995690510) (lf 16175169768) (lf 16175169768))) (node (node (lf 47832446984211) (lf 6442999838) (lf 7969669061156398088212) (lf 47832446984211)) (node (lf 2056371) (lf 918826688060915742) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 9372080995515052818484) (lf 8389369885) (lf 8389369885)) (node (lf 860249) (lf 1062939682415673380) (lf 860249) (lf 860249))) (node (node (lf 30239724199943) (lf 1144009973803499566) (lf 1107986673470193686) (lf 30239724199943)) (node (lf 8486466154191170060422) (lf 1135039055815114782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 1144026463994642508) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 108862053597252) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 7305577260705321746440) (lf 11074084997)) (node (lf 26941189316623) (lf 116559172075604) (lf 891813892429758502) (lf 26941189316623)) (node (lf 5839151123) (lf 7527172396562072010796) (lf 5839151123) (lf 5839151123)) (node (lf 62129856700463) (lf 698140415009931276) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863536651) (lf 3359103) (lf 1044936278015803404) (lf 43433863536651)) (node (lf 9002857884217955877012) (lf 95663954444316) (lf 8781623065464292442182) (lf 9002857884217955877012)) (node (lf 729175) (lf 8855392014166615818286) (lf 729175) (lf 729175)) (node (lf 7852433461) (lf 891797948303196180) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261056275651919880) (lf 900827139132686376) (lf 891794094777827348) (lf 1261056275651919880)) (node (lf 16980091061) (lf 95662746484766) (lf 16980091061) (lf 16980091061)) (node (lf 17047478486) (lf 8855392018564662329398) (lf 17047478486) (lf 17047478486)) (node (lf 1139548160517701820) (lf 1130522264866586662) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1384489) (lf 1144013272338382900) (lf 9076861016248450646038) (lf 1384489)) (node (lf 57730333745221) (lf 9297942731852075089960) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 1135039055815114830) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 108862053679174) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 101164196954120) (lf 9597689991)) (node (lf 131403384938639) (lf 138549404860512) (lf 12348686384) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 8855392013067104190508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9372026984762366017710) (lf 1130522263121756172) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 13086867484) (lf 738668407435853838) (lf 1204243)) (node (lf 100617327796375) (lf 918844280247222300) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 8855256909476329340980) (lf 761931) (lf 761931)) (node (lf 7986896983) (lf 101165472858134) (lf 7986896983) (lf 7986896983))) (node (node (lf 10551816850382935736334) (lf 878297596391964716) (lf 9003056024455457079316) (lf 10551816850382935736334)) (node (lf 1548473) (lf 100060793061406) (lf 1548473) (lf 1548473)) (node (lf 1876131) (lf 8855355999663247949896) (lf 1876131) (lf 1876131)) (node (lf 8523751521) (lf 138001997414448) (lf 8523751521) (lf 8523751521))) (node (node (lf 128104447402121) (lf 1135014320695902262) (lf 1062939679261065252) (lf 128104447402121)) (node (lf 127557845983368) (lf 7896107275837910876200) (lf 127557845983368) (lf 127557845983368)) (node (lf 1080992019110232232) (lf 9372026971011221946454) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3359023) (lf 138003205521488) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 1130533264412213352) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 954875276826345539) (lf 891802891542118436) (lf 1417261)) (node (lf 129756131049612) (lf 9298113868637915480104) (lf 129756131049612) (lf 129756131049612)) (node (lf 110016824881924623630630988) (lf 747682759421771784) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 110512261111941) (lf 3309929) (lf 1044909887320621064) (lf 110512261111941)) (node (lf 12148170899) (lf 5234737180) (lf 129754720993348) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 7527091332868290822190) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129722499121) (lf 138001058480142) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 116560313360530) (lf 107214061027358) (lf 7969885230639977381902) (lf 116560313360530)) (node (lf 94905178124558540946620442) (lf 1080981565829988380) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 8855392017465150701620) (lf 1663131) (lf 1663131)) (node (lf 1112522164304265398) (lf 90170355744804) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517145063557) (lf 878301994572759086) (lf 9002758787979561713686) (lf 99517145063557)) (node (lf 98531217821735768226848834) (lf 139646433083422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 1135019264605536332) (lf 6778560549) (lf 6778560549)) (node (lf 3227913) (lf 16845832272) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1130537662861443182) (lf 1089541)) (node (lf 130303739125925) (lf 117653516173379) (lf 9076770951952484466724) (lf 130303739125925)) (node (lf 62128917192783) (lf 8855220876281263800364) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590573) (lf 1062934733338279944) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887797121270128132100) (lf 3309943) (lf 738667309266403340) (lf 9887797121270128132100)) (node (lf 134702591025331) (lf 94563234840604) (lf 129749620490308) (lf 134702591025331)) (node (lf 8191327264458147414166) (lf 7896125293534955274286) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896691) (lf 698140415546802196) (lf 16577896691) (lf 16577896691))) (node (node (lf 100065692762246) (lf 131954482479134) (lf 828752501322055700) (lf 100065692762246)) (node (lf 9224227824150015983770) (lf 92365419511838) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 138553297895628) (lf 7896125297933001785398) (lf 138553297895628) (lf 138553297895628)) (node (lf 1007731) (lf 1107975678689460260) (lf 1007731) (lf 1007731))) (node (node (lf 88859811120685952352403462) (lf 918841538447507508) (lf 891795194960723990) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 7379472340983537303592) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 963886874261880910) (lf 7986798663) (lf 7986798663)) (node (lf 3490073) (lf 118757658394692) (lf 3490073) (lf 3490073)))) (node (node (node (lf 738671712145571973) (lf 3211601) (lf 7969669054559328321544) (lf 738671712145571973)) (node (lf 34637770711055) (lf 1080980471888609364) (lf 1071957877524906022) (lf 34637770711055)) (node (lf 14295916691) (lf 7822338316140471222316) (lf 14295916691) (lf 14295916691)) (node (lf 61029808201775) (lf 1130494775330652172) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 9961448981879698046982) (lf 3506559) (lf 972854491232206860) (lf 9961448981879698046982)) (node (lf 11437260579116744491030) (lf 918833285130780700) (lf 1062977062656868432) (lf 11437260579116744491030)) (node (lf 729173) (lf 8855401021365870575662) (lf 729173) (lf 729173)) (node (lf 134706483601589) (lf 1044920335634071572) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 237595) (lf 954870334661230632) (lf 1098959680723877908) (lf 237595)) (node (lf 4228309023) (lf 1135002771930857502) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 8855401025763917086774) (lf 876645) (lf 876645)) (node (lf 115457101795695841518534718) (lf 1130533259983028262) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 26940786663433) (lf 900827140072210486) (lf 7305658340891777351716) (lf 26940786663433)) (node (lf 48933703852041) (lf 7822230227550390878248) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807456308923179341512744) (lf 8855401042256591503444) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227941) (lf 1044943975603830854) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 1098953083654111240) (lf 10134610055)) (node (lf 1071952929991475342) (lf 139646433230915) (lf 134152767569968) (lf 1071952929991475342)) (node (lf 102762974726248130400518164) (lf 9298122878036193493036) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144045712696983726) (lf 1130533258238197772) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013723795) (lf 117660831105052) (lf 738668409583337486) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 112155421147164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007711) (lf 900818887963639860) (lf 1007711) (lf 1007711)) (node (lf 7986667575) (lf 891797948437413910) (lf 7986667575) (lf 7986667575))) (node (node (lf 86441664369572064459407374) (lf 918828887084204067) (lf 828752501456273430) (lf 86441664369572064459407374)) (node (lf 614467) (lf 1080963973643681822) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 109957605867592) (lf 1892515) (lf 1892515)) (node (lf 925793) (lf 138003205521456) (lf 925793) (lf 925793))) (node (node (lf 128105521160329) (lf 918844280247222339) (lf 101166076166180) (lf 128105521160329)) (node (lf 13758980235) (lf 9371846801737359360040) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1144052852273938528) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 138004547862608) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 1130537662458789992) (lf 1335429)) (node (lf 33538393350181) (lf 112156629106755) (lf 8781541981979301953572) (lf 33538393350181)) (node (lf 61028331806791) (lf 9371909852132142661672) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873101) (lf 101165472743432) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1006739467) (lf 3195245) (lf 8707836055084459556872) (lf 1006739467)) (node (lf 16308920467) (lf 138546786844700) (lf 118759604551760) (lf 16308920467)) (node (lf 103367511432038939215052822) (lf 819750796135940142) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7583965233) (lf 1130512367651176462) (lf 7583965233) (lf 7583965233))) (node (node (lf 2080563219) (lf 109964249595934) (lf 1071934784022380558) (lf 2080563219)) (node (lf 1548443) (lf 138546787385372) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 8855401024664405458996) (lf 6510321741) (lf 6510321741)) (node (lf 7986913385) (lf 90170355908644) (lf 7986913385) (lf 7986913385))) (node (node (lf 125905692565637) (lf 95668451000366) (lf 82468741185558) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 1144030862041055262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443613413) (lf 8855392030659290234956) (lf 16443613413) (lf 16443613413)) (node (lf 3522827) (lf 138004280049768) (lf 3522827) (lf 3522827)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 6051171642093026263048) (lf 4630585349)) (node (lf 130303739076749) (lf 131948912164899) (lf 9076870031144286797860) (lf 130303739076749)) (node (lf 12396644407632502292552) (lf 810742497369554988) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9298240007368016167084) (lf 1098963530357309448) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988677) (lf 3219847) (lf 8560027917512914272268) (lf 11610988677)) (node (lf 101716973625493) (lf 1135001672419213340) (lf 1098997064119550020) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 9371864819434403758126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 747682760227078164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117659959222406) (lf 139648916504606) (lf 7969732111551181389844) (lf 117659959222406)) (node (lf 8389107765) (lf 810742494416699422) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 9371864823832450269238) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 138001058676774) (lf 2056435) (lf 2056435))) (node (node (lf 100617059360903) (lf 98962489376803) (lf 9076689879462610255894) (lf 100617059360903)) (node (lf 57729796874311) (lf 774711501327269928) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1144030862041055310) (lf 16577798375) (lf 16577798375)) (node (lf 3440925) (lf 129752774836292) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 738665111048454152) (lf 2617319431)) (node (lf 91277957880799342247591950) (lf 1144030866671910996) (lf 9076689888258703278118) (lf 91277957880799342247591950)) (node (lf 1744981) (lf 9298077842039919706156) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 138001058463756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11745222795) (lf 94568939094044) (lf 6051198666989325418510) (lf 11745222795)) (node (lf 11437512784544503480342) (lf 1135006070465789980) (lf 9076861052532334362712) (lf 11437512784544503480342)) (node (lf 119311441764553) (lf 1135002771931267118) (lf 119311441764553) (lf 119311441764553)) (node (lf 134705544077493) (lf 1071941933398343700) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269899) (lf 1080956277062172707) (lf 1071957876316946452) (lf 1269899)) (node (lf 8523341855) (lf 98961281417246) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 1135007169977778230) (lf 843843) (lf 843843)) (node (lf 1148555360443547838) (lf 1130537658029604902) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57727649128485) (lf 100062001020963) (lf 8781397866791225835556) (lf 57727649128485)) (node (lf 119310502125705) (lf 9371756729744811786280) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388489) (lf 1144030862041153620) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211559) (lf 1071965573368102982) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 1044936277747367944) (lf 13355901063)) (node (lf 26941189365801) (lf 1144046257687216240) (lf 1107994367903711280) (lf 26941189365801)) (node (lf 121510599237781) (lf 1144008871808598060) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946257) (lf 1130537656284774412) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1946329107) (lf 13087014940) (lf 8781388847497343172622) (lf 1946329107)) (node (lf 12416639157) (lf 1080976068271767580) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 7896125296833490157620) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 972862741730230294) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 94564442800163) (lf 7969732112650693017622) (lf 1351843)) (node (lf 1728707) (lf 109957605818398) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 7896161336625625464904) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 138004547862576) (lf 3219847) (lf 3219847))) (node (node (lf 1044936279962468488) (lf 963880277192015907) (lf 1044936279626416164) (lf 1044936279962468488)) (node (lf 42336231399437) (lf 918826689403387944) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 129752774959212) (lf 16040943787) (lf 16040943787)) (node (lf 3244337) (lf 138005084799056) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 1130534364192292972) (lf 1335431)) (node (lf 59926403915789) (lf 1080976073842098252) (lf 1044925280483409956) (lf 59926403915789)) (node (lf 100949364644900102929465414) (lf 9298239969427482083368) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 891797947497889800) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11476770955) (lf 3162479) (lf 828743704692031500) (lf 11476770955)) (node (lf 64324987412517) (lf 918826688060915740) (lf 1062977067757174888) (lf 64324987412517)) (node (lf 119311441748119) (lf 900815588220796974) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507124990184) (lf 1044920335231418382) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838725143) (lf 13086867486) (lf 6051207677487115059220) (lf 5838725143)) (node (lf 1564827) (lf 1144052852273938460) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 1135006070466150452) (lf 8389369941) (lf 8389369941)) (node (lf 7986815065) (lf 90170356006948) (lf 7986815065) (lf 7986815065))) (node (node (lf 8412526037914533249156) (lf 107214061436974) (lf 1071939182068629526) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 1144031961552699422) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 9298122895628379537484) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 138004682702958) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 5534689829625983565832) (lf 4630683653)) (node (lf 1062952877763674252) (lf 138551552344142) (lf 1044926379994775590) (lf 1062952877763674252)) (node (lf 1728595) (lf 819749696624312364) (lf 1728595) (lf 1728595)) (node (lf 9298240007367613317292) (lf 698136016963354636) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891447050372) (lf 3441021) (lf 747674509326467084) (lf 918828891447050372)) (node (lf 134702322458773) (lf 918829986595848220) (lf 1062958370958999622) (lf 134702322458773)) (node (lf 5973401685) (lf 1080959575597367342) (lf 5973401685) (lf 5973401685)) (node (lf 68727329415253) (lf 101165472841748) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5972877321) (lf 783718705078321192) (lf 828753600833699860) (lf 5972877321)) (node (lf 1548469) (lf 1080958476085461022) (lf 1548469) (lf 1548469)) (node (lf 8523604047) (lf 1080963973643878454) (lf 8523604047) (lf 8523604047)) (node (lf 114852565098911132447113276) (lf 1130512369261789222) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486322024707362447522) (lf 1080962874132160564) (lf 8707836062781040951318) (lf 8486322024707362447522)) (node (lf 57729259986953) (lf 7527055300772736909352) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1144031961552699470) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 134150821412932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 828753600028393480) (lf 4764852231)) (node (lf 96218744414351) (lf 1135024762163740739) (lf 9002983976757023670310) (lf 96218744414351)) (node (lf 48933972254741) (lf 1080958476085739564) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735727) (lf 1130512367516958732) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171597) (lf 107214463729692) (lf 828744804337893390) (lf 1171597)) (node (lf 105015777091751) (lf 100062001020956) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564376776) (lf 9372080992216517935150) (lf 14564376776) (lf 14564376776)) (node (lf 1103514964915290292) (lf 1107970730417373204) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478164998020038606860) (lf 1135014319756378152) (lf 81369229721620) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 1135006070465789982) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 9372080996614564446262) (lf 1892581) (lf 1892581)) (node (lf 8523849841) (lf 16845832240) (lf 8523849841) (lf 8523849841))) (node (node (lf 92919941079177) (lf 1080963973643788342) (lf 891802890870849572) (lf 92919941079177)) (node (lf 118760746303624) (lf 9297978760649094119464) (lf 118760746303624) (lf 118760746303624)) (node (lf 1080992019110461640) (lf 1080981565830070358) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375405) (lf 1107994370387132486) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2751537159) (lf 3539297) (lf 74772159954952) (lf 2751537159)) (node (lf 11216124826914795126824) (lf 1144052852273938499) (lf 130849266335792) (lf 11216124826914795126824)) (node (lf 1098997070630109332) (lf 6715425586424339398702) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129856913457) (lf 698140415144149006) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3557007381) (lf 138546787147804) (lf 828753600431046670) (lf 3557007381)) (node (lf 516157) (lf 6443089948) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 9371864822732938641460) (lf 1827027) (lf 1827027)) (node (lf 135805995245751) (lf 1062934734277804054) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 1080958476085649452) (lf 747680004737122326) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 112156629106718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 1080973869248675912) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 138005084799024) (lf 3350935) (lf 3350935))) (node (node (lf 3154468875) (lf 1135017068199903304) (lf 1107986674409717796) (lf 3154468875)) (node (lf 59928551661581) (lf 954855485617061928) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722712141) (lf 698136016694919176) (lf 62129722712141) (lf 62129722712141)) (node (lf 3309875) (lf 1130531064315183192) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 90117) (lf 3473717) (lf 1108004265991782488) (lf 90117)) (node (lf 11745452171) (lf 112161125417036) (lf 1071946878650187812) (lf 11745452171)) (node (lf 130305886871693) (lf 1144006672785195048) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792429645) (lf 1130485978969063432) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13490004103) (lf 3178857) (lf 8560181037701221892104) (lf 13490004103)) (node (lf 3691421747) (lf 98959536406556) (lf 12348686404) (lf 3691421747)) (node (lf 48934106488855) (lf 8855247898978539700270) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722695761) (lf 85221681004558) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136283283) (lf 107213658325022) (lf 1107986672933322766) (lf 117110136283283)) (node (lf 516139) (lf 1080980466318344220) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 1135006070466002996) (lf 2056403) (lf 2056403)) (node (lf 1144050111280365782) (lf 1130538756467507222) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 99517413531813) (lf 1144008871808360492) (lf 8560036930209727168534) (lf 99517413531813)) (node (lf 47834058006599) (lf 6443089950) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 963882476215320652) (lf 7315693605) (lf 7315693605)) (node (lf 3383707) (lf 108864000450630) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3195205) (lf 1108015258960576620) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 1144026468625399884) (lf 8560262117887677497380) (lf 90673421238057828838834188)) (node (lf 53331750412365) (lf 7527055302971760164908) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091565) (lf 1130522262853320712) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957888523) (lf 3457393) (lf 6125057699778824273932) (lf 24740957888523)) (node (lf 11363716799950764670996) (lf 1144006672784883740) (lf 1044943972181000260) (lf 11363716799950764670996)) (node (lf 135804250415255) (lf 9371846805035894243374) (lf 135804250415255) (lf 135804250415255)) (node (lf 1990771) (lf 1130534357884059662) (lf 1990771) (lf 1990771))) (node (node (lf 47832447049751) (lf 13087014942) (lf 8559964871516177481748) (lf 47832447049751)) (node (lf 1400987) (lf 92364211552286) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 7896107283534492270646) (lf 14832804045) (lf 14832804045)) (node (lf 1693418338862825560) (lf 1130533259848810532) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 88858040197222780681601030) (lf 1144021519413788718) (lf 891795194289618966) (lf 88858040197222780681601030)) (node (lf 1035945575395639430) (lf 1144046255204073502) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 9298239989218691383372) (lf 7986864231) (lf 7986864231)) (node (lf 3408153) (lf 138001997414468) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 666607517010395144) (lf 10000375941)) (node (lf 61026184060967) (lf 116554675683395) (lf 101166210482214) (lf 61026184060967)) (node (lf 102158438002440724053245970) (lf 900814489917128748) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826438324303) (lf 738675560435449868) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 25840603750407) (lf 3383707) (lf 1062950676525318156) (lf 25840603750407)) (node (lf 1499191) (lf 1080959575597105180) (lf 9076861042636729712710) (lf 1499191)) (node (lf 6510288981) (lf 9298113871936450363438) (lf 6510288981) (lf 6510288981)) (node (lf 68727329169461) (lf 85222083919892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 153937533648904) (lf 918826688060915747) (lf 972858889278455828) (lf 153937533648904)) (node (lf 16980091053) (lf 963865983540641822) (lf 16980091053) (lf 16980091053)) (node (lf 6510288977) (lf 9298113876334496874550) (lf 6510288977) (lf 6510288977)) (node (lf 9335178535360133824700) (lf 1044926383417786406) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26940786663461) (lf 1144013269854871604) (lf 747687701318516772) (lf 26940786663461)) (node (lf 48933166948361) (lf 9371729708147047514152) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 1144046255204073550) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 138001997496390) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 74772159791112) (lf 10134560903)) (node (lf 131404458745999) (lf 138546787385411) (lf 118759604551728) (lf 131404458745999)) (node (lf 102762974726248130400632852) (lf 9371900847131911159852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796782) (lf 1044920335097200652) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675923) (lf 116553870237724) (lf 828752500919402510) (lf 1543675923)) (node (lf 135801968418983) (lf 109956397858844) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007709) (lf 9297978767246163886132) (lf 1007709) (lf 1007709)) (node (lf 8523800679) (lf 101165137092630) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960965571011592206) (lf 810742501865848876) (lf 9076861015148939018260) (lf 10551960965571011592206)) (node (lf 12752224440) (lf 954863182198259742) (lf 12752224440) (lf 12752224440)) (node (lf 1925351) (lf 9298077857433082495048) (lf 1925351) (lf 1925351)) (node (lf 1024113) (lf 10402529328) (lf 1024113) (lf 1024113))) (node (node (lf 101716168319113) (lf 1144014371850010678) (lf 1071946878650023972) (lf 101716168319113)) (node (lf 5302231115) (lf 900812290893873192) (lf 5302231115) (lf 5302231115)) (node (lf 1080992018976014504) (lf 9372081014206750490710) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3408175) (lf 127553751547984) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1071984265065775208) (lf 1106053)) (node (lf 26941055131661) (lf 954875284275494988) (lf 7969885242734605287460) (lf 26941055131661)) (node (lf 1062970472097464460) (lf 963862685677174824) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016382146554406048989228) (lf 1130494775062216712) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13490266249) (lf 3342697) (lf 1062924286098538504) (lf 13490266249)) (node (lf 16308936883) (lf 117653515780124) (lf 108863999836230) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 819750794927980590) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584161873) (lf 85221681168398) (lf 7584161873) (lf 7584161873))) (node (node (lf 954862087049461892) (lf 98966985670686) (lf 8560181040999756775438) (lf 954862087049461892)) (node (lf 1564861) (lf 1135024762163740700) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 9298113875234985246772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1144050110474928310) (lf 137999715532836) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 125906229469349) (lf 900827139535339566) (lf 9076545764274534137878) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 116554675683358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709733) (lf 1144026463994495052) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 118759605100632) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3162439) (lf 1108016360619688046) (lf 872488965)) (node (lf 130303739125901) (lf 117660831105102) (lf 8781695104366632828964) (lf 130303739125901)) (node (lf 53331750395977) (lf 7527082324569524437036) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 1130533257969762312) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9887797121271134789636) (lf 3424633) (lf 7305649320498383061004) (lf 9887797121271134789636)) (node (lf 134702322573477) (lf 963864884028997660) (lf 130849266335812) (lf 134702322573477)) (node (lf 9076798002144061571222) (lf 918829987938271278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 675621316220600340) (lf 16443662515) (lf 16443662515))) (node (node (lf 117657878806662) (lf 138549404860446) (lf 738671707312914452) (lf 117657878806662)) (node (lf 1548349) (lf 1080956277062172702) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 918834385984782390) (lf 1826911) (lf 1826911)) (node (lf 1007723) (lf 91269867372582) (lf 1007723) (lf 1007723))) (node (node (lf 100617059377319) (lf 98961281540148) (lf 7969885235038023893014) (lf 100617059377319)) (node (lf 57729259987013) (lf 7527046293573482151976) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 116554675683406) (lf 7986798631) (lf 7986798631)) (node (lf 3522841) (lf 138003205521476) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3244369) (lf 9076473698983914684424) (lf 1105927)) (node (lf 61026049777679) (lf 1135023667417153620) (lf 1098979475289178150) (lf 61026049777679)) (node (lf 16309215443) (lf 7896125292435443646508) (lf 16309215443) (lf 16309215443)) (node (lf 69826438094895) (lf 85221546786828) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961593097067773902854) (lf 4496539676) (lf 1044912086343876620) (lf 9961593097067773902854)) (node (lf 11437512784544503578662) (lf 98961281417244) (lf 1071984262045827152) (lf 11437512784544503578662)) (node (lf 6510288969) (lf 9298122879135705120814) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 1130531059751780372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253979) (lf 92365419511843) (lf 101165002424340) (lf 253979)) (node (lf 8523341879) (lf 1144009971319816222) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 9298122883533751631926) (lf 827459) (lf 827459)) (node (lf 140204310388927) (lf 1071947981182058534) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 57727649128487) (lf 918841538581725238) (lf 747687703466000420) (lf 57727649128487)) (node (lf 57729796874249) (lf 810740298346299432) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 9298122900026426048596) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309861) (lf 1130531063107223622) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 101164197117960) (lf 11208351879)) (node (lf 1071961176664260750) (lf 139651063988320) (lf 135252279214128) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 9371909854331165917228) (lf 134704738771155) (lf 134704738771155)) (node (lf 1974385) (lf 1071941932861472780) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 6442737692) (lf 7969732108252646506510) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 954875276826345500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007699) (lf 9298059832039456702516) (lf 1007699) (lf 1007699)) (node (lf 69826975260759) (lf 1130512368188047382) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 303139) (lf 918828892922937388) (lf 738672806824542230) (lf 303139)) (node (lf 680003) (lf 1135007169977434142) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1080973869248528456) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 127553751547952) (lf 3162371) (lf 3162371))) (node (node (lf 828755251310133384) (lf 918844288233209928) (lf 891813892295540772) (lf 828755251310133384)) (node (lf 15772246155) (lf 918826688195428392) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 9372081028500401651824) (lf 15906726091) (lf 15906726091)) (node (lf 3522863) (lf 130852286480464) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1108013062084804712) (lf 1597573)) (node (lf 26941055082509) (lf 112163273048140) (lf 9002902910864219226148) (lf 26941055082509)) (node (lf 44535523106831) (lf 1080956277062631464) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873069) (lf 138001058430984) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5033287691) (lf 3244397) (lf 9076861008551869251592) (lf 5033287691)) (node (lf 8929043885775664726162) (lf 139646432690204) (lf 127555697705040) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 9297978763947629002798) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111225344864161882050265136) (lf 85221681266702) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5838659603) (lf 112155286855710) (lf 8560262105793049591822) (lf 5838659603)) (node (lf 2056381) (lf 139646433230876) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 9298122882434240004148) (lf 8389402717) (lf 8389402717)) (node (lf 7986913369) (lf 137999715696676) (lf 7986913369) (lf 7986913369))) (node (node (lf 6641602578041397330052) (lf 107214061289518) (lf 972859988790083606) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 117654187327518) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 9371900864724097204300) (lf 15906676901) (lf 15906676901)) (node (lf 3178765) (lf 129754721378412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 6124958618387998687240) (lf 1409392645)) (node (lf 846771849111306380) (lf 131948912164931) (lf 101166210220070) (lf 846771849111306380)) (node (lf 12396716465226540220488) (lf 8855247897879028072492) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8855504637150434525356) (lf 1130537656016338952) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472325) (lf 3375485) (lf 8781388846397831544844) (lf 13758472325)) (node (lf 134702591025317) (lf 1144008871808172060) (lf 1108015258624950340) (lf 134702591025317)) (node (lf 1777753) (lf 954858784151945262) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 1130494775867523092) (lf 2007157) (lf 2007157))) (node (node (lf 963870385950048390) (lf 139651063988254) (lf 8560027921910960783380) (lf 963870385950048390)) (node (lf 4094009373) (lf 918828887084204062) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 954863182198456374) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 91269867536422) (lf 2056427) (lf 2056427))) (node (node (lf 127005875364007) (lf 98966986031156) (lf 972859988790345750) (lf 127005875364007)) (node (lf 44535120453641) (lf 9297933724652820332584) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 117654187327566) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 138004547862596) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 7969732104954111623176) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 117654187327555) (lf 972868784883367974) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 9371864818334892130348) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192090799) (lf 85221546950668) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222791) (lf 107213926793244) (lf 828743704826249230) (lf 11745222791)) (node (lf 93696104730988573316399126) (lf 1144013269854748700) (lf 9076861061328427384936) (lf 93696104730988573316399126)) (node (lf 119311374647496) (lf 1144009971320225838) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041812513980628) (lf 1130534358286712852) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10478020865789331144716) (lf 1080956280485314600) (lf 1098979474081218580) (lf 10478020865789331144716)) (node (lf 1564855) (lf 963869282075574302) (lf 1564855) (lf 1564855)) (node (lf 843811) (lf 1144014369366736950) (lf 843811) (lf 843811)) (node (lf 1148555359906676926) (lf 1107976778201088038) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 57727112224777) (lf 100066497658934) (lf 9002758795676143108132) (lf 57727112224777)) (node (lf 128106595147913) (lf 7379517376979811090472) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 9298239993616737894484) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227943) (lf 1130534361642156102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 1062950676256882696) (lf 13356032135)) (node (lf 62125695688749) (lf 1144046255204073539) (lf 118753162035248) (lf 62125695688749)) (node (lf 134704738771093) (lf 9298239971626505338924) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946225) (lf 1107970729880502284) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3556941843) (lf 131948912074780) (lf 9002749776382260445198) (lf 3556941843)) (node (lf 12416639145) (lf 1135019264605519900) (lf 12416639145) (lf 12416639145)) (node (lf 1810635) (lf 918833286473154612) (lf 1810635) (lf 1810635)) (node (lf 113039213249465437307715638) (lf 972859991139221526) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1368227) (lf 94568939520044) (lf 8560027923010472411158) (lf 1368227)) (node (lf 46734412161093) (lf 1135017065582231582) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 954873078608461896) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 130852286480432) (lf 3260675) (lf 3260675))) (node (node (lf 1044936279962452104) (lf 109964249792584) (lf 1062950678135930916) (lf 1044936279962452104)) (node (lf 59928820162629) (lf 8855355982071061905448) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 130852286586990) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309873) (lf 135250333057104) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1099008061853302892) (lf 1597575)) (node (lf 90671650296583557193433100) (lf 1135019264605519939) (lf 1062939679261327396) (lf 90671650296583557193433100)) (node (lf 100948774286038799349235726) (lf 9372026945722454507560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 1130512367248523272) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 3244399) (lf 6051207673089068548108) (lf 13624254603)) (node (lf 64324987297813) (lf 92364211552284) (lf 1099008063799459948) (lf 64324987297813)) (node (lf 122610110881991) (lf 7822320302841473335342) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507124990184) (lf 1130531059349127182) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838921751) (lf 116561319460894) (lf 6124994653782087483412) (lf 5838921751)) (node (lf 2056383) (lf 774711497837576222) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 1144013269855109172) (lf 6241820701) (lf 6241820701)) (node (lf 958569) (lf 137999715794980) (lf 958569) (lf 958569))) (node (node (lf 8412526040113556504708) (lf 1080959575597277230) (lf 1098960780235505686) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 131948912312350) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 9371909871923351961676) (lf 7449944167) (lf 7449944167)) (node (lf 3211535) (lf 138005085356148) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 6124985639985762959368) (lf 4630814725)) (node (lf 8707709974640019669132) (lf 139646433083459) (lf 1098969576328527910) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 8855256905078282829868) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1130481581190922252) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3473789) (lf 101164465389580) (lf 1171471)) (node (lf 6936804533563976614036) (lf 95662746484764) (lf 1071965570347958342) (lf 6936804533563976614036)) (node (lf 6510288983) (lf 1135002771931119662) (lf 6510288983) (lf 6510288983)) (node (lf 8389566549) (lf 138001058529300) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972860937) (lf 878297596123529256) (lf 747678907372978196) (lf 5972860937)) (node (lf 1548461) (lf 1135001672419213342) (lf 1548461) (lf 1548461)) (node (lf 6375989279) (lf 1135007169977630774) (lf 6375989279) (lf 6375989279)) (node (lf 1139548161054703836) (lf 91269867634726) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8486285992611741450374) (lf 1080971125033140276) (lf 8781623039076013375510) (lf 8486285992611741450374)) (node (lf 48933703852101) (lf 783718699374067752) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 131948912312398) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 138005084799044) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3408215) (lf 747672310303211528) (lf 2617434119)) (node (lf 131403384971431) (lf 131952334995552) (lf 9076861025044543668262) (lf 131403384971431)) (node (lf 51132995510293) (lf 1135001672419491884) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773485231) (lf 85221547048972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171593) (lf 112155286855708) (lf 7969669057857863204878) (lf 1171593)) (node (lf 101717107859607) (lf 1080963973643681820) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564360392) (lf 7527091336166825705524) (lf 14564360392) (lf 14564360392)) (node (lf 1135041811574325428) (lf 738675561106538518) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 85837127663780156267462668) (lf 1144006675268616232) (lf 891794095449096212) (lf 85837127663780156267462668)) (node (lf 17114325175) (lf 1144013269854748702) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 918844280381472840) (lf 1925349) (lf 1925349)) (node (lf 8523849825) (lf 10402431024) (lf 8523849825) (lf 8523849825))) (node (node (lf 128104447402149) (lf 1080971125167358006) (lf 90165322580004) (lf 128104447402149)) (node (lf 127556839325832) (lf 7527172394363048755240) (lf 127556839325832) (lf 127556839325832)) (node (lf 1080992019110461608) (lf 1135024762163822678) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391789) (lf 1130538759688732742) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2751537157) (lf 3162467) (lf 972852292208853000) (lf 2751537157)) (node (lf 1369155862660497452) (lf 1144052856904466556) (lf 1044953867785797680) (lf 1369155862660497452)) (node (lf 1098999269653364884) (lf 7527082325669036064814) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7584211025) (lf 738675560569667598) (lf 7584211025) (lf 7584211025))) (node (node (lf 5704491029) (lf 138551552344092) (lf 747675608838094862) (lf 5704491029)) (node (lf 499763) (lf 131948912164892) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 954862082686828596) (lf 1827019) (lf 1827019)) (node (lf 140204310323415) (lf 1071941933532561430) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29140078370853) (lf 1080971124496269356) (lf 828753600967917590) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 1080976068271767582) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1135017065582428232) (lf 7852597349) (lf 7852597349)) (node (lf 3449251) (lf 135250333057072) (lf 3449251) (lf 3449251))) (node (node (lf 7181033515) (lf 1135017065582231619) (lf 891802890871013412) (lf 7181033515)) (node (lf 100344827939109294114947140) (lf 963862685006020648) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 1130481580922486792) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326259) (lf 1062968269717995608) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 1130538760896692312) (lf 90119)) (node (lf 15772016811) (lf 112163272900684) (lf 1098968476817063972) (lf 15772016811)) (node (lf 129757137707210) (lf 954855486422417448) (lf 129757137707210) (lf 129757137707210)) (node (lf 59930162339885) (lf 738675560167014408) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11342520453) (lf 3211625) (lf 9076689871766028861448) (lf 11342520453)) (node (lf 92487031301390908245950482) (lf 100059182252060) (lf 118759604551748) (lf 92487031301390908245950482)) (node (lf 65426781003799) (lf 9297969756748374245422) (lf 65426781003799) (lf 65426781003799)) (node (lf 62129722695729) (lf 137998239137806) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 98966046916740) (lf 94568939094046) (lf 78070694838286) (lf 98966046916740)) (node (lf 1007679) (lf 1144030862041055260) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 1144013269854961716) (lf 1728667) (lf 1728667)) (node (lf 1144050111280365750) (lf 747687708499165220) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 95119098552453) (lf 1144021519279570988) (lf 8707610882799672016918) (lf 95119098552453)) (node (lf 56630687948871) (lf 131948912164894) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 112156629123148) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 138001998348358) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3227973) (lf 1130538762238869612) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 116553870327875) (lf 8781623046772594769956) (lf 90673421238059478307602444)) (node (lf 62127843434573) (lf 783720898397323308) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057627309) (lf 1044920334828765192) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42333143932939) (lf 3482023) (lf 738667307924226060) (lf 42333143932939)) (node (lf 101716973740197) (lf 783720896249823260) (lf 118753162035268) (lf 101716973740197)) (node (lf 135804116066455) (lf 918829986730311726) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 1130537656418992142) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 131952334995486) (lf 6125057704176870785044) (lf 118209782145171)) (node (lf 2056363) (lf 954855485616750622) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 900819987475267638) (lf 16980353237) (lf 16980353237)) (node (lf 1024123) (lf 1071946881670430756) (lf 1024123) (lf 1024123))) (node (node (lf 88859811084653856798556166) (lf 900827139937992756) (lf 82468741349398) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1144052852273938462) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 9372026965513663807564) (lf 7449927751) (lf 7449927751)) (node (lf 3424537) (lf 10402529348) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 675614714117668872) (lf 11074117765)) (node (lf 61026184060943) (lf 116561319559252) (lf 1044936279760633894) (lf 61026184060943)) (node (lf 14430150867) (lf 9298059827641410191404) (lf 14430150867) (lf 14430150867)) (node (lf 61030076637231) (lf 1130493675819008012) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 43433863536647) (lf 3408255) (lf 76971183210508) (lf 43433863536647)) (node (lf 65424633258023) (lf 1135002771930857500) (lf 1044953867785797712) (lf 65424633258023)) (node (lf 6510288981) (lf 9371900848231422787630) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 137998642053140) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 153937533632520) (lf 918841537642201128) (lf 1044916484390125588) (lf 153937533632520)) (node (lf 1564735) (lf 95663954444318) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 9371900852629469298742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 1130531060959739942) (lf 2089087) (lf 2089087))) (node (node (lf 22542605918217) (lf 1144021519816441908) (lf 828753601907441700) (lf 22542605918217)) (node (lf 57729259970569) (lf 7379508369780556333096) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584161833) (lf 1144052852273938510) (lf 7584161833) (lf 7584161833)) (node (lf 3178789) (lf 972886381565771846) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 972852292208689160) (lf 11208302727)) (node (lf 855780147877691534) (lf 138551552344160) (lf 127555697705008) (lf 855780147877691534)) (node (lf 102762974708232082422267924) (lf 963864884700430380) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1144046262788374702) (lf 1130531059214909452) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10134659219) (lf 116561319460892) (lf 738668408778031118) (lf 10134659219)) (node (lf 135802505322663) (lf 109957605818396) (lf 135802505322663) (lf 135802505322663)) (node (lf 778323) (lf 9371765743541136310324) (lf 778323) (lf 778323)) (node (lf 8523800663) (lf 85222218039318) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551960982613777399830) (lf 878300894926897196) (lf 6125057705276382412822) (lf 10551960982613777399830)) (node (lf 565315) (lf 963870381587218462) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 9371864833728054919240) (lf 1990887) (lf 1990887)) (node (lf 1024097) (lf 16844980272) (lf 1024097) (lf 1024097))) (node (node (lf 128105521160357) (lf 1144021519950659638) (lf 1098968476816900132) (lf 128105521160357)) (node (lf 7181279307) (lf 8855337967672552390696) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 1135039055815114848) (lf 7449976939) (lf 7449976939)) (node (lf 3440943) (lf 138004279394384) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1130534363923857512) (lf 1138821)) (node (lf 24741897609229) (lf 963882476215304259) (lf 8560181053094384680996) (lf 24741897609229)) (node (lf 1062970472097464460) (lf 8855401018067335692328) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824881924623227781164) (lf 85221278351368) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 900812293645844612) (lf 3359083) (lf 1071931485487497224) (lf 900812293645844612)) (node (lf 12282388627) (lf 6442696732) (lf 972886383511928902) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 7822239238048180518958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584161841) (lf 137998239301646) (lf 7584161841) (lf 7584161841))) (node (node (lf 116560313360516) (lf 100066497314846) (lf 972855590743834638) (lf 116560313360516)) (node (lf 1548467) (lf 1144031961552699420) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 9371900851529957670964) (lf 1810525) (lf 1810525)) (node (lf 9372058511608756486326) (lf 101166076878884) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99517413499013) (lf 918829992434565166) (lf 101165136478230) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 1080980466318344222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 7896161338824648720460) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 138003206307928) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1130538762373087342) (lf 1409359877)) (node (lf 103915460010125) (lf 6443089987) (lf 9076843009546522525732) (lf 103915460010125)) (node (lf 62128917192781) (lf 810742496161595436) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127393965) (lf 1071941932593037320) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11610988683) (lf 3449251) (lf 738667310071709708) (lf 11610988683)) (node (lf 103916265447589) (lf 94564442800156) (lf 1044953867785797700) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 8855355985369596788782) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880275) (lf 738675560972320788) (lf 16577880275) (lf 16577880275))) (node (node (lf 117659959222418) (lf 138546787147806) (lf 7305649324896429572116) (lf 117659959222418)) (node (lf 4094074925) (lf 1134999473395925022) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 8855355989767643299894) (lf 6510338135) (lf 6510338135)) (node (lf 2072827) (lf 137999849750566) (lf 2072827) (lf 2072827))) (node (node (lf 96218610196615) (lf 107214463942708) (lf 8560181045397803286550) (lf 96218610196615)) (node (lf 40136939708425) (lf 774711500119310376) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1080980466318344270) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 127553751547972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3342675) (lf 738665108900970504) (lf 1006706695)) (node (lf 91276186993368266130636814) (lf 1144030864524427348) (lf 91264834371622) (lf 91276186993368266130636814)) (node (lf 14430134419) (lf 918828888426643500) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567834670) (lf 137998104920076) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9961593105863866925062) (lf 13086474268) (lf 1062926485121794060) (lf 9961593105863866925062)) (node (lf 11437512784544503578646) (lf 98962489376796) (lf 1071986461069115472) (lf 11437512784544503578646)) (node (lf 794713) (lf 9371909855430677545006) (lf 794713) (lf 794713)) (node (lf 139104664461493) (lf 1062934734143586324) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 221195) (lf 92369916264488) (lf 891813891221798932) (lf 221195)) (node (lf 4228243487) (lf 819754091852234782) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 9371909859828724056118) (lf 827427) (lf 827427)) (node (lf 1148555360443678942) (lf 1130534359494672422) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 57727112241161) (lf 107214598160438) (lf 7969741127546529169444) (lf 57727112241161)) (node (lf 57730333745161) (lf 8855247895680004816936) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404841) (lf 1080980466318442580) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326245) (lf 1062958374113345606) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 891813890416492552) (lf 13355835527)) (node (lf 1071961176664227982) (lf 1135039055815114819) (lf 5369266224) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 1080958476085887020) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946281) (lf 1130534357749841932) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 10939531292) (lf 8560027918612425900046) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 963882476215304220) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 918833285265195060) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975260727) (lf 85222218137622) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 319523) (lf 918841537910636588) (lf 7305649325995941199894) (lf 319523)) (node (lf 1630403) (lf 1144014369366392862) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1135017065582280776) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 138004279394352) (lf 3187075) (lf 3187075))) (node (node (lf 1044936279962468516) (lf 109962102161480) (lf 101166076264484) (lf 1044936279962468516)) (node (lf 1053954476615417994) (lf 7822338313941447966760) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726059) (lf 90170356359204) (lf 15906726059) (lf 15906726059)) (node (lf 3178801) (lf 138004682096720) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1130538761970434152) (lf 1138823)) (node (lf 59926672416805) (lf 1080976068271767587) (lf 9076689887159191650340) (lf 59926672416805)) (node (lf 61028331806735) (lf 1134999473396383784) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 85221278515208) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 80396297311661228071944203) (lf 3309933) (lf 6051171644292049518604) (lf 80396297311661228071944203)) (node (lf 1482805) (lf 783718697226534940) (lf 129754720993360) (lf 1482805)) (node (lf 119311441748167) (lf 9371765740242601426990) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107241) (lf 137998239399950) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080563207) (lf 112163272884254) (lf 8781623034677966864398) (lf 2080563207)) (node (lf 1564851) (lf 1135039055815114780) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 9371909858729212428340) (lf 6510321693) (lf 6510321693)) (node (lf 974953) (lf 891802896575283236) (lf 974953) (lf 974953))) (node (node (lf 8412526040113757855906) (lf 954870335063883822) (lf 1044917583901753366) (lf 8412526040113757855906)) (node (lf 118210990497927) (lf 1080981565829988382) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 963882476886474828) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 138004548485228) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3375437) (lf 639585917098639368) (lf 2483134469)) (node (lf 1062952877763674276) (lf 131954482479182) (lf 91264834207782) (lf 1062952877763674276)) (node (lf 12396716473473078771784) (lf 9297969755648862617644) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9298240007368015970476) (lf 1107970729612066824) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13758734477) (lf 3391869) (lf 9076536751577721241612) (lf 13758734477)) (node (lf 134702591025301) (lf 810743593928343580) (lf 972886377069412422) (lf 134702591025301)) (node (lf 53332287348821) (lf 963865983540903982) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566579) (lf 85222083657748) (lf 8389566579) (lf 8389566579))) (node (node (lf 1543675913) (lf 774711505823563816) (lf 9002749779680795328532) (lf 1543675913)) (node (lf 8389107757) (lf 94563234840606) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 963870381587415094) (lf 6376054863) (lf 6376054863)) (node (lf 2072701) (lf 137999849914406) (lf 2072701) (lf 2072701))) (node (node (lf 127005338427527) (lf 98962489499700) (lf 1062931982679932950) (lf 127005338427527)) (node (lf 57730333745223) (lf 6715398561528040243240) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 1080981565829988430) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 130852286480452) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3490133) (lf 9002749773083725561864) (lf 1543626759)) (node (lf 91277957943850287122137102) (lf 117660831187030) (lf 1071947978161913894) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 963864884029276204) (lf 64327135158293) (lf 64327135158293)) (node (lf 140203907735783) (lf 137998105083916) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95667109314694) (lf 95668450738204) (lf 6051207674188580175886) (lf 95667109314694)) (node (lf 101717107957927) (lf 918834384642424860) (lf 9076870070726705397868) (lf 101717107957927)) (node (lf 14564376788) (lf 9298239972726016966702) (lf 14564376788) (lf 14564376788)) (node (lf 1135041812513980596) (lf 1098963531162615828) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478164980977407000588) (lf 1080971124227833896) (lf 1107986673335975956) (lf 10478164980977407000588)) (node (lf 1564847) (lf 98962489376798) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 9298239977124063477814) (lf 942187) (lf 942187)) (node (lf 9408965512754617893054) (lf 1130538757541249062) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 57727649128457) (lf 100062001127478) (lf 101166076002340) (lf 57727649128457)) (node (lf 128107668906121) (lf 7896026211044618059816) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108474212521) (lf 9372026969911710318676) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309863) (lf 1098987171132375110) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 1107986672530669576) (lf 7305658333200028598407)) (node (lf 62125695688745) (lf 1144046259834699888) (lf 127550328799280) (lf 62125695688745)) (node (lf 1098999269854716114) (lf 9372026947921477763116) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7584211049) (lf 1130538755796418572) (lf 7584211049) (lf 7584211049))) (node (node (lf 46731190509587) (lf 131954482479132) (lf 9076536752677232869390) (lf 46731190509587)) (node (lf 12416622761) (lf 1144026463994478620) (lf 12416622761) (lf 12416622761)) (node (lf 2056413) (lf 8855355988668131672116) (lf 2056413) (lf 2056413)) (node (lf 140204310421719) (lf 1044920335768289302) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1400995) (lf 94564442988588) (lf 8781388851895389683734) (lf 1400995)) (node (lf 46734143692805) (lf 112155421147166) (lf 46734143692805) (lf 46734143692805)) (node (lf 8929278100447367282850) (lf 963880277863219272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 138004682096688) (lf 3293443) (lf 3293443))) (node (node (lf 1400875) (lf 1080973869248479299) (lf 1071957877390688292) (lf 1400875)) (node (lf 44535388872717) (lf 9298077839840896450600) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 698134917183275016) (lf 1941613) (lf 1941613)) (node (lf 3326257) (lf 138005219033168) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1130537662727225452) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 1135019269370642508) (lf 1071946878650286116) (lf 90673421238059478307651620)) (node (lf 100949364644900102929465358) (lf 9372080988917983051816) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 85221278613512) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11476787339) (lf 3285391) (lf 675616913140924428) (lf 11476787339)) (node (lf 11363464594523139899412) (lf 92365419511836) (lf 1108015263054217324) (lf 11363464594523139899412)) (node (lf 122610110881943) (lf 900815589428756526) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175186156) (lf 1062934733740933134) (lf 16175186156) (lf 16175186156))) (node (node (lf 30238650327059) (lf 117660831105054) (lf 675621311187435540) (lf 30238650327059)) (node (lf 1466539) (lf 783718697226534942) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 9298239976024551850036) (lf 8389369933) (lf 8389369933)) (node (lf 958553) (lf 972867689868099620) (lf 958553) (lf 958553))) (node (node (lf 1368103) (lf 1080971124630487086) (lf 1107967979624464406) (lf 1368103)) (node (lf 963880284776317062) (lf 138546787385374) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 1080976068271931468) (lf 7986815079) (lf 7986815079)) (node (lf 3244303) (lf 135252279517302) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3539277) (lf 666607514862911496) (lf 9463472261)) (node (lf 1062952877763625100) (lf 139651063988302) (lf 1107976775717486630) (lf 1062952877763625100)) (node (lf 7718215763) (lf 9297978762848117375020) (lf 7718215763) (lf 7718215763)) (node (lf 62129856929839) (lf 698139315498287116) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 25840603750411) (lf 3506557) (lf 76971183046668) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 954858784151683100) (lf 8560262136579375169606) (lf 9002857885867424759972)) (node (lf 6510288983) (lf 1144009971320078382) (lf 6510288983) (lf 6510288983)) (node (lf 8389566517) (lf 85222083821588) (lf 8389566517) (lf 8389566517))) (node (node (lf 153933104447496) (lf 878301994170105896) (lf 9002758786880050085908) (lf 153933104447496)) (node (lf 2072765) (lf 1144008871808172062) (lf 2072765) (lf 2072765)) (node (lf 8523603999) (lf 1144014369366589494) (lf 8523603999) (lf 8523603999)) (node (lf 1139548161054703804) (lf 137999850012710) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8486322021408760414342) (lf 1135006073083625524) (lf 9002983967960930648086) (lf 8486322021408760414342)) (node (lf 57729796874309) (lf 7895990182247599030312) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 138546787385422) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 135250333057092) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 7969741112153366380552) (lf 4764917767)) (node (lf 131403384971407) (lf 131948912312387) (lf 12348588080) (lf 131403384971407)) (node (lf 64327135043605) (lf 1144008871808450604) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773452463) (lf 137998105182220) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155209) (lf 112163272884252) (lf 8781325797102559870990) (lf 1155209)) (node (lf 135802102669479) (lf 1135007169977434140) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 819754093462863924) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 747682760361295894) (lf 2023543) (lf 2023543))) (node (node (lf 34636696838159) (lf 1144021519011135528) (lf 972858889278717972) (lf 34636696838159)) (node (lf 17114325167) (lf 900819985864507422) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 7822338331533634011208) (lf 1990885) (lf 1990885)) (node (lf 1040497) (lf 16844881968) (lf 1040497) (lf 1040497))) (node (node (lf 101716168335497) (lf 1135007172595253302) (lf 972867685371478052) (lf 101716168335497)) (node (lf 1044953874296258696) (lf 900812289685913640) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8855486620552901755048) (lf 1144031961552781398) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457325) (lf 118757658394704) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4899282953) (lf 3195235) (lf 1044909887320522760) (lf 4899282953)) (node (lf 1369155862660497448) (lf 92361661333532) (lf 1108013059601662000) (lf 1369155862660497448)) (node (lf 1098999269854716052) (lf 810743595673223214) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7584210993) (lf 1130493675953225742) (lf 7584210993) (lf 7584210993))) (node (node (lf 3556941829) (lf 139646432993308) (lf 8781397854696597929998) (lf 3556941829)) (node (lf 499755) (lf 138546787237916) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 963869282075787316) (lf 2056415) (lf 2056415)) (node (lf 140204310323383) (lf 1130534358420930582) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274378863047984037892) (lf 1135001675037114412) (lf 7305658333195195957270) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 1135019264605519902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1144024264971386952) (lf 7047258181) (lf 7047258181)) (node (lf 3482023) (lf 138005219033136) (lf 3482023) (lf 3482023))) (node (node (lf 11745468587) (lf 1135017070347386952) (lf 90165322743844) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 92365419823144) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 698139315229851656) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375413) (lf 1130533263338471512) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548871) (lf 3522869) (lf 1062977065811017832) (lf 548871)) (node (lf 8633859947400709554314) (lf 954875276826345507) (lf 1107975676206022692) (lf 8633859947400709554314)) (node (lf 120960038027404) (lf 8855392010868080934952) (lf 120960038027404) (lf 120960038027404)) (node (lf 68726792233005) (lf 1130493675550572552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004101) (lf 3228009) (lf 972852292208951304) (lf 13490004101)) (node (lf 12282405043) (lf 112155286552604) (lf 127555697705028) (lf 12282405043)) (node (lf 65426780905495) (lf 9371756733043346669614) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584194609) (lf 101165472792590) (lf 7584194609) (lf 7584194609))) (node (node (lf 116558232961156) (lf 95668450738206) (lf 891790796914212878) (lf 116558232961156)) (node (lf 417835) (lf 117654187327516) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 954862083492184116) (lf 2056395) (lf 2056395)) (node (lf 1144050111280234678) (lf 1130494776941264932) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 125905692598437) (lf 878300895061114926) (lf 8781397859094644441110) (lf 125905692598437)) (node (lf 47834057990151) (lf 138546787237918) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 1080976068271784012) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 12349300816) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 1099009161364930670) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 116561319460942) (lf 9002983975657512042532) (lf 95119232770189)) (node (lf 53331750412361) (lf 783720899605282860) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590605) (lf 1130531058946473992) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217805837) (lf 3252619) (lf 828752500785184780) (lf 42334217805837)) (node (lf 101716973740181) (lf 918828887084204060) (lf 127550328799300) (lf 101716973740181)) (node (lf 9076798002144061571270) (lf 7822338317239982850094) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7718199347) (lf 1107970730014720014) (lf 7718199347) (lf 7718199347))) (node (node (lf 118209782145159) (lf 131948912074782) (lf 738671705970737172) (lf 118209782145159)) (node (lf 2056347) (lf 963862685005709342) (lf 2056347) (lf 2056347)) (node (lf 16980353229) (lf 7822338321638029361206) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 1098968479434702884) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120682653817520134) (lf 918833285130903604) (lf 972859988790247446) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 6420241649148895789096) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 9372081008709192351820) (lf 7449927719) (lf 7449927719)) (node (lf 3473689) (lf 16844980292) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11074183301) (lf 3178833) (lf 7305586267904576503816) (lf 11074183301)) (node (lf 25841409253391) (lf 1080980466318344259) (lf 1062950678270148646) (lf 25841409253391)) (node (lf 16309199059) (lf 918828887218683948) (lf 16309199059) (lf 16309199059)) (node (lf 69826438291535) (lf 747682759690207244) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43433863667727) (lf 3441023) (lf 891789697402585100) (lf 43433863667727)) (node (lf 65424633159703) (lf 1144009971319816220) (lf 1098997064119550032) (lf 65424633159703)) (node (lf 5973385289) (lf 963865984212058158) (lf 5973385289) (lf 5973385289)) (node (lf 139104664576181) (lf 972862741596012564) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269787) (lf 107213658636328) (lf 1062930883168043028) (lf 1269787)) (node (lf 4228309039) (lf 1080959575597105182) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 963870382258569270) (lf 843877) (lf 843877)) (node (lf 8523800687) (lf 1062940781927301158) (lf 8523800687) (lf 8523800687))) (node (node (lf 57727112241189) (lf 900819991971561526) (lf 747687702660694052) (lf 57727112241189)) (node (lf 57730333810761) (lf 7527082322370501181480) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047028777) (lf 963886874932985940) (lf 7047028777) (lf 7047028777)) (node (lf 3195173) (lf 1130522267014070342) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3473755) (lf 1044909887320358920) (lf 13355786375)) (node (lf 1071961176664260774) (lf 139648916504672) (lf 129754720993328) (lf 1071961176664260774)) (node (lf 102762974726246480931749908) (lf 8855401020266358947884) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144046262788341934) (lf 1062934733606715404) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013707411) (lf 117653516083228) (lf 7305649321597894688782) (lf 12013707411)) (node (lf 135801968320663) (lf 1135017065582231580) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 7527172400960118521908) (lf 778315) (lf 778315)) (node (lf 8523800631) (lf 137998776172566) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960982613777399822) (lf 900827139401121836) (lf 738672805482364950) (lf 10551960982613777399822)) (node (lf 581699) (lf 100062001020958) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 963880277192065096) (lf 1892547) (lf 1892547)) (node (lf 8389533793) (lf 118757658394672) (lf 8389533793) (lf 8389533793))) (node (node (lf 128104447385737) (lf 918844280247222307) (lf 1107975676205858852) (lf 128104447385737)) (node (lf 15772262603) (lf 9298059825442386935848) (lf 15772262603) (lf 15772262603)) (node (lf 109412288176133265261412394) (lf 1144046255204073568) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457327) (lf 129752774836304) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1099005862830047336) (lf 1204357)) (node (lf 59926403964941) (lf 963882483530252364) (lf 8707755005684329529380) (lf 59926403964941)) (node (lf 129757137707148) (lf 9298122875837170237480) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104396091627) (lf 137997836484616) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1138699) (lf 3178861) (lf 8560262102494514708488) (lf 1138699)) (node (lf 16308953267) (lf 131948911771676) (lf 1044943977549987910) (lf 16308953267)) (node (lf 103367511405016791359471638) (lf 7896026214343152943150) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129454063665) (lf 891797947900542990) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 107214597963806) (lf 1044913185855504398) (lf 1237015)) (node (lf 1548459) (lf 131948912312348) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 963869282746941492) (lf 6510321749) (lf 6510321749)) (node (lf 974965) (lf 138001058660388) (lf 974965) (lf 974965))) (node (node (lf 125906229502117) (lf 918841538044854318) (lf 891795194289455126) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 1135023662652096542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 954875277631717452) (lf 15638241445) (lf 15638241445)) (node (lf 3457291) (lf 127555698122856) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 1130538762775740532) (lf 2483101701)) (node (lf 130304812884133) (lf 13087014990) (lf 9076861023945032040484) (lf 130304812884133)) (node (lf 62128917192777) (lf 7822230229749414133804) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 1130534357481406472) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758472331) (lf 3187075) (lf 7969732107153134878732) (lf 13758472331)) (node (lf 103916265447573) (lf 1080958476085461020) (lf 1062968266563715140) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 9298077843139431333934) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880243) (lf 738671711003901972) (lf 16577880243) (lf 16577880243))) (node (node (lf 963870385950048390) (lf 138551552344094) (lf 738671708118220820) (lf 963870385950048390)) (node (lf 4094074909) (lf 1144006672784883742) (lf 4094074909) (lf 4094074909)) (node (lf 6510338127) (lf 9298077847537477845046) (lf 6510338127) (lf 6510338127)) (node (lf 2089211) (lf 101166211096614) (lf 2089211) (lf 2089211))) (node (node (lf 127005338443943) (lf 954870335466537012) (lf 8707754997987748134934) (lf 127005338443943)) (node (lf 48933703852103) (lf 7822194198753371848744) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 1135023662652096590) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 138004279394372) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 828752500516749320) (lf 1543577607)) (node (lf 91277957943850287122169894) (lf 1144030862041055299) (lf 891803991053746214) (lf 91277957943850287122169894)) (node (lf 16309182611) (lf 8855355984270085161004) (lf 16309182611) (lf 16309182611)) (node (lf 110620845065368920025317422) (lf 101165472776204) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9961593105864873598982) (lf 107213658325020) (lf 9076861010750892507148) (lf 9961593105864873598982)) (node (lf 11437512780695877238806) (lf 1080962874132037660) (lf 1108015258624950352) (lf 11437512780695877238806)) (node (lf 729161) (lf 1080959575597514798) (lf 729161) (lf 729161)) (node (lf 139104664330421) (lf 1130533258775068692) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269907) (lf 107213658783784) (lf 1062950677062189076) (lf 1269907)) (node (lf 8523341871) (lf 918833285130780702) (lf 8523341871) (lf 8523341871)) (node (lf 876647) (lf 1080963973644025910) (lf 876647) (lf 876647)) (node (lf 1148555360443678910) (lf 1098969578946330662) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 26940786647049) (lf 963877534855512118) (lf 8560036937906308562980) (lf 26940786647049)) (node (lf 128107668906183) (lf 9297969753449839362088) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608430249) (lf 1135023662652194900) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162407) (lf 1130533262130511942) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 101164197216264) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 1135039060579942512) (lf 108857020432432) (lf 8781505959233624260750)) (node (lf 134705007239381) (lf 1135001672419639340) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584211053) (lf 1098963530625744908) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220629) (lf 6442999836) (lf 8707601871202370748430) (lf 1220629)) (node (lf 9076653868811560468630) (lf 112156629106716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 7822338320538517733428) (lf 1827037) (lf 1827037)) (node (lf 65428660084791) (lf 972859988789911574) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 417827) (lf 107213927071788) (lf 738672807629848598) (lf 417827)) (node (lf 1663171) (lf 963880277192015902) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1144024264971239496) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 129752774836272) (lf 3195139) (lf 3195139))) (node (node (lf 1044928033423917192) (lf 109964249645128) (lf 972878685588357156) (lf 1044928033423917192)) (node (lf 1679437) (lf 7896125290236420390952) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 10402881584) (lf 16040943819) (lf 16040943819)) (node (lf 3211569) (lf 134150821412944) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1071986464089030764) (lf 1204359)) (node (lf 59926672416781) (lf 1080976068271767619) (lf 972867685371740196) (lf 59926672416781)) (node (lf 61028197523471) (lf 1144006672785342504) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639725) (lf 137997836648456) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9597722763) (lf 3342701) (lf 6051198665889813790732) (lf 9597722763)) (node (lf 29140480991253) (lf 900812289282998300) (lf 1098997068683182168) (lf 29140480991253)) (node (lf 135804250415315) (lf 7527172397661583638574) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507124990184) (lf 972862741193359374) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3691241495) (lf 5235040286) (lf 9076861011850404134926) (lf 3691241495)) (node (lf 1564843) (lf 1144046255204073500) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1080962874132398132) (lf 6241820749) (lf 6241820749)) (node (lf 974937) (lf 1130512369127571492) (lf 974937) (lf 974937))) (node (node (lf 8412490009117514285188) (lf 95663954616366) (lf 1062931982679670806) (lf 8412490009117514285188)) (node (lf 127007083520135) (lf 1135024762163740702) (lf 127007083520135) (lf 127007083520135)) (node (lf 1099008067021611172) (lf 8855401037858544992332) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3244301) (lf 130854233006190) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 639585919246123016) (lf 4630618117)) (node (lf 1062944631225090188) (lf 138546787237955) (lf 972868784883105830) (lf 1062944631225090188)) (node (lf 12396716473473078755400) (lf 9371756731943835041836) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298226494919463764140) (lf 1130538755527983112) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835717) (lf 3416479) (lf 828753600296828940) (lf 112711552835717)) (node (lf 103915996881045) (lf 819750793317302300) (lf 1044943972181082182) (lf 103915996881045)) (node (lf 5973401685) (lf 95663954706478) (lf 5973401685) (lf 5973401685)) (node (lf 7852679221) (lf 81372115238932) (lf 7852679221) (lf 7852679221))) (node (node (lf 5972877333) (lf 878296496611885096) (lf 9076536755975767752724) (lf 5972877333)) (node (lf 8389107741) (lf 94564442800158) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 100062001217590) (lf 6376054815) (lf 6376054815)) (node (lf 8389566573) (lf 891803996086911014) (lf 8389566573) (lf 8389566573))) (node (node (lf 6715398561535624495238) (lf 107214464090164) (lf 8560262110191096102934) (lf 6715398561535624495238)) (node (lf 48933166964745) (lf 7379481348182792060968) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 1135024762163740750) (lf 16577847527) (lf 16577847527)) (node (lf 3522845) (lf 138004682096708) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 747672308155727880) (lf 2617368583)) (node (lf 91277957943849737030778894) (lf 1080981565829988419) (lf 8560262118987189125158) (lf 91277957943849737030778894)) (node (lf 64327403610181) (lf 94564443078700) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192058031) (lf 891797947766325260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9597722761) (lf 107214061027356) (lf 6124994650483552600078) (lf 9597722761)) (node (lf 135802102669491) (lf 100060793061404) (lf 9076897092324469669996) (lf 135802102669491)) (node (lf 119311374647496) (lf 9372026949020989390894) (lf 119311374647496) (lf 119311374647496)) (node (lf 1135041812513849524) (lf 1130537656821645332) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10478164998020038606868) (lf 1134999476013858856) (lf 891794094777991188) (lf 10478164998020038606868)) (node (lf 2089151) (lf 1080962874132037662) (lf 2089151) (lf 2089151)) (node (lf 106994141370981130044981282) (lf 9372026953419035902006) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1040509) (lf 12349300784) (lf 1040509) (lf 1040509))) (node (node (lf 101716168335525) (lf 107214598307894) (lf 90164517273636) (lf 101716168335525)) (node (lf 127557845983430) (lf 819747497601056808) (lf 127557845983430) (lf 127557845983430)) (node (lf 132506789159081) (lf 9372081013107238862932) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326247) (lf 1130537660177088582) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3514795) (lf 891787497708224520) (lf 1122313)) (node (lf 62125695672361) (lf 1144052854756982908) (lf 129749620490288) (lf 62125695672361)) (node (lf 990910679573217428) (lf 9372080991117006307372) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856913489) (lf 698139315632504846) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946329093) (lf 138549404860444) (lf 747675606690611214) (lf 1946329093)) (node (lf 101717040857256) (lf 117653516173340) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810587) (lf 9298077846437966217268) (lf 1810587) (lf 1810587)) (node (lf 140204310421687) (lf 1130531059885998102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1466531) (lf 107213927219244) (lf 9076536757075279380502) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 963882476215304222) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 9298122893429356281928) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 134150821412912) (lf 3326211) (lf 3326211))) (node (node (lf 3154485291) (lf 1080973874818842696) (lf 1098979475154960420) (lf 3154485291)) (node (lf 59928820162573) (lf 9371864816135868874792) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930667) (lf 1130480481410842632) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277107) (lf 1044953871208480856) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1108015258624950299) (lf 1335435)) (node (lf 90673421184014633310388236) (lf 1144026466477916236) (lf 1098968476817162276) (lf 90673421184014633310388236)) (node (lf 100949364644899552838074382) (lf 6641611587432091074604) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823917) (lf 137997836746760) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7453250302387237781643) (lf 3309935) (lf 828744804203675660) (lf 7453250302387237781643)) (node (lf 11363716799950764785700) (lf 1080956277062172700) (lf 108857020432452) (lf 11363716799950764785700)) (node (lf 135804250415303) (lf 8855337970971087274030) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175186152) (lf 1130533258372415502) (lf 16175186152) (lf 16175186152))) (node (node (lf 47830836371475) (lf 6442737694) (lf 828744804740546580) (lf 47830836371475)) (node (lf 1466523) (lf 900812289282998302) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 9372026952319524274228) (lf 6241755165) (lf 6241755165)) (node (lf 7852597337) (lf 1044925283906158628) (lf 7852597337) (lf 7852597337))) (node (node (lf 30239724216359) (lf 1135002771931029550) (lf 972878684648833046) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 139646433230878) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 1135019264605683788) (lf 7047274567) (lf 7047274567)) (node (lf 3326223) (lf 138005219573878) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 666607516205088776) (lf 10000343173)) (node (lf 1433647) (lf 963886874261880899) (lf 101166210383910) (lf 1433647)) (node (lf 7718232147) (lf 9371765739143089799212) (lf 7718232147) (lf 7718232147)) (node (lf 69826572574799) (lf 1130484879725854732) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43432789794827) (lf 3539325) (lf 101164465651724) (lf 43432789794827)) (node (lf 9002857885867424759956) (lf 963865983540641820) (lf 8707836089169320017990) (lf 9002857885867424759956)) (node (lf 5973401673) (lf 954858784957300782) (lf 5973401673) (lf 5973401673)) (node (lf 7852564533) (lf 137998641954836) (lf 7852564533) (lf 7852564533))) (node (node (lf 153937533648916) (lf 900812289282998307) (lf 101165002260500) (lf 153937533648916)) (node (lf 12685058221) (lf 918829986595848222) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 954863183003811894) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054572732) (lf 972868789379727398) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8486322024707295297670) (lf 1135014320561684532) (lf 9076770944255903072278) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 783718700582027304) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 139646433230926) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 138005219033156) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 9002758780282980319240) (lf 4765048839)) (node (lf 131404458746023) (lf 131954482479200) (lf 108863999754288) (lf 131404458746023)) (node (lf 102762974726248130400632900) (lf 954857685445673004) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788374758) (lf 972862741059141644) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9530605704) (lf 5235040284) (lf 6125057700878335901710) (lf 9530605704)) (node (lf 135802102669463) (lf 1144014369366392860) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 819754094670823476) (lf 761939) (lf 761939)) (node (lf 8523800691) (lf 85222217875478) (lf 8523800691) (lf 8523800691))) (node (node (lf 52228882882575) (lf 783720904101576748) (lf 9002983966861419020308) (lf 52228882882575)) (node (lf 1564857) (lf 918834384642424862) (lf 1564857) (lf 1564857)) (node (lf 1876163) (lf 918844281589432392) (lf 1876163) (lf 1876163)) (node (lf 1040481) (lf 108862053597232) (lf 1040481) (lf 1040481))) (node (node (lf 128105521160359) (lf 1135007169977540662) (lf 1044925280483147812) (lf 128105521160359)) (node (lf 1044953874296258696) (lf 7822320299542938452008) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1049465172316979368) (lf 9298239994716249522262) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3506477) (lf 118755510911056) (lf 3506477) (lf 3506477)))) (node (node (node (lf 9740205152082650513412) (lf 3309923) (lf 891787498379329544) (lf 9740205152082650513412)) (node (lf 1369155862660481064) (lf 94560953024540) (lf 1108015258624950320) (lf 1369155862660481064)) (node (lf 1761367) (lf 7896017207143898185774) (lf 1761367) (lf 1761367)) (node (lf 62129856716849) (lf 747682759824424974) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704687637) (lf 139651063988252) (lf 101164599607310) (lf 5704687637)) (node (lf 1007677) (lf 139646433083420) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 98962489589812) (lf 1826971) (lf 1826971)) (node (lf 140204310192311) (lf 1098963531296833558) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 88255274414891845003001860) (lf 1135014320024813612) (lf 747680006884605974) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 1144026463994478622) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 9298239987019668127816) (lf 7047258149) (lf 7047258149)) (node (lf 3514795) (lf 12349300804) (lf 3514795) (lf 3514795))) (node (node (lf 11611234443) (lf 1144024267454660680) (lf 972867685371641892) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 1080956277062484008) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 1130484879457419272) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391797) (lf 1071975468972752984) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p41907 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22bc43e8833271648842d894190ad61a8c2ab8645243a50c634a8662a83b014ca08d4110f9d504e029836702e616d49ae81df22de06f416e922128264f9a9ddd21924365074a1392172862472c02891ed281e1e1c4588823286647f41b2803106fa0dec2578459285211441fc921f225e488485682b5058e010c9dd916ea86b090c8ed542986ca50a2a19c05102da1e1c3c588b110da208c3ea81a70aa216ac91091fd285300c41be84af08b250a490f82b5225d50c6a1392170b6605cc8f681df037a0b74a17c717244150b63d787baa857081419453a1a742208aa14c03106fa12bc228921f0b1a1c2aa13c5b306da0f3c1cf541da43248241b38053281a01fc3c6878b103a21b441987d5283a0b0ca1091cb23da0b7416d922127ce45baa10c16d0b5a069aa0ec053281a01fc3c5886d0faa1e3440e88330f0e22c43b78367283a45bca1091cb02da16b40d3838f034a476c090823f04820024874808f01a950768f6941d239650962da935ca84711441be91fca84316d40b981bd03be47b2a0fd35d23d950762d683670f1a2074419838f08fe04b2a0bd35d282d506e12081a4a8330d9c0b685ad034e0e3c161847f0e11505e09c916ea82b08fc06a5413905650464578785281f01fca06c03123f9502e41893fb034950261b385a909020e3aa03c71b243d50162db94038e364d0c90f5401a63220b29ffc81d10654ff6005801708e60ad408553fb90da1f529fcc7152441126624e84990a154fde9c38882a7eb105c90e53f384860692257c3650b0a115c1be44ad895a13e425753f180e64cc29f7c44509554fb622c837ca7d70b1c9e753e9805e00ac85653e78b52121c1c753e590da1e2a9f1c06301194f862de806707414f7e2c685dea7bb01540488008a79f05b49e753db82da09040d280c927b31f4c9ebc8a70f394f5625083a0a7a7003c0058128a7a3002c09553cf8b42016c0d3439b86da0e6a9e6c06d073d4c5e0399316a797127c1cd413189ea13bc1ad8750825b04c400b812c8db705c402281928daf039408246398db6157436b46358c72156c31a48bb91761f7645287dca7931aa436a53c785ae0ca29e2c35905d14f0e2b98026a783039409553bf903a222a9dec59f0b42493a0bec16b006a08640be53bb81ca042a385c6a90db11c1e38385650e154ee693b92790cda49d20dfc1730b7e06fa9dbc355264d2036456880ca76b111c35853b382ea07fc013539780a64e5a9d8c23f0cc54ebe00c8574a75b16b49d5c36707194ea61b3805f071d4e9e0b985bb0ae94e963338784a7270ecc9c953a383ba16ec03281ba8f8f01fc3e393a191621e1a3f8c8a70fe14e7e2e481a5273b199c441539b915e1fb29c9d38b272601fa9ccd387108d4e5e1b3838d272b01fc4159393915e1e129c8c7111fe94e3e1e583b11c354e360fe826490a722b442946ad8aea1cc4356850aa7170d9c0b687cf1056069c374838e915716bc2ed477b8ef622aa9c4c36506f50e261b38388a70f22bc415538589ee1424203538382d605f29c0c2650cc54dfe25884d6a6fb16bc2ec537b86ca15f41de837aa6f31b3c39f537781ca041a9bac523080d4dce397853f0dfe1d429b8c74f05ba09b29b7c14b0692045c0b2536d82960d340638166a6d71b2c36285748ea71cbc1ab8752a6d312349b3d3110f791d062938740a6cb1cb439f87410d5216442ba41098212003c086536382e201042ca82b303c606623b8c0090ee21dba9b0c5ef07d90e8e03883a28f4b22b43d243a386da12942de83a2a6bf0d743aa535d82e60b6c0ef81bca6b715fc0be535986b61d3a9abc49f07414d561478328a6a7148c205535189420e8a9a7c0e5025d1d563978754a69b1114285534b83fa08ca44cc8af11314d267518ea10a154d1e4368826a68b22c43e353438d521c22989c5b326811f3607383288ef31de43e6409f82a2027a3dcd3130f710e761b6839ca6830db41cf533f8b721704133533186da4cc299ec5330a76315a99dc76518ed4ce61aa8362a6534ca43dc441b88364cde3be87bea66b1cbc3a953338bd2197a998c5c1073d4cbe2df81bca65b05cc0df532b81ca04a2994c8c310dd4c9e0fe826aa64b148c23b532386da0e8a990c36d0b820e8a98fc1730b8206fa98ec8250f2f229c3cb483f918620fa449c8a71125201e35486d28f031e04403531b8e5a1d0298cc8b110454c5e2e081bc800f001c00085810c160dec44988a710494c56437885991862162421c7af10e11df63be88428fb722dc3ed5313918622ca988c77b10b94c3e413886d0f954c36293840ca6170cec97c5309900222b43d8474f8e5e1d3a983c82311622212982c5c502f6477a981c5e90c61178e0fe82668bc317842ac85e2a60315642ad865ea5ff1dfc45e52fd8b6e1c12451c77d11454bee0ba817706514be60fe8238a5ef0c3c13347af916e1eba97ac183067e08ca3ffc8b70ffd4bce1b783710a154bc625b843b08c54bbe15292e8a5db01c41cf52eb850e4ba60fe833f06514b9e0a4852102ad1e0e3c1885909194b96129830705994b8e14182cc90f71f14333c8af0f9d199633285630ccd1fae3c087ea8edb1db443d85568fcf22943f347e191861f8245ac8b711694b8646187b8a5bf23243e0c8770f81230646188c0a5bb0cfc11a477f8efe1ed296dc3e708094b662f983230a15) (ReplayFast.packedGroup 6 0x209e0d49357072111f6904847d23d91e6645787988edf229c44d447d86ce0a9c1d2921923b6517c0f4940f011a44bc014803d23fa42b441385990b6a16bc2d891cb243a4884121876f08fa45ba43ec2170b020fe4a1a447d81b64f4c87482c3082e11f23b7c16d06ce017407182c703521f44458876f27ba511a413c2a7074a48642f0866b0bbe4f7c2bb858b243e486c10b83f910fa209c436889528c31cdc306545fa7164142a2dc7cf04f1515611f8278a87f05b4a1081a5058608fc094801d01a94e6e0b6939aa81f00fc046487da3fa15dc43e803906fd4e2e9c582a69027230c4098308a7170eb48fe42e5874a0232153d21905ca0a9c03690e900ce4144038916f00e6472c025801b287e476c1e785b30392503c3c5886d0faa506c2d593cb24410a9e1729219241247b415380652396018487491db0482012c031916f0b5a05b40f483672716485c241838f105a20c4458886d10461f540d482c305ee47f409b912f056a487c257803728830374856538b80ca472c03090e923b60904025806322de16b40b681e90016005c78d83d501ba42b4a08912f27fa487c9c5945503520b0c16382f724420abc2d881070bbe47f423893790b16486c11e840f042e0fe4628c73718a15046071803328b50a9e90c82e524120a9c8e585ad20a251048ed806921d2012c0e49411283705b40e4941aa88341448b7940d054e48248e5804b2882517603f85ad06ce1e343c5881d10da20cc3ea838f02365082a2bc6a90e0521f62c6887d23f90a9e828806f22de0a9ca1f5417882e5144a2c42a780d643a4037916f23da077c2da9209009600640058017281a04d489793fd28ae0d9c78d8f1905ee06e415382af06aa0ca412d921d28b220b44588823282e041aa11c58b0bd21a543195417a82e508aa2cc5a5082e4eaa379c56b0cc50b96172905124321bcc9ffc36d0b660f4c1cf53f582e64c5a23ec16d01ba036c85690e90122090402b81a927b2033223cc47909e211f23cec33b04651bce90482e520a248648f6879d22de50948e586f307aa485c8fe80dd215a00dc9ff46f38f3a45bca1291cb03d20234014803d215a1bcc9ff92168de750948e581e9011a47f401481e90b5a017c0b693d301b60b0c8ed90e9048206a43eb86f3103a15dc41985df275a16bc9fa479d83d20d9c02e945907aa485c8fe848301ba42b401b80db23b643a4048879d239616b4a2d8241071e0444a2e882e8f3b01741b38f1b1e3205cc2da81bd03760b7416c82d5047e48849f3882f114e1e740668417243a096c1b08328a7ff16b402f816d06ce036c8ed90e901220904a2f8129025a038423f8009071e4ffc3bb545f8b5a05b416182df035248843eb93ff28115176453879d019151660f4945923960374856808d005200fc89780e301b6476c874945b8b5a017c0b68367012209049ee87770eea1dbc40e886d116220cc3ea879b071e06a409180c8a8b305cc2da81bd27be515e16e921f0e1e4882a2ac5ad00be0d9c3e887d7116220744118833071e11fc26b9423006e47f2a29d3ab28a30334a27d3d7105d51362d885daa8970c7413254498bb615d4102865304d5511e06d90e8a737069413e87cfa7361f3aa0bc473282d510e25182df025950ee15a84730db150e615782a7065150d62f2860aa83f1c3c90f53d58b660db49ea541d88e2136a9eac3cf27a94fee2b38569004d4d761b382c727ce50849abd3fb106121f622e921e8de70d9c3e887d711622074411883306fa0e3c228887c8aab0db42d883cf26ad0b9690c86f305ca510c17281c10aee16d42ef91ed26ba45bc8fe85812436155490483cf287d152e029940885cb0b942a59427283d22a6355832885cb151c454854b0a9a0b948e5805128390b96a1d854a85c70b8c17283288a9715342a3920900a6152c2da85af23964874a06807f0f1621b43ea94350349152e90494390a95507ea1792168a97014c454940d00fe152c8e5944723b5152e91080530a96503403f878d103a20cc9f3941f22dd50e6a1c9208a88f15342a3878b10da1f540d2823f04864874a22c695282550e6029940d00fe1e343c5881d10da20cc3ea9439239650643549417a43e4e2e2c291fc9153486c2c091fc90fb11fc26b46f3a4324e2ca0b858b0382511491086f30b66177c1e78717242d1bcea0b92090aaa16d4a21464d916221f42ab4555a88a48842d4805306ce162c0e085db0cd61a5490e91db0e8e07248f691cb26ba05cc0de81bb22de0b0c11f93e7090e20c4436889f115219342aa86f2a88b07042d891db039247b48e582dd285305cc0de5417a88650a4a2292170b66505c8f65445a84e50a6904921b038247b4a149443a39651060e491daa853014c1b381730b6a4d740de81bb22de0b7416c922127ce20b44588823285150fe09c9216a8530d9ca068135225e508c8fe8f1b1e320dec1f783f9215a010c086810725d6007405c538ba4324e2ca139217285250baa0ed40f0f1621b43ea81a5283a08fc2d991db0486504c90e5429a84e485ca1d91cb00a2503c3c388b1104647b4a1491fca87b090c327543b8b6650e60b991ed03be50de16e81bca8670d94018837ca83b1a54a1a921ca82717a433153bb8d2a16bc331538ba4324eec90491ed2826472ca0685ad02da014ca0e81a5047e0d9c03f93970f0e1e343c288b1103a)) (q (ReplayFast.packedGroup 6 0x21ac276481990ce13b240bc86109d9205643184ec88872134221430990360c223fdc81706111fe640c83088fef205418442858ff20a123c8c7fb05091e3e3fb8284812b1e4404a47738f1e0252004c77300111dae3b580088eeb1dd400447778eee00229b9c56b0c614db62d6805f08264eaa9b0c5b907354d4602c9458a65f017ca10454b876e152a98fc36d279948860b993a2a43f1cc49da417d8b0605f290bc05f275948261b793608e831cb43a051fd8a764db2076c14f01d91ac639886b0840f05d4103474d8e5e1d323a8c72f0ea106ee0b981ba837305cc0dc43ed86de0fb20cdc171033506660b88198832b05c40ca419782e2065a0dbc173036d17ce39985f28e7f1cb439f473d8e5a1cf239dc72d0e750e861b683a0852705dc149419382e2064a3a1c72d0e8547b6037932ea3b701bca1251cb86b64dca3ebc073263d0df602c805f21bd0a9e18e831705d508f611e920906fa01643eb423d81d208f415350e98f3220823ebd3e921d108f611e87d7242d45be2a4864e847b08f415387190e3e47b4910921f094a16f4306c2df268508f630691ec846f08dc187823c8c1b03a430680652396485c8b791db06f945be07491cb242e1834032916f00ba48248edc5c107a24d028e5c60d01d24fcca17460da2de472c8ed860d242d21a6276830927fa21a28edc0e900b60df415387d78fae4fe2828c0910199217601c93508f17072c3c548238b724d023ebc3d106da127c9f0437d854e48248fe82a727ee476c153837d27f112762f4862e86fb21748f6837d054e48242cf80e927e6128c16f91cb03961e2c828438da8024eaa1bed1db24120a9c8fe916f054e0df48e5882324120a9c0e5859f06ce127440e87d72842046c1c652eb86b24baa3dac7b506124ff643b881a837b07740328173274616ec12d825f0379042e14a810aa7ef1c8490b51fd875647f29f9c06503ba3c629cfc81d0fad06f60de888b85aa0ca242ec2a7104715f48fe449d854e167c445849c8f1705b41218679273d116e9ce85c8871b0e3c418886d11121a342e4437d81d247b40ee80651e321e2a1bdc03906ce1f443eb88b1103a208c419837b06fa0e3c1c6845b08a614d41f184ed10ba1232997c17305ce4cba9f6d3f70b914fa606d80e8893b12742e453cb87c24d02157c17305ba16fc0dc410d855e043278cc1731e3148762de93caa0a3414490e53dd80e64d02428c8b710a14d461b2857d27d94c5e2df82dd268503a607491daa5db0d941be41a782da069a90cc341065144be0b694590496502a828d405054d03a6074860d8e420a9a26bc17325d912660b693f281d3414407482a7078a47f2074c4d7242e486482892170932135c306912f23da04d48b7878b00e216f416f836105ee04bc9a180e905812196276885d90ba22b4432460d89ae485c3069219893e1e2a306d21723da135c828860d22de01c4072812f05be1e2e90c92208c1b0a9c027938b239618342b285590b7a50ec9108711243d183615381d5281a01fc15385a10f1621b43ea8f1b0c194bb616d9316a4371684a0d4f1b80da4c8a415c57d0b3619e42e444d789ae485a306d41b21d1135e828920900a60a9c1dc859f06ce12640ea860d239647b426b847f071e20c4415886d115e1f543c2942105860bdc78d916f09464884388921f056a4ff48974f1b854e04d489782b5280d135e8f682a709ae45bca2193f889af414415385c307b604d426b912e8c1b48248288053054e0ee42cf8367093207540b991ed0c1a11fc1c7883110da1fcc976916f00de0b6c0de81b70b7608fc90e867904f93c662df94368c1b18348f6449d8d1a0a9a24cc2a70b8607bc9ee916f00de12641b685c126a1126615385c327ba45bc0f7905124120f6c02982a70772167c1b3806f02e6136423f838f105622bc3c29403225e039424e80531e363c64a0e849925e6486c01493e90136009aa01c053054e0ee40ea93fd805a01fa9eec2a70b8607bc976938b093e4fe29eac889277f21b43c5807ea71701cc99052eda0a204d4897804f054e170c1ed92ec8c1b0a9c9fc860d054d4bb626b940d054e48242cf8367077211fc1c7882b115e1e140ea807ea4370a9c2cf83670772075426b847f272a0e3a26bc2a709ae11cca0352198e2a0a9a306c5bf05ba500a23ec78d277e17221cfd3bf0f190a9e90c847d0b660db415383a50c1a0e7c82848a18f1609e443687f291371f5c2ab881d1101224603893d488db11b428548278b661e7e1b688268c1b486423e85b306da0a9c1d2860d242e04e4976916e8c1b1e7c910847d23da1834038916f026a44bc9fe941e873f019c1cf4827874a0e7a3cfc2a7243247f41e1921708fa16cc1b683a52795183623e82a7074a4c4c90c447d88fa012c904836724324e2c828806300ca01848b791cb21d205b42d6860d0b5e16c490e92210496105c24382c7104d18368ed938b20a247b490c82a7241207a48fe83a50bbe162c90d93df243e15742bb85e10cd611f403090e900ca472c031916f00963c6c120879f243a1cdc30682c305ee0ce439e8891058e4882448c2c30e0a196408b8b488c1b09042d6816d03521f4445888912882085c1fc860c8f3f09042d6816d06ce105c9ee889b1142229c40e882f0fa61e7c1c881a90246033a9eec4170bca19cc327538ba7164822856c8b11121) (q (ReplayFast.packedGroup 6 0x21fe8ef859f01ba4eac852882d2632475c257c0372725047e03288a5023e023401e943a823f07748b440cb8aa2068c11e887f2842032c86a90df21ce047c06e9095095e50142d6805b09060e3c417884b0bc219ac2668436895f0fd4872411f83d2438a065c551034612bc08f916523860374851809100b208f420983670195047e257823d0826068c2a8936d105a20cc9cf917301ba502c6b385ad02da01641b3811f024606a412080bd214a1dc401b91d6a6bb16149765173a6da20bc9eb80590826459c12080cd0122348e06e909a895f08f40d1855110fe348ca10916d2392476402a816d048245cca1285af09b2037490590ab01224f7c90991fb06ca00dc25788210f321dac08880c8a2e721fca1091c923b209040d1916d00aa08f42a884d901ba482c855809126b603343cc88470a8610c2691c1c103d2348c1b3841300b245a48b991c301ba428c04880cba38e4fdc01b8691019610cc0888119109227c43b8517380b24d748ea4d2383d250848f54b6f96ba2dbc08b8d2296bb046c08c8b5c90ff21fc86f81a321aa1544876823d073a439c02d80dd212a5014241945921c921fe2a881a3047a0e749b8917301ba4de4209920d2392476485594070b4202445f0811910fd4de68b9805517ba501c9bc91cf2386167c34793ab105e212c9fb8432a6f30154a38936d281620cc08b8119273e06a412091df214a51648eb5371873a15440d1823d03824dc4209937924194dc68b9805503820374a3c9371275a473c8519459238d4eb69d6811728154dc62419370a8f348348e491d921561684048946ea2e745b42099172a8ef2f8408c8b1ea8eb09040d25473a4261c3c90a455189b21542a38c5a10b5a4832a37c241118515462a8823ca8db16bc2ef546b8b62177a8b9d16500ae45b48b9916703964d72a34ccb50246322aa2bc5b128ad519e35e91f6a8cb47c48e281cb23a9518e22e8d5ca8bf151c9c45459806e167c9c99401071d511e2808406a88300dc9c9859f071950ee84d917322da45ac2cf841300b200dc1c69392915f212c4124551915e019c44e855123fe0ef491154378f8613b2a17c68f17c9509620a841324210e76033839ca843019c44e4f179e2a3c5c285541fa3b6438aa0ec3f52711032e02c84132146471c9fb80910196506e3cd93d7263220bca0cd3890a8e4eaa0d1c1a3001e018c095540d904a212c219868f21c1502e02c936d105e4f5c06580cf012209048525407a41a47240e591d8a7ef428c1fa91c6a7b74c1c9f3539da73a4f9a96cd1e907ea429a2a8c3c7077648020d1c063047a0e740d1808d038207840f491d5238a438c8f585ad00ae090420992d88347018c0468063073a08f42a880dd0346077487191eb0826359c26084d923dd068e0e081a327b6104c9fb940589b243aa9fbc54327c313046ba53dba41a439c8e491d9115a168402b824127354f669f3857d0072221498c92eca6f347248ec88ad0b424fe4333888327ce47ea2a8c1c100c60e7411e93db27c2077406e855108264de296cc1a50fa64f5c066809101ba429a0d1c1c103464b649fb937189b24dc296cd1c327b24eb496c82c3269d4fde26693f6a7b30df41b390e1238642940b69217275a0244019883305861ddc070812e8aa34f6c9ec81a307620df48e7855121614fde9fb90ed21ce437c3479403a76a485a9fbd3f7086a211c33393872806483490b91cea8074fe48e4837d27fb167c9d553f980ae09042d081a4a7ef22b434791cf114e4eb29f4c84b08694f9e2be85c8874316e41d053e1a3e20ec48f553dba1da0ec487353d9a3b20ec48ef53cd8b3e1a3c9d593b5a73210d29d6d21726af4d5c99753a38826154612080910b5a230a0d1d0e7215602448e491d90482015c2a880cd01ca4f5c09787d30586068a9c9c3f526f54de690683bd23f54dc61be90eb23ba47349aec5ad048222de45b9216a6b70fd48fd4551a3b2439c8e4912d215605b4120805700660244066879b27ae1f4c0d181a50586154409780e10ee14b661be912721a2449490dd36d0b5a090445b512f8826104487848c3819a4f640d248b790664e7c0d248b18b7606ea457c8af24160e9c8ff48af87760ebc8fd48ada3b21a3c90648a7858604b2452c5c1074122762d983a0911b017ca0c45ab8b564e4a440c061268121fe02b93da90fb0d6c9b8478b8b421e2a43bc5a5225d21b639992d890d7013490d48678ce621f2431c0512835218602f935c90bb0d9c9f3485582d64d6a426c72d26f1055e0a4815682c3052c0b041678296059a39cc7250e7106060b5818082ff05ac0bf4159829205620adc14902b5054e0a4815282ab05240aa437786ca0dda1bcc36506f10dfe1b2837e82d3052c0b44165829605920b1c14b02c506a60b681a8834705b40d1438f86ce0e3a0d2c16d03491d26393874887170d9c1c5439186ce0e4240fc3c110b9025640f80948f87207c3e147b7903e1eda3d5c81f0f5520ee43b8854903b21dc41d47a990ee1ea23c8c81d0f211dde40e87768feb20743fa478d903a1e323bac86d0ee920c643688308ee722943b94839914a20e2400c8ad1001205645b88148fef22dc3fb4837916e20da2f3c8c30bcd205e46188169013230c404478f913a1e3a425c8a710951e5645887948ed722bc3b545e7911a179a2abc8810aad206e43f855689db) (ReplayFast.packedGroup 6 0x8fc908838d22da01540668799108e10cc33f91d8871b078406e90ab006e0fd48f692150b46476433f84331092211c98c889925b24e221bbd1ff090645aa019c7b702b1000e06480cb074a08f41c6841300b221fc9f980dd000648b485885a901224eac41793d7019a08fc910922b048a477a001c23d071a104c02c80cb074a167c9d5882f0ede4f5c416931910fe032406e838121e60ddca1d90b513e200cc26a84511e26488411f9051019a000c9764f13882601642cf93ab105a4c6478990a921664bb4001920a9e27104c02c859f275620b498c8091095e482c90140338b3e037420985490a9a15ec2be8d23240a3c4c7888033240606f401f8473021942d606e920c86ef08f42098059074a167c9d5882f27ae03749f98377216a024490580cd242608fc91050b5a15e1c6485a5213a4621c64912437786ee4772906c68f238e42949108091047e0332900c22b0bda0262874c09107ea43a243fc23d01960e941c6920d24020164209921326e221fa9bcc35306c54dc601b83f5263b10cc424884726324e1ca0c5213847a032c1d2838d241a1a448ef520d80b2104c2cf93ab105e212c906921308654b662a48d22a427037496c520d8d1e4752905c05926a20914a2851c78d1e19dc8f1438d8192032c8e384b307a20e3490593f30e2a4852905c0cb238e0f448f551c78192471c9f988ad241a482c38c9214a39f0a3c90f51c7915a47aa828d16b215201548285175840a15d28b2d321284943ce16d812ca1df01649a8838b090645d2452d3871149428ea0093509a47091432748ad8192019499040998132081a1c6c38d241a0f54905438d87a20f4c91143778e3247549f991e68193032486f823d019622b487385ad21c20e941bb90eb07aa43b41c690e486ef032486f823d0196434445690e70b5a0df487083a50d221c8487690e51a4644bc2a1912b21de0fcc2c084371092211c98c938706ee12dc1c74d238a86500a456d0e1074a0f4c87690e50b420e360e5868f27ce221498c84af019f037484a40c981960e9411e80c90826016406791c3071a47341ea91cf0b3e22b49d5438d847a033c8e180c900b2104c06583a5071a4594241838b115b20b4417879527ae212c06e91c721464fdc0488037086602a413980cc871b0e9403180dd2146016420991c727ee00dc9e0912508b243cc1bc85530719068e2a18434819f032402c80cb074a08f49b68833273e16b40d182410352104c41793d7019e045c064805901960e9411e936d10664e7c2d681a30482104c41793d7019a02449d68d228347032411e80cb074a068c1ea91dd23ae4db44169319082622b48e4c0dd214922b601b83f526e2130c1bc41a381960e94064823d26da20bc9eb80590826068c1208d71019a072c048887f81ba42c20d1c0cb074a032411e8059082621fa064c0cb074a08f406491c323920f4c03381a3239e03748e3868f27ee428c219811f915e12ba08ec581012200dc10b80e181524c749c440c9847a032c041811f115a47ec1b283d524164764120805702da0e9406e90ab012200dc1fa80e122da1a442a184371092211c98c87710f32199c9c480c90a8e04740d440e1a1560fd401b809106ca4f04896845901c11e6e12080570f3522b68ec83a5241a501c456947127f2199c44193e70e424e4a08fc057074a0f441e980dd023e42bc91191dd242602442d081cb28dd047e033805727d2047c2d081cb0d1e4de49fc946f0cce024444193e72151047e1208057023e4804858879b812200dc1fa80cd0f361e6498c8795108e4e2405484330a8e09dca3753e98e42477a9d6c8a7035144ae2d7858b0d2a176a019d31900b20d9c89590a901c602440198770a427482c0339212a6f3019c9bc539d87e64dea9c9d1ff07a247ea9bcc415023e4c8c38c85bd0b7248c29b8d217273210c29adc45906f1489e1ad8328806712bc019912aa43716e49915213882a4c8c2dc9224a3a30ad423a50f386ca02441fa80e181c243ca8b9c8170f5943ce410837881c31dac070812aa1a3022c0654d7180ae486a452c88327cd15469fc868f2739068e20a93230b72474208fc415264616e491540cb847a068c2a880cb00ca229408f90d521ce01746b8808d005200f401f90e5212a43441fa917321da16d49ef90e321e64fcc2c2845d21ea0dfca00885ca2e70174a2c848721ea3c648714d7183ba438a08fc0cb00ca229411e811f03c216d46b8841323d64fcc9ef94729ae308f40d1855101960194452811f03c20234014803d0b6a06ec11f8d67007e484c26c8d70a1d3033487483789ae316d40f0917326b64fcc9ef847926e244c49149227090e11746b85371890604dc6b8845722694d6e894813723dd484e02a91fb215644b4048935b27be0334909879b08ba161498c837e9acf45b48b5909b0826016404883f5127f506c066411f819601944528551034608f408f80551ace0234014803d007e24fc20989f109b245cc9b89223026e44ca9b8c59f0d1e4eac416882f2632212c21a857d095e4bb426290aea2e744ac09b91fe93e3477c8eb9441214924fe02a920d23f642ac8968365095e0fd404880e3104220943cc876b0f2e27c449f80a90232032413891d89acf08f40d185510196047c02a8065114a07748f5841310fe13648f891ef0b3e1a3c9d5882f099a4fa2081c10301d9)))) (q (q (ReplayFast.packedGroup 6 0x4d42916c5a710c548ae20a92cea45342c4961522580e24c4a910c3ef242b16249c451ff8b4e00ac8ff52138b125072875c5a5005643aa908c3e70be5483e14382eca41b4bb4903c8290f1a01fa902c03521260efc95952038b4e01448ffc24b23f701fc8f6d3a5034945b62d290eb88224e5a3cdc79b21d64b4c01a909324fe07240e7925b253a48bc8ed804722d708b48e051658b660f3c2ef5137806a424c09a813b2382224496848ad838200d484990252042163c0cc912f238222b40379050a25f00d48498135253a0ac48b150eb806a43ac84950f38b8206ea875c1d524fd43a601a909321630ecc967479b806a424c3cd922f039e49fa3cdc03521264a743cd88ada4b6072493f479ba4fe070401a909303aa4b4c2c791db03324704158822d826a458a070c2ad045900d606e80e1011603840e0929d03ba496c93f90b12382016c0f492d30b42078c91790cf006a084c42a87c50cce51d488b8061034a090c96a9345110a22b441192c3259e1e4e34783b10b91038696790cf01c249fc3c9879b21d202341d283d107aa4b0c95992d30d1e167c06550e98f26433c93f8041256648bc11b821321d51e6e93f804b00ce019403092c324b64e8c88b4793a4fe433c85891c125660d9401b83f521d2036c88b809100aa1e4c03380652586496c1d384130f351e4e85891c1219e49fca07808d22c60104071922f02d6084c3b58793015143a6070927f074a0f441ea92c325a6017434781cb263a496c208841300ca4b540679116a163433c94e80e124fe018c95990b1074a0f441ea92c3259e4b4c2cf83f5095e1a3c41280cb1096072c219925b0822104c16d92d506ee445a858d0cf21d24acc93f93e3008248bc11b90b104264b3c875c3f508122eaa874d29d01c249fc0e081e303d2077491792d324b615fc10985a121ca1f249a287f1110a4b3c34785c904f20e941d8824325864b542509360a1cf4fb49d550e5806a084c9c150ab87aa01040f393e2915b15f4959487f8b2a0662070d02520424b44070922f0082439403390e721d64b4c43f925b27ea42ac2e081bb25d622b40cb50aba1d64b4c87380e1245e01049688199115b1654874487fa1ca43cc87592d3215622b443f50f58ab24d02879d0e500ce439c070922f21e3010404650ed867e4be2875cd6721c942ae8728067074a42ac96883c7259d439e070922f03c64a72872c0e1245e4b4496190f125a60ed406e90e70382076492d90e524fe35c496750e7a1da0384917804121d6066419f90e6a1d743c4070922f0b2a43aa873d0ed25f24b4496190f125a60ed487380e1245e010493f90f524b643cc87250f580ca0232879c1cb04822eda878d2c325a243c41d792cea1e3439496780e1245e079c2c790e725860374209927f219e0244905946d25a943b696180e1245e0104968927f01b6037488b92cf219e01641d7841321da4b4c0f390ef8b1e065a876c68f26e24aca875d2d325a243a638f92d6a1cf4b3c961808b010603849178041204a40841eb90510b1e496c0cc929d25660e94070922f25a24d8c15892d722c6161401c90b310424e1c9b690e581b6445a86ad345110a1722868c41327990386959803b0b124b4493f80db01ba445c96790cf0776084c1fa809101c142d6414877902fd42ce22c92eca16307440e192d3215f496c8ed929ca1574c4c969422d845a064a456c3a524fe0f4c95992d3259e072c45650a989060ebc1c750958d1e4b3a828c5b50b1e3c4ea1481bb03324bac0cb4e7d862e08e26b3c06727fd24fe0bf922e916301040c948ad8b42035c867868b019521fe96792b310fe445c2a8927e821700ec976817f08a2042a2a8c5a10aa121fe0e5927e88e316840e681a4881f202c1664409881213cc207446d8b5a017c1218411116d0e3601c935a86ef09840d1c5bb2659033e13088b081974f6c25740c988e211b2001c0030192032c1d2823d115a439c1bb90d500ba033c875838d27e643d442e882f109621fc878912f0346438243fce7d1cf606f21c6c00321c5033e11e80cb0192000c45690e706ee435402e83a507aa43b487290e327e643d42439459019d0dde00180c9283e000c06490d1115a439c11e80cb06ee43ac8f690f50e3243b21bbc065074a0f5487690e506ee44bc2dd942905b6438a1bbc0dd212a0fd4a0684ae8007032400181e100ca03742da81bb047e032c1e983d5074a08f41c6841300b23c4c43f83771ace42bc04883f5006e24fa6b3c06503c216d40dd823f01ba104c1bb8d671c86391485381bd86c206f26b3c0590826024401b80cd1ace4f5c241882f07150dde02c837720a2513c1c5487f9e260e3402c823d0826032400181e100ca03742da81bb047e032c1ea83a510fe104c02c90ef105e4f5c42580cd012242cc85281a38cfe068a789c38d00b208f420980c90006078403280dd0b6a06ec11f80cb07aa0e948ed91ed1e2642bc91480910b52514a789c4131e264f0485380590826024401b80cd21d24f5c22c882f281244da789c0592152481c0489451281121fe912887f215d27c601b845921d121fe9a8809128a10e36064800303c2019406e80cb07a60e9411e91fb21560fd41c6887f22c90e361e991fb03c20374855823d07ea0e941c6887fa3b20474895920e8b471a44219438d83c2019406e90ab047a0fd404885b50376) (q (ReplayFast.packedGroup 6 0x39c17081c522d6011c91742e1a6c200d48499117009a4acc018807f0f0a199c066925b05c24a749b080352126445c02692b3006201fc3c393452632039c066925b0a8e168497692d308a20adc91787d9a16605fa124c57f005e168402687870f0a4d14333885502fe21ac23881a705060cb4123824910261f64110516b81ce033492d8035212607140e6922f253a4bac96951378e3e4b42859c29502111bce2b286f281cf039c94e50b1805a0f0c85942e1a8ea49fa073d16301ce4b4c170927e927f128499142e1819a496c01a9093039a00b488b804d27f21f549f2939300fd039e01a9093005a033492d9117009a039c91781c5226e4b0c2d6927f28ea1f549f290b100fd039e93f81e50b1e023c2d78035212600b4066925b222e01340e49137258616b443185df0faa0e949df40cd806a424c07392d3253a476c8e0822d01ce4b4c94e927f006a424c15b922f039e033495942b7808e4baa066c0e725a64a740ef935b019a00d48499117009a0adc3e593e500fe0e942f042b7811e033407392d3253a0adc96b858726b600d48499117009a05fc14a936100fe1e1c084931908a24bb215bc58d03be22aa073c93f011e16ec073810b2539039e01a909301ce45aa12fc1352381042e03782db2851039e9eb893f006a424c93f81d5222e023c2dd804d204a4084073806f01ca06eca14825f04b60b8419482b7245e00bc2bf920900fe1e1c98c934502164aca15bc047056e1b5a073c035212648c49eb80352126445c026927f03aa01fc3c393192382039c9ff92d70af64acc976845102114ffe96b857b006a424c0ea829527fe1e1c9a2940502fe5002a02c035212600bca00d22f05624a729ffc035212601fc017912f245d4f5e04785bb006a4f5c84940e781ce0ad494e40e7a22e49fc49f810d245e48240738104a41300d484981d50086433c95988ad078a1f2c9f292d4821b011c2ca82b90331039e8e0893f006a424c04785bb204a4084007801701ce06eca14825f04b60bb4194810d08e604e4968493f806a424c9598031011e16ec90492c300e61e7c2be9117009a49fc0ea807f0f0e4c649768451268a170c991934107c212848e08035212604d48b1929d0212075c14a893ea7c7216c2445209a566167c01a9093077249fc0ea9117009a4816018848380fe4f9444480e18d1a4f9a066c0cd09060382456c57f21c91e6604d92088907170c35040e1a5a6077c94e40cda22e49fc07092d3259e120c3cc922f256600d484981cf253a4d6c02683bf0b1201fc3c39319268a4bb40bf8451052a03340849162819b00d484983bf019a0404961841315351e668129021006a1e6402280de89074a748ed91c1006a424c026800b00e64b0c2098483039e22b49174483806a424c1d9935b00fe4e5c3c387850a8e4c649c3838b08fe120c96884d508a24bb495940e1806a424c0ea866b011e16ec026902520424a7407081b927ea50a412f825b2586005c00593ed245e4f8c19482a5052615740cc40e1a53a00d484981d50cd6023c2dd804d204a408416d82d905aa4704902823f04b606c419480e100524ffc9178045008e433c959916301220d941e2857d01c601fc3c393e50ee222242a985c8a7ff00a401a909303aa4fb49619341074a2282070d29d006a424c0ea804d27c64b0c9a083a501c248bc01788a180fe1e2413ec7f104f9038601a909301c20ab4867819325aa082445053f78fe209e29f1c035212601349f6922f01c24f8c86753ed8b3e0ee49f6520585aa0b6404785bb006a424c02681bb002a002c03992c30772167c902922f27db00bc9eec57f08f94816812902127ba4f8c86780e124094f8e2cf803521260ee4015939708264b3a9eec193032e0ab42ad820706514f6e2f88206a7af0e941dc93dd25854f362b5855b0db14eb62bf859b0cf2435487252d58056013403f4d238f364f9c959449b83ae135a047c49b1a46433c96a808f25a6166c3cd92cf0cee032c95953a38056166c33b847d88fa01fa24dc08f25a600d49c99092892b126c24a850a9a47023c96980352126348c9c9c3cb259d48b61f79388a45700d403f90929a4743a43cd80352126036488b804d00fe036488b92d5011e4b4c2cd879b0f0a4f9444c888924fe19e42e485492456348a902c227065143a601a92312125439e1588104a15f166c33b841121cd023e01a9093011e4b0c85892b325aa023c96185a5006a424c3cd8031272e10449674819a5da4e2428b843b07fe20e440c408f806a424c0479051809e014485791c0811f023c89b9162819b00d4849802d0b6616240bf90b305364b4494e92d7079e077c9ef408fa59e00d48499205246249fc96a808f259e01b43cd8035212601fc3c387852632199c24c925b20a203348675051a0a2011c91792132565414681290212566484c917879983b6414224cc5a70931033606c808fa4fe1e6c96a80352126445c0268245253a4d6c9c98667270e1e64916925b0b6a077c91580cd011e024486790e9258601cc9fa81bb05b209ac0fe93a3008602e41f792cf0cfe481403f843310961e229d1d117253a00d484992d524fe4e4c333922d24b6476c8b55393a53a4d6c01a9093009a1e6c3c2807f26c34acc01a9093077e4b3a9adc035212600a4017802d245e458c975c1e50b1e4b661588198a46300c495950e9a1d2) (ReplayFast.packedGroup 6 0x84c28484f7081a52cc4b5448386220c8c11c84831e8e399c31d815106da3ec47e680370b5a017c4208f21042616240e193831be21f12420cf4706da3f3402f85ad1f6200dc2af8151032e0704420900703ce38a41d6807f0f0a37c6333947512c30694a0a8e9c908307047a3836d1f9a017c2d68fb1006e37c4191814706320eac2be94af268e20c49769389095e4eac1c7851707e210ec29a88151082107405d824104ca235c0538960a95f16b444487931fcd120e284814f09ee05440b9802706da157c20694af1cce3ec47e68037296a3c840cb81c103b2076c7149007078a014c2cf8482a96b3ec4109896d29670fd47f354b180a601faa57c4f70a121034a5584f70a12103410a896d295b52b472983f31cb552ae2af94ab042e25b4a56c3f907ee3e92a55ce43032e075c72754a99cd6399c2bc8311064608e4725814f0632054472382670486529c10a8e4302e2009c729836d1cae017c1d5878aa94f053c0a8896112be009aa52c2151c85528e7298041008e37d471e83c527b2117473785951c9e075ca4f54a18232058a426c52506822132a4fc2b3032952760538158a937195c9a054998c2218742ba5497884614440538159212a524a2f7c7330bde142aa43c515245112b625684b1088a136a15cc2b9290d52561b78404a9271444a0354918c36183c2ba548f8d8e1b342ba42fd8aca156436c422587c20f642d99322843f089417e821ea91b4a9c84483ad256d522e1d383bf20d9522610982a2a90f16540cd426d8a7e1d42134c26d062e09a2a42c27103ee0882a41c6210809520632c9478a8ff1b743a8547d835651ee1538266a8f30d7499a4d818ebe1d946c054738b7e06e2a38c44d01d951b619e931aa8a301ac0db544f8a7e1d4aa20c32d02f60a8a3f5c593032d094e06382530fd6107294ec0ef25394c1613b9304a87f06b40d882f6a8770b6c037932aa5bf1d2496f8168a84b031c9b054218fd2094aa0fc59303291fa63e087e8a83b067c12652ffa8124bfc0ad541b8356099aa0cc4c308c550360fb82730441502e3079364a813181c28e8738a80f0f8c1ff54058c3e50063098574a7af02c49eb53ff8b6a17629ebc0ad004d4e4e0c181ea90af13ec205478185421e0442b5361869214dc09186e902d20b349aec80d0f794d6e2dd81b8a5d719641ae826725af01ac1355239838a48e2969c1b101a60992968c7b710ad4b3e29d80c702d14b0e2c98198a5671114254529d8d660afa165c19f059549fe1f1841ca4b701ac01352318c4a02d411c522fa66e1072915c5bd073548a607c8156a4330b0418e8234a3830c5c11a513786aa09aa235c46b0a1543a608d82cc908b16d40dc47eb8fd6211284ac8390f65424e2ca8194a0a31ebc3d15025a6120a8a691c04703251e6e0d5826485c3163c0ca42638b124392073c58f011f01040cb403581ce00d4849879b04c64d848748d23011e0b8493f4d23a04a023e047922e914f16b40d2479f8db21b4c1439218845b1f1c872408f811e08b40f2929c84c7023c01a90512125023e01a909304c648bc047804f00a2014c8e0925b2586126c94e408fa53a229c961808f0b72039c036879f006a424c691888927ca48c489b4d23a5a608b4131922f03ae496c2d0927f114e4b0c84a8d22a41300c403f4d23a5a6023c2dc80e700da1e7c69148a7806a424c918803521264b4c1dc859f226e1e143339387114e0e3a8b5c06b06ed229e23f8263245e08b48b591c1114e075c94e48a78f36496c453932ea2d708b43cd811b253a4cbc0eb925aa2c7046c99750cf805e1f1c4564263806a424c13192c300a64b4c3cd927f212a4fb2131c0e7219e098a89bc79b245544be027807ea19f4b4c04785b901ce01b43cf8035212600bc0bc822d0f3649fc45681f303de1f2c1bb93e505b601fc02791c0a047168402884712046069a116c22d24fd408e141834704a61fe63f387f8845b4d8401a9093011e039c067925b00a21e6c116922f005e01fc3c393452046433c81290e4a16716842bf868f0b9140962c492b2a047036407342e180fe1e1c9a290e504c70364867425f80da208a116c08f006a424c170822d074a208c914422d85c2023c11692c30b72208c991825f22c6098c268929d06f70ac4084426384be458c08692d7204644dc969425f85c208b4961808f0b724c8c01a909302764b44250825e845b0b8404780e7019e496c01a90932166458c016929d04c608b48e0837b05664b5c81291172565409601a90930b5a01443cd88210cce4e1c997838f058611fc099437ba166458c1bd92d30b1e066402290cf25661e6c967840907ea2f1c07c8a98845b00d484990b30459098e94e8035212642cc8b1837b25a6163c04785af01ce0b840b890252042003c0cc82a505660ab412f8025003a03ac35885750be20ca413180d4a22f11749ae50b386f64b4c811c04725d64a721bdd29d011e039c067925b0b5a0b8401a909300a21e6c1bd912f056247048b1943f006a424c016808f01ce033c92d80510f36407e9df87d486f7023c07380cf24b616b401a909300a21e6c80f9023222e42cc8b1813b05ee0b0c95981a70afa0dea88bc035222e424a170c0352126039c03491c105c24b4c88bc13522c642ce086871b25ad0b86005858f01ce01a48e0912f0331033e03580ce81cf00d484980cd24b6))) (q (ReplayFast.packedGroup 6 0x3c447bf8fa10b1e126c78c932122ca12aa3fac2170ce61fd244bcfad07f21a6c62746a38d463eb42c0886707f20eb4447c895268e4e22351c5a506ce085c2f285b5112e3c347bf858f0b02219c1fc8575111e25a4351876c912f16d418f850523b63c6444b858f298715d4996d49f0d61225e27f83810a0a12c47888edb1e520fe42438c4a8fdf4cb46fa821706460c643e7826b0fde19cc70a87f590ce225c3fa94b1847e09ea996c32306321f3c856c0db04d530be22e829b185d1fbe06d8e2c800f0c8c3e7823f09060c4411c800700524cb433990ad1bea010472994a51c86160413c9383268a1fba856c673042e09e43f790ad268a219c0be93a39c2a0104788532d8a1213dc7358e2d042e1034a588fb4800f1f3c11f84830052001ca52932d0b064e0c3e487f10d0e09e2003c32306321f3c133826b09060c4411c850909ee1034023823f0052001c9d18673298e530c10b82790fde42b443394cd9d7a04d47728f7f29970b6c9e954c39ca60eb4a6154c78ce601fc3c3878926321fc4a6353a39cd63ed410b83f91756075c7cb4007a746001aa63c279042e52a67298581295a4e22003c04f00a6053ca5480070252531ca64c2db1f05531e02780070936531a003c6730bca39040038ee4a98f19cc2f28e4f1efe001e10b83f9000d52a602780531fa23bec24d8f96a747014c1d294c329524e8c7e854c3874a4e8c72b54a98ce6085c13c87ef215a219c7d093a38b824c7a996d4a51c863c9433982790fde42b44338f109847053c09a8f0d1db60b6c09447cf89060c44191823927465294a5486731846530c70294c9265a1f3c782532da746308ca6194c91c0a0c441918239090652a433994a50052532ca66932d298e077c78654c7805219cc70294cd03e63c7c16d8edb009e531c03f83c51e21531e2cd85790ce6142427f84f70a0a1e249f287f11112531c2e48e7b074a0ee498f8f16a99b16642e085b51e2a3c7c0298579077211f2a65c151174e091406a8e7aa99338140e08df103aa06ec2da8f1ea987308c9d194c3038237c40e781d1037616d471254c3a9860c44191823909064e8ca5485e5294a19cc2c1817d0f92224c30583f70fe2531c0a880d51d25530e6118311064608e424193a3295252946fa85e50ce6390c2c18029039e530aa51ce3d026a3902611c311064608e424193a3295252946118e43299207040e881c31cc6528c72354c98b0619cc2f28029298753249c14c2389ee1424241840d06220c8c11c93a3295219cc2f294a51846530c2c1817d29931f2444994ad0c15531e1228278a9873c44a58c3f9010a2eaa611c1c129863c441fc8c23048652c478254c3838207440e194c307f23eb4a518f32a987070c2c181c1007e19cc2f28029154e182c44b87792962060407c8eb0a953529428484f71cd63c94a61840d1f6a0fe45d581d1038652a2a62c3f91755530e73580290a1213dc0e0817d0f921e5c2058feb07ee142427f84f70a0a05446118b33015202f4a55c0d526914e8e2418311064608e428484f70082011c20693a31f6a39ac7168ed107f2085c55394ab0312530607c8c2aa9572eac0e481d529533d2c80594a38b6a06ea9d1c4f70a121034241804106220c8c11c85e50ce652ac9d18df52952391c0dd85990b6a398c0ea94a2a9530724a5453a382a2085c9d183f9184652c406a94bea963308c27f8319037616fc3aa8c530c96311a9d1c2171c2a52c479981bb0b8216d47d08fad00a60ee42bc81d527463e92a58c24303922e9aa55c673008e010401481c1031252ac10b94b11c2a530479987cf8486169c02882790f9e0692a60c1d71efd52e61e58fa4a963085c1fc858110ce308c5538c2b112a090c9a3938906fe04047588dfd03b60f1476454ab838219cc2f280411bea52a472381db1cc6166ca5154a982a2090c2d38051034a1f4c3b7864f01aa38e420a8e5a89070c4419182390a12053c18c84f702a2120ca5c817102f25054a588027081a0db4a6094c3042e52ac7358e531cae391ca5482670ce6090c731899d03ce175c6fa83ad1315530e1b684f70a12103419183191cce405c7d88fcd2986099c7a38243131e029c46b54c38b4a00dc0e081d903b638a480383ad00a601fc33c839f27cd53061888323047213dc284840d298152e61888323047252e4a6194a5298325aca568e6729663ec2a52d4c1294a399aa61c50909ee1032a60c213042e3c82a5fd4bf048a09047a554bf8a1213fc27b85051cfe090c9a454bd82a20352a5cc311064608e428484f71ede52e472554bb81aa3a0a241c311064608e428484f709063dbc72594b12973102c784821912d60fdc7b154b19c963dbc1888323047214240a784f702a205c4a0a8027081a3d6c0e0836d07f2160401b8f5f297227ac9c4808b105238343c694b0a9730eac1d68f6b03ce3832a57cf3304823a2aa0ac14f02a252ba241c48306220c8c11c8509029e13dc0a89415042a085c7218171004e1034729836d0abe395c0cb94ad1cb61a241d38a1913d652de04594b58bae0f6a8fdc15101aa08fc8fd54af832e05c42af8026a82b0c441918239090613dc284840d295a25ae0a7815112d625b40134df19be2070c0e78e089be33c140e48e04908321040e881cb1e09210678f81c31e85120e0a781510906009c7d88311064608e40b88f211cce) (q (ReplayFast.packedGroup 6 0x3e45754823808e3ad40208e0d029e070409a8edf1eae4f4c09581d705861284795932f1ebd160e1d283c5075a160c7b546a3808e3ad40208e0d026a3b7c7ab82f127a50dfe27b8509081a001c7258f6f07f2120c188832304720dfc0238f570d463ad415994cf18551a8e75a84f70a0a3ddc23d94c486ff13dc284840d000e392c7b783f90b02120c0148311064608e478481811c1a01247ab837f056a1d0c6288f768b074c4c7af437f87f22ccc2c0810908a20dfc414877902fa01f40e28c411e5650ec76f81190272312c2688f6683033c245538029007e3ad407c81810f964d1c2c1837e800f120c18883230472142427b80071cce10347d886a31c520104a528823010e3f347f383f5074e3102411c00709061a8c7148881010e208a440c00709061a8c71480411e423ec473380291102225c4b09007077a3f9a4b0c00709061a8c71480411e423ec47338881005230ba440c323063207040e181d11e8e401c2da81bb07a62204135489784c61f2c9a388968d47001c18883230472120c7d88e67005200440098c491e42011c351900703aa0f144b093a31ff6405a9d1d4bd04c253547a34ffb8cf2166c0658fe692c3001c18883230472120c7d88013002200a47338c491e42011c3519007078a075474e92d50f0e4c642578fe68d473ec46248f210d4625841d283ad26263f32351c58f0a120c8c18c81c103923d1c7c985b503761a8c2ba85f3019e51224b0cfb118923c842c78ecd27461e1c3c293190cce445c80d94a91ff63f344b08f4703b6527c7c9496182a216b443189609ff7163c2d98ffb079e177c0f28f929ff73b347d88ffb29660e32a54c05300a2013c7e68f471df216cc0ed810b1f254e8e09d813500fe3fec77c805311223f32624c1cf04c61f2c9f293a3200e31247e68053075a01fa9d1c1cf04c61f2c9f283c525aa01fc9d68e9d00a2405ca5e82611e8d31260e78c2f84c61f2c9a38827112f484c7f3458381f62a9a23ec0910151001e18883230472120c003847d0b0600a428484f7112e102c70e80df1c2a085c1fb868902a2160461783a5271220943f894b101a930be620825f074e386244bc5830a1213dc2068c2f274600fc75e8217295a02145d581d1010e225c7d64c2f89ee1424206803f0082085c2c083f912d23ab47618689189e02140438bab1882070c1d38eb11d8216eca4d81ba92d302140438897188201045538029175603e407d837f10521de42e381811e3d225e020803f12d216bc44b93de92d32a9c18884f7063e1414160847b185604046244897954e00fc0208311063e07a415d94c08b0700a428484f71bea010401f840d1ca6529472185831cc616bc44b94ad12d20f549ef81e91c9d25a671e8e5309ee141472f847708b2312244bce3d1c86394c18884f7063e141473782c108f630ba3f7c58d0bb1160e0e888550f964d1c9ce8e5a88fb001c241896908fa395c3f78e630b06075434285b90052011c71e8e53078a15e472d939d263222142e4813b0b3a4c8c72f849f1ce51fbe003896908fa395c2dc84830052396c3448e53295a16041df9389104a212c21b9341079e150c72f458392d2396c3448077090600a4a528e430b06073ca6894de88fb25a400384830052538423e8e630b5e1fbc44b83b31cb5225e014805300fe1e1c98c802929511fbe73184830022004c188832304720c640e081c9039e391c72188970376163c3f754e18052396c1d994dca9bf52949c18e42a9bb014c0a880d504c2391ca6dc1c929b316b48fd447d80a61a142bc81d50772167c23e54d79f5a3ccc0ea94d48fe74f943f94969a95a25a2a68c7c90fe2439613c823f297a037a4b4d0e50a1213dc205896900ee001c241802906220c8c11c815101be53447f18fc103aa097c1d280d504c23ceca6ac0510b4247eaa68c21729a1534e1d283cb04be3f22872c50909ee102c4b4821706220c8c11c94ad21ca534634486a1189d43961c080771fc60ee41ed8c4092d3001c241802912d2160c0e790e500a608b41d6946187663e92872d4d1039e160c87287c91126085c03b802929a60e9406f825f1f823f5434483f728c1534e0e7858321ca1f243cb8217045a0014a5680a8a9a3073c2c190e50f921fc43cb8217005252b40548005045a0e942c685af042e1764a63c66b04fd4cb69968fc107923f12996c3b3076e3f724b4c007042e120c18883230472142427b8969265a011c0c481e5081a52b4a6354cf81f22a9aa63caa7185603e475c532d842e01dc18883230472142427b932d081608f406f8689189e175c12f8c4107663c52a61d20727114cb61fb823c92d325a410b807706220c8c11c850909ee4cb46f8840b047a0fdc5d5532d842e120c18883230472142427b8505008e163c206932d293e11eca6181c91e663ac47a783f9298b117462454c3a95a2eaa996c2171e5e3dfc0e494c492d3001c3e7886d82a21fd613080d48fdf15aca24411d87f204723e7c07701bd1a8e18f85051e324cb2003c4830022004c18883230472142427f831909ee0c7c282886d0f9e099c00381c10fde073c0ea88970d463c9480587f51f2d225e18f85051c86398c72787f58b1e16d478c94c28d4713dc284848309fe1414436832306321f3c133800703821fbc0e781d5081a19cc014801100260c4411c82170d46225c27f85050fea) (ReplayFast.packedGroup 6 0x3f74a708f1d02e2009c7d4840707c2011c1fa84771d8e2b8407d8d5ca9c3075486793ad00a201347ff8f3f10da3a5aa6ac00701121c84a548e6f0b86535434f54df8ad618daa67c36d03aa537c4429319299e12bc09a81331dd9537e41593e70b321674a52902aa9ab19aca62836d005607542f485b925aa1e1c9f29319111253540b88593299e15d4a6f84af27ce445c2ce8fef0d523fcaa6fc7150e363ef43548fb8a9ab08f4a68c4af1e21533e0a7815102e2009c0238ec3095e3af296ac02b25aa01fc028804f02663b744368e78a98b075410988ad219e1f24026804f0fe209e411f8133297a39e2737c66b03aa397c72d94b306da5304721857f005e52ec3c393e526324d14444817f2166391c0b98e530cd6075414a8e43005e15fc18884f725da20ac9f384510d8239ac2cc859d1cde17a48e893650c7152ee03f804f297553060ea94b306da053c0a88171004e011c71e8135297704cc72054b39cae167c0298e5300624f569ea93e6a963390c72b93ed80a64fb2a56c0912417105c90554a99bea38543908e210112387434684af26322214a5493e70382072c38a8e091c223c6471a54a98b3216742cf8e351c32529624f9322a893074445653fb893e4c5a8e8c1d51ce63ca486793ad00a201348158f5310da3a9a50fc053071d1f660a78047020d1c2e2f493a68cf7071c7844181829e13dc282810723a20412044c08903021c847b544838b221c2a044c1811ed6392c50f80890cf63d7c2cf84831c1a01047ad8f090756071c7ab8f2b1ec64fcc25794cb1ef6208476f938700ba121c1c7448383a607347848f571e56011c75a94cb090519ee0448a1f03023dac3ec8e0d03a619ec78480471d691f660448a1f1ece06047b5804107a23c240e393311e5519ee0e981cd1e123d5c795849b090502260c08f6b01123d6c1de8f628267053c250812a811306047b58a1f274600a4725850909ee04cc020803f1eb63c2475a8f63080e12bc1fa88290ef205fc07c8a9901122b82099c1811ed6287c9d1867b00523d9c706813300fe1f647ab53a38afa3d6a3ecc787268a4c6401487151ef64e8c7ad87d9008e3ad488b8f770d520acc36c47d980523c243ec8048a7474c64014845125da3d6a617c18d046504ce0a7805300a2013c7af8f2b1dbe128409982db1ead19ee50f802903023dac72580070aee164c2c88f5b27464fec7068049078a19ec22892ed10521e347ab807f00a2013c617467b9ed638341e28f090cf61f2c3ec467ba68e19ea9fdcf771e123d6c18884f7063e141401f8eb508f60b0422e829b010a2f229d1cf091eee074c0e38f571c1a3cac9f993a2a78707040e98f5725b23c228ffc14f02a215c49e14a1f83023dac0038323029e0c440a88a1f004e05c40b985610ade08cc7848f2b0b42071c8ff53a38e223dea8ffcf631c96142427b8f5b080e0ef4065866b0c65287e7b181811ed6392c28484f706da3d6c2038f5f077a0fd44f583db0d1612bc412884b07ea0ef406d843308263a0a0c0ce4b000e14240a784f702a206042c18a1f004e0db47ad8f5f1ec6101c1fa83a713d647fc7b383d51c1a014c9fd869527463dca9fdc56d0b160c8c18883190c6608cc2ed81e506c547fe7b1854314251fbe3f7873e943f0c441918171046615bc0b980070b16392c28484ff063213dc7b18f5b080e0fd431986951ee6099c99a898d143e192c501467ba4263d8a2c1c14f02a24fea0c0cf5b23fe160c0e080110026001c7258f63270a0fd40c0912b1ee651247b18f670a8619ec6ce54499ee63d8c7b3831109fe0c6427b93350a8636843a387571ef6502c6cf41818302405c06f51ff830238342c181c11eb6392c0038f63077e47fc1e78f5f00a650ee9d1912b1ee54e8e208867b26e147fe0c080070b0607042c580df202e177a897c7471ac9405e191831902a216bc2da8c4984ce03520c0c0070b0607046248f6707aa3d6c0208f090b1200fc75a8311064608cc2c58e4b1ec64e141fa818102f645947af83a715c203ec7fdc58b09ee14146ae8ce708f61b3c9ef85630c6d31267ad803f1d6a392c27b85050966116423b8f63270a0fd41dd80871ab9258622c8bec8b07160c7b38f5b1c9625847068f631892314609d8eb498930f0c01480471e12484c414878d00fe04e40288f57185f3b7ca1d8f2a92c33d6c2c18f67007e3ad422c850509ee11dc7258f63270a0fd40428bec8b073d6c72583230632160c2d785b50b663dcc79582671ebe258470683d51ec64e141fa83a7010a2f6a4b0c05f02a20eb48ff94ba8b073d6c01480071c960c8c1888583007e011c70682331e1222047b98f63077e43ac9098f5f105222443c6912f1dbd225e1d283cf1ebe43ac7b148818b16142427b86950bd2208e20386328b073d6c01480070b16392c75a85830d2a17a441183a5079e0f547af8f63270a3834024805307ea18cc03f818d030a1e1c5e38a99263204041bc45839d6a3d6c7258f73110201047068f63077e43ac2c18f5e910301241ea80070b1602142ef48238b161a8e34a85d88b072244241c1351dbd0dfe0a7812a800f001c7ad80071c963dbc2418311064608e428484f70b020fe4206837f04323c2402080471c1a3ad42c1813b1ecd160e0238eb50082383401484f70a0a1a8c2c193891042199c41181950b2a3ddc23d845d19de))))) (q (q (q (ReplayFast.packedGroup 6 0x794797936d0b5a47ec74340a380560224003818904c6209c2c5850909ee082410989e70f0e1e143c49319270e212c07a840728462b840e081e51f06014c0514ae1a82a011c570867f086610447c18fa11d82527c88b8fd495c33ed45038f97222e527c81340f58a1213fc27b85051e2e3c3402980f503be476c78c8edb10ba3ca207ac0531be203d22a6c8811e4903d6782936d0b5a47ec73d40a3a1d60d9c98c82090056142427f84f70a0a101ca118fb52712151c2a68585272e409c209939526923b448fd8f4b03b62a6405180f493cf02240c48263104e279c0298051009e3cdc77491db1f05279e044821300560624131882700fe07244f38f371e2a28567c191db056e3ba409a8ec093cf022413b827103820d9c50a8433108e4e1c9d585a513cd28561b3808904ee09c40e0841113cf022410982090312098c41380070a1213dc20394231f6a279c503cf251f2e0adc76849e7841200ac1918311063204d44f383d9140e2ae4578869506c6099c8ed8efa940f053c05180fb01e20de4410876b140e2854268869502563bea4f3c0ef15c203ec07c8ffa904f14240a784f702a2398c7128fe31f9200ac1d9836700a6209c90982131e3e05c420383db1f5a2b844f389eb0146009c0238ec901ea1e1c03f81c9026a3d0ca628f8e81eb4c643b880f506f1484e7318e251fc63f2441383b30a12053c27b815124263c7c0b8840707b62b8462089eb004e011c0c68ec901f2339a909c82700a60ecc0158151039e43ac03f822d20161e1c2a3879508fa3a648fd80d504c23d0a413c3f51f59098e0448189104e3f8c7128e6302a2053c1b6826302e6009c0148fad12c23c7c0238ec9242605440a7836d02e6009c0148e631fc6258478f849b1f1d484e09a8ef492c30efc90993d4913b077c8954827800e162c13184ff0a0a209c0ef84d722ca3c6425582251139218e4318fa9077e3f72431c3c307923e92413c31106320d8a131c863104e53941318e1d1bea218c2d980070b160db4284814f09ee14140a894e70bd21a54a748171004e101c70a804729aa18cc1fa8dfd079e0614710847712c153a6003886329ce1a542f4858b0a120c8c18884f70466208aa73d4e504c6382470e886301120c8c18c82671c5a090c33f8e1d1bea142427b84071c2a0fd45dc8c970bae32b2a72c2631c1238746fa8863000e162c044850906460c6427b8505038237c470882b722ca101c70a8dfd08ee38841fa84592256099c7168243194d098e00388630b16022413181c1039237c479782b722ca3ac4a68c13b1e7d098e0448863000e162c1b685090646053c18884f702a2098c723805129ca101ca5c807f0f0a199c24c94d11cd54e9603f93a5093153961318e5b077e394a131c863104e098aa71c1351df5538679d83bf1e65535e7f583bf1f695356003858b0646053c18881510bd21a5431985dd046606140b8802684c7022443180070b160db42848323029e0c4427b8151080e098ca68c5e90d2a18cc1198171071b009c0c2912a84c700ac1b6814f02a2098c0b88027008e5344028807f0f0e1e1498c866709323fac7da8ed107ea0e34a138ffea9a3098c0a8814f06da05c40138047299f3ac409a813b1dba224479f42638056533c79d8f331e0a098c909d30f2425533e015805100fe1e1c3c293450cce126479282631f694eb679d8f331e0a0fd41098c4090c706240448e631c4a3f8c7a18fad00a2072401583f5077e01fc3c387852632199c9c4854710c606949d68e98a98b532c77a54c19c8e3d2c79b94ad1cfd52ee13394bca97300ac0188e52a967073c78654a983be176a867c5b5219d52960e085da8fdf0c4427b87eea85f00bc0158e42a7ab073c1315395808e0ae296ac66710c63a622a5c053272a152a8e8c5af0cbd43960c285daa19f076c2ed4e6f9c320eac70a4189831235766ae8e1d077a38526aec3c529711c8638a8e3486ef3ffc4158fa883130224a5481d50e42062472f8e5b0d1e52cca608e430afe00bca5d93e5111217242cc859d294a47420c4c08929520ddc6ae868d0311357628484f702a2053c1bb8407000e164c0b894a9011235740ea872106da009c73785e90c6608240c290cf25aa1e243f8868d21ca02229d6c23f2979433e2e18fdd07c250ba737c50909ee0ddc20380892952357439085c31cde1a3c8678fa907c20fd46b050cf81121c84a5483771cde1a3c0a8814f02e20db40138047299e3af4763c13502663b92737cfdd1fd63e9433c94ce86ef0224a5481d50e4239bc1bb8ec7115a4eb4a7087cb298a4f9434792d51fd53b1e04494a903aa08f43478ec71e4a166c0658f109d8f022411e87211e3a52a4737837703aa4b543c3931929a139be01581d502a2167c0299397219e08f48758ec69abb0224a5481d50e42001c0a8866b1cde00ac6ae818906ee167c02993ed272e08f42088ec788263c9473d91fb01aa0984782437783aa170c28484ff09ee141478b90cf275a0144026804f1fa23cdc7478ee9019e0ddc16d81f28feb3e849f68f10831300ac0ea85c30a1213dc0a8840707b606247d08fa50b3e4e5c87584131f6a3a2c3fa94d6831300ac0c48fc10b3e014c9ea418982e2053c0a883f5019627ac5ed8ae10b3e009c0c4804719ce03e47604d5da952001c04487211cde170c284814f09ee14140a8836d29aa) (q (ReplayFast.packedGroup 6 0x28541e98a0394063cda50ac8410a1213fc27b850526264eb4501c1c31e2d279e0438085176d264618c832304ca0df44c980ab0146022472b8e471c72390c0e1824106da053c0a888470b06009c9a0808b1271211e28484f7080e021c0428bbb176e10845dc437d932602ac05180890646053c18c8151108e1fbc132837d1c8e38e472181c3082609045dd899112d70214013437d86320c8c3f782650a12211c1888993046602ac051808909ee285420389e707ea25ac1be8213010e31021becf0506fa39ec2d6841301220904a29496b829e0544013896b1406084c2098e7a942b0e9c4f3cf111d163ccc10984130482309249ac323063252ea423c7ef108d22b61098f10908f15b41888323132608cc003855f0a1213dc20386330cd602ac044831904ca211c45694bf2846210449a8f431e66167c1d880ca932702ac0518089000e1424191814f063213dc0a881710082101c2c1802704c61fbc1328847115a52fca09866b0d2a24d47a18e7f1e660ec4209805926e124d62d682411d160e9c74c81cb019522b64c7899307ea22062098e8a908f391c71c8827882609044c947ef81b6028a131c36d0146022472b8fa107ea036c1b68f3706460c641328e8f0482263a055c0a3029e05440558fc106da098c3ecc1710082009a131cf3b1cb6028c044832306220c64119823d0426070c06d82651d2609045d38085294d02ae79d80a30112053c27b850502a202ac13181cb03863f8c11e8f8702e2010415b9363004e3e947618fef08f611744ca82410fa3036c74942639cb6028c0448263000d0e360a78151126a24dc01342638b5a017c0a880d51d260904048947528de1f443e98417268a1fc47f585e90312198c2d785831fc60104456823c831319ac13c8209042608f47c3804103c65052055c3230632036c13240a386460c640a8838d0fb2028c70e82631f82014ca5c80891cb6062441387ef108e08f4055822d0b123e92423c0890312098c41380a31c3a3f04a5c87ef00a6076c7d283ad00fe1e149c38f8723b63c64776885d1fe51fbe0e7823d1f0e0adc8ed8ec3026a3bb21c6c0a31c3a001c044818904c6209c2c58695071a07040e48ae11e750e361c680070bd202240c48263104e1a542d78663014638747e0805329720c8c18c87ef04ca536479d47ef800e17a4044818904c6209c34a85af0cc6098406f438d84c6028c7e08e1d01570eb47d240a9839216b49cb40a3815252e405180890312098c4138007071a10843ca83f51cae02ac2a647959f42014c20884131f6a3a2c2f486950b5e198c13094db1e6515362a68e56871b02a4131838d1cae0ecc0448189104e1e542d28e6b29ba037a3cad3970392073c7238e431c9e0adc8ed94a2871b02a405183ef011206241318827000e0fd47d083b3071a508c7da90eb0392073c79987ef1e210e36044818904c6209c05183f5071a02a47d083b3000e0c8c18882330f2a1a547da90eb03923ccc3f7cf7f056e476c9ca479586220c8c1198171000e02240c48263104e162c0a78151146a037c013901721c90e3634880888153028c6fa83f51c29028e00380890312098c413850909ee028c6fa87ef1c0a101c70a838d108d00161d3803708664dc442480050f2a02a21c6d4230d2a05c40a781510d2228641c648479c320e9c01b81511c5a19fc20885a5295a484c6fc8849108e035498c8899047e45bc9c447ef86220c8c0bc8233014637d40448213000e06241318827110238647168411270a311a3eccc4901bd03d62c580f48147098c05183b3077e3e8207ac5e90d2a16bc3f7863081470224003818904c6209c2c580a31cae014c07a81c10392391c57094b91ca619ac34a931d0a9b104473540f580a60224a5c8e5300fe1e1c3c4931910964e2490985471cd64e5c055c41329ba38e2051c0890312098c41380070a120c8c18884f70056028c0bc81cf12c208cc2038fa1284643ac7da40a3814602240c48263104e001c2848323062213fc27b8505015608cc78b80f5038237c4a5991db1e323b6c2588f29090e4e1462540f5a1d61532055c0a30112062413188270a1213dc20380ab01ea11f60f28f8281eb05440a7817101ea2eac54c8945004e011c0c68ec101f22f1a07ac1c9142a3cda055c0a3005602240c48263104e014c07a882d105e20cc98c879510961e3423e80ab00fe07040e485a308221e5c1bc845101f61f644f347979f6a1e5c74549e7940e3ac40678e7681eb142427b8407014602240c48263104e03d40034797819e3cca07ac053005603d43cb89e71ff6510c90b93ab28be3ccaa21c411082644ac284832309fe0c6427b850502a2099ca554ffb856e014c2c591db15c219ac34a939526e210447fd53959d7a04d477249e7856e03d402988290f1a01fc0e4939523b63c644f38ee527ab21747de5395829e3ac409a813b1dba3cfca21812b1ea611fc2d48a1e93cf014c07a858b23b6279c2088ae10d2a3feea718a0695c316d42ed49e78d224c723cbc05300563dfc4f381c91e5e2b844248ffb104a1e5c23e8e87019e3e5c909c67f082210ca7fdc14f1efe4e241bc854708a2287c3ec847f1d7204ac09a8ee095c34c643ca938908fa151c74393ab019e10447cb49e782a2053c7bf817100fe2eac54c89450f0e009c98c8047031a0de475c8101178d03d602981c103b6) (ReplayFast.packedGroup 6 0xfd41d380831ab5396e7298e29014201940034e53817602843e74e43a3b616d427f850500e63c649a09323079e12aa71ec3bf1f61230e12585a7082a230a6fac1c5079616849ee4c4b81a60212624c53d02cd311e0308006988301b4a5e4baf8766534a5d6c8af27112eae2bc81cd0b912e9e7b18feb163f126479d4b1b89fe0c6499a4a159406072479d84111e6d280e7b184111ebd279e09186f11e01264e7b981c91e9526465ee8bb7018e2c7a4c6ce9907623a3a4b5c84712d310542098fd092bf01cc87948ad9e3212aa423c50909fe13dc2828e932692104474747d1876243423e4c7c91e5607547a147c9839207347b543f187963f021c6d4b11cc5098e03580de8313108c20e417d876643aa08fc38d07e21fac042800b1c1a06246fc806b071a0c44191811f0472098c7148df51c0a05f43e487f10fa237d471482170a1213dc70e840b0d120fdc62747d19bea38a410b94c687e302140058e0d031237e4035838d06220c8c08f823904c638a46fa821700da386470480691c022c6c8778e0502fa1f143338117265d098e0e090ef1be1047e706811f04c619f47164263871a02140c483f11bf1047e1c68085031237e4036806b00d237d4706800b04c61f44109811f1c0a1fae0f28e1084c7162c7048e191c1a002c19184ff063207046f88197225638b4133824304c616c4a3585db074a188c70e9335082232f4a01875b19751f461c68085031237e40358e091c1a012c3bc8e2d07e316bc1f847798486516c24c454d8b1616bc35143f18d2a17a40698662871b02140c48df900da38640358e090b5a37d47068e250396387434783b101963852131ce011c12386427f8319063e141471a82ef0962121c1638c8e83bb0fc440b411f8412047a0c4c0bb01bd047e10987eb1c0902ae0a7802d285e439c71e40a38cf227da044c0a301120eac1e08fc481473e847d683b51f5102267e483a91fed021605180070156021408f80891fc607848954089814602ac08f81dd01123e1c78c93631fe61c447f74089823e396c04480ab010a07742dd81bb047e028c7d280070bd2142427b840706460c442828233115a08f40e89449071a2eac3e4803f010e1fc45d4818906e618cc5d7859108f5077605180ab023e07747c3411f814602ac0b98089029e054408f8263038207840ec854d06da25aa2a6c54d1f5a3c7c7e483f5006e084c2c49383074e4c3c9c4454d8a1213fc27b85050d1e1e5c2a684af019620a42cf877928923c5a2a6cfa11e22167ca24857f21a9098e13187d10a9a1e5e1d883bd1f4115363e88263015602142dd81bb047e047c31d819d0a9a3e843cb859f00b2024420994528a9b05440a780ab02e61534013855f0fa20224131868f010a16ec0dd823f2852033c08f850909ee028c203831109fe0c6428283f5095e251441281d10fe20d8c13d8f1902160bc410484b10336000a2a6c7d10112098c34780070156028c042912b019e047c1918311008208cc2a683f5095e2094414884b0ef210cca248e7b08263c523e8c0ab014605cc04285bb029e05441b689e7004d153602088471326021c5d44263800e02ac28484f7014605cc20380852256033c044811f0646053c18881511f5a0fd4131836d004e010401f82331e3e3b24109858912d1098e74c8fad029e05447e483a7082628144c88d5a823f0214003811f04c644ac7314263811202ac042811f0b7606ec11f94290146001c1318593008206641788e4e84c7394c1de868f1c8607447298e4f1e3239cc2ce93e704fa221a08fc0a30156077472740858a12028c05584f702e6101c4c6811f06220c8c0ec8233000e0214131411f931a028c05581730112053c0a8811f0a9a396c7f58fe30cf21f441b690f3004e08fc020823d03a251249fb87c88fa326342a68fe31fd6028c7d28e5b01123f041d594ad0fa1153605180ab06460c642a680410b06257a2a6c089014602ac4c6811f0a1213dc0b98407000e0c8c188823304c615342e089e7810e4d022a6c50909ee101c2a68c47175a264c1fa8e4303a2398a4c9cfad03a23c422a6c54d09ae0fd40438c41074e0ef47e444d79f4210447da4263829e0544013855f0ada1a7c319411f8412098c08f88ac84c70104a0a411f908e047c1de8e6304263c7a08fc173108e053c27f850502a2047c131836d0b82009c014803f1326084c78684d71e324c8c9a083d10955264e7218e631cd638f42c481d10d1e166c9ec882b08b2221472f934507a205fc0808a96823f211c0a781510702047c7218e630a9a07444a38bdd1323021c013411f84260fd478f8f25023e484a4c6c0a301560c8c18c81e10b6a257e85681ba915b396c109823c908f22b472947ef882200161fa800481571fbc05542638a1213fc27b85051cae084c78b40ab8646264c0558089000e0c64132899104c652fc1be884711aa51243e59347095e52ba46ace9904823d0a423cf05048239ea1bec5e92775098e4c883190646099418889930466098c4af88d5014e4e144c64263815602244c88319064609941be8311132608cc0518509029e13dc0a8840713ce098c1d28027108e210450182131e220ef478f4a03810a2e9a423c50909fe13dc28288472626280a4f3c0ab0112264418c832304ca0df418889930466028c284814f09fe13dc2828151080e098c01389e71082))) (q (ReplayFast.packedGroup 6 0x1ac46234e9d8112070472d84d3023e0214037807100d244ac03e8993010a012c72f81c91c963a0c1258091282e3d7a72fd4c11e55311e2c58e5e8cfb02240e08e5b09a6047c33e8edf03923b742da8e9c8cfb070472d84d30112047c27f85051d3a16cc2da85af0962264c62387470cfa1362623c5051cb602240e084d3023e3a742da831f06320bbc27f85af132616cc25887470cfa4cb45b7467d8b5e16d42d980890382396c269811f0b960c6427f87551326311c50a867d1b853b3679781c91ead3a7672d81c109a6021400590ef0b16066400d831106320d8c0b8858b063e141415986b11cbf50042ed44d3808a134a72dc58b0112070427f83190a0a21a472d8e1123b638048958e2d055e4cd470e8e350e8e3a748b28e190962397a74ece350e2e388272dc08910d2070472d8f092966476c2c584ff063244ac1578f25266a3ca43a38e9d22ca1c5c78e4e9d9e5208f47928edb0a1213fc27b850509623c5c72fc487082236e272dc1c1039e3d5c8958df1055f0c8c18c82af25ae3c626f8c31909fe44ac99a8f7b1be21c3c7bb4df19ef6476c2da858b29524f7c34a8f730e8e311c1e787171ecd311e7b98f7b1dbe13fc2828f5f0962280c2438db890d337c47958f09038a3832269c5930462065a044c08900c62102044ce5f10d2396c04481c11d3a0f54a07806100ce03742698f871d0e3cbc7c18f7f074e311a74ec03f01120704733808d00c2019c7c58f871eae3a1c7978f83075e311a733c083108121a672f8089038221a473383d5011a0184032806701ba134c75c8f871d0e3cbc7c18e4f1efe0e9ca088ee09ccf02247708eb9026e3e2a72fce5f01123e3a72fc0891cb63d5c0e58f2e9cb701944204e4381ae021271ec24b082e38a6a348b4081130704191831909ee1414044884100c20194033806304ca3b7476f8e791dd2072c0e182411dea3b6c89582b726c63bec7548eff08f6105c7728ca588ba32ca4b4c3d5094d25860d982ee81130224434c00b007a021233dc31109ee18d431985910e7d057e0a781510ada15bc01340898112043c0e084ff0a0a2104030806500ce19ec2c5886902be0f54a3584b109b1057e08784ff0a0a12a40c0815f0386000a434d12b0b16019c0328061104e020ca35484181ba0212413c4ff021e14142588319064609947b18e831ebe3cac7b98f7b12d2092c3f6c487196919ee4208f6b0cf63caa044c1c10b260664044819684f716dc33140898462021415893630b2605c40e084f70a0a11ec044808304f502260428083010a019c04444d38a1213dc203808500c2019c7b18e831c963d6c7af84131cbd022608784ff0a0a0bc426d84a901122dba13dc4f70a0a11ec042806700ca0184025801b0412043c27f831f225651ac25886b10bc219ac309857509a616640af8827297e09ec3f68667270e06a41638ff31fb242a480148278a1213dc203808500c2019c7b18e831c963d6c7af89691cbd057e79f81371d6105760ae815f10d1001e0038fe682430eb49d540cd829e05440b98073004d001e0908e9d019a3c840038e670a120c8c18884f702a23ec4202803b104e3f3420983a7046a3dbc05c8961001638a40e780a91f264e5c7a3859f0b52401c81081df1e31209e0668f211f62162401d84f70a1210140908e9d000e399c188815112c238a41df804d104e01fc3ec878704124c649a280b925da05fc0218451052a3b3488b901b263618e24b0c3230622054401e82350171209e0e080cd1e4207140e98f47200e390c7c947d98b1200ec3e3c7c7270503360038e67029e05440b88045019a3d1c3ec8961004e3ec41b68fcd00be16b47b7882701ae38a401881c923f5209e0038e6702a201140a789611ede05c4013836d1f9a03347a3832306323a74132882692c3258477c8ca51edd25864b08fcd0fb203347a3810f02423a746238f6e994b25847e687d9019a3d1c03480631d3a38a40e48d70988f0c8c18c80bb0826090403a8265010632624b0c04b0fb203347a380071cce011428484f702a2019c0368e291d3a3ec42028031017208247b782410392154403f90070f12163c2d987f104f219ac7c981e50bb51f6672d87d900ce311a3ecc0071cce01140b8814f02a2329401340cd819a258471480650fb232961b68c479f620e9c7e649619c7a0336066806b00ca01cc0378e9d1df225847b78c471c523e4c15b81351d99311e714900703aa3f3420983db17b925860eb8f92819b001c733804502e2053c0a8802706da3f340908e9d082627bc06681d903b60f6a066c151029e05c40038e67008a009c1b68fcd1d3a104c06e8f931e3203344b091db07b525861b68fcd09fe14142588ef9090e28aa090c00701b2399a003c0a1194a3a747868ff7188e38a400381c91edd001e4b08c471c52329474e80a11ff6401c003802b00a201fc3c293870cce1e1c0b6850909ee0284205806d00d23f3477c8f9306ce16b4997838f03ca048c0908b2114fa02943b84ffb988e38a4015805100fe1e1c98c84af1f613fde7a3806b0109258679089611f613c366238e5b9c7a38a24b0cc471c5200ac4b08f6e9ca7071403f4c47994a3a740508c468fb3053c0a887d8994b02847298e29194a104c7e68067000d329672d8f470176142427b80a108160c8c188831904723dbc1328241157632940538c249cbf) (q (ReplayFast.packedGroup 6 0x4f94444878726320db404480071e563ccc33e8eb10d1e17a42dc911727ce3d3c2ce85911ea61aa42ba41478afe02243c3934502fe215419693e511121e143338147216637d42388def0cee07dc12490228cf33c447848f050afa1a3c2d085c887e30e3415c836d0112053c0a880cd0cf20fbc3e587ed00fe1e1c3c293190cce0fc49bd8f111e6605c4435802700da3a2a3f6c14f02a2012c028802702e23c123e5c0ab071a19e415c836d019a02243f683ef01121e1c9f2931911120fc49bd90b31e6519e615c836d019a0e34055808902a202e4104867910aa1f2c9f287ed80fe014402680d91cfd19e60038151017208c41b680cd01123c24782868f00a2168403f878527ca199c444886b08e24f9c33c438d85720db40558077000e00a4018802f005a03341c646799d1608fc620438d9e223af42c984d30462066c15881f0857302ac0448007057217a41c68679005200c40168fa50d1e1fd475e85930462066c1588f7e8cf322043f680a10112001c0a88fc100a601fc3c39319175e02e411886791f492ebe1f78ecd1f4922063f6808911021e1c03f80531407013406c8e8e9103028404480070a1213fc27b850502a24c649a2888126f60fbc05c82090462215433c8f16910302247d0859f272e036444047ed800e17a405880b3008a010c05080890fda1e1c03f805300a2013c79b8ee929963e0a3f6c089000e4d143f68ebd0fea3c44335857f02fe18cc14d85911f711fb69a29319011215f497686791d823c54394c0ff02fd19e62be83650112051c029859f00fe4e5c3c293e5270e22241c787ed0e521cac6f6816b0ed90e3604480071ebe014c2cf87cf00fe1e1c9f29319268a22241c683f127461724335867a87e30fbc7b1937b1eb50e360448007041208c442a8f08857302ac044814f071a0fc415c86791fa23e84415888927ca01fc025804f1dd253240944679814202240a380530b3e4e5c03f87870f0a4f9498c938711120e3c33c8df30fda3ed240cc20901711fb629a859f0afa1e4c9c483e3103119e6044841110563e9215cc089000e00040148031005a3ed433c8fa10fea3af411882b91f7215ec8578fa487e302247af8f730b3e1fb47af438d81120e342d083f11ebe3dcc3f6ca03272e1f3e0188f5a89af0144005802923f50fc61c680ab07e23f44044850909fe13dc2828feb1ae203649a443f18b42014404482430cf212643c587d30a9215f43b7864f09ae3e921c6c0ab00ee02240038f2b1e6e3d2c029867927da3c142c984d3046201140f8819b05663d3c79d857b215d02ae04480850fda1f3c03580ab07e20e347238f371e9643ac79d438d811202143e7806b01561fb41f8838d29721684042804b011201fc3c2866708e22ebc1218f5f188f280c9cb4baf810a012c04485a100fe1e1433381a705864e1c18c806909fe3f4477d8861071e40ac23f93350e0d0e36042804b1ed6398c7a1900b00564e92055c0ab000e17a404287cf00d201ac3f68089071a312c5d78fc91e863bd4430827b20252ebe3f687cf071a02140258089175e1f549f294b900fd2ebe04487ed0f9e02ac1c68c4b000e17a4042806900d6504c13d8baf1e6e3ba49f58fd8975f02143e7806900d6012c0448e41188e00ac03f8785270e2a5c3478f3b1dda21847f94a979dbe21747bd438d975e3f8c1dc8fc08157001c2f480850f9e01a403587ed0096393c1c680d301550e3633580850f9e01ac3f68019003601dc0448007293215d42c9861f07b60fc40f7838d152e2ea40538bda9c9f19ac04485b7188e3f2472b8f371dd23f047ec802b0796407c9f54c47811239040158e4f188e3d0c77a88612025393e2cc83b900fe1e149f2938711124f9c9ea8edd1dda16ac7804e419cc639047238e7307722182055c08500163be401580ab1c9d3be6044808500961fb43e7806b00d23be477f8c471e86517477a4eff8aca001c33585e9010a01a4035804b011213fc18c83b90b3e01fc3c293e50cce4e1c4448669071e17243a8857b0d523d3c77f811b279d3be67e48e571e6e3ba47e0802b079601fc3c2866727d63f6438d86a91fa93b8618884f71db74d9427f83190ea13b362be93889d3b06b43314e5ba6ca18ba1f8c3f10772311e1d98fe287e30fc47e44a159cf64d447924993882e4e5a3f6c08500ee098a3e4c5a7093206941258e828cfb3d0c7a5882b1e65098e03680de8113001c0e0826301121f2462384d3010a01cc0e082630112311c26980850cfa1f24035806f064613fc18c8505132607547e48ef51d32396c50a82af04d6402c2589013048a1fb272dcfc908263f8a4c9c26301121f240e08c4709a602140378992988f311c7b581d31e11311e0ea81cf1e3d022613180890382047c7068e2509a607447024a1584c607043e485bb0cfa042c4c981d5039e3bd478f859309a602140058199056204d4764499384c6070476f8f6b03a63c242c984d3010a002c9e181351d6919f67c781d51ead098e0e08e5b09a60214044811f0cfa098c766467d8cfa07042c58e5b09a6021400581990096022408f84ff063244aca26946b055e264c33583a5266a0bc43838395142a311c0e48e4b1ebe3d8c9b88f5a988f391c79d8f3726e23cca33ece9d1cb607042698085001643bc2c581990036022408f8171063e141433e8f7b03923e747a982b30b6a) (ReplayFast.packedGroup 6 0x1a5472d478d81560dfc2558f5b00623d8c00380b702663d7c1f8805301120c8c0a7831902a247fc0af807f0f0a199c9c3888d1e5605cc01380d91d064d442098f73128e0e2c34a866308fe1e6c384437f9eb600c40998f5f07e202247bd85a906fe19e66238f7286ff02240998f5f00a6001c1f88f6301563d6c018857f06fe3dec2d485e90d2a4e5c209866304c23a0a1bfcf7b0b52053c79588611dbe0dfc23f838f025220cc161939f265d15fe7bd85a900a601fc9cb878508264e1c7418069152d12ae05584ab1eb63d8c00381331ebe0fc402980890a120c8c18884f71c96101c44b8f73284650ec11981e51ead12ae099807707b10fc61d98f62826704cc1f88f5a826704cc036836d016e033479580510156022400384ab1ece0f3c2a68f730f921f543e793be895704cc038857e82670db405b80cd0156053c0a880271eb60fc409984aa8aff04e476f455587de2062255cf571ece060462841339e560c6418f855511220f3c7bd82ef1dbe0b1c4e340b782663d6c05b83f1877e3d8a05bc00b026602ac00380b707e23d5a05bc13309563d7c0058085005202ac04480071e5602dc7b9920301b23a0a05bc5b3001602dc04244ab8016021409980070156162c04480531eae0fc42558f2b1ee624d443b8e8287e3077c78c8df08267002c01480ab01120c8c18c813307e216d42bf82490cf209ac0dd81df1f063e5c74385a5132519f63c38785268a4e1c9d585470b4a4e0c79246798016198606c80848aff02ac1f885b50016021400380b78b1617a434a80b687e30fc4099800b010a001c055858b011212ac0058f331e6e0eb40148f4b126a16944c98e7e87e304cc0058085000e02ac2c5808904920fc4255c5e90d2a16bc05bc4ab016d135e2d688b6895717a4008801309070c4427b8edb0cbd0fc60ce8029001624d415c8e8f1d2611b475042b980a2067403f87850cce4e1c24c8ba726da3f42124c249075a0efc7e04249a8c23e82099c00b010a02ac124942700a216cc02280430052002c003808910c604cc15c8ead00fe1f643c3878504124c64333921509320fbca118ed08573218c028804500520224003807f0f0e1e1498c866709320ae485893891e3a3ffc1f787d90412508a15cc0450112001c2a38589034a3c9411f80110026162c18884f70bd21a543308edb016f18bc05b8630826704cc75e42498156092415c83f1055e04ec7c542af8a0a002c00384ff055d0fc6055800b010a09240038043057213fc2828eb9055f077c8ed889d055e12ac990438d80164c4a15cc00b284d0926055800b010a010ca67414783be4592099c13b1d8e3ea2055c077015635740558fad077e3f8a055c08902663dac7d6803104923d0c15c8fc9015616b4028807f09ae4b543c240ab826609247a1805101563eb401880770112001c0a3807f1e3e1e1c2c984d30462066c98c81f105620acc7649117201d0ae609982491e8601440558f6b1f5a00c4044800702a20ae4005806d028e3a6403f8f1f0f0e1e1411893190cce02e4a3a83ef28bd0ae61b681330156053c0a882b91e3e0dde0b88045004d0ae6055824902663d0c04480511f5a00c403f8787268a4c642c4814725da05fc02180ff1d91092609980ab04920db406682b91f1e013ca6242b9826602ac7d6824906da03340228f1f0b12010c76480730062022403f878726324d1424192ec84933eb40188089000e05447e4805304923c7c118804501720fbc03f8fe30f0e4c649c480d90a8e3a6413ec413272d09260298fad028e010c764858900a600c4044800700fe1e1c3c28f8f26324d149c392ed222e05fc228900f052a164436c86a920262174a6241479f5a1624018808902a201fc3ec878704124c6491680b8826704cc0a380311f49051e0998fa502660ae4044814704fa012c0368f6304923cea13ec14702663cec0288f63011216848fd82499d26407c43541bf80a21e2a0a3c0ab05720db4066804302663b0c04482b906da03340558043008a15f42bf8133000e051c3c39319268a2ebc88b81bf0bd23d8c11e8fef10aa164410486330cd619f20a3c36d019a010c022857d0afe01cc03f814710da06fe7f5882b1ec5051e0268e9282670ae40558089071a0fc40058043008a051c124868f026621b4a66857d0afe20ac9f38ed10b3a40ac7cb82dd037e08fc1bb827d10490dde4159117103e409c9fd83768aff002c442888926324d149f292ed00fe013c2418ea929963ae2241c729184504ce347804500860db4044800702663c4475e8e8b0afe013403f878727ca4d14444817f0b920a6c2ce859b1f723ef433c8fb482671a3c005804500860224099882926321e34442807f27ce0134027859d1cf23a9c17393d2826715f4347808925da120c3c3807f009a013c2648e7902663a5a241c57d25da02249a2848311124f9403f804d1cf61ca473b4483a68a15f497684510112001c9f3859d0cfa3ab476c817f052a1b042418ed48cfb02249f3859d10564d142be92ed06da001c88b87291e4a3ca479386798bd21aa42c893a6849302ac1c683f1008a010c0448f091eb64e8c75a80d91d06013403f878726324d1439492ec828f02ac1f8804300160e3415c8089028e01fc028804f1d623b7409994d0828f02ac1f88045008600441c682b9014202249f288890cf2092402881468493)))) (q (q (ReplayFast.packedGroup 6 0xe447e08e8f0f2e0e3a1c8c089045a01bc1c880610b3e0fc474983b10d1e037471c80cb1d150fc6044822d00de0c64032832300c209941c783ab07623e921c8c31900ca0c8c03082651ebe3d8c74183b1071f02044c8406f80de3f240158e251ed6022419183191fc621040328061071e263413288d5082602045dd422d9cce08b21c7c06500c23d0c6b88e9886ff017c26b427d80be21da116c06f07b503a688b829b216902ae06c8df880df00ac0448007062213fc18c84f700de0f547068e191c3a03a434a85cb0bae4cd471680ab082205cc4a38c030e8e1d5c71a940b180103a6015806f07aa3834003808901d202ac2f485af04fa08b215cc5ad00be199c9d881a484fb00ac1ea826381b2047a074c02b00de0f54003858b1c2202de2da94a880df001c2c5806f27fe01bc003858b26fa01bc003858b0056022407480b704c602042f0426380560224055415f807616249c140b78056022405b40e986460c641338e0d1ebe3cac25580e9010a00f42c185d881d33d7c02f8f7300c2018c74187c91dbe105c12587d5168220c408c839080df00ac0448007064613fc18c831f0a0a1a5499a806f0b6a16c42e6826701d2021408f806100c612c4177815f297e209c76f415f963a2f0c5de89e7176903a603785b5000e1a54015808901d101be003869500560224037815f016f24d405b8f5f1ec63dcc7958f5b1d06017c1d38876816f02dc04241e1829e054449c893b004d057e0af808506460c6406b81e104d606ea0afce191c3a38b470a8411074e04ce5ee81df1c2101be003869500560224191831900de03a4032806b1c1a386470e8e2d1c2a37e4135896b074e091464c40e9816e037470640b781ba02ae70c8e1d1c5a385470483a708d901be003858b0056047c04085de805700ac124807700de098c042406f81b2001c1b680b7019a02ac191831904ca03a401583a5015648941b680b7019a04cca5f83190646099401583a509fe0c7ca70886329ae48743aa82ef00de0efc7458ee51f7a1054071c2c7191501be7768ff3058e1d1c64a402b81c601bc00380ab005609f413c8f15016e02247d08a0302bd09f603780e30056001c055827d08fa134a13ec0e300de3cdc02881330056001c05580891e2a00bc03f87850cce12647e885e90d2a16bc06c822d86460c649c0415f805e01fc3c3931902a21f642aa921481c700ac06c836d016e03340718051009a39fa071c31906da02dc066832304ca04cc0a8814f045a009c0b8815f005602ac00385b3011250c4071422d805602ac003836d016e0334099808906460c640a8804b00da099407494bf01c6134c11881e501720fbc7bf803100fe1e1c3c293190cce22649c48ba70a8e069473f8f4b0a921a4420a864e81d316cca2240e381d2038c7d28ba70062407a074c1511e4a3ed401787d900fe08243c380b926324882071c1510cfe038c10480b907de03a424c87d30faa212c9f2843300fe10540188e8a81d33c14799802f240e4852071c7791e0a1f64799402b80ee02141318089026601bc04293850096006400d80070156162c03b8e57005601fc3c2866701be01ac79b84991fa217a434a85af01d101be03794b900de00bc01880e31e2103a632f822d0c5d038e00380ab00de00c4099808904f23e947998d7101b23a2a037c0e300de014c1c08133016e02ac044800701d209e406c807f0f0a4e1c50a827d108e25ac9a88fea84fb014c044807f0f0e4c640a893970cfa169410480b907de48547da427983b6134a074c0d909560e049cb884712d60ae479d40e380de001c055858b0bd21a54071862f016a18c2071c0ab0b5e001c34a85e900de014c09980b70b1601dc044832306320544071837f00fe1e1c98c8663047e036413282790172433c1f7838f242a4e2473d80e90a8e09f21c7c053011201fc3c4884b000e162c2f485af06fe0e047d287950b4509e60298089000e01bc03f87890fe204cc104823104f204cc0558077071e1a44074438f80a6022403f8787268a0e0400393830fb2151c7d28795272d0dfe00d93ae81c716bc34a85e90ae215cc241406f800e02ac042801b003201bc2f486950b5e120c071422d8bd23b82071c085000e02ac03780e300d6162c2d785e90d2a014c044807f0f0a199c19183110c6208cc331823f114e44ac0f28f2e81c716bc2f4869506460c649c0912b0b5e1a542f48e9d010901be029808900fe1e143338787010a0d9c09980ab0a1213fc27b850506fe0fc4037838f0a8e154c2d28e6b26923bec11680910ee2038c503438f8a1213fc27b8505272e0e3c9a484131fd50e3e20884171d250dfe029807f0f0a199c042806b06fe0e3c2088b1e871f014c03f8785270e021403584ab071e01a43338f4b22c63bea255c5a50b5a3d2a1f8c3811cbe52fc453437f81524e5c2d28f4a8267001c055858b02663dcc2d7837f0d4504ce3e781331ebe0fc404485a5188d0dfe7b180b702663d7c1f880ab01123d6c018837f0b6215fc2c1437f895602ac7ad803102663d7c1f8808906fe1e343e58e8300d63cac2d686790032006c003858b01120c4427b85e90d2a15d49b286a90c5e18c47bb83ef041208c42c28f0927124c3c9c147cb8032006c0188f63000e04cc7af83f100a602ac2c58089062213dc209807f272e1e1c2a385a526324e247b983ef0bd2) (q (ReplayFast.packedGroup 6 0x1cdc8cb4a97917e1ce252dc229065128562e68574940f0c7411949ed81f627b2501c5db115616c43a749eda5a24bc24f3c8090f59271e0cf905893274d6ca39874e834701940d147df86ba1f7a4c8c1170599263629e936e927703bc49d48a5914a35424b5c341114d24ee0508152926b184490848d58dba18ec3a448c3830608da3efc65d0cb61f7a45bc0a102b1229e3108740914b30540cf8cd0913b05dc3f5489983fa0d7432c81810f9e16fc2f1485789de215a44bc31505752246399820106511ee63dc8738911b053c14492e885a7093418382d2910343fca28923290ef1f743d9486d9582067c54e486b8da60afa431c53b26dd2186291840490bb11749ec48558bd208d2423d1fd1b7520ce08d813e904f0c7418783230f95207e6a3811916cd207614586b09033296c52f85748feb17fc62647ed8a3a148457747eb8512009a3efc33f25d24bec14585748fb347f41a694208fa7196434f47298dfa1ca23e7c2670f8a09aa103c3e707d2081a3e5d2fb22ea0ca23e4c04521dd01ae0358f188f8b01aca1447ab85160ca22cbc6d10b2d1e6e2ae85590e111e5e19492fb040215d23c4c33f0f111e560c782368f271eac42f41b780ca06da3c8c1fd067e001c97782328f1f0274103478d831a08da3c4c2350ef30a9419447738cba15d211dc2a504751ca637b85748e43045c0b046b98cb64842351c1230a6e05920c5c18b03e519f60cb804107c1193635c864c8cf720743ef467983fa08d2329c6530cae15d2327c3a726e10b3e1aa82ce80b70ec402d45e780ae230a2d1c5a11755167619994968a970edc2a545838a1e50622bfc3b1215d15562cf879281970ef40654551877a15422a9c3b128b1048602981208a9b108ca4945498a6e528228bc32f2451141602b947488871cac2f3428586d6110a0a6c16f050902560a6809489af05343b944ab82de1e42254c16f0f1d120e199838e845b0cdc116447d80764852238c05f114d116e2ca949e87e300e488b43a1866a50221cac1cb27f1017602e885c8723105c33985a5048a179432741518b260542073c1e701cd0e3e28f949c871b06ac9e243778692045c0b087bf0f7a1f9c40692e4863f4da40b242d18a6e04640b242cfa5ee0d8a157c3590f35098e1f1851709d9025e133826b012e496a116c52102b10786316874083030d7432c874e82a30114118819a82671644385411f85a20c0416740f580a211c2074d033038640c2071d0e121ee071481a40cd899e13349f040ab829e05441bb40818b72197a02dc05f215d00ae22d81a4800f001c19183190056016c0408e0d1c4202ac6fc8e1d01c603a470c85b31c2a0eec0668e0904ca090408f80f51931047e20a94451c5903d601580811c1a02ac6fc80cd1c12090418c832304ca03a470c836d01c6047c02d8007029e0c7c0a8813301ea05c426981e5004e01c41ca8e0105d238a207ac02b00b602040748e19063202ac19180cd04ca38346fc8e09048204cc07a8089030201c41ca8e011682046465a418186320c8c13281e1030207aa07ace151c4213dc28280f4826738346fc8e0904820c641918265023e385471084f70a0a010c07acdfd08ee116465940cd80b600ac04080e301d238641b680cd055e3842074c0e3010200ac70e80ab1bf2016c7108e0d0112104c1d78d711c12388470e83af07020f6409940e3810200ac70e80ab1bf2016c7108e0d0112389434783c701c6386420980590b3e4eac4528e1481c7016c01580811c42387471283c71c1a02ac6fc808906da038c0668e090aa23852071ce211c3a38941e38e0d001638541f0855126623822055c02b04c6020604080611c850206040884100ce016c0558fc51f820eec7d040ab81563ea41d78fa481570ea41d38fdc8103016c0448841064613fc18c850500ce020c0328063010209942548bb728ee01be76f8edd048239e202dc05b00de019c420405b800e00ac04480ab074a01bc70a83cf1c4a15f41b6805b019a00a408f80431bfa011470280e91c62164403981731c1a3874347814f27ae02cc0718e2d0b3620ac9ec888508a24d140bf82950db215ac34f867a81c700ac08f806f06da0224055805b019a001c1d28e15079e38942be8029008637f40228e0501d238c42c885e9274e1aa4390405b9c2a0f3c7128e0d1c3a1a3c1d28e090b4215449f38df9110601b433380e30b723104991823f0942069402d8e0081c701b449a40ab8056047c00380ab1c4a038c70287eb09a5038e015811f01b200ac003806f0156389470e88911c02383408f836d06460c6418f8df9045a03d4716826b082a0914989921d00e638d417780e31c1108b64488e0100aa001c70a803b0b120db4044820901624e0c06687c51c12199c24c854d1c5902ae6ae802b023e01bc00380ab1c4a03641c68df91c3a38341b68323063203347048265048215347168415193102ae015811f1c3a3854706806f06da022434780ab019a382406c85511bf102ae2be800b0722221441585c91c5a16741d0849f1c6901be1c7802b045a01bc08f8e6f1c2a15f470c859f1c1a022470e8793110a220c9c380ab07234d1498c857d0052010c02292ed1bfa1ca470240ab8056047c1c8804b01564eaa1c8c3910157104c055438f871e21021c8c14f02a227b44f78026871f01bc116808906460c64032806104ca) (ReplayFast.packedGroup 6 0x11be145846ea22f0f1495250a99c2607547c84c47988e42a2875d0eb255a0eb495e50f782ea08d2879c3ab210143ae1dc83c5254143a62c98636a1cf17d400350e58dd246fa86ac0fb027d41c61a68c9485570cfc15550658682523c3a15059a3ba48dc0e29064988f311c83881cb20b141c66239070a1a3149c202505d8aba537a829d0d120ba070c82950d1839e07248e650cf8562433a859c17121650a26059802682070a24081408f8b26023a867c2b308f542ee28985150a222bca237c6c9243d11ae237846a8f2f0cfc3cb50b58f5e0562859c17303d542c619f92188ef34ca40b242ad855a1de2857c72f050e489a856c59b0b9142a69199061039a4992833d2e126dd1fae97d87eb06510b2e1a382ca90d7399c4355057a326419409a9142891314b424450358ae2159c3845033a85a1a8a123c34d0296091a818c5710abe1b62708c0a70c023844241502ba3ea1d1c8fc438f814e18041c75027833e45e2811c6a31a1d3fee08c84c1069a3fea810c34d05a1405e1389016a03f1644319501b80fa2dc280bc1f7049d404e0bd8277224d403ea0f86db08113d4e27b8f530111402e691913ea00f14949b5873ea007132409f87a10f4620243d782cd05f638027ffc4c102323fee73782d09ecf1b047b34ff78f5a1ff419780f90a2e0a8428686b30e7d091e97088091026058412382c89ef70ca416a8264903f3b0c40f46ab9ef61aaa7dec3491f793fce33187529fdf162c9814fcd8b2a1b527cbcfcd1f2e34627e6c6bd1f993fae2c9819a9fcf171ca464fe3a7d247727eecd070972343a782c3491e093f660a4814b15193cbe08b8f2e9ed703e47b54fd5982605ec6364fd19a4610327e6c6bb1a0d3f26849941f0e7904f609e81648d5b16f43564fc581fe4bc27e0c98d0dce3ef63de880d13213ee61a483511aa53ed60fb832d0fed264614189909d930cc439c45418ffe0a82285c5410a150a663ed87f7053208723fac7f51b3e31bc3008de48feb3b242fe87f49d933b2463646ab8d561dca7d8c343065128562e98a149f5b08cc2f48fa98b2618ba7b3c32f1ece3c427d2c6170c521ca27d0d42d0a2d3e76291847a9f2f1b046e74f9383ea08ca419c4c110653e3e98485168f6b0a0c3da4f0d865e03e478685169f17188c7c3cef50e793dfe14782ea889f113c3584bb58dce2ed27bdc571004a0a4a7b9c5f51edf1acc39c4f6b81fe2c020f0c34303c107b60b8817303d93ca618382811e513d9e0808efa9ec7199c2384f5f823204fa7adc5d70d413d5e35487049ea717d4a364f4f8a4a1cfa7a5c5251b993d1e19e873e9e870d4c17983628d7f1adc35f85569e7f1b0415048778b6615d21c7d40d10ee0e3a79dc5f50a4a51b279bc8010ff53cae68b875d1a3523561a8853d06aa06ac1798f2b0f8223241b1830d061e0bac46a82669e570bcc1a8853d0a02059405d810f1e560aba799d1fd18ad3cbe1a4880925c20b240b0819d01760992795c31d071939ae73587b0813b097404e4f2985d606741274f2584ca06741644f218f52201278bc5931e2d3c7e14683289e3b163c0cc4f178082066212ac5f50d41094612a830304a115962c685db0aca1b5278ac0a10bea102214fc7ff053d3c46197851b0202055a01fc03f02091a8e1a486a28eab51cc9ad87549e1b1ec4400829c9e0b048c29b82cd26ba0592780c58d0da93bfe0fa88129df74c241504ef9917a1dfc28b4a978a420cdc54b822c9deb08e411a8eed808a21fa774c6e70dd23772772c98d1dc350b424147738cb61dca52fc75d14bd3b7e9bb8e9c9dbb14f41a8816498930d0436785250e8514061a88c48881b148c206850108f53b6e74e804105753b4626784c91ae53b263038d9c9d8f228c3df4ec38236045c5c94ec18ad6158c3844ebd89a211149924eb5a8f21d3c29f8eb18b7e1c22756c17502e6099a753c53f0ea93a8693391d5043242ea74ec2bb1cce065a74cd301032d3a5e2c986309d2706bc1344e8f8e6650aa745c44509a23a1e29184749d070ce499c47ab8e621eaa73fc26b04ca16eca144e7b8a464d3204ec09d27b539e62648dc68d6b1ad43b64e778dd243a2739c44508f51136226850a9cdf1ef4735c7a5027d399e15d8595057d398e038812e917722ec39c4e5f83ee38c272dc75d173d395e3ae8c70977b14dc25c8bbc9c9f353c8e58dd8827b1ef43d2813c9c9723243a44e47840e0ca2721c877044139060fb821a9c73146c07d84c908d138d61a3834f1aa538c632087d89c5b1d745874e2990ee086a54bc7b7152d38961ab83629c430d341a78b9e9c3b16442c68696926b194449a4e1989de11da70ac50309ea11da708c7b30fba087a706c1f70fba086a704c6e908760c7e29b831e9c0b41440a24e018a3638026f8cdf123be48e48334df19be207340e991c29c0303ec0ab42ab863a0aac11a4dfda0a205526fcd1c106c537d6396833f0f1208d427b82b30e8537ce609875d182d296e19f82a514b537c682681c720ad37be07d92f09bdb159c2b6865e9abb004c0128106996720241644c5198a2354a64cc33f0d9a18a439e4c518eba353a625cb9f0eba2e6a623c1d503924912620cba70f79308e19b92e6978716d40f94bbd88760c7a5ddc53f28f12ede2f48788976b1b946a34baf875641fa5d5c2f506c52e9e3d28142963f1b741364b1da336))) (q (ReplayFast.packedGroup 6 0x62c2a78ecd0a8e15dc49f804f0d06172444293190c123e02027cfaf1dee00c41f9804f298524fe03985c1127e3d5242ecf911f023e6c75d868310b93d562e0807327953b3611880f50dc7075c7c2460980624e722a7c0f503ae153c2c98f948a9f08c407a81d702e23e142a3c7330e620db48cd418b81ea076c0eb823104be1664048817103161ccc3988f950b2615d41b68f848317062c34486831ed9062e28384f50bea10142cc87330e623e041f98547031615d41b683db13d5151e28384f50bea10142a3854f00620fcc9c48825112618247cd86bb0d7a13d4397850319f233bc67386e308ea13441bf8f9e84bf03d40eb80911c2508c60488f551c2e387c07a81db01223d54713857d2412167c70781c10d1e15540658885110637dc98c938704be38bc76692d50462164c7154ecd8b761ccc39784130cd209846fd42318b3e1ccc39693fd25aa000471582311d99097e07a81db01223d54713857d1c1e07042aa8883270e221498c868f0b3e032c6fb92090e661cb4208857f25aa0004715825f1d9908c61189204a41303d40ed80911eaa389c1c0938f1c3d3d5607a81db1eaa075c7c8520587de18da7aac3b90b3e014c07a81d703823d649028f8086ff1cc439785bf0e0503d61bf92e501ea4c3c38d8f509d2f3a5c7a0930f1ea23f343888f549f9b1cc43978bac9d2f0db43998507064e13f427a81710e323d5435685950e3e3d4207ac09106fe03d4972930f0e3638ca5d6c5bd093e1c0a444c7330e5a00d473a82311d2d1f567dd871f1f5512667eb87111fb503d61bf930f01ea199c44187d527ca4b940e0857b09320f2c1e28fa6893316842e484991eba1a3c7d3449980a2482212fc3ef0b2608c431b40f580a24b940e080f5074a0f2c1dc825e872b1c447be425f9eca0e5424c8fed1f86097c74a40f586fe1cc43968fcd06fe4b9498192fd11124f94978805103820dfc972930311124f94441938709320e542d081a7058603d411f8fb71d1a2eb49f58ee700d24bbc7d1888f08fe4d3c03f802d1d7d2eb67db87330e5e2eb47df52fd8af6070402884990b42069c16180f5047e1724335931d0e224bf4018925b0f0e4c649899432a5fb1cc43978fbf25fa3eda98ec72f0cca40a2989c72d0e5e1b0435d875d05ea3482987c7310e5a3f32981c7310e5a1c6c7e68f78873f17241cf925a9f9b0acc7e652f18062496a972d2e506fe07940488e271e8a01447b681c125e2403424c87d527ca01fc0188faea5e30dfc0f292e51e8a1ccc398872f02e24bc41b685b90aea197c2c986a0a5e3079404881c11f964c0c4d192f0a607079404881c10b6e4bc680a8fcb1c4e3f947d780310b554b961bf81e50122389c7d78ca3877e3f9264fc733064a0c6c39785b904be099433449a38e621cbc381870508fe0b0c43b498b8dce272243bd357111d1c36399873106da21da2f3c7330a0e0c9c27e84f51f7e3e8c1b686ac86ff3e0404881f10122384c2f38f85075a3cc40e0832506361cbc0b8858f1eb21c342e685cf0b5e099c7cc824306fe328c31f8c9e8e1b3d6479881c10e660c94398831b0e5e15d438682671f32090c1bf89a3131618fc2eb899c8e1b1cb4397870d0bae27f43ab8a008e1b1cbc6f645e78e661cc40b8836d0bce3e442c788768bcf02442e181f083c70fe49c440e1893e1c32048d2f101c2078c0488f8507563e02048d2f101c2078c0ec81c10e660c9418d872f01ba036c13285e725ca02422f3c3bd1f11024679a8e551f4e3a347db80910bcd4bde97b8fa3077a3f0a97bc3ab07623e9a978c1e303ce3e42977c7330e5e4b92973c415191503860f181e71f22036c0ec81e301c23d643338f31072a3a22972c5b90cd103860f18f591106078c0ec81e7038203847c84bad8b6e19a2415c23f0cd1038607080818e661cbc7988f810b4220ac9f38f990cd60202070c87b01c23e0243dc59f0b423ce21bfc24306fd15ee2be857b1f7514161f98581175a10da0afc5ad0386141443d815ea5af015c0e5824100554b561d383f30b024eac00093889c97148ca23847a80571684015434f8a7a0d3c8fe864b0f82392a958c0fb1cd63802957c6250d39397e0638e5e8fbf1cbc3ef5283822e39bc9b74eed85663bb2931c2c3265d394e0178e52a4b701440e4807e90cb2194249488f8b5a4ea2433c3f9006e223c4335259a5160ea49414e1182f638427eacfd51a2d491e0bd91d4a47f0c5c1878362a47341cc8f981c5248d48d639b92589bf30cec6fc522d86ae0ce41b15229a5621cdc957522782aa48864218544a2df0ce48b78362a43b0cf439e423b867e0c7411d5219984650b40b252158a2e50b41685213867a229a908c35d0e9d0e6e2d9839aa407185490851ff818e48ba718c0c71c611f4602c87d08aa3072c2a846b9840a1ae23f6c5130fd9113e197948685230a4422750b58646001c2fa831104713ab6017823c82bb052c0ae40979d5a025a2d5c05f0b55416685a87baa0a7414c82c5067a0ce21ba847d07b077a423a8fdc33302b1005600a800b0171418e83181c5246947d647286bb11f541ae91f81c920d5470629885330a5a2e628cdc5c10ae943ce875907b21e6423a8bac3410e8545be18a830b0579458e0e181cf20b543de0b890f6a15342a47ac44ad8bbe51ac2d984ac8893414c93141038892040a8a1c07d0285) (q (ReplayFast.packedGroup 6 0x15d44ac875712b90de61bc807102fa03bc1bc8e1507020184027837f0b860f5c5ef845908ba40021bfc17d01de0de470a806307020184027846d17a611745ef894907b20f5c2aa8bac86f305f40318061009e0de41bf83f108da2f4c2c2845d17be25242aa9009175a2f122aac04f0e661cc4396817109a6164c73285750b9618ba236c04f07ea2fb422e901d113644ac80843f180c60de41bf817d009e167c1f883f501962fb4347845d1ef10fc60be806306f20dfc2cf80ef00c2013c189872d06422f4c1f8845d0e2220846048bed27b24e1c35e866b0d1e10945e48889242e0afc3868f2c86ff1cc439685950da50de60be80ef00c6018402784f50a0611ec1bc837f09a22f6c5f1842317b90dfe027872f06fe11b42aa8c0b08462fea2aac72f0dca305c2118c0288db2fdc3728bee86ff1654030804f0e661cb42aa84d30c5e18dc335820906fe405473a912b0fde40b21bfc7310e5e515c1bf87031eda3d142db846d20191556397900928ae00d21bcc4510b3e1a2c9ec417d80c6018402784f50e5e140c0be810d0dd6114423a893f0aaa00dc1fa8bdb128a2fdc1bc84d110424c645f78bf10cce221437287f1110e1b0c2cf80cb08522faa443c7330e621cb40b8858f0aea16c42e5862f00691fc6027810d00c215fc36182b71bf51b0e397901506fe1c1c9318f448aab24fc027817d021a140c27a86eb08ea018c396872f0aaa0fcc3618bf48aff167c34193e68aab013c086895116ba114403087330e5e2f842ab82b10ab2164c691900904123dc43478555110a221c98c87f125da00042bf901928aa19a25f0c04f021a2f4c4a88f95009e134c38d8e6497a7013c80e84d31ce12d762be858520212546228804f021a0e0415b8dfb16ba25445e284d30b0a40725aec2b70b1e018402784fd06361cbc190850307aa42ac5f4946b09620bb45f08bd316ba1bc47814bc580c2013c4a884d3178a38aa6fdc04f0e5a0fcc5fa87371f3524fe0be893f1bf63f925e2c0530062483249fc17d0dd63d94228893f1fd2167c027810d1fe2161403086850b92221498c943303c62f1470f4dfb856e3e22651cbf50d762fb264fc72d0e6e2f9a375c6eb02fa0dec7c44bc581ba39720f1c03703c524fe02785930aae3e22375c17d127e1baa5d6c58f00c2013c399873102e240747b88bad0aea16d42d78f4908da40625d6c94112920f5422b8ffc92a3163c03087330e5a37dc73480310c5e1a548b68e6c927f0fd41f9837b1ca2013c2698f94913740a42088bea8dd7013c031872d17ea1cbc361c75717ed05f6031804f1d8a1ad4361817d17da013c3968bf5261e1aec76b46c389ea140c23d930f1d751ad602783f307ea3b3c2698e3e82fb018c76286b50e621cb43698ec50702018402787330e620c4c396832102e23b5c15f866d0332004c02080450aea37fc1ed8e3f02fa16bc76946b5809e0c4c27a872d0642140c2c985951cce3b3c76b847b07e62fb45fa86c3178d193671581d51ee118fe321863f12a219346034645a62a15122d6d3870cce1ccc398872f12822fa42ba85bf0b6e3cd47db92170c9611c2038c59500e106a67d785850e1a3d1402f85ad02da0d9c27a872d0e5e140c077845d07e211ec4108667270e1bac44792170b6e11fc8068707058606a432586450d6a375a386c7310e5e16fc16e87048dd71cc439787030e0a11fc16e888f1e891b8e0e48f6c8cdb2f9c5ef86c31789182e12f8fae8aef1cdc8084557808e4b62137c71100e240020edc7150e1e4042038c04f0e621cb4086807083af2fa43ab8be680e33854369406180c201c40eb83b3075a3e9a0ebce1f074e385a038c06100e2386c7d183bf1f85018e027850709ea101c269840480c301c4027804100c23c7403192f71f95018e027806100823c7403892f704dd01860ed806100e2018c032801b074a013c39983250e620c6c190817104ca4bdc0eb8fc31d223ce47758f611f9609042c7946b0aea0bbc7ed85af058e4b9c7e941d783b601c497b81d700c60194030801b074a013c399873109fa13d4281817104de163c2ba8577219e155a2bbc55928d64dfa2abc55925ee0c6c192826509fa0e94190850305d23e241d38faf1dce51ac2d784b11d123cc471e8f9884df3ebc1d38fe483b70e940ed41d783ae09bc7e383a71fc109be1dd83a91f85075e7d18fa7075e3eaa07ac04f064a0c4c0c981990b2608e2038c3a500e2075c02780f480e301c40708faf00e20f34137454f8a8e3cb2137c7310e5e3eac12f8bad1f7d097e3888f81261e3eea125d02d0e2240a2118c5e50cda182a0ebc0711c2d062e3888e3280e30db439983250a0e1cc419384fd063613d4397832102e20d940c5857d078a075c2a386ad0aea16642dc8231009601c403680670732380c177826f1bf6382c71b8e2f058e092c0b68c8f191632540d486430dd6226a118c18b078a0e941de8e1f03b7013c87841d783160f041e283a50b2a164c2ac857d06ca4c7c87a804b00e201cc0338e031c16388c7158e331bf6168464f8e2f0bca092c0eb8fcd1c6d075e0b686a5058e155c9cf81a88317013c0708ca31c4e0e9407ac06721e103860b8858f0e190246398872f0b7a0382027c0f5009e0e949f88ecc809f03d402781d71f11013e0b880f5009e16542a382310dc5013e12f80f503ae076c04881c102e2) (ReplayFast.packedGroup 6 0x72c74040658e621cb4397857b0e15001607a805b00c6018402787330e5a05c4032817d0cd60de480c84d30b2618dc73682091eea0fd400284131d4610cc717857f201a072c7cc8f4d26c64fcc125457f8e621cb4397857b280a172c6b187571ac915ee5118757143910ce1c0873109fa140c0ea81c9201a3e647a691db0b6a01ac2588efd280a40b42438a0e86f3019407a805b00c601842c083f306f238bc018938910424e1c2198f7503923e647a682b723b63b4c09a8efc886738bc1c0872f201a0f6c2cf81cd1aca287c7cc8f4d0dca1c34816437981ea0fcc2fa817d00ca018c34d866b00c21ccc1928731062605c42c780e706fe104c1bc8ea282fb01941c080f500b6018c03087330e6213f4397850302e211b480c83f302fa40342c78f750d1228646d28d610aea16c42da902d1e9a07243728e2f12d2365a0bec0f500ca018c236901907e60e04030804f0b861a0c6c38d6108260f6c751804102fa15640cb832506260de606b823882fb170c1c0806100c635841ed805b009e13f42818f7503963e647a6810b27e612c477e902d090e365a032c0f500c610440be84330aaa11b480486771b0e018c07a838102fa104421980610aaa11b480486771ad60f6c1fa8e690af61564027832506360de403281bb01ae09aa2bdc0f507ea018c2368e69009e13d42818f950aae3bb423d86b5203a11746d6446d8e661cb47d4443380c603d41c0817d0822018402787330e6213d4396850302e219ac23684d30b2618dc219940513de28141ed83f51ca2155c9b1847b0d6a39c422e8a26886703d4208804f09a6018c399872d0b2618dc104857f00b610cc1fa8e4d03aa072c7288df71c924d8c2df8e710e2239d2219c0f50822013c26980630e661cb42c98637041215fc2be80610af64e2498c84328aff0014732457b8b26013c2698039006e38fc2ab8e50886710440308849086511b603180f50d2e05f620887330e621cb439781710b1e11b42c784110e661cb42da817d0c5e15541bcc3250636099c1bc455587e619c46c343799e923dc433f8243197105f6030872d0e5e172c6b687571add03d603180610e661cc4396872f02e23e9c0be8faf0b1e0de47d9862f0d2a3edc20883910aea16c42e580f51f7d0de60be8faf1f4e1ccc39783790cd619c48e88fb686f33e9c2bf8fb7082215fc7db85a506f205f47d7858f1f4e018c03087330e6205c41bf855507ee227c72a88312756014c2bd457f86f217d40be8faf0b1e013c39983250e620c4c0b885af0aea004c0cb8239009e033c79a805b1eba07242bdc0d71c2d15560be8faf0b1e05c47ae85550b3216bc2da8fb71e6a1794a1e45558e661cc4396872f08db15d41c8ca390eae28f21bfcd871ab628142e5857486f305f47d7858f1f4e01840b88e8d08260dfc41783791eb90dfe02c87310e5e4eac1c585990b5211fc3818fbe86f3104c39987310e5a1cbc425876f086a0e447db85af0aea075e51c875b147905f602d8f5d009e07540e58f811c2e3cd40328f1907e103d63a38d6e80b70184027817d1f4e016c75f810d03ae3ebc2cf857b01ea39542698fb30d061724441938704aa0364746425580b2104c9fe40f5814205f402d8ebf008e03d41588f8083af05f40318061009e1ccc39681710b1e09547d9837f0c5d016e0be8fa700c60e04030804f0e661cb40b8805b1f66134c2c9862f1caa3d740eb837f07b611b47db94ad06f111b6398872d0aaa1d5c4ac846c8aab1cc4397895d08db1c2c79a8d7106f3036c74641d78e5a1cbc0eb405b81de05f47d3806300c2013c39987310e5a1cbc0b885f504aa3ebc2cf85790d061724441805b12822f9c5ed8be50c0e2ea434d846d0b5a4e9c7df83791e6911b6030804f09ea1cb42818595031e11ec3368fba80b705f412a8faf0b3e01847d3838107b6016c2ac859508da3efc2aa89a31e69155607793f310b911b60be82550c15016e12a817d1f5e016c1f8c25f1f7d0de69c3866706ce05b4997888f0dde1bc43b68c1d0bf62fda02dc17d04aa3ebc2bc8fa70e661cc40b883790aea16fc2db8f3500b63eda1bcc25502fa3ebc7d386830bea013c350895484ab05f40318061009e1ccc398872d02e2163c1bf82551f7e16c42ba8959128a17f44aa425582e2013c030817d0b1e0dfc7d3872f1eba1a2460d8ae10dce1b9443b8f3482fb018c1b38061009e1ccc398872d0e5e05c40be803906f2160412a858f07e20fcc5ed8bf5128a250c5fb93890aea20842cc85af0b62172c5f986710bee40b436f876c87e309542c7837902fa018c030804f02e20fc422cd30f1f110fc607787330e6213d4396850308f63fc464f845d194630244a485fd0aea172c603425586f205f401c80ef00c6018402784f50e5a140c12a859508f60fc42cf84591fe211746048bed0bfa4f6222cd39d260e15fa1f8cfe520220fcc22e8bec84ab0de42c0817d0072018c1b38061009e1ccc398872d0e5e05c412a83f11fca0fcc5fa894512862fdc9c48bf30bee15d441086710b32199c806876d274e16dc7a290150dda4cba1f8c25506f2018c02783f107e61a0c5f943f18b3e0de40be80610e621cb47b2868507e1095612a837982fa018c030804f0e661cc4396817106f23fa42c9862f0cd60dfc7f2859f07e34f64228845d0da63fc21bfc7330e621cb439781d70b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c47e9837f01ae0472038c7330e6216bc2ba872d0e5e15ea01cc00501c23e8c2c7805b00c6018402787330e621cb4397817109a611b40d48e591fa60fd42bd85750b62172c8978fda8057001400080e11ec2016c031866b0d1211b47e74001800a000470d805b000a3e8c7e580391f9e01840278f61005639640388f390aa2035c7484071800a013c030805b1f463f2c01c8fcf1ec200ac72c806300e23f4c34d80d70aaa047620a8e9080e300140278fcb0072033c350837880571a0c2be8867023a00ac7e980cf1d2100e60028fa300b6018c02784d308da39647b0866b0056076c7c2402b9e7221ec038400180b6018c0278171000200e40158e2b1c2e134c2c9846d019637dc2a38e0f0cd6166c0388e0a81970db402d8063009e1ccc398817109a6164c23685470aea19ac2cc85b91cda3dd47a680718396032a033c36d0e661cc40b88fb31f6e164c2dc8574805700ac1b680630e6205c403880670e3e1c6480e902f08da01942de940480cf0db43998507064e13f427a81711ffa40042c987110d5a4012015c0670082013c015403980020db402d806300c2013c39983250e620c6c27a850302e240247d78e2709a6164c73285470aea3db41fa8f450b7240341338243192e0f441c98ff919523e4425c930f08ea329a000c061007205f40008faf01b63a6c06e8f6d023a3992000c0670082013c0008fb7005605c4398873306da16e42ba85950fa90006020804f0002019c015400182e200042a3859500c2013c0c58f792052033c752811d01ba39c20c5c00100ce1704991818b0e3e3e320c5c04f09fa140c24d88ac8003016c1f98683008217d41b6806300c2013c399873109ea140c0b8818b0b7215d42ca80011ea2078c7a0847508ae1a846c841e39ea2019c27a850307a2503c759847b28c50006033800103963de438f8f6900570f4404640018b4216e434185790e661cbc2e4888526324e74000882b0055062e7a68f750d36072c5f9417d80720db4399873102e2389c71785b90aea165471987110e3e38dc7e68e22807300e4707805b0072385c1f98e270ce218ec2fa8063009e0c9418d81e30d3632b45f9817d04ce42a40368f19261e062c71b403980b619c431d85f500c6018402784330af208c434d826f07e6219c6b083d102fa035c01c8e610b2a1c7c738417d97e618ec192831b04d6257c656824502f909be2bc86710c760c9418d826f01ae09ac746895f25ae3cd2137c5f5064a0c4c11c8e5507ee085c627423180c2016c03182310b2a19c431d85f509ea140c7ae869b1ef20fcc6b083d108b23da2118c04100b619c431d85f500c6013c18d872f02e2151c0cb8f5d0d36178c1f98da5195a192c6c34039800a05c40358041009e065c10484fd06da05c427a87330a0e0c9c356857900ce016c1f98231112a4d1c257939d1cea00e438c826f1c7e0f44a07443380b619c42fa8faf07e63db47d7863b00c6018427a85030d3635841e88ff908661654808845988ea115c6c8443380c2018c6b0863b009e0c6c0b885470cfa3d142f1824319590e462cc85af0b6216d47e98fdb1e721794352816d0ed90ade0ea8f6084bf0734028802a83c708fc121895f1c15076e9f993630931075e9d0925a81eb072402891ed24b501ae12f85e680b700147e180e11fca116402d40658e661cb4874405b9fe21c4438f8ff51f9a3f82002c00500b601947f2806b1fe23d940ea81cb1c3e3e2479e93f3272101ae7b281d51c3e4d8c7c44065800a1164002806100c6163c03281a91fda3d9402784d31cba52b474a8ff101ea3e24035870f1fe903d60028ff100c6163c03281a91fda3d942fa80f500c20c9418d84f50e5e140c79e826704863e2415b8ec508f611746628c9b132a1d1c44340658b1e001407a805b00c21ccc1928731063613d428181711fd2075c7f685a50bca01942ba85b10b6a3fd479e81db1cba3d9413382430392387c7c480d726c60adc74a8ff11d8a11ec20b8ca483b705b42c0836703c620849c3876d0dc2223a032c0051fd2013c00990ef064a0c4c03241d7800a3fa42c7804f0e660c94398831302e216bc2ba801321de019611c8f89000a03d402784f50e5a140c15b8eed1d8a11ec7f8845d0e6e292a002c0f500b6018c02787330e6205c400280650b1e16bc2ba801321de06a419283130e5a1cbc11c81d707e615ea0ebcf7103ae033c7a481c901ae38aa0ebc72d0e5e3a7c209839083531ccc39686950c5d019607a804f00ca0fcc1fa81a92012134c73241a9800a03d403283f500b6013c39987310e5a1cbc0ed843309a6164c72681a91c764e9c3e8841303ad10ce07a806507e6016c7b8864d03963e547a493f326c600d4388901c80cb018c1c080610e5a0194236843320123db43448da31ac20f6c7c893630aed10ce031806508da001402d838100c2013c19283130e5e0de40ed80a1047210cc0208e98886719341ed86831ac10de6399832506361cbc32f86650b7609920edc05b009e033c0d481db1e5a075406b8e0a83b7016c0e681cb01ae383a0d4ce4d03963922032c6a100c6164c002805b00ca076c0d481cd0dc506a60ed805b06f2072c0d48e2683b73d1438d8f51261e3cc20d4c05b00c2013c0e58f9126c6155c80881db1d9606a480a43799eda383c38d8f5926c63de2125c0590826193a0bece9b1d0a) (ReplayFast.packedGroup 6 0x42c4a788f1075203e44db812f88da299419c82f506c60d5c3ab8a6a82170db4085807107b227ca085c36d025e042c03e83db13e5042e097810b06da41f424d89f3074e523224dc36d07b504be24c812f0abe07042b385df11e20ce407783a908da299426885670ae20dc43ab8a6b09360d5c23d83c509de1c243a8449b867229542b38e2505e2126c4eb9343103e1ba4825412f8ace157c0e085df026a126419c88f10752134409784f585e24de224cc9b701f223c2097c5670382006ca1489d7004a15c452a812f0e121ba48ce81c92315042e1b6849902160f6224cc1c10ace157c1b689f30bbe01f4841410b8382159c2af836d0036004c085906d1f0a3e0c92f81c9039e490478991ea821707041b6801b1246126c0858f1909ea411c08c849914a913d61b6813522fa07248c7410b89360db41b8810b09ea275c37486e714aa29ac29f84b089eb042c24d8923074a07042b3855f06da126452a81190dca411c8d691a314d600c42ed91a90cd614148d7912b26b1126e012801b0256126626883a911e1042e0e0856706da421409a91b1021649440e4927088eb0db42e183da88db0dc436784598a4a11ea22bc2830dd23c12219d1e523a6072482a43f186de18b405a930c878b0a1c17882be875303ec522439f81f6282a1cac0bb02c50e4647481191199069e0d388f486ff03ec913437b86de520a1bcc379082e104487d4379a4aa104c87e43278ace157c1b683d90643022c2ed431b86362864303897a863717f42ff896c85cb07440e1925685b30d549c6404f86da29140278a5480e30b64038836d06360ea41e083bb256e0b940f4928a86370b64038831b05cb004c00d82e500e10c6e19081e906350c861b6832125460f1c94f4321876a0ebc953431b86da49641d7928085b301c416c8321063607a494283a725210c861b692a105b201c495a83bd257a07a494642d9874a157c2b3836d05b20c842ef92bc86430db416c92a1077a4ad216cc2d906370c6c95283ab25890c6e1d883a725590b661d285670abe177a15bc55f0ace176214dc11702362472137d0eb076e0f341e192a284bf090c02f939a84630ea41da907c83c70cec99c41bf85ea48b2038c071037d076e22e829b135d075e1e09082837f0db40df907b21020e9c84341bf86da06fc1d983bf254106fe1b692a5075a4ad20d3c42911c101c6038836d034d06a61e28bae834f069c83b83af20f1069e1dd83a920fd01c61e18070831707f419d823482fb03ec8ae411d86da52da07ac34d124503862618a508197032c502842d1469032e211842914310246488936f13910206835925c80e30db41e483b7253d01ae06e90c9047a084c9394067879615f4018938927420182032c2d91115018e2f485ed04d5018602683cb00fd016e029802f0f8d013e2228e19256500e621684291ab500ae0e89260800b00ec9764001805600e402793f500e61704070800100ee0c6c190800527e24c8c1f084a1093e134477b82ed026a0dec765400582e200ac01c85470b2a013c9fa800501c2000403b805b00c60184396872f00ca0fcc0338f7900d642a416e839480d72f6c38883e11f9a3df2033c3f300621a0c0ea8bf717ea1d6c28240659f0200ac01c804f27ea0b741f84039800a00ac070800100b6018401c86830af201947ae8f3500a2097c3c5823f25de3eda032c05b000a0184000802b01c200e43418609263222142d18f2d03aa3a5c04040399f5e3db47a280310b020fcc0eb9388800b00ac070800100b601840028fb3201200c42be80391e923dc40e685a10d1e0e7a01cc0050056019480c80011f6600c4070900900b60184027895f019e08fc01c8f711d3e1a3c02688a080cb00147d9802b01c240242be836500b60184027872d0e5e05c431d86770b3601947a485470b2a407438f8ffd00721a6c9f38be518363064442938b17fe134431f4065800a3ecc01580e1201215f4000806100a21e2c7b8400580ce00ac070836d0002016c0318061009e1cc40b884d30b2611b403294050a8e16e400283f51cca39b47268e490afa06fa002c1710056164c070800500d63eba033c02b00c6013c192831b02e201c47d980670b2618ec2a38f5d0072099c79a8243177101c601580e106da000403180610e6205c401880712012164c2368065280a151c7b685990b723d14806824301e901c6000803100ee00ac070805b00e20f840318061009e1cbc2be937b10424c64333888500722fdc048846d019619ac8564091807200ac000811d1e92168402881a705861b9c0488034823b00ac0b885470b2a40743888fcd006901c60318061009e2f6c01cc0390056038400081711eda3dc40e685930a9d00e601580e106da0004031873102e207540e490091e8a11b403285c1280900ae000807700b6018c0028061009e3e8c0158fcb07b600e47e784d31cb23d841fa81d517b500e60028fa300563f2c02d800100ee0f6c0318061009e0fcc15b8bda805700040028fa30062016c031806102e2163c01c8fcf0b020fcc9c48825112600ac104811d00e23f4a08ec671286900ae0028fa300b600e47e783f3000200c40308581271220842c78365009e1ccc398817105c243bc009857507223f5c1598f848003016c031800500c21ccc1928731062605c4000858f01c23e8c70d80e7005600e47e7823907e6)) (q (ReplayFast.packedGroup 6 0x15ec2dd936f069a47f44e682d1239628aa2ddc8d7089e261a2d6c77d10ea15122d4c4cd2521168e1878e248b030d5c3a9874f0a7e40d22bbc52f0a6624621cfc5451086113a1c8d3290a8908962c08295073e157c012801b002615c41bd85772396041409586d5099a08942d1839109aa47d48de4225852a0094009810506f6157c2b886d50b46135411280710eca27f2112c4cd0036113c07c87b10f4a089403b81448b470dc47ce4585869a48522bbc39f06f616841bd876513c215dc4974581873e16041bd85850eca27822c2c39f06f615e42c245818b020e7c1bd85a18eca23ea2c0c581073d165608d92b08b0b1d944df4581a42615dc2bdc765125d15de28a8248873f0e7c502842713d604744a284fd11ba15dc4b6857b1396092448a457f82f60a0c786457b91ba13f48e58a0f0af226a4227817b0f5a3c34970830105a224522bcc2f1245915de1ab8a0511ba14bc397833b06c624542bb89a9089e1eb4970936f23fa272c4c7948103fa060427f93c68aef24541ab833b06c6237427e82f10492272a1cfc3570a2210ac21189ef023a238448c839f06760d8c2ab844f135a0bc44e68249899a09222abc35706c614cc3d687b125c21e949b789cd23960bc451584cd135a046407c813e873f246429988e1128e157c012801b0026008405c896f032e120c05387ad0f624b843d2936f139a472c0958a2b097a046484e909b039e050a124c04f0a66045c9b787bb0f7a4b843b287af0f4a1dec437844f028604fc2a280ef01f609245259213073d09261b7824910c2148c3108625080e25fc2aac0a123f5092603b804f05860db41b8824909de14fc23b847b09b21acc1ed85c30e461ba450784231455092603b872f0aaa09244fe842b143909261b68525109a4bcc12489a48aab0db41ec84d1206a15461ab87508a9f13f4299936f073e1efc47088dd11ae1df40c4c3e3018e06222a3d1fd07c6031c211922e873f14cc08b936f0f7a4b843d2886f027e151407d839f0846289a281c7650a6629ec47f811726de1eec3de87af0f4a113c09f89c501f6213452844fd8a2a144446e4475912e0d8a1fcc3430c461cf2027c04f11e10dee293837a85273c4496884628377131c0adc07d028904be0fb810b818e1f6207ac425280d013e2b8855f0ace15b40ad88190526013c4cc80f5136e0cbc085812f08ea06ec17989d705060d1c15087fd10121d7473b8a6b14aa14fc7f941bb8ae2157c2b3856d1032042c4a785db04ea17148a2415b81ea0094009810502b60a4c02780f5136e06ec4eb828307f106ee4db810b0ace157c00d801305e6253c0cc81bb08ea126c8a4913d038644d224dc55f0ae21b5436c84998a4a11b6311946c87f303d44db832f02160fe423a82a087f3200445c88050efe03d44db810b08ea0fe4611851714ca1434a3643f982b603d44db832f0bea188c53285210e71056e149804f133203d44db832f0292042c2af8025002625dc0cd81f707f20bcc08289d705060d1c236847505421ff440288130efe138c75b821302b511d61b886b30d7a1b045328459148911b67578f3705390fe62af8013033625dc4cc89b7021600944a7817b04e2041489342938526299419e80f507f211b4311873d28da1494818446d809e266407a810b0ada159c2af8025002615c440c8a2f0cc61904082915087f3013c4cc897707f215c42af85670ada20641398a2f1cbe248a1fcc04f133207dc1498a65067a03d44db832f0292484c7128363142629ac1a2835309061c9c3da89d6852728bc02789990216308c3d692e123fa248a027c29314d628bc1aa80f50216009400d8013124614ec0278363067a299461187ad25c204149b789d7239629540958119223d0f1632c826a809f03d40978361052629ac491872f136e042c2af80250036004c02782f32396253c0cc8a5502560464754911d2232070c0bd911b12ee07f4032404f81ea04bc51789b713ae0a0c7b389d70216009400d8923025214ec22b804f09664a0a149c2930eae2992149c7450e4e0d5407a89b7065e05240858567004a15c4396833d078a253c7a189d705261c14097828306961b9c76c83291dfe3fda1e2c33d01ea26dc085855f004a004c01081c10332297c9098a13075225dc05c817b014e041484b43a98c4619e2097c0250026041207ac339025e253c17a9339075229ac097894f05ea0ce408580250036004c4cc80f51e86275c49181290a7a045c90c8a65109a041c88f43a9825e06fc4a7412f825e0094009810707520bc42b381c1003650a44eb8a450992042c01289230252045c88d911d2242072c0e484db22460f5481c43a98382042c012801b0752275c4918129022e447a1d4c10b1d72452c75d83390abe004c2b8828706a60f143cf886b05763a74113822907e242648a783f9142504be097884d14c904be0858c230f5a4b8419c8757124629ac7128a2f05e214ec9b789d682170db400d80130216170c47883a9025e11b403b808d09360f5a236c12f129e042c23a85c713e5042e08580770036004c097808d11e211b424c8a548937134452a846d91e2248c08c80ef075203e44db846d14ca0ce43ab84c114d6050c3d08e2525c20bc435189d6893303bc1d480f9136e11b453280fb004a006c23f84d1009e04a43ab91cb14d504be24c80ef11e204bc1d4410b81de) (q (ReplayFast.packedGroup 6 0x28044c580348123004c94a8071809e15b42af8633012218dc01080a300e212cc27e8199109a1d7c2a640a381221d7c500401b8ada157c00d85c10c65006e0098021000a0db495c92cd25524b241d585c1014649da009c29b023a17d400280130d0a4ee2009c01b03820a6c01080050bea0adc34b819704920474027855f06da004c50c85bb08f208f40cd81d918924ef4524837325564a7c12f924c80370a6c01080050bea1a5c0cb82490036004c04642b78536170415c429b8bea001434e8021056d04762fa8021000a1a5c00292cb254e047493a419792ce27ac30089f6823b0ae42fa855f002619cc50c89f712f60dcc10a8a49047a31240cd40218abe0db400985e5064e0f6c010823d0116065a010c3270ada157c08e86330bca0014009802101720a6c96692c9219a19d450c897b014e23d214dc005053615b42af811d0c6651b427787530bca0db419383d70966013c24d868114ea25ec29882190b41126e00292cb093619bc4bd449b842a49d223cc2150d0a25ea14dc11d05350c9e08e832707aa047402785a90ada157c31985670036008419e921d28da14942ed849b0b8e0d8c1aa80d4823b17042f2804f023a1d7c00980210172024447f8a23130a133405390c8823b004c2af811d032e08f4027809107aa140c27a85e70ebe11e44ae45038122159c00d94290a061d7c4ae45e78ebe26122f2c04f01960244002869d0bea1d7c47f8a3d144616744c245c78026008405c80de8b83001434f4459864a11622dfc3b1079641da2dec6370d39162611e8503a2c6418a002c005009d0c868e291d50392413a0ded233038e4992002c75f000903860708a05085627ba070c423084e27aa002c005037a0244190921d28da1494070903109ea2794281893288f305ec4e241bd800a024423c8a230b120014048847911fe288c0de80a70b7a26120dec00508f202440098021037a02e42dec623064106f600285f5000e1a54048836d218e431472e90bd21960eac50083db023a25740e590bf037a42e22ddc36d085649d493683ab24dd16262118a3c89eb0ce427a454d947a23fc4e2852f073d143e262837e89370bd48184479800a0dee1bd83c581220c863af876514f500162b3855f06da0dbc1908ded0e5e001402783c50536149c86884070bea18b405080dd000e15dc979853f08ba069c28a831b067a0ccc26c815907b61eb42ab85db25c210a47a1936f13b50f1602780cb000900969a18750800b37b43978321000a0f1401285f509aa14fc00392f2804b0f142a6804f292a00921e2c04f0b52001402783210a9a0f1425985270aee151443887af08f20c6c241850e86e315b42af849b0c650c6e3b4897a85730c6c537897f0c022872002c0051bda1cbc190829b06e21494873946c853716a40274005809e13bc2a68005004b15b42af863328da16a2002c56d0ace37b4190853f09b20e94012801b025611441ab854d0abe0db4009836f26ea218406e863107b60cf4426854f0bb63d0c0cd80b7038208f414d91a5235216240028821057245fa14dc53f053516a63b2876914dd153602787691bda013c47a8321096618ec2b685670cc628d429781fd06ba145439787650a8a29bc437887107e20d0c41f87af106e28641f1841d017609942d480a102b2153419785f5137637d42a745a98ace157c00d8013010a037c11981d91e25168647a83330a2a48840ac4459800208d21b8c36f06e2032423584588af70ccc10b8158871f0ccc1c7454f867a0d8a287c76911e911e63b48a1886430c8423c44ad8ed2013a190c5670abe0db41ec832107ad126e293863088f3013c038876913ed11de28a839e85370a6c4e78119121d117649484291231114e19792b0878b145428788e484930db4124948d07560ee61dc907884930db494f81a9256d089670080fb1c0906661d2819883b70d741e2419989b601c20bed2e110de024e2668544812302440498e25067a15ec0be84d5239609220bec093044a16a2049c0911aba08940ed847902fa160432c84cd012505f62bc90310331024e112809108f205f42bb921309fa151443792e10126289c8fe89948127484c27e82250aee151443792e10036008406a8479221a02446ae915d24e63f7c952836d256a05f40a5807108ba114c96388172062024c2bc920b08ed05f66ae88cd123613340be44798aee484c27e80911aba08942b3801b0966136c26a8545023a14fc8e5886f28521d4ca4092e10c7611dc4668909121e246c481819f01f644ea23bc54f131247f44e641db8122076c26a91cb08f1076e048855f0ae21b4c6ae822508f206662af80130af20bcc0cc84cd047a4a948ae81db258d00ae0159292812315dc112872f0abe009400d80130ae20dc40108091095a041423d847709361b54259819b242608f427e80b90a8a021443892f30f5e14fc26c811d0b76168449b88cf090625122ddc9a912ca120c46c45a182f6113c46944ad8af2213423cc57b0493168428a876504922782048c3570aee08942af836d004a006c009802109de1434292852329021d4406a8479067215e47128129206a0bd495984d1095a12cc04686a10a8a037c2fa886f10e202849708837012224642a689148123004c00d808d0aee0db49b780911fce24f223cc5770abe00940098571020a1b5423c84b30a8a21bc43892e10f5e) (ReplayFast.packedGroup 6 0xd4c4f1811700460064094835f003e4362339c35706a6278c08b8023003204a41af918c8c5b015c1a9860900460d4c00c81290ae60d5c2b487050dce045c1af91a08c131d7c4e9401f80460044082856102e615cc0b8801f048244e492586090daa484c05c91c5042642da310c62100ae1acc1ab830b0c5a1cfc292875f13821b04526462d8d6626cc3608f4f1481188602b83570c4229dc3af862c8c430d5c35e86208cdf19a434e405780ae1cbc33786718eca1d5c533466f80ae1cb4397864f94ee1d7c53046218eae270202bc01102ea00640bb801f00ae0cf41948007010a17d43a080b880af015c3108175003205dc1b0864e80af015c4be876512e5193e420832880af188402b80dd02e2193c3378215214d19be2fa81711d41193e0b88219042e4752310c62106c242cc32683390c9d19b60cf917a8c43015c2b0817302ea15cc0bb817106520d8c434864d05e60bd436a86210e6e18b44de89dd125614cc38e928301f223da310c023002204140b88f771daa3c9c10a860880af001c02b92fa886710cc310923b038a41a2329d13d2292072c8b0463fa39a072c911415fa3e6499c10990c280af0ce40b98011003205c431f81c106c201c4329866d01b6037404683a507aa0f4c0118011020a05cc02b817b0c12452c869913f2272057c8a6405782e605c411e90e323aa47ac89491c5214e47a48f784130482015c4f8466d867218fc327c65306c20ce40b981710c9e0c8483081c52465193e0b981710642008c008810502e605ec0e181cf0c1240ea31fc63f0c9a0ce403b864f0ca619b4530808b0a2a27e407c851709963812336c6530eca14843168ef91d91194e4de87651365193e47b876511d918fe0b981710c7e19364ab8765129918fe1b081ea8c6705d40bb833b21ee439c194462d93661af45304621839e070c82f460b9df6308a1d6c60b075a456c1df9156875b0eb41d991588c17410481f83a7208518264b180f911a117fe299853d0a7636fa2fbc60f0bee4cd427784fb26360c3c2f945f786160c5c98d84f30be517b61cf93588bd71bec0d345e7884a49fa2f2c26b06fe09922eec23120ed171e7358c228b8312dc704456d8ada1eb22ddc205240516a62c688068b4f140c3a845a18df61bd414d4581909a35022bbc63b0035013e0fe932704ca4be402782328aeb132495845719cde05922b6d2e123f9159e8ff91fc8527146c0808292845f04645de4229845208bc194455f8b621abc14d45578f3651322a7c08f08111536029840c8a0716dc98d85e9056d13f621d852d091512b629987790a890fb638490af0e05026e2f5809b07d900160028796893700148324479800a227223ac0050fd511760029006880b00147d243f1800a1dca1ebc0050fbd0f1600287ca87570014413439f800a1ca204bc005012d0dfe002870a82670014099437b800a50121bcc0050ca50dc6002949086df0014a4c436d800a523a193c00527ad0c6e00293b2857300149b542b7800a4d9214dc0050ae9009e002802685130ce423a425587624ed412a427d84fa445420992c084fb104420a910884f3307c61680c71661097e00290b3142909267098001039e3c3a0ecc00103b23c2c72682191ee101460288e52843f2404483827112090766000821f03b23c8a10fc215042639a20ecc2171c8906f607d8154834f0d5c7534199866e029c97f40cb863a0c3c15d40ab82f6087a029c005015e0a22027c0050b261c2a026c0050156021201cc00f27a100861f7842b084600e46b54013909a1352002c4ad0026001402789290a6600840298005009e013427a88f5099a0e7c4dd4053800a013c28a88f480270014009804f01960fc402940a386a6028a0cbc3570a9d04761aa85e2800b013c0298013000a0386311869c816f0ccc70040a385e2483a049d1f320e6073c933409186a20b42038d465037a07440e1924480a70f142d440218ed20082026c0050b01006e1ab874e8027004c027837b00360c6c027401b8026013c1b7801b080e01c429383c480431d7c53a401b81420134010804f06da006c47a8a350a2a14bc8fd87ad0f5e4b84438805301ba0f6c51a804f000a157c06c845d23fa26741aa826904d602dc91f40538126013a026c04d002619ac038804f0852028433581a708ba1454199876702b228e419e87610aae28f2026c0130cd601c40508021009e0db402680dd0a1a148c29383d90aee12cc3b388fb06fe292a026c66b00260dbc202807100420e941f7800506da037406c83db00a6013495d92ab24f24444846827300b200c403f87870f0a4c64333847d08e208f413c925480a70db401083db0ace157ca52404d812209e411e804d00a641e481b90a308f9014e2d2823d00a63ab49cb807f082e1e1c882931908f901361b6929f20fe441c23e803b009a481a048c36d01224a7c83f924f24de441c01885a700ae496c12191ec812300140518091206e09f482d409180620242051d24d04fa4412048c0530b4a4e5c03f864106f23d8c3c240218036008425689f68043006c2b3855f0122176401082488123004c00d80dd00e30dbc2038371081100860278427085e28d200dc01306f6013a009c04f0042038401080050ace157c00d807100261a742ee4013802601c4954836d2572006c01080050ace15c404881e905e6422c2c08705075a)))) (q (q (ReplayFast.packedGroup 6 0x28b452e85f10bd21d2c0518a630e5e1b8c1b2836906820fc439e874109ee28441948425055625d419980a70c020ff433d940c8b8319442fb45a18146168453140a38dc61484392814906d60da43c58a5309821c7c4ea8a2d0a6a205c34485c10f5a043c36e80a30a2e26d238fc7250dc614843c58a5309820524374871f0b811a2637185210e4a05243cb87170d111e5e37185210e4a05241b5836706d22192233c6e306ca0dac08084668f1714fc37185210e4a05241b583690ec62974a408a2d132e24848fe853b286d1b8e37188ee8dc3052c1b583690e4e1b82249d337083d048e09186a326ce124a3bcc4bb14b11b8e26686e28ee712ec2618a3e8bd719542f5476f8a5e108c2d6476d94660d9c1b487478a5e1062371c8ef11be14bc3a388e706ca0dac1b383690ede23f429f87530eda0d5c31d87510eca1da437d86f511f223cc15b833d068a1d3439e88db11c61acc211845f0dc610623b7c75f11dd1db6477850d0a260ea447c45ad86ce0da42d684188e8f1d1c08c88ca8e8f23bc3a388ca8e9b14941d4474786ce0dac296848b10be1f0c0a58165060a1a24288851311b623e4909876911e51ca63b48a728e3f14d4516471984260a72386c9f513d2484c4fd470b9242108c48b4705833e047a377c0ff0ddd17061b583670b811c0e325874888370d3420d46f1984614848b9468986d60d9c34446ef8d821192376c16526ce122a2e0c5c127c51bae22b8ada8dc720fc42746e18a7a205a20dc0c708351b6645389268da71b0414946898b82216c24546719072100220dc36706d214ec20d81668c9f045c2e3446982960dac1b485370982205442d84688c7f0dac1b381230916217c3e186a28c1b1ba41a48123063d11a61b583670232122a232c46509be11a2172c2e50c7d17b63648172808b07f4186828d046a4be402280268bb7145c4f392e28b830da41b588148b7716342d886a905be100c30686d91eae1686292854c8ae70d64179947c8ad31894985434586ae0cf42938344809f0d742f140118022013a2b0c0110d110d160088344875300441d4454d802215ca281c0110b81126e00885ba88bb00442f64405802216821f8c0110a050e7e008854c80a70044029437b8022126a1bcc01108b90dc6008840486df00441f8436d80220e7a193c01106f50ae60088378856f00441b8429b80220dba12fc01106d90956008832682ef004415c417580220ada0b9c0110535009e008802682e322a439f4011802205dc3968175038215a42b0817302e2097c1af85db00e100460bb825500211936325812e858f0364132417780220cec0ba90f70bea0224163864e81d303a40e481cf21bd04de09b813b208905d63268011067643dc2fa8007058e1b4c0b9817502ee05c432780dd058a0d7c0f5464f8ce2193a326c64d0e5a004412f825506ae254c4ad876112991b4e0ba81710f3a004233cc2f305d5061e0c386788d9f1ebc45a873918de2c442418d9e8d874d6ca39874c8d6b1a7c2f486a08d5b063423c46ab89f613e49ba893b26491a9628d810108c51a6e28e83e309d91a5e292858d0b161cea347c2b310fd1a260a78327216900ae015823c809f0d640fe826503621cb41a1804f064e053c78f404f86861cb41ac81fd216a4d5402744fd86b20c7414785e4896b12d427e4229800208a202bc34900ad06f628d81bc8333147c0cc4231876e08c20d4c3bd03511a161398e5e8abf05dc2af46838d2a3fba021c0430dad100e2c693c8864b0c5c192409b8806026a22cc31308b11a060008f068cff0004703467d80023c2a14cc32d053119de1ac8f7a8ce70c0479442d3868e0b4a319c1770d5518b61ae8eb48c430d247e046098002296a156c00105590eae1a48990864b0c941d545bb8a7e4d7c2dd85a08b8314fc2d087508b4f1da43af8c1a8ae714fc1d4c33d06ae0d162d3875284ab0d0c12a42c782ea05dc397835706510b163968fb085770aec16c42bd86ba0ca215dc0d90465097e319801084ab188c87b421f86860ea2108c41304a90506299936e825313347684057822e1702011c1172561007e08b85748033036c0f7401184be007c02b835506a60d5c1a2830b0ad2006401185730e0a00444c08931134205040948173058e0bd4316895a828324c40a581f702e605dc0b8827112b60bd4859808b057601dc15e89ff01de045c267917b22d246847718141058a08443d287fa802315cc02b835706a615a4382825f003e0d541a281730032008c00882f50252182410f853d0c4224e437381172316090412192de8c4305cc0b886e7022e45dc0e1918a8c13182437386208c5b067c08b91788c4305cc91e919d033e045c483460992021b9c08b919c858f49ac8c682c724650af600c802302510046008875f0eae2982008c01f02e2015c185817705760af436780110046041a12fc25f00ad15be34a91e284bf0d4c1ab860913c507b68fb9269042a4a6a00fc05706be015c12f8355120e2414310890b06a624342b78901004600641ab8931025218b413989250ad215cc0f68705003e1b9c881462d86a624341ab817306be48cc2b4918d24d20b1c7ab926a84bf18b412f456f82e605c4138819f02f6470a12fc05706ae0d544d089810c4219cc138827312b629c433b835f03db15bc2b981ed01b6097a33bc35706aa26844c0827314e2) (q (ReplayFast.packedGroup 6 0x457484381352365164e11c859304651f5634486188fa34dbc64543cd850603e415043c1879a0f0483c44cb899612b23e5c53f2901185e29f86170c520f5c202935e8b2f063c2e885968f8f1d7c6d847c58ebe37523dac0fb1b251e7e293837a8f3b0dbc24d45d98b1e1762226c14f08991e5e1008238857b1cbc0fe82bc8f2741bc92181c924c101a6034932a8f170f5c04b4125824e0494013478183064b72315c53316e91866315861902e51ac603a884507b50ee6a4681a907724a7a225c44b0d611de631192f8851b0a341624777833e0b223bad35b28e6069a3b9c7650ed22e823b8c75f0eca2e923b7c76916111db63af8d148ed7019434482b904cd142e04d850a8e8f1da46a447298ed2319a38fc76917291c363b4875f1bc11c2e2668e788ddb0ae434e46e381f233f2370c6dd023d1b66314861702e51abe17186af1d611afe3af8de28abb15749b944ed89da3152169c53305a51a96309863e85a714bc5c04251833e0944169863b0dba006a344c73126a900ce01986be801300cc004467180661dda322c0330ed518fe019881a8c2700cc3ba45f780661dc22f9d32307b5077e2fa80070b160cec0f181fd276e047430981df0b6a1f140b9873100c9179e26486a48b5b0d2408b80fb2431168635994408b3b148428b456b8c4a10221f6c7ab07d913b65fd817b19f9130e3b48dde892714545854469a85a113a22fc53b1b65106e08b84ac87f71b741d54045864e01121b5c53b06c90d9e3f3825686cb190406391fd266e179a091c17b2055028e7de936e806700cc3af81230c76106c371851506ca13b49098a21014651b429284c30ede28ea1b2c36506ae00cc3b481230c76106c19e83fb0dc6145449386d90caa194448984890a06245c38587730d110d961ab80330ed2048c31d83fb06ca140c328865b1466124c4cd4365806614cc3b481230c76106c371851506ca295c90986550ca228342448a2908461dcc2d6436580661b8c28a8469006612ec1828119006614cc1b583670dd9048e1fd803308be0d9427683570036140c22e86dd0ed2249c52b812313b10d961b2801b08be106c19e875309e713bc0ba83698b621a7a1b2c0330836484c3af8a210d3a028e37180330a2a0d941b485f50c46028a22fc41b0066117c2768753003613bc29f8ec128da0dc42fa86150ed200cc3718a17146616744bc44ed89da1ca401944ed8ebe00ca22fc5630ad6106c90982b70bee4874a3686b309e614942f9820108be133401944c380661d7c2618a4e88bf00cc3af86e3006614541b2836b1442293c4c1845f25a2120a20dc0330eca19143c084ed0ca21d4c29f84ef0e3e00cc3bc841b08461b8430892da89db00cc3b287810e3e1914276863b0cb2267c4968493806614bc1b38369092513b61fd864506ae140c52c803309da150c38f852f08ba24b431f89de89db0fec32283570a0600cc38f852f0dc614540a4836b06d216842d685450c7621bc00d88170dba1c942768a588c8b00cc386875f14f1168601983fb06ae140c3b2877887f700cc26683fa89130cf41bc43fb8ce20fec2d0841b80661c7c29786e30a2a0dac1b3875f0eca29e4496841b0a8a267c43781812902216436e853f091229622d0c3fb0ce2156c2ac86e30066145419e861b0b420de4a3686b304be13bc3af8645149e1d4c512863b0d1314bc2d6464580661d7c371851506ca0dac1b3836908be213c41f868913861d4c4d5863b0e8d0fee3c086710dc600cc28a836506d21d7c3b48a730c8a1e2c7a3921d09de17d43a983fb0c7620d441f876c8f17156c3c08559067a0de40198769148e097c34489b88f0300cc3b2876914d919c63c0867100661da451947818ce21c7c3a5c61b0b421cee2c686a08e3f28dc386c765006519c601984290846109c32286710dc218743b2870d0de3174435046e180661d9450d46718ab61564371836b067a484c2d083790d66097c5048293134d19160198a170eca29b419e85270c4e4c6a2d0c61b2439146e29281770e7513b637180330a2a0dac1b386450911048e019852d06d60d9c0914493a3fa031c24940a39306029c24186710f6500ce0198a690e4e1b8c0a4836b06d228b429c851b1422147c05184ed0f5a1f0c49091fd131a145c4cb89d5136a15a61788e828a3700cc5348a2d0a721c9c371814906d60da42d080ef01f226d419c851b14c6148405184ed0f5a1f0c490822d0a021d648fe898d014202ec52e899713aa15a446a82f1050e3b6c06f45a1806629a451685390e4e1684531851ba426146c52e45a18dc605241b583690de1146e019875d14d1028e0198a690dc22482019c0a3148600cc52984b90dc6028c521851b0066294c1b2836b0d1226d407d8461109e21642d084f513a91a26371836b0da51686374836b06ce130408d848e8aa31acc7a344678a4a1cfc39d830d0c4e18541b6845d243e0dba051c0a314c600cc52986e306d60d9c5168535109a24844da8119098203e42458793027d10060c086590dfa1bdc15b869c87fb112c40e4033806614fc2a840338dfe275437d80a314c61b8c1b283690b42290c28d944f07fa101423389b50682326412f83f112ea1cf429383330bea28440538401006620f2233c6e30a360cbc14186c102021e0423343fd8dc6290c28d89d507fa26d433dc2831ecd0ff6328865b132e) (ReplayFast.packedGroup 6 0x13340b58b3d1526120c05387b30f621f7441c880110a606345ad884d172203ec142850f09ce13941ff85830bea227a142c42317110636199833d01f20a145c8852526361cfc2fa86b3290a0f340c642858d8219eca20818d96da3d0c597416b867a12641fc862315262e44359816b171214bc21187cd014206320b5ca93172203ec5ad81090a2e0cbc33d82930f6208945b684e51002214c7a18477054638e459781cf07e6451a03ac75f00ea1334299888325c221bc086c54508462bfa03ac34d0a6603243af8075021a213427a84cd02d64dbc08b87bb0ae21ebc07d848318c505ae2998c3f1a8a19bc287410d8a6604340b58c37115233920b5c5330a2e1eb497091fd02bb4dbc69e410d867a3d0c0ae8c3717a207dc19982710fde17d4086415d867a0d4c1a685330e5a11fc07c8517065e1eb43d892e10f4a20040b38165017602f40618111099a051403b80df021a17d4900800710320ca415b82810b323d9c78682a102d600bc35b867100660a1439583e503f60572086d46d243a149417e4075869a14cc064875f09320fe431184cd05fa01d408b84ad0846235c3e3407589ea188c1fc84990a660cf46a280fb00ea0c5c11c82350f020284424810d0f9a20748a540758c460fe415586c7193213d423684f7067a1cb41b182c5000a0bd442d82b50ae206e411b810f0162037406c947106360e6403a48db9a1a235e07d85708cdf108c69e42fd85fa4f3433748cf8eca1da46d140c981921d7c417853f06ae1d4c8e587510c761b743b284cd15e636246978b7d23fa031c1a3811706ee176c3de8cf70f4a203419c8143023e0d8c0e482f517e91fbe24180a71c85032606487ef0ee5232e3b2876918e51fbe064884b0a7e0d5c3a886dd2396041c19c85330eca1da46aa936f022e1ef41b1880d05ea047c0cf8c18820f14cc3b287690fde3552064c10701921d942668a91170e120c265c52f08464882064c1070ee214fc3a985b509960ce471282f50d8620ac06483238eca2cea064c72f0c3e063c3ca82350f32037419186a10b1a174485884cd20a6032426d45478eca2daa265c4cb112a232c2a387650a5e316a465c7651561151e3b284cd186a316c21184768997472c3b841898a66151a083c75f020e232c26583390a66233429f83570ea61d44712844d0c761b7417a87bb0f7e1ef43d7877d101a120c46e8117023e067c0c48a9a919b14cc46888ad11533b849b744cb919622a4299853f06ae1d4c3a8863b0dba11343dd87bf0f5e1df424188dd01460624565444d8a66236a083c75f1196233c46684cb0a52235c397853f06ae1d4c2da87510c3e063c3ca80b10f321a84226810691af14cc45688d1099a4dbc08b87bd0f4a1d9486a8dd6919b0ce429988cd26764dbc08b853f06ae1d4471287bd0dba0bd4406811f033e1d945d944cb869a14cc46b88ad0a7e1d4c2da863b0b2e23749b781170f7e132c3be818915c523763b28adc91af14cc46b853f0ea616d430f818f0da21e5485880a101de05543d692e111b747f49b788d98eca34ea46bc34d11a2045c3b284cd095a234e2118dc491a31d946ac48cf919622a4299853f06ae1d4444a86dd119a028c3b28c34919b1d9461e48958a7e22543a948cba39613d4454c8ad115222e2461c4770846224a45cc7651a4122b63b28b189153145c3d692e123fa224a265c42b0995210e0bd9126831b08dc461818d1085228628a850d2176153457a489f8d66487244ecb7b08522dd2298c52f0a622e2244dcc83089e2b0a44ac8950b69225e5a8844f15111e5630f8794912b0cec30f8e2505ee174c35048938eca371203ac0df00ea0952447cab709063082445cb3509062a22444cadb090630ea0c8c2550db208e411b8201063606440b9488795be120c61f488395fe47f4549487f8b961a7a43dcb3d09062a4a34dcabb09063092332cba323fa370a331c26d0cca198c0c193cc86e7131c1b945e78d82179a074c7250d35038e07480e28b2f187c2cb43cd865e0f32377c4c90ddd1de61a18778903b0fcc8a7473d8b820d0443b825f09e21cf430d82b7080a2072127c0f9243109361278415049921de1a0825f0e7d21d61a4886b899a106a1b9c3730ddd21a664c84048a1f144428748678402140a287c0a70a1d21961a086cd0e7901160fe804490bf1424430485d89a24fba361c53f23961b0a42dc60905661cf240dc6f91efd198e40d866290ab045c69c45b58ca2209a0dcc1b926b616d434c484f8eca3552425c7690ebe1d946f548498c460fe477692dc90870cec31183f9047208dc18b868f06c51166193845890831d7c3b28c1c907b1da45d148378ba605ca418d36f192920be3b28da68f13116419d878906c520ae3b28b2c8ccb0cec332872f06ae0d8c13682f704022eda413c3570a0520963af8cd69037080442a481986a61a22403c7650ed233523fdc7650ed2374a136c66504f609b23f8d31b0e7a149417e47ef814634723f5c7690eca3062147c3470bb501160d88045009a0ca2022c28f036601123efc2ad0465041e2d4810721611f3628a850e8f2f0c74076831a8c5f504c31740cb8306032c97a462f8f2e198a2ecc2390b2618ba262c1f10bb207aa172c4c51605071e17291dd246e071c93d44a7a44a129a031c35503fa0cec985859300c618ba0a7c14f0f991f660518d00826b))) (q (ReplayFast.packedGroup 6 0x2aa43acc8f26de2d0a3dac8710f5e145c4728b5a8e5731fc23b8abe8ccb2a2c28b8b528c57108c6db42938dd21c120a7c52f0c5504160a7810480eb1d7c03a80210cca22743b2874b05261da46d1866f1b4a0d2439546658ebe01d401087890042228403a829310ea19ba149d1cb0cc901d6010875f114201d43e58af5099a2dfc29988f90eca34c46d38349022e0a4c3da857091f301d43e5802116fe14cc266876509ea369c67c833d03ca0a4c28b80f91e86314c6c987b117ee1b04400944091ef2a1c28b8b4e91eb1da46e14887865a0a0c07f8f3e90f7022c06f483d8ebe20f2435c75f16791e2e17a93388caf195c74940c98ebe03223c0c75f26751de61aa84890e86195c38082ef04d20e5608783948e8721342448645836606bc17b46178cae21fa287c42310d5132e322878485cb03440698026808b0004022418786ba14fca3c865b0a061d4437a865d0e5a07f41a182e50db2061c7c342e586860d740fe888d05ca13dc00390b50bea02c496e8743012e063c363836e85cb0d740fe861721da4b74058818f0f15043628b84831869008603a8021021a1dcc3af883d0a7e472c3a68769151e0b945c28b8d103214bc211850e821b14443e5877103ca1d7c266887b09962e22010c7650a2201d42998021021a1d7c17e91cb1092108c26687690a8a419c56d410d8a6614443e5810703ca1d7c26687790f0204323bcc7cb03ca2acc19e84f51e862b4c5518fc902f62bfc211823c82bb108c2a241078ebe2c62010c5330eca01d4288815d00421d7c44384cd0ed2041c3bc884d11e215142118c591a7236b4011c333004523c6437887125c21ebc9b78888820f14cc08348d384ee3842443c75f0a6613343b481070ef2160c42682ab1baa1f6608b834911ad1de603a875f0a660d54288877908460c6c29f87511a721b743ec431b8a220aac1a4831a8ef314cc23b854520ce3382083d1cb09ea347c23b84231b8500862998355109614fca3c91cb0ea2196c36e8405020e008446584830f5a4b849b780738ed23552010c33910961cbc1aa81fd0b26063c44680b1015a036406e8235004e0b642c5807307b600841dc821f8ed235fa0aec5330a221f2c3af821f03ca13343bc87810a8a108c62e84830f5a4b840ae478190de21c497087af26de221a3bcc4cd03ca0cf43e585330a221e0427a8f430f621ebc40088710a8a108c62e8d05180603e4a2086b30d821cfc2928db0843f1f2c29984cd043e4cec46684f51186348210fc5330a221de4469854483cb0cf499c835503fa0fe410f862311e23bd40f286a085cb2e8c29f874d0b060b923c8c88d1bea17d431480070f221eac12a80d30bc923ce28b8483166123c63118df48f0313d4474477990e21ebc28b886f25c24dbc0fe88f11ab2239410f87790c460fe43c08eed1d0523c647688ef89ea3482476c01101b21de2474c517090630da473c1170692093a472c86f10e24b843d7936f0a2e3392435c42d170920c60fe934b216a164c000876a84e70d1c0cf901684a709cc0fb834d07c61904129407580ea20c429f835723961d4437d886b19121da43b28cad195e1cf43a68c7b194e19ec55c488f8ed22b0a435c0751062239443591cb073223a426688e70a2214cc447854491d3239403a8423085a32e2473c769168d2396435818d106121ae41880750a22472c4718765192632ec1a4842310d5223e437887125c21ebc9b7888e91c71d945a4483180ea238c288883091c71d7c65848e18ed22092418c0750ebe13345638b4b1062108c65e48318a66151423b886f190e4b8427a883091bf1d943af8cd880eb01d428888df0e8a228246fc0750a221454454c75f15e9227e3b48cf491071d945be48698eca2bca42ac7651b1121263b48afa903b1da463048198ed22ce23e6c765170d16663b28afc81931da463a4075819201d42cc91cb031a19bc3a583470e5606343c4c76916f51d2e3b48af08e5714cc29f874d099a1ade3b4811711ae3642337c7691a59166603a875f0b3219963b48da48b331d7c03a8af50ebe032403a84cd16fe14cc1a682930f6a166427a8d310be3045c2b8459999f2145c3d692e123fa362a149c33d109a12642928cf918a61cfc07c85170d664a0c3d88d3110023d0ca208bf6831313d4698407580ea062414984e78ed22a3a149c1890526032403a876909ce14fc1ab87510df6153427b8753067a1cb413694130be2487419482a9032d139e29f91cb0e9a0b965c68b570cf62da20c4c2930a7e1d4c31d80c923961d3403a834d0312139c172841b885a2bea172c76905ca106c56d44e7852614fc3a9863b031214cc8e580750192139c21685990b0634e44548c588b33472c29f874d0732166424187ad25c2198e9b78d388b3330cc630867b1875139e29f87530c7606241a691cb0ed2139a2c1c53f06ae1d4437d86f50a9a13dc43486d904021e22273c4cd10aa12b21ccc53f06ae1d4437d86f50a9a13dc3a991cb0e9a0cf436c866324390c6e299831b085a347c6ab80f925050c6e29984ad08ee045c672429380ea1d7c41e807501921d7c14982fd8ed22c5a149c34d0a660a4c42684f5099a0aac08b84ad085a235c6ea42ab8ed2355a149c533050a145c3d692e10526133423b4293885a1992142c7691a3d01d60648075031b14fc3a9874b0b6901d6064875f00ea) (q (ReplayFast.packedGroup 6 0x108c2a2886f10e221cc97087af10a21e941b4842b02363bbc77991932302050c40a81c908762c92215c90315090da635191fd113a323407d8ab6815312f40548b6116822c8c08d816d833e4602054c4bd0a5a144408c9193230205b4215836906924dbc2b887bd0f4a4c440a1802d039202a425a8bf886d3322c56b8d33051f0d3446b41a5821a01d40d283391c4a0bd41ab812d13260a3c3e688e31056151c211819f023645fa147c4bd0a2204641478423095a0d341a482d38eca324a147c1190a5a0bd446c936f0f7a2034147876519750a3e3b28293180105b62a284ad10de0d3497087d0821b0ce471282f506ae01d40b685c1109a133426a810d044f520432c818109de0da443b410d932604345b28b8116862c9c211819f24a504361698511044e108c1c8810c844f2bdc69a87d91b5105b603a82d30f6a05f40b681a58d5e09e20bec765172d05b6211851102fa04368fe8874812b076c0488075021a065c0ba8551097a14b428882f703820a3c1f184230a8a21bc438887310f24b8440488590f5e1e9411388ff0dd220cc08d848d0922047c0a18441070a0e1c1c1816d005a01fc3c387850bee199c0d2834703f203049718095014a2a0a147c4ed15122d845a08b510dd2046c14744ed89da2b5c22b8aca89db04642de834926de48542b887bb01f61ebc67d849909d916f666e8585191505d60cb833d0b82520432c818109de0bdc0ba85a38b9a1a7a2a8c2d30a22195c266842315ee1b8c69a92831701089e25e852d26de47f463c8477156d043603a810d0c56089c13cc65903023b043cd85bc844f12f429685110cca108c2cc87cd0e5603e42c2928319150436315810c83b7024403a84f503b60cf47a18401044e14b425e81311f9209e421185510d362d0447285a28aa315444458b5116462cd454487b3065e029c0bd82711c19154608c834d05a215c43dd87af0fb613b45548a9b159605ec13881f7065a08741fb821a89db03e42418c2c84f312f429685110a8a21bc43892e10f5e13b41f1873b04f223cc5404279897a1444296854510e21ebc43792e102960464168854905f20c1440b843b0aa22ad424182788aa311dc5528abd152a05ec292816b8aa205aa39dd1fd11e62a0c53e875b14fd13b643887af10de4b8434d9021112d04c62e0846d0c460fe4098873b06d9089e200833d1e8614441698657099a108c57b88a10dc62e0467e8bfb196a1eb43d987b1065e0d3497087dd0f4a059c0a280bb00ee037c050822718aa13b4435c2711c81089e19e8f43032e12642368f8b07f2089c26a8131262e414a32bc4cd0cad076e288862b021a076c21185990f9a1cac35fc51701f2168e3d887a51139076e25e852d0cca151432c886f10e24b843d786bf0a9202ec0aec1db10fa168a086c51105a61ed408687af10e213340ae410d8a221d9408647b58eca36da315c5110d5e18ac25e8665084616643e681190e5603e42c285c719751cae3b28d028ccb12f4296854510de21c497087af0cca1afc8fe8765158a11dc64246bf8eca2d6428b8a908ccb12f42968599112e11dc168834d18f918ae28884cd0eca18ac32bc2d30e5619942a242ff83ee09c410e429f8176195a0b5c545095a21c4180829e812301d40b580910d7e1d7c04882ff109a13d426a82870e0e1ed45498b0500ae2b7a3dac4bd0a221ed424187ad0f624b843d2885310d62e445b680fb106521ae08c86a3237e35143878dee8f6b21ac6318057187d0bfe04891c105fe108c57f82ff0846144447487b10f4a200442987b51a0a0cf407c88f9106622745c88b6d0a4a3d0c39f85a1165d1ed64358c3701f2227217fc33d097a14442a288710f5e0bfc47481190f6a2acc5698f4315463f243adc17b04791afe288833d0ebe31ac5868b990666120c05387ad0f661ec497087dd100205046a68f43182213d468a817b01f23c3415183070d66088c2fa921c820f041c3ad88ac81231e0423091c10ee21afc04884f5119902463ad80911dc2041a35fc4bd0a221afc45688c311711afe3ad8351020e485448544618eca1afa0b5c8ef00ea1184236852500ea135426685110ebe05ac31180752382144408c88db025a46e40f2890925c221bc2a283f3234d236e08c846d0a4a23b427a88db160a2b1c569834d01fe15c246dc11911b60be41a692b11989236e08c921511b5118626691c10a2207943af8b0d173233341a68461095a11dc08b8d1509ea3532477c07511dd1ed62a284ad0f6a0d2456f4909a6de41c416848ef8eca041c3b887650d7e046425e91c10a2223bc211890892171d7c45c48ef895a11dc1a8834911de3562484c75f1b89077654781dd171924062118900850f0ce40968039050e0bc47a18ede920f1acc2928f46821b0434585466590de21c497087af0cc9106e211841a91fb1ebc3b288fc8eef0d1c3bb49058e5e0d7444681fd067e076c97580d10ac209546178474920707745b14901885a36d212fc3f908da170412f84ef0caa1d4a357c1fd06760d5c3978659009e2c6c3a786af057923fe5428517169923f668e844f1629199645091fd0cc923ee19d81fd04ca19dc0d8856083bb052421d8e01037a03ec0ee44cb899601fa47cc6c11f89239663e80f91575228657b851719f911862118db885ff2a4c28b8b5a83bb118417f81dc913b12f47af40ab84ee) (ReplayFast.packedGroup 6 0xcc3914299829203e4141829886f72de41bd8caa8a37186c5aa449b8d72119c28d86cb0cba11721fec49b0c2a189c3ce84050d8e0ff224dc52722ea1ae43cf86cd0cba126a14cc7ff0f5e055c0a9829d0542138c10c820d05310de632d865d06f1117e29b845e8d372b043428af88cdf2efc3428bfc8ccb408c66f4663998e1a146d946578c2a189c1b6463d96ce20cc5c9462b8652096c177461b99021a1467f45f98c4e1e7a25cc64d1b750e3e25c92b084a70e3c12943f187e21d422f7cd4710c636ca2f5d44b05dd15b62b68d368bcb0e0420f45dd862a16f618e828b0bc916e634a82688b6705ec5eb45818c9a2be22bbc7ad25c23cca2a8ca8d15b22c0402b8b06892f10ec62f42b78b82146c0bb861b092e0ada220c44119fd0f5e2f5873c86f71a146c24097868607f411a92f906ba1cbc446818f012e197432d83d709ee0dea129cac1155a094c57c44e9966e10b45c144b798ae36cc25b8d36871f13a41c7842d196d13a662b836b184d0dc60fe834306ba004406c80d30cc2164c97c868906de0dc49ac444389d205921f2c05708ae37344268d1683f70f9431e85f903f6110a25bd0330905125e1b691ce887710ec25b86d284f74cd43a886f30b6e09ec38484970bdd094e212853b04a51446183825681d31f0c07444f38f961aba276c0a71c52120a220c56d090510b628f8601014e120c84a80f487874a9c96283c321110a360fe83590519108e879826f0bb9106e2dc93f104d10c6e1f085b307b10a3e00580d484a3031c12841c381221f92009c075085a018c009874b0a2a025429684bd0f1204640e18227113e213433783490d6d070e03a8063002602543c484bd0e9614540a784f5113d053e08c8226812b1da46cb401380ea06242168063029e072c0098aed150e2ba455c84bd02320d348fe85710f761f6c04a8ad50846015c564884d15d5025619e84f502623d0c5648aa7153203fc19681f702f609c45758f3b0439004e03a8189085a072c0cb8063029e0d5c18d812d012a213400982f504be1334220841b0386464a0e5c5c1067a520432c84f30301070e20d899323020a3c27681c90396070c82491b701ce45c2276cb2100ae2fb2147cb5f19120a3c693444196ee34a43ec8d8c812b14540c485c100ea018c0ba8441097a106c1138b4f19da336c1a48057095a33bc2138489012a339a18dc515029e170419e84f5026210047a18fc9088212f42768119044e33b463d8c2b178e0d341388571025e0c6c31d852508ba38747a344ed96662cfc5a788f716420cb407c87b102f609c440091270546241c084444196ee32a46c18cf11f4247f2216c441067201d40318189085a12f429690bb119e13d4712812d08360bd427688550eca2df45fa83490d461ba425687bd0f4a203498881430e0a047c2488caf0392104432c91988a1f0c1c36e857704ad13b63b28d2e888301d4031842d097a42ec434888302321d9467b8227844e145a216c7651b3110ae26f8782884703e422b8ad48837046c08c8b5e860b1564182431b81f203ec67743058caa117217ec385070e1a920aec65902b90be61a486e9063d062617c806305fa22a418d8305109a1d7c6c9805703110c6e3af8b7e860b046425e875f06d233e217ec75f105d0be603a80630ebe366a142d2b11a1107763af8284834b1d7c17e416b8f7a0246406870480c70694048806300ea07743b48075063610ac0b584230a66106c216884d09ea198c3dd87af1112120c02b881c82d7046425e853302960cf42888545095a21bc47882f9060a1104557884907c6205c21d8f43160613d454f8525159e05ec0b544418a22151443887af08823804241884d103910ae03a831b0ed214cc2888b0918ce133424187af10e224042a2431b8636077638f87690a1e2a3c25e852d0a22151423b886f10e22d5c3d78851109a077218dc7690a22065c18d842b0846046425e8533067a0d5c20d842d109a326417882f509aa280c09686631de246dc3de885b0f4a45c48c9889d03a203ec603442d884610b43d887a5113a03e4680442b823212f42998545095a21bc43882f9069a0d2497087af0a9202ec2768adb08564ac42c044ed85e2004444d431b8ed20c6a261c46902810c6e2668b090a222404299854508ee21bc68892e109ea4dbc3a340638122069403180750636076a220c5110a8a21c43d78477090630ca18dc8cb0ee60c6c22044b58eca2c52220c119097a14b42888545095a21c41a487af0906237427a876911f910b621684230a22106c28b8d0088572b6c28b8ce080c701d40ed83570e5e018c18dc423085a1d946e040638ee6046425e852d0a2212b42a282f9069a0d244378871100e4b843d781e30a9202ec47d8063116e23720edc7650985069603a80911096076c8e081a50e1a10ac216875f06362e8a215c5110856151443887af05fa120c064442b8a2220f408c835109590696048883d00ea024442581db034a01d4425842d0e1a076c3af831b962e046421582ab0636015c4268dd4885713d41428369889e089e07c8e6a83b712f438641a5a3821c3441e851102321514256886f069a0d441a492e10a9202ec155801111c1043630383350fdd02a619d8e24812b195443f40918122076c04a8075025a0d5c19c8e2505ea04340d285c1109a135411384bd0a5a14444c980a907c6))))) (q (q (q (ReplayFast.packedGroup 6 0x17448b2805d22810bbe200833d06a60d8c7ec8f4324260b0c39682ef13622f2c5668b5519e6346c7a983330906147c39383510a7a1eb497082d10a023b7468780bb022a044433b8cff03ea0c7410283e3017e204c3bc88170d4e341c0a684c90c2601ec11242ef867a0d4c1b18f4324261cb419682f11ea605ec1b9852528da1cfc2c8860f0d661b143b584890e860ae418e826901b6162430b869f28d60bbc087844101f20a8c402877f0f52120c09f84cf1abd11065778af908422b921b9c2f102f63d4c1968401067a0d4c1b192130e5a3dac1b983030f661ec43ee8801053a0a8c18386b3243a17d411180a70202363a1b9cf6b065a2c4c5468b0115de1b0415187fd1006201497087dd10761404377823d01760fcc1fa867703ea088a178c32d08020cf41a983631e86484c4a58b29153a2fc41788c1701f21eb43d883510a7a3ffc970880110a605940b38c0b022a044405d8bfd017e0bfc602852528da1cfc2c8860f09fa1de217fc0f90d82132471c83730546089401d84ca856f02ac19e92131e863f2415b8c31184e2cdc6268aad0a3e15dc28b42b7a4260adc6408acd16aa110467942b7867a484c196853702f612e429282b728da1cfc2fa86b30a8203e41518803100a1f743bf848305fe32aa2a0cac116262a3413885808973042425c82711582040465f4537867a3d0c9098bbf16520bc43d692e123fa2ff225ccf6b10850ade2e08305056d11ce029840888571c3c3dd87af0ffe52240a943e581f210ac09f40ab88e602ac1f28de718da12e427a84728973353c5878b9b131a1eec3d780b70a6d11ce23980ab1a9e345c1f285ef1bcd11ce05583530a82304c68b8c6d07ca379c19e872d161e2e6c07c810106a214f47ff8dcd1bb2149425c8ccf06c63d4c39f946d0d66164436294410ffa4b840b28167021e02ec33b84fd08e60c9225cc271097115060558d1707ca379c2a086019a9e17be3108b9a8a830cf47a143e5815631b4587833307ca21346e68b9b0aea045c08c8e4e87cb02ac1f28c6d161e0ccc68b8fd5032e0bdc5cd91cb01f2376408c8fff09820c0409f8f2105390f960558b0f067a3d0c0cb8d4f05ea2e6c1f28d171bb219ec7a5854c8a372f2c1418bd689d31acc39144b7996e067c5fe449795b234fc1998574891b334c6a9819f182d122e07c84c110661ba429a842b844e10ac3d041018d8204047888219a6125102055c0ab0432395a239c70112c1086610c80ab1cb508663ae8473015608646a9811716260ccc2ba884d1ba111ce10c80ab0eba354c68d8b1301f217fc20bd36f01464a0c3dd871309190dee64886211901086627a8218860702dc2418d8e843302ac3ae821885e32fc42418a9c84330cf45898d1b01f208646d085270e821cfc7a18627283e305c809827702f64c14084847323ba5134129c71723cd08662168dbe815702ac10c8b3706ae2ab44268c5f01f6094c61c8349022e015c632853f0ea21b748014253909a2cdc17891cb09aa319414384c10232467a10cc0ab043221341298a8d171602dc07d87b10f4a18f429f834509d1094e055884d06ae0864181853f289e0d143a8863b0dea094c1b7819710ca0bd42fa837b0666105c2168d37003e36aa1bdcaef15b22be454e84250a7609dc2e286931d8e4dba129c25306f5105e695801f1b1d0c0e10c812d103e02ac426855109aa065c17a830306f31304385430386664ac48c982771809086605582f1032d02ae055852704322cdc61883451e8e2ab42958c570d660c0c61c84b726dd0c0e55680f9065e149c7a386b30a9a319419e8f4317620c0c6138467092d0c0e8fe82751c621eec1838540843302ac293830304322d5466f833d0a9a3d1c08b851b025a343c33286b30f7a1dec26080570dd2341c39183790d1a19d48cc42198a4e15347a386b304322a345b380f9079a3c8431e42198a4e3d1c35983450a56153420b85490432122a2a4c5ef1a8e12de3dd848d8ffe0f32245cd3708ae36ca20bcad9160e1ba405143038156149c1818b55159a1534199851b1a1e119c08c8d071fba4ac2181c0ab0a4e0cb425b833d28da3d1c7a185f50d663f241818b2901f209dc0bd82a3100620143ee877f043a02dc0fb8b8b08ce2d12181c5271e8e1acca3685f5067a3d0c2a680f90606119c0849013181608645fe430381f20cb4331866f04ee05ec15187fd10064b843ee82d10606087210cc53b01f20cb408c84c11ffe089c09f830109be1e843d187a725c221643d787ff11461524246848b02a60a741508413082e084c10c87110d2512de0558527151a0cf42a6946d1e861a6c30a8627153a3f24233845d115609dc0bd84d51fc502ae0558c4d166e30c4556933d0a3e145c3d692e126de30e48e58c6506b7046414cc4c1044d02ae30d835b01560d5c27480f9066612dc6c28d2b0a760d24141936f0f761ebc3ff82990e32054a25bc51f085a12dc69b853f0692045ca3f85da815702ac1ad44e989d22de21adccf3085a33fa055c35b23960cf47a18fc9015636545f8843b260a363c34b8a028157180424180a7085a1ecc5fe87dd0155186e5468acd0c362bbc56c835704a62be429d80a30dba006c3a8865b09de51b480f8f468c372b345778af9067a10947a18fc90eb62a7224dc4df0915119e24d84670c2a189c362836f08b914de4268dcc8067) (q (ReplayFast.packedGroup 6 0xbec65987a080f7005402e884d19320d0c0cb83570b06097c01289931406216c26a807b06f2071c5948c0500ae302a03dc4d517ae0de40e3405d8686060c17a836322de37e418b86c725ea1b6406e8bc32725011e18b8866806713d4008402589ee13fc1f88b1a8023005401281e5068600440198cdf1a2e2d543ae8d1b030e343c37480571e0a341c140874d09fe0af2019c0330022009400a81e5008e04140128355002a07f46d08d531b7e0bc428f828301823772023cad9031a2c4a019c011004a00540c3881f0066011c5b38b8305e22e4a023c45f01f2011c22b80a325061c4c2a440479a5602ac6a3403395b22a3422b8b068023009400a81e506e23cac01280150022034c0688561051a009c0fe834304aa08cc0c2859303ca0d5434481910366047445592f91e2e011c0bc933f058a0a041b8803307b638b407c8f0d075a147c6af40339626368428f8f0c804b0054019807b0932009402e8c8119be346c5668d0716aa38d426480fb022e14f42b8405d802a1264012805d01c202fc71a801509320174393846d0a1a188c1a180c50506098a062c50d16ce15b428b40bf802a126405f805d80ba2c4a012c46d09de0d0c31187f107f222541ab802480f701ec7958033018a04163ae860081c30dec5a240c5806601ec6698b131b42354c71a851f05062c4c1978b9f0a2e045c3d692e10886091a05fc18d15b101ee01980150732207c14c807b01f20a7c28f80bf044e13045c94033802a0d0c01980c50c4612641fc87f1279a19a407040c580663cac01980c51b3a1d746d040c58066312c14c851f0a2e1eb497080c50eba211c66740c5806606ea060c5170f62200407c832f002a0d0c3968f0d1ece0a840bc8dd10d6608cc29280b1020a39ca019c0150686472c7a18131053200cc03dccf3190205dc68b403381f20a7c28f80bf0a2e2e6c5a2891f17062ca45c987ad0f620f8c21286410b8a130429a883f03f61e943bd841d0832089c0a280c501820e14110811300f619c4019429f99562de47fd8d94817f147c1ad80be85332bbc5878ac1151a0dac57c426381f20cbc0a48f0d02ae05e43d68eff046905de0bb8b5484431204243813e8377334c6f38dbf06d636820bbc36b19fd02fe6d9845f198e37641b28d948157147c14c403b818e144200ac0ab00760d04453803b015600544268c5f166e13d461c8aad01f6045c1a484c900ae15c4632853d07ae31c202ac5ff26dd00560dd803b09ea21341778333002a363c69f8b8b0a3e029c82c898c802b02ac01d84c905de0ccc42684f503760d0418187ad0f664b8446087dd002a0d2c373898d044a2de4053805506aa4ce417a8b291706406c29c86170e9218ec34e87cf0bea07d411081cf044501560dd834b11822d1415b8b82802b0bbc01d884d06061eb446092e10f6e132419984f503761c9c7ec8341052a27445b38d2b06a2140476e80bb00aa04440bb86df04c632441aa933905ea08945eb8d3700ee01ec05f8613029a037c409801503ea39fa131d2e1053d05de01d84f516ce0d4429e89d106661c9c7ec83410e920bfc648933905ea34dc1128bd702ee098c3238643017e01ec302843d0d490bfe1a78d3685df00ec42681bb1fb20d045468aef1602132427a8ad90dce045c1a8853d0e4e3b742b887bd0f861e94406877b0286047c177933905ea2be454e8263039a115439142ef95820d3c57c41cb8e8a2ed4096881f09aa1c1c8df84c105fd06ee01d80ab09ea21340dd83d7173e37446a982ef162506ee01d84f5109a04b440f84d5037637446a9870709923ba48df41bb815600ec27a881f109a072c0dd85510606125c1a383330f5a15d49708dc705a22e2a15bc5390e0506ee5a28cd319220f5c4268cc700ae32fa0bbc3e30a7a029c28f84830f5a1ecc97088c1107214043a4841507fd05d613881f706661fba02ecd530cf6374201dc0ab00ba2cdc01d8c39186205dc0ba862118e105de02e803b18722cdc08b8c3118be13242298aac822b50b476e405d822a02ac909833d00760174292873f0d6605d40bb8acd16aa33cc7728d1a82ef05dc0c683cd0ffa2014970877f131a120c5bc4177962606ec98483cc82eb1494a36860f067a1cfc0bb81970caa168c17b405da42605d402e82b7159a2d5468382ef8666007a15bc18d06061eb43d892e1100226341e686c1171506363108a8c80bb017468d417582123f649098175031a1544761812d06660c0c177877f05060adc7b581f7068e3aac18442ff8e1613545da881f237d0456055803b02290a7e8fe8d36822b337c19692131a562d9c19e8ad901f2120c3d687b125c2200408a852528da1cfc30786b302ee0a84a20830117ae3ffc6a3854d1a6e17fc8fe8167053e324208acad909061ec442988010f5a4b8466f832d13a234fc2ba8f670202179c08a81110602139417f8167017e34da178c11b09150bbe6838d0f1fba165215bcac10cf632fa0ddcb130906368202ecdd1173e354c07f84c9022e221c790813e807702ac396833d24260d4c7a18fc906c60adc20082ef12e230c45d88b37189a2ab46388f530a3e0cbc07c83510a7a145c90a87ad0f62319497087a51002214c3bd85011dba315c05d810f022a044405f8677063a08143bc810918be1b0426481bb0dde0a8c1128c43007601dc0e981cf0bee45143919057105a) (ReplayFast.packedGroup 6 0xad475e41b5a26e09a40da832483af43cc211826f0462075a126c26904ca16bc19241cb81ba101a0c8c61705361bc43764157856607ba074c3330a2a055a06ac5cf0baa05ca05ec3390f1501be0fe833f185d00de074811c804313d4010818d03960d3416887bb0f5e046425e847f025a00dc009806f0e0e09b405e8107020611fc06a84d921c9035628a884b03061e0419991fb02ae028407793750812392c1f483e70c3a1b2400a817301be172c06a806d07b502f602b81bc80df004c23f812d03960d3416887bd0f4a046425e83390a5a0d5c05e81bf132606440c18e250ae203bc0378ef12302464c12182412376436c32a809d01b21eac098406f82060ce426c82a100a60364037824c85434e149ba8e4b055206ea126c339028601dc3588397079e0a84350419186ae264c23f812d069a0b443de87a5023212f426a91810222050c0e48190817b11fc09681cb069a0b443de87a50f76046425e80bd06ae004c3d7833903f609ec126836323260bd40a187eb132607248c0427b8a2a0bba126c52326ea4e1427d827a817b0d3425e80730ff500de010818d03962134131803703120fbc01084bd017a063201bc47f109a135409681cb00261cb419c85270e8207847a3861506ae12f408c8ef1069a0b443de87a5067238941548143065201dc9008036839713d4009847f025a0b2c3b8877306ae06fc4c981830eca2dac5c381cb165a2cec1a3811b101e067c0fb82710fce09348bf42cb80262134909883d06ae0ce4012847f09aa1cbc09684bd2426149c0f087411e8e185471282f50552264c194878f0596436c8c0824102210b2e08d82c58ed22da2150c29b24021eaa0e5cb6b165a046c1494111899a13548c940378f1e037a010c0370402008204ac70b1b9604446a54021806e00840c68263012a13d4096846109ea0d5c0df89930eca31a46a58c0f022e0536138902681871d94585409584c605f201bc021006e076c0f08012806f00dc031c3ef00c500de0c680210e3e00dc0618767012a31a2061c7651bbd025634287671b6d00de04a884d0672149c3a08f470bea1acc06187290a2a1c2c29987691b9236d4111803681872c24555868515ed008606183ef0041030e165818d018613d40a681ca84db1d7c46841cb80ea484c15081cb020e1e04226851506661eec3d7815701de3af46c084cd04460b3a0e5c0752426072a111c53323fa109c1c841cb820e1e0422687bb0f5e02dc0dec7650ebe375a0a6c4f500ea484c19c872f06ae14fc0df87531c4a0b1436185b50c3a1bc4350858f081203740a684cd09b6414c1a681918eca2f6460481111541053642f81ca80e71d940fd8073022303ec29985f08187063403a8339037a133405e884d109502f61a6853302960ce442581a50a4e0644a36873f0a2a07dc19985f50d66088c07d80b7006e1eb43d887af25c2214c43891fd02ce05949b7846508c6151405e80c302220dd4275843d085e204c0a68a310c25088e0b786850f8905be6d687611b6100de19981f7069a052c07d80b70f5a1ecc3d892e10fba214c0b3816526de119423180bd01860444275843d102612ac0a6816f1052184c23e8037044506f603a83570a7e0d148e5944f0ea209b437d83e70bd211343dd87af03f614540de87fb26a60bbe05080b523f6232a0dec0b7037a232c050862e859f1d7c449412f84e204ba165c0750596484c3b8807524260d5c8e5853f037e264c3a985b50c3a1bc4350858f081203743b28b87165a2dcc213858885971dcc03a85270a9a20f2162c33f246202d43ca8046856f07dc138941c85430cfc3128186853f144c28a8a90853347f43dd87af0af604ba146c513092506360c687650ed232146418263a426004a0c6c33904c613d4009921311c6237c71282f5031a0a32147c4091ee6392a0c6c5150a661d942668c9319762f0408b8141069215c43de84ad01de06343d2880d0ef6109c291814319423af466586e905f2047c21c81cd09d211ea146c7651589098e40388e1109a223c009851503c2149c2a68f470d661da46608c29199227b405b425f80c633d212ac76515a1091e03888b1188d088620884908403060c00941fb8ed212d20f2c7651801072e2918e7b088a1b44103943908f506ee2838e4683230d040f088a70191063607d8cc2830f4abc91886a1040216bc33441858c3a1a820c1c0b50ad505de32c82ce827f0a0c1a38fb5081d04de37e86f702630a6c204411d869a4b3a089c32504cd041629e83510e1e1d22070c32d0a3e13b41838f0c818b100c9e485910d310306a0f82e10d3102fe45d821c815701ec048c09107820f0a048c3bb078e0f2483e407ba11e421a006c00d051d00560438083004d004600a81e10021017682b8137223a04e481e403381621e32008c011002a0d0c396803303fa3a0c1aa879080670044019807b002a0174426809108da13c427780bf01562a345a28b9f16522e2c5c18e350dce14e43258749118a231c3d7880d1c020bec16540ab8bfe4dbc3e088c90f7a203408b8fb901561b9c08f82cd0e9221b425b82fb0c9615d465f40bf95b232446958b671a7e354c69b8e350bfe03ec26481cb0c960d3c06391fd07c615c436e87bf021e1df42f284b08123312c6288df3022e3ee4055898d0eba1b9c3de8091199d02ae5898dd1091a03ec2648575027e))) (q (ReplayFast.packedGroup 6 0x2cac22780f903c2149c3d8881903973d1c40085a0838f0cf444784e7002607843a086571092006c31d8769153e04bc55741378042013c0fd8807010614542c2877282370084027811b026e020c00981e1068a13ec3b4851516ae33846198057028234243dd87af0aaa4dd2041c769010504de3b48ace8237013c08d844f01f201ac3d887a5113a0b1208dc4e70ed21baa035c51500d5020e3b28d1c80d712f408d404f84c6013c03581070a2a008c485851701f21ec43d2889d0ee101ae00981810cb2520436e869f0d3a13e42778023080616c414d86f700d606ec3b28ce30692015c7ff8d0b01de11ea035c4bd0a5a072c08c80a307ca2372027c2010042004c90981df06a6013c4858255031a06ec28a834d05a21eec3d78765186a02dc8fd8d0b01424dd409b84fb0ea1013e0108013242612f40ef806b02321d9402783691589013e3b281190026484c25e847f069a0b447ff87bd01f21e949888107028602d403b8599009e2b9c04182f30425020e55881f701da2a840418271038e08f2035c0210026484c25e81df06a614b43b8829f036a0c8c23b832f0a2e1f343d984270fba1d945a48b73044e0444087806b05e63d0c2eb830d0d6a0db4176406b83ee20ac035827110d63c5410e42138bae0f6c9c581f083bf0084009921303be09540c681bb069a0b443de9311101a1e9425e8515023214b43b28ce31a061ba411187050922050c6758bcf070201dca5a41df8396115c46e82d30a2a16120e5c4bd053e06d408d8546838f031c08590e108223c6c8ec41bd8eca2f3a0ddc76516b106d63b28a9082e30a6c34e411b8236089a041cab115a205ec550406380c62dea027c52d084e0e0c24d84ac804b0dc41ae834303fa009498d873f057a020c31486330c5a013a04bc72f06ba01bc446809705ca17d431485dd000e4ba20b7c1c1048d055e1ac947a82ab14ec2b3403d807a102209ac347056d044630e86f0812312cc04840ed8306403a074c69503bd01be058806e804b0c4401240d58a66117a05ac563060902560c68c8080430a5401040838e6205c203dc45b283e1b6c7e840738b221b52035cb5902f62cb202ec5090375012629985308047008c14a80210092004a013c72f06ba223419f80b5004e42d415e4027867e07f405a80af00de08e42c982ef004d012619f81fd06aa3a0c05a90b50fbd008e00984cd0046148c02e804912d60a5401084f500d601cc08c807b04da2374a4081810fa6145427c84fb0b624d0c9ba847b014203bc6fe889c80f701ac27a80bd0a4614cc1a481410ae21ef407787a5028601eca4081810fa613e42d8934308f501ee4b588410e0e01f423781911b0101ce29180c3051a1184a4081810fa613e427d85b126864dd423d80a101de05543d692e102821d946a5406b86724ce427a80bd12d61f2c118884104da360408b814100fa3102011c05d009225ac035847f09aa017408c804912d60a5401084f5025a008c32c8181236646ec36e8765023201cc46e8d43059630f2039c1190a660d240a0822f0f7a36bc988822080d7012414a802109ea008c3e580c30eca352c1a480948047041c3c081bd004609b202ec04912d60a5401084f50ee21f2c0c0817d290213bc27c87d30b624d0c02e847b01de1d9459d8a9116d603a4828883280bb1d945c78b3b15222dac19985948093004c26682950042012402e8773017a13d43f5824d022e05043de87a5028601f43b2821e80bb149c1a0873f0d8e012442684db0e82185443b82a1052a00841aa80bd06c61784159805d00ee036c0e584fb0752106c06481a500d60ccc2d38225038e0dfc13e816e80bb0a5401083410e82149c024884d09b61cfc05e85690bc20d541b182b30e5a17d400382a906520ad4039828700ba04d4348808300f60efc1e592ac81072dbc5f291b703a245c2039c5e106821d04293873f0d8e213426d82a1052a00841fe883d034a14cc28a82f90b4e15140e393f104b20dfc13e875f11e9012614a8021015e0124426877306720d541b1856904620934096814102061eec00a87af036a09ec0fd4049852a008403983410e82149c39f861510ee012436380d5035e022c0ab81f080e70a5401087730ff615a403940498092021c14a8021015e020c23c80dd0a9e005406d80770682149c39f835506c615a415a82ab09aa0a1c00180ed107a1c3406481190222084c85042ab852a00841fe9471107a043c0a187a125c2050476e82aa80930a54010856900921dcc3fd807380e60d24126c769109d012619c87410a4e185443b804909aa0c6a024c29500420d5419c872d0e8217d400383630a4e1cfc154832905660ad4363861510ee0a842b483fd072620f406481a50a66145419982f90a8a169c17f8691049a03640249471021e4ac43e2424d87b62b8412642ff8666145429981f505fe028406f804901760964a38810f2562058c3dd87bd0fb61e9410e81430f8e07142148d411baa1b9c82984a324790bfe1998e4323f50be643792e102820bc63af82aa836b4dd420480df07ce18c42c580d30ab217ca076c35506720d8c293873f07520a8436382a9056a0acc27c836f01da06d40298049815e005406f80d30092009a101c0d30cc102be10180d107d202bc04f42ef81a616f20dac0d303690b2e19992b0854315642ad85f884df4b6c32f42319d16) (q (ReplayFast.packedGroup 6 0xe460098d8e870b004c5c5437f802634fa1bdc013197d0dd60098dce86e7004c6e84371802631921b6c0131b650dae0098d7486d3004c5c9436580262c1a1a5c0131bb10d160098dda8687004c5b8434180262a32199c01316f10c9e0098b668647004c5aa431d80262e6a18dc01313610c5e0098c308617004c67943098026341a182c0131a1d0c0e0098d1885ff004c68d42f9802630e2178c01318dd0bbe0098b3685d3004c62b42d380263132167c01318d90b2e0098c5e858b004c4a542b78026302a155c01317950aa60098bbe8543004c5d8429f80262ca2146c01317ad0a1e0098c14850b004c556427d80262c4a13dc01315c909b600988ea84c7004c577425f80262b3212ac013160109360098c16848f004c602423580262a72117c01317e1088e0098c128443004c5f1421f802636f210dc0131b75084e0098af8841b004c6d54201802634da0fdc01317f907960098caa83c3004c56041df8026331a0eec013199d076e0098cb68397004c6ce41c780262c3a0dec0131b9906ee0098d4e836b004c5c141af802633fa0d2c0131739065e0098d7a831b004c5cf41898026379a0c2c0131b4105f60098de882df004c6694167802631c20afc0131af1051e0098d7c828b004c6b441418026357a09bc01319d1041e0098c9c8193004c62140c38026345a022c5f50c3e001c02240ab83fa3eb497c40918e621ccc0b94083861639f2040c15f042a085c85340758156024403a83c3077e4ab203ac3cb222d018e00985b31871013e0098dbe808b07f41ac8689057207f41ac86890bc606cc0228327046901260fe833b261642d43ea4037a85a1672012c14b006d008e3598a96804308343fb40138042008c02480250106077400983450a7e0322012c049004a013c4258189067a149c7a181a50e7e0bc4197844f01f21acc1418efa809f013c031854d0a4e01d2031c025009e0cf47a1804902ce06bc26181da809f0d5c0248147040207ec29f824d089e1d443d686dd10120eac3b9404980460124040804900c6008c09b8263009d0126061817d0186041c22787ad25c201243af8765028a3362024c06306aa01243b8814104da3d0c17981ab061a0c3c174839504c905163b891fd059d030e031813704c6030a09bd44f00ea16d4071c5d30309030e0318021018604dc297844f0f5a4b843b284cd08ee109c6bb85d70d3e196466591fd172d03263b48d1080c7009401180630103242c909807500421db2031c263004600940de802500c602a4011804f002606ec3e591cb289e1dd4076818d0b6a05bc30e858d0812036406e80e3247210cc06387371a05018e0128023009e472c17b404f80421d946894025804a018c02785a7031207840d280c9038e14542bf82f0809f018c027819680c70094027884b0fd6051c10083570a7e09343a882830df61bd403a81fb0a2a3c342bf8179119618646fc402584c6013c14a8021004a1184420810700ea113c07c818301da1ec43c087a5100205eca20823d22521acc2a181091d16051403e8d80804b0084031802523961d94607402580c620ac29981e5004206d4012844f0f961eb497091fd02820b4a031c04f1c4a0c3c18680a906ae0a5401080812396030c146806302f6004c26680ed126a089c8f7810f09b20bb4088836c8103013c0548357052a06d40e587cb00ea513c29f877501da16d43a8816f0c3a0444201840901ba1e4c91c80810866150c39b8449093e0c84a45817b1889072e28a802100c61d942bf8d4a836b0d5c010859911ba030c0da852f163e028a027c2950042013c17b81c70b4e472c0ef41c784020cf40e3818903c2149c0d280c90e7e0cbc22780f902f61acc81241c78402472c0d78013089e03e40f085270f62072c0e342019096472c0a341df8ed230320edc0210e8d071e0108728835f00843b7416780421c7a0a3c02103b5013e14a804f00ea0bdc909818301da472c083878110821dc428a832f02f6113c07c8f0d0a6608f43d687b30f620c1c180854325c21f743d2880102ce051415180bb00ee01f435980df1b02028474581110436042416781d5039244cc8988413224a051c896404f8042013c230817da4260622027c2950e5e0d5c02781810cb22c6c17b80b50dee0b5c1b0811b878a1a742c5869e809f008400992130186013c08d813708d247f209bc0210f69046e010817c8007036c001406380421d94634404f80421d946654025981e2c9c4738bd48043013c01081a50a2a008c41e86bf03b900863b480250042013c0118acf04be2d5c041811903c2149c1a2819718663d1ca3684fb0666164403184670d8a185417b836f091206bc134806b81b24dd2031c4bb050900963b48021052a0d74027847f0236018c266806b067a065c292874d0e7e4c6c01284fb0b221b141b7801b262e099c134820501b2208a035c515009e053c3b940638236145402784bb026e0cf40358f4300c501ae25d8515029e01aa09bc43b0ff5046e0108295009e11fc0fd84e7067a12ec22b8adb00260dc42338f43155e3f2408484d516062a7c07f817b226101ae0358b6880431da408d804f034a00840ee8515104a161441e411b8042013c08d8137067a3d0c0e3818d002607843a08657003618ec3b48b57186634040978bcc838f1da4027811b026e0cf47a181c70a2a1334031c14f00c6) (ReplayFast.packedGroup 6 0xcbc07c869f0b16177c31b84d11d16217435982190d5502e61aa820304c20964747869d0d3e1a242c5817281670044143830302020dd407c818102fa0d447ff8345016602ec28087bb0f7a1ebc3ff87a5090651041f486b31d16065c38e815a81670d4429e845f021e15c476e871d0f761ffca20406586c20d540fe8065058e20c2014c1270051010e2b4801d0166014c0218521066e0bcc07c859d0f621edc40088bf017101960d9835903fa0cec2b0868908b2019205cc7570d7a0934a2082a30e72059c0bc85f5031502ce021801d030200ac057c2f30ad211a407c86bd066e308c3d888010ec6030c21482a281270da43ab91cb0319010e14e818100831d5c13e402b83fa0cec1ac84650ac21a2400e872f003619dc1b780d90b2500a600e8569287e034c22f401d803a15a4008802900560c0c061875900360bfa015c029002200742b4802b03c615cc1ac804107e210a418e85210b3a3c343d6828106024b8417682d1021e0d2c76e81a70311010607c85730ec600f614382f104ee402c923402b805200740e3802b003609f2015c0110eb20f9a014c011003a055c0d981b10ae60d642b481e30e9e0d8c060830d06560c3c1769137021e036434e85f5005205c409986b300560c0c191825f05fe14843dc8edc80570044021802b046a048c13e402b81f200ac0be824d005b08642ce402b82460a1c015829e8053010c0578029050e08d414f824d005703e42ff8351243100a60bd90a7205609f40538184803b0d642b482a708ca078c1b1830d067a0bac17681ab04c2043c016802b007a1964020804300521b5c049801d015f0c8c12f830b05fe0454241401d88c2118c0bd80b9209e08f4894801d0276004c07c812b23de134421e40298ad20d640f18363067a0c34176810f05d606ac130802d005600f432c8043008200a4049c683010e05ec8fc871523e1021e18180538eae0bfa014c10f0cb2010c014809301ba021c231813704be0c2c0d780a708424332014c10f0cb2010c335802880870bc414282ef062e059c99e8351049d00a6014804301ba014c10a904f23d210bc11e4053a0c24984217925c80870204750404183261b6c02080de807b00f40c981950072472c980403d8c6a106c04980dd08e2118422982d2805b043c143823505560a7c2ce87ad25c23b74126815d0ec6088a015c0af06b20d8c18682eb04c206cc0d582ed067a0c4c18881e3054e11942b480ff0cd61964076814f0a46064401580df0086014c0598ebd01d6142c049803d209e08f48f4802d225100f60e7821520ea059c3728370805719ac057826103560a9c23280dd007a021c20481250d064e2c00181d1005500f606e866b2936023401e868304de00aa0c8c3590ad20a9c23281e306c60c3417581ab0366098407f814f01da19ac05782ed067a0644a4d80b301be023401e8683042200aa059c0430166014c09280eb09b24c920c8c3590ad20a9c23281e306c60c3417581ab0366098407f814f0a4603b432c866b015e0bb418983110322111c184869508e6102407280dd0126418492e913f24c200b6016842e861319ac350830901be0f841ed84a10a150c260158087024a486c108414f86b20d8c18682eb035615a4153846503c606cc07f82ed067a053a148c213041a0e3c1b6426f84de07460e8928f21824404125928684df429c87191eb049647a2108d26524be084487f414f886618e40998191061104ce2258291025503fe1b1830d05da0bac19e900f01fe04249e08523239609ba07fc3b723961d449c584f908e203fc178828505de0dc429080f9029e4554240914c81ff119c0bd92470aba04cc89482771f3a03fa238c30308d31d8c06143b7a6660edc233830301861d6417f446788c605ec923809322521a1c07c81c688cb0d6496941d5a4ce4a640e881d523e6010483942a784b60a9a231c0dd08c30204923445f86b217aa22dd1cb02f90f2e1fa84af115e0f2a07fc0c301f203fa22ac5cd106d0fae8f791690272413a1dcc1370d7a065a184c4db02524a5a07dc0fb0611070e0e1813483530fac1dc81a90b7d114e944929507ea430a1f5c3b907d60efc1d3908287d741f41d992a2815b031c917811c813f07fc056809f07d6176207fc0c301fe2c0a227c01107e10f961f284dd044d11362679142889303bc2e344438dd20daa220c01105e10ede1db8c730eae31d21dbc75d0ec631da14ec763038d09be999826e82ff0a0c07c829c8163004406383fd03c2148429d859d0f5a4b849b780b123960d6c0ef413f835e0c8c063809481630c9c06383c080b70cfc19484750d5a02c41868a0680a307748fe821a805f0edc01781c500a2161c2a5805b0f0e1e149a2866702fe11c409f932e885f0efc217401380263daa21ec013088110ee009851a886f004c25b443580261232008c013002110ce0098f968863004c367421180260842217c0130a0910a60098fd4884f004c40f442580263f62211c0131f71106e00987f48833004c710441580262292207c0131a8d101e00989d08803004c61343ff80262d121fec01319a10fe6009843087e3004c6f243e98026367a1f3c01316210f5e0098d848797004c21b43c5802610d21e1c0131b8d0f060098c90875b004c56c43ab8026337a1d4c0131a550e660098d24872f004c6a843958026354a1c9c0131ae5)))) (q (q (ReplayFast.packedGroup 6 0x32448280530472041c02384430e0901762fa827b015619ac27a802f07320ce41a181450a764dbc3dd87af045a028419b8357003e0e4c1a4872502920824241820f02821fdc140935310ae520402e40ab802201b40cb4013802603ec12f409f87c6055204bc09707821af40f085210075025e02183ff239607840ef852106b5022612f83ad08ae0d02040d1fd040101ee14682a903f610ec14f9425056d01c61ca806f8eae1d74017406d8ec600e2035c32f0c15019615181d30e45014e30f818f0da242c2028c06d2435009e037872f06ba223417281fd04ca025c013833f120a027c0298465264e02ac050819d007201440328763043d019603287630349019629d805b0ec60e5a02dc349022e4dbc3dd87bd0f5e203411682c907d20bec28f815880a3241401c806f0e5e0d7444682e503fa099404b8027067e027c0298465035a4c9c05580a10426098c1f38235075a0d0428e85fd0692022407a82bd106a0a0408b805080a7158402d4051a5c2202479280bb02d2011629d821280871d5c0b7403d875a067c0f0402f805e00440d2403b9f1e0f32017c03900220e5c01d8303005e18840be402f80220c0c14181170692052c1f3821f01f20cbc29d9283027a4dbc05187bb0f7e1ef436e87af0ffe1df440681810036145c1e6817f059202c431d84e109c600bc20f403b80220e5c08b834900860a1c01e804502fa087c29d936f0f7e1ef43f3880d0d3e18ec32c83fd082a00ec3bb4045869214f44c687c111921b9c3a4863b0d3d00f60088045072e010c143811706be0f9c028817d043e14ec9b787bd0f4a11340cb85cb0ba200f436e86e9003616d41a2403d8022045c10f853b26de1ef440683e706921c1408f82cd07fa067417d865909e6520401e801f04d21a7427d905d00d60dd2028c011072e045c1a487450a7a263437387bd0f821e9440688c9089a1c1408f82cd0e92065c1fe819d05f618ec30b85d10bc6099c00f869d040a0c941ba863708de08c4383404580220e5c02182870672045c99c8e2507fa05f44c687bd101a1b9c382404380220e5c05e81bf07fa05f4373834f043d00e6227803903760c7408b83490086011410d404d8692052c40981f51e5d011629d824f038d010e06180430672113c17a836306ae00aa021c03903760c741a4844f038e0cdc0218339044601141aa8363005615d40de821b0a7605943dd87bd0f5e1e94406844d02be0144096804c80a3113c11680a100222eec11880ab0396120c167404d844600e40dd834b0dd2130408f814303920734024d19d0aae4652022c223063a010c01c81bb03ba01141a590210f7a2034149404583ba00e40dd831d089e010c01583570a7e1d4436e870510221f040284043807206ec08b831c807b0d741b781128073004427a80c307e2071c14a85210056472c01c4037806e47f2016c75702cd00a63ab804e803b1d5c0a3400b807a0074014800b008601140168040808b07f40f1846500c900b635e875701f20934016816680870074005856900a500f600e800b00571d8c3ab8188803b002c00e85690dfe00ac14e85210ec600e618e80c306b60d2a015c02b03c6007437f86fd0dee00a400580110ad205dc32c815d05ce03140b880c101b21fb401c8235053e0aac1ad82b680731fb401e803905de0dc41ad8316807300e4191830506160464053909e807b0a1412f803982f6519a015c355003a1bf437b872f05ae00ac32c83611636046a015c011003a0b74022800b015e0a72014c2f3035600742b4835506c6078c186830f071a0abca0d83a301b616dc0f881eb0b1e066c01c881b09460ae41ec84c480170044005828707ce15a4181801d0dba069446a817d0dfe0d14260811907c9002e00883e70ad20c0c00e81c101f200ac021804505e2424ca0f82e11a46064c01e8653001e002c0148433073e0fc446983e8808b00741aa833b03fa0b642f180d901a216dc98585930092011424e4043800206c416e804d007a0bc419d81fd05c500f60e08209283e0b8469186db0326075484c8217227d00ae2b4801106060f9c07c81a50382007401582e703660b7402182f1007a05ec1f891692252046408483450df201c406e8463214e0a6c05383e880e30fac82784d100fa065a021c01d05ba06c419d81fd0466158417180dd04923d62015c01100560bc419d81fd057500ae2b4801106060f9c07c81a503820074104817b00560fc413b803d05be459c08c875d08b60d12015c56900220c0c0bd802900e20c848ea80db01ba16e404040298ad20044181817b07ce03e40d2832f003a00a4134815d0c7616dc0be80ff06a2054c2418fff01420fa41a286f9026100a60088361003a0b5c2b4830307ce03e40d2835501b6080c74780290652097434e869f0b1616c422e832502fa1be41a88fff068900a6340867d039219fa00ec01100860f9c00880430ad20074179802907e201ec178802b010b1d740be407b87e20a1c181820904ee05ec08080e106ea0fa403d930523ce159438791e480530074008804305e60a1c2b4830306aa0d840d283e7030203e4197817d06a23ffc1a2802900ca0bc405982db0c8a0b5405c80d30c76096c07f8153090602841f4808501d61a2414d40ff8f5a1ec44608801020a5102075c08503b218aa069c011060609ac102869d00220a1c178810106ea) (q (ReplayFast.packedGroup 6 0xd0204cc639002604248af409784e205ec001409586763d0a048c02d05e1019e08b829e80c33c6c05c405f866e00e202cc05900be443c07d910a80bf03ac082910680b3443488480ff22250146037824c8063025c04a400380624774001904d00a2043c11e4051806247741298059000600c41ee8003209a00c48ee91d50272459c09d912700a2479415a85ba80b300c48ee8003209a04e48b3813b224e03948ea805923ce129416f8e6280b300c438b91dc80a300c438e91dc8007475c001823d00be036c06e90e1214a0fd4030805923b20f4c028405980b2104c04c812280c308f402f824b017e47641e991de800711fc001405f847a00c48ee80d323ad017601884c123b9014634591de806300c48eb805d23be08f40288885263212bc08a40518062033c02f91d900ba477c8eb857d047a024403091e7093e01448e391e30b3604ca030c05d0e2a477a018c0cf23ae024402f91d907a24134018805d23be15f411e867d1e124384033806107de0fcc3c3801101be478498c812708a2135404d85290929033e048805f23b20f4402e81c11be2257c00593f480bf01741c080b3000601741c080b30122022c02e8381016611fc8eb823d23be017c87080590aa6472202fc09108fe01748ef859f01ae429425785531042017c9c391c3024a033c20891e2812301748ef823d0226475a02ec091209a0f5402e91d923ae03d411e4091812208f208ac0d9214902669cc81308123005c02e91d923ae19ac048809923c216942b740998cd6040404891e10d2a478c208812b2732048202ec23d079e359c826811523ad016e1a6805c8097012c1228241230d012e86b824321b9011e1038099081500ce1a98672800b0cec1e08327069a19ac017835f05a20eb43dd8521242a1ebc1d5822d00b602840a381b9084a19ac0178033052a08e411b823b0f2a07fc023868f056204b4213811b007a0cdc002804b0aea10341bf40058cd600bc0dc811b007a03540cf85ad06f61034002411ba30a1cdc8c4404b81aa07d4392840707820eb41d48201081e0d3419b9219004a47f407880f7087210fc3dd87970f5e1fdc025822d09520294004400581aa4dbc3dd87bf0f7a1ebc3be87a5101a001403e811b028500163ca90b50cd600bc350869d0b9618ec002814909aa0de491491b3237202440a14149820611bc00a86dd01be047c38280bb007a10dc0f281df045a0f8c260841d02860fdc0e49196828f19ac0178235058a0aa414681fb066e0d3408b801f0a7647f412392190f761ef407780f101ee1ebc3d2931100a608b40508239008e0adc26086e90162050c1c380e100fe060c3c3822f014a17da02dc14706be0cec02d80dd0d421a7485a823b0b5e2244334405b8676061c27a8423028e0bd419d805b014208e40fa814902de10d41ca81170d3a037c31d80bb02c21fa412b41498cd61d5c017405b89ea051c17a866b005e1d5c008827d086a0e542ff805a828f13d419d933901520d8c04180a1028219ac01780410cd600bc021822d0f5a4b848fe8028828b0c9c1ff829f00fa271a0a0c06f031900e601c807d044904f64af8845036e02ca09bc337066a0a1203fc3a500fd04ce1d285c882630e941fc412b874a0f12093c3a525d904961d2838882470e941c5401d8842007208dc4cf003904561df801c82270ef400e410f87920072083c4bf003904161da801c82030ecc00e40ff8762007207dc3af003903d61d3801c81d70f1c00e40ad8a7602b2012c53b004902fe1de83ca812300c4217403f866a02fa002c0910009003e007803e81a70eec00e40d18a32148412a40b790c6076a046d1fd03f609cc1744075a7de11142534039898e0072015c0f90692045c01584dd082d00ae01d82270e26176a00bc02b0071003e00780170119012603a83e1003900ae0688763016e01240158011034a00441f3830301f20bdc00591cb07fa3fec1a240b780221d8c0d28049043e14ec1f3830301f2034417980b681a300443b181a500560d5c02483e7060603e410f853b06c60cec22080d3001602de1cb80a30e2e4a0a024c02b06ae0ce45d580110ec6087c0088763034a00ac1ab84f5072e045c1f3833906c60a1c29d936f0f7e1ef43f3880d0092034401383fd04ea0942024c011050e06941cb81170a764dbc3de87a5089a00743dd87af0b8a19ac13b842d016e0fa41ba8231068a04b4374804881c30e0c00e40d3843e1a141fe408581f20d2408b85ff243100ae335801100560212068c7630881025e04b83fc81931434290851f08da0fa2062c2f7021218e4219801322a5030e28b80f91c09030609484db0c720424219801322bd01f603e801c81730f7c0eb801c81670f6c0d4801c81631244272848e815f05ac08e40ab85fa184c20f86490c7d017607c8ffe803b09ec02e81370022065c2ce87b1100200741cc83b90799007600e805d026e09ec00881970b3a1eb4970800b2396041c1a1902106d50076008801d032d0176055866b09ea00bc00e80ab09ea0e641a18349022e09ec335802f0a420cdc0df8145044214ec9b787bb0f7a1f6c45a87a5101a017439c871d0e1e050c166811f0e0a0c1c0e481c5020e087444c80c880bb09ec055866b09ea00bc1cc83390686051429d936f0f761ebc11680a10f7a20341a48117243203bc19b801f072606fc11085f500ba) (ReplayFast.packedGroup 6 0x50408b869d0bea1a7c1b19339062a010c4228035033e0cdc290917b249248cc122809b21f21eec03488b51ede0afa00dc0710282021c0158034802b004c34e85f5000e1a7c2c5866b001200bc008835700361d4ca2780350dba3b042af85b109f213bc29581730d52109c0968039020606fc19c922d0bbe0fb40258637004e18240ff822b0582005406f80ef0176308c3d692e1101201240b1811f009e0112025ce8708f612cc22440398d3e006c2d8869d0b16513c0048ec102e61d4c27d835700260044213812d00723894054918d061e417403585d726ea1f3c06c813d009600c2035c0cd09b2467a01cd44f001204b4213869f05ee07a42eb803900cb033426c806c809f067c14f404981020c9a022c0b707fd00969b7811d0a5610dc370875080170ccc1eb81170239002627a800b004a00440188419010e00d4004859d0f5a00a497088c123fa02c40c64009806a00940438009002202440058031034a05f407c809f065a47f41a7842b0c9900968e58049006a148419b80110af2002c01880130012009406a834d006e0b4490a81190f760c5c90c87af116a03bc241822d061600ce050828e804b472c02480350a420cdc0088579001600c400482ef01260c8c260859d0d7a03e406187ad0f621edc035806700ee1f8440088bf008a51041518ec90c760a7c0bc82150bea0bcc0f98033080607b2004c2c30022013c005857923960cec0188f43030600d4212804901920cdc392800901260a7c19181b50666130429a859d0d7a03e41f1822701861eb43d88817090a20043bd806480131c9419b834d006e0b442c281190f760c2c0d780250f5e10fc11680a1014a0b443de87a505560c6c3dd811909823ffc07b80f1028601dc03c800901be12a400687f701463e4a01bc305006e0db2027c4f5009d02c600880b0809f00d40c180c9010e145c3d688c125c2004400580310832013c04f80b18a72192c8fe8749034a1b9404940878022021a027c0350022002c018818d02fa0bfc2ce87ad25c247f402740ad83de1f5c05c40ab9eb60bda051d2c31e3a1a8204fc029043d023e073808f0d4101ce78080730d41026e1a48720813306d4810836c812b1d5c0c2406786660bbc35e819880bf0cec0fe8e8306aa0ab49a5405d89ea0ffc1e0805b8a76045c620936e8073513c915801a803f1364066805c8027017c2bc80130072109c09684d506f2467a009c05f0026016c01c857905ea13541bc8427025a00d409b92b1232646cc00f8291070a0f0c165837f04e21a8c374837b0f7a196498891bb082202c202fc05b0e6a00e421984d500bd004e0338039025a109c02d84d506f213cc1ab80350b8e0cdc958801306f60dfc0df801f132605b2033c05b0e6a00e426a85790866017e1bc809880b700e4024c011068a0694335802f0af2002c181803100b600d201cc66b0072472c0174039809214fca4091cb037e00d419b801f007204a402f838506f6083403e91fd0f7a0dfc08b8ba6807314fc3a985b50ba20444350861f0071007e14f828d003e091a01cc04906ae00d419b80d10a7e52048e581bf0eaa1d443a985b50c761cd404a85f50d4216a42e8812909b6026c91a8039086e0e141bd8299059500e6958803900cd026e1bf80390519025601a8337012a027c04d86bb06fd027e35d83848137045c04d857506f5026e08b857507220b2c0ba8246812b00d419b80d10e6a10c439c87bb0fc622f43bf8e01070a0dfc046837a80931cd429f83570ea2472c06080c50bae022c059849f0091022635e844080bb0174848406da35646cc080904880bb040495f4057a32a46440759192808b02d49ac86f702e10106050879502e500f60708107016100d601a83ad00220f9c020803d03c20d041a4806d04be0ce408b875704fa01143d0808926de1ef440680170cb238943e581bf24220d9411a86dd00ae3ffc260811f04aa03bc0a1819d0392071402e82690566036472580be811314aca408016808b0d24970804502c901b601a8295007a078400883e701120d94037827d0f9601b2020c01107ce1d5c13e803d03c213cc00b403d806a0d04008803d07cd00d601a8016807b0d341d6809b0eae09f41ab8213018e14ec8fe87bf0f7a1f9c406803d046a06fc12f808901462c7c1b2403d875a08fc01e87050a1e1dda01ac035050a002c0f08341069a00441f3826d0eae13d40c1809504fa097c13187ed046a472c19886bd04260d9406a83e3018e47f426081191ffe1eec3df87bd004a03cc07e88b50efa1e9421f8739028617d430185fb00f202ac34e81f909ae18ec1fb809e806b002c0f08341069a109400883e70e4a0cd40fb803504c61d5c27a827d04be472c35e821306ca03547ff80c723fa130408c80fd0f761efc3de87db116a1fdc3f3877d0f4a0a0414b8143008217d4308861d0e72087422e84e109be09c431d80ad083e0c7c2d58256808347f43de877b0f7e1f9c06381f7069a0d4c34e86a10c76170c08582570e4609c40ce86dd0cf208d201ac00b00220f9c02081e100220f9c3038341019e22cc1d0803500220f9c36e80d30d7a097a069c213018e13d40df83ad046a045c0e1403583c200441f3801b0e1e1c6c35e803504be0df40df927d04e208d2067c21325c247f41a040bf80220f9c005875704fa1f2c13c408181020f0204dc3ad022e))) (q (ReplayFast.packedGroup 6 0xc5c770809a8017005400086590022000c0188009001a002c155813f0032067c17b831704e22202005c00d002a000432c8009000a004400180310c7619ac0178019006a1fb401d800b01110066001800100120062006c005002a000432c8011000600c43358009005e0eac1d486bd001a006617b80a8801b147414682f900c607dc3038271007d001600a80010cb200440018031001200141d5818305f200340768097051900360008009000a00d400a86590022000c0188327069a080429d83ab0cd600bc07185b5084e093a002c0150002002400280e30b6a109c096800d0bae0e6c06684d900d607a4036400d8002004c00a86510caa00140718173088e0024335802f0cb2000c2da812d084e00d40c185230d4217d4006800f09b221ec02580a10045003e0088031001e037c0a880ac801f022c0d1839d019a016402b824123010036350800900060054000865922d600347f58018800b00041ab80150cb200249ad8003001e14fc0028750801f0bdc008803100f6109c096866c800b002400182f7000200d400a865926b61944009866b005e004441384450dea04440398e871f3a12cc077800f0c9e0512001c0150002194432c80130e5e18ec3358009005e000c1ab81bf245a00d400e80050a7e209c22287510da21b7400d85230c3a3e7402388610a1250e200dc01b004e002e0fb80210016120c08687ad04e21f84046829e80370bbc20082e90542045c05740058012005431d80010cb2000c0df801d006a19ac017800500360094013c0451dc20792012c1f70042026400591fd021a09c414f40218f761efc3d787e7090609cc117401d864e0be41e08201025e0a32002c001037e000c00a86590c76001400dc2ef08020ba41b882a106921a8c0639425033e1efc1838366800b00040df80150cb218ec0028369056e0db409781de800b000400985230012109c01a81bf002a195432886590cd600bc260800507fe076c154805d0c1a01f421c81110bda012a002c0010012109c01a866b005e171c077812d002a19640df935b068e0014168814d053d00163358009005e000401a8521000604dc00987bb0f5e22d4019822c8007001400a80010cb200240df935b0026000c00d81b507fe067c01080250f2a063c2cb818301ba002c00e8588804b00540008659001206fc9ad86550ca2004c335802f0b6a05cc213812d0d92046c8c486950e36460a010c01500021964002801b07fe000c00480350cd600bc3dd87bd0f5e203411680a10f2a16d4213829306d10016000922d037e0d5c0098035067e005432a86510cb219ac004802f00921eec3d7822d184602840778795216a16d40b9840f05161b2401580048037000c0008009245a0d5c0098035067e005432a86510cb219ac0178349022e008400d81db008a14ec3dd92190f5e03bc1168053014216d40b990b5025a077c14586c90dd21304160811f00b618240e48b1c8043000401a80150ca219ac004802f101620443d787c1045a4dbc05080d50f2a209a00dc1170006000400481bf06ae004c01a80150caa194432c866b005e009438287bb0dba1ebc23780410459000e0008009037e004c01a8209002a196431d866b005e0a7c14682a903f60d2408b80c7023a14ec3de9219101a4c4407780f700a616d415b86e90982047c01e837700b6068413f87f300fd0006004801b000200d403881410cd600bc08b8423002a18ec01485ff26de1eec3df87bd0f5e1f9c4069219045a03bc05090b500be010c063800300a20bd40654003833e14443bb40018cd60024017801b0002014401a852106720bd41b18315017a010c01680710282045c21180150c7600a42ff829924324a7401340018cd60024017802d00360ce403880150382000499c804326b6067c1389232800300043358009005e00b40388141006a148401385f50d42000c05091fb00421eb2013c66b001200bc01a8521066a01c40a08739116600869708054800700043358009005e005434a8035005a008454b86070005008601680a70007102404a4001838219ac004802f005a006c19c80150e6e001c0018001054a00841af8329013a023c06f402189a61f243504003806a1acc01380030012006c03881410cd600bc08b833900420a0416080ef00710086004866b005e0cd40a08423029601c400a863b0e4a0084021827303ee1fe2010c66b005e0cd4211814b0e4a0d5402685ff0f5a4dbc11680210f75009e3358009005e0cd403881410036045c19c842302961c9401a85ff26de48643dd80ef0f5e0b04116828104161fda00dc009028201c4335804f005d00563358009005e1a7434f85f5002a0504038801b00a2009c027c087010a00d2013c117006a0cdc290802701de308c3db88bf0e7200e638e85c6804f148419b833905ea0d8c18a8289057e079c3598a970e72028445980df25c202ec04d401b80120054335802f00e2050408b84230d3a17d434f8035066e148400d804301d217fc01685ad26de48643dd80ef0f5e22d411684830e72028404a86b31c9601bc1b9401b8012005401a802706be19ac017801b067201c40a084230d3a004401c80c7013d00e60cf8521066e045c2fa80070022026c3dd87bf0f7a1ebc45a87e7101a308c39c8135059203bc3598091050200ae30482c0804f002400a866b005e006c19c81c100e2) (q (ReplayFast.packedGroup 3 0x1c2fa86a101560e6c0f48064800f002c00480150002004c002800d003204b4213866b005e1fb401a83570cb2004400180310caa18ec003801b0d2a003c25984d9044e022c1d58323027e0c141a3809b26c21efc18382810fce08a412b819d03dd003e00780db00c1006e0058009002a00040098005001a006409684270152000c35091b501560e6c0f4801e80331944413861f0a7e194439786a10ba6175c22a8503080a0c5418c8083243e01d43cc846a801b001400a80010cb2004400180310cd600240178357006a1fb400680f900ce16142ce80370f5a14fc97088090ea20fec024400d806a0c2c1d58323027e) (ReplayFast.packedGroup 0 0x2e002400a80010026000c002800b001a02a400c8427025a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41907 : (runProg 6 (evenMask 217) (s41907,get4 s41907 0) p41907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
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
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h88 h96 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u72 Z811 72) 80) 96)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41907 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,Z6644,(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),Z4588,(R Z7525 u98 98),(R u93 Z1077 93)⟩,⟨Z1949,(R Z5395 u103 103),Z1949,Z1949⟩,⟨Z2750,Z5966,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z173 72),Z3774,Z6849,(R u72 Z173 72)⟩,⟨Z1254,(R (R Z5059 u78 78) u79 79),(R (R Z7688 u28 28) u98 98),Z1254⟩,⟨Z2197,(R Z5516 u112 112),Z2197,Z2197⟩,⟨(R u64 Z2851 64),Z6120,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z478,(R Z4190 u79 79),(R Z7122 u28 28),Z478⟩,⟨(R u29 Z1473 29),(R (R Z5173 u78 78) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R Z5628 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3045,Z6286,Z3045,Z3045⟩⟩,⟨⟨Z908,Z4366,Z7325,Z908⟩,⟨Z1765,(R (R Z5286 u79 79) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2528 49),Z5788,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3339,(R (R Z6496 u28 28) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,Z6682,(R u65 Z30 65)⟩,⟨Z1119,Z4619,(R Z7544 u104 104),Z1119⟩,⟨Z2031,Z5419,Z2031,Z2031⟩,⟨Z2774,Z6002,Z2774,Z2774⟩⟩,⟨⟨Z247,Z3825,Z6925,Z247⟩,⟨(R Z1330 u28 28),(R Z5086 u78 78),(R Z7734 u98 98),(R Z1330 u28 28)⟩,⟨Z2224,Z5549,Z2224,Z2224⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6154,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z528,(R (R Z4235 u79 79) u112 112),Z7181,Z528⟩,⟨(R u93 Z1495 93),(R Z5199 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),Z5652,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6382,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z953,Z4418,(R Z7351 u28 28),Z953⟩,⟨Z1815,(R Z5308 u79 79),Z1815,Z1815⟩,⟨(R u49 Z2579 49),(R Z5810 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3432,(R Z6534 u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,Z6755,(R u65 Z64 65)⟩,⟨Z1154,(R Z4654 u112 112),(R Z7579 u28 28),Z1154⟩,⟨(R u45 Z2096 45),Z5464,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2797,Z6038,Z2797,Z2797⟩⟩,⟨⟨Z316,Z3880,(R Z6986 u28 28),Z316⟩,⟨Z1358,(R (R Z5110 u78 78) u112 112),Z7778,Z1358⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5568,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z2962 60),Z6198,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4276,(R Z7229 u88 88),(R (R u12 Z589 12) u28 28)⟩,⟨(R u93 Z1533 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z5689,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨(R Z3208 u128 128),Z6424,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z989,Z4466,Z7390,Z989⟩,⟨Z1832,Z5338,Z1832,Z1832⟩,⟨(R u113 Z2617 113),(R Z5833 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3465,(R Z6570 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R (R Z6818 u28 28) u88 88),(R u65 Z115 65)⟩,⟨Z1193,(R Z4702 u112 112),(R (R (R Z7635 u28 28) u88 88) u104 104),Z1193⟩,⟨Z2158,Z5490,Z2158,Z2158⟩,⟨Z2835,Z6076,Z2835,Z2835⟩⟩,⟨⟨Z406,(R (R Z4160 u78 78) u103 103),(R Z7083 u88 88),Z406⟩,⟨Z1400,(R Z5148 u78 78),Z1400,Z1400⟩,⟨(R u45 Z2299 45),Z5594,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3002 60),(R Z6250 u28 28),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z745 u16 16),Z4316,Z7280,(R Z745 u16 16)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R (R Z5250 u79 79) u103 103),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R u113 Z2510 113),Z5757,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3272 64),(R Z6460 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z1025,Z4508,(R Z7507 u88 88),Z1025⟩,⟨(R (R Z1870 u98 98) u104 104),Z5376,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R Z2679 u124 124),Z5859,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3536,(R Z6604 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z6656,(R u1 Z18 1)⟩,⟨Z1095,Z4595,(R Z7531 u104 104),Z1095⟩,⟨(R (R Z1973 u98 98) u104 104),Z5401,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2755,Z5978,Z2755,Z2755⟩⟩,⟨⟨Z183,Z3799,(R Z6857 u104 104),Z183⟩,⟨(R u93 Z1286 93),(R (R (R Z5065 u78 78) u79 79) u103 103),(R (R Z7692 u28 28) u98 98),(R u93 Z1286 93)⟩,⟨Z2210,Z5523,Z2210,Z2210⟩,⟨Z2856,(R Z6128 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4200 u79 79),Z7138,(R (R Z508 u76 76) u78 78)⟩,⟨(R u29 Z1483 29),(R Z5179 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),Z5634,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3049 u124 124),(R Z6354 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z923,Z4376,Z7329,Z923⟩,⟨Z1786,(R (R Z5291 u79 79) u103 103),Z1786,Z1786⟩,⟨(R u49 Z2532 49),(R Z5794 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3353,(R (R Z6504 u28 28) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z6692,Z35⟩,⟨Z1128,(R Z4627 u103 103),Z7550,Z1128⟩,⟨Z2038,Z5427,Z2038,Z2038⟩,⟨Z2778,Z6010,Z2778,Z2778⟩⟩,⟨⟨(R Z270 u8 8),Z3856,(R Z6949 u98 98),(R Z270 u8 8)⟩,⟨Z1337,(R (R Z5094 u78 78) u103 103),(R (R Z7743 u98 98) u104 104),Z1337⟩,⟨Z2237,Z5553,Z2237,Z2237⟩,⟨(R u113 Z2921 113),Z6170,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4240 u79 79),(R Z7204 u28 28),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1499 93),(R (R Z5203 u79 79) u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z5674,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6394,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z962,Z4436,(R Z7362 u104 104),Z962⟩,⟨Z1820,Z5317,Z1820,Z1820⟩,⟨(R u49 Z2589 49),(R Z5817 u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3437,(R Z6542 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3690,Z6772,(R Z87 u98 98)⟩,⟨Z1165,Z4660,(R Z7584 u28 28),Z1165⟩,⟨(R u109 Z2116 109),Z5474,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2806,Z6052,Z2806,Z2806⟩⟩,⟨⟨(R Z321 u8 8),Z3885,(R Z7009 u104 104),(R Z321 u8 8)⟩,⟨(R Z1381 u28 28),(R Z5118 u78 78),(R Z7803 u104 104),(R Z1381 u28 28)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z5573,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z2982,Z6210,Z2982,Z2982⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4288,(R Z7235 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),(R Z5233 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),Z5694,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3237,Z6432,Z3237,Z3237⟩⟩,⟨⟨Z995,Z4476,Z7492,Z995⟩,⟨Z1836,Z5345,Z1836,Z1836⟩,⟨Z2651,Z5839,Z2651,Z2651⟩,⟨Z3491,Z6578,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R Z6826 u88 88),(R u65 Z125 65)⟩,⟨(R Z1197 u88 88),(R Z4707 u112 112),(R (R Z7640 u28 28) u88 88),(R Z1197 u88 88)⟩,⟨Z2162,Z5497,Z2162,Z2162⟩,⟨(R Z2839 u103 103),Z6084,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4168 u78 78),(R Z7087 u104 104),(R u65 Z446 65)⟩,⟨Z1407,(R (R Z5157 u78 78) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2304 45),(R Z5612 u112 112),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3009 60),Z6258,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z750,Z4333,(R Z7309 u28 28),Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5254 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z5763 u103 103) u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z6468 u88 88),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z1035,Z4555,(R (R Z7512 u28 28) u98 98),Z1035⟩,⟨(R u109 Z1906 109),Z5381,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),(R Z5868 u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3542,(R Z6612 u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,Z6664,(R u65 Z22 65)⟩,⟨Z1106,(R Z4603 u112 112),Z7535,Z1106⟩,⟨Z1983,Z5407,Z1983,Z1983⟩,⟨Z2763,(R Z5986 u28 28),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z195 1),Z3811,Z6864,(R u1 Z195 1)⟩,⟨(R u93 Z1299 93),(R (R Z5071 u78 78) u79 79),(R (R Z7705 u28 28) u104 104),(R u93 Z1299 93)⟩,⟨Z2214,(R Z5527 u112 112),Z2214,Z2214⟩,⟨(R u64 Z2860 64),Z6136,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4216 u79 79),(R Z7148 u104 104),(R u12 Z513 12)⟩,⟨(R u93 Z1487 93),(R (R Z5185 u78 78) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z5639,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3054 60),(R Z6362 u98 98),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z928,(R Z4390 u103 103),(R (R Z7335 u88 88) u104 104),Z928⟩,⟨Z1791,(R Z5297 u79 79),Z1791,Z1791⟩,⟨(R u113 Z2553 113),Z5798,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3370,(R Z6512 u28 28),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z6734,(R u1 Z39 1)⟩,⟨Z1140,(R Z4633 u103 103),Z7562,Z1140⟩,⟨(R Z2052 u8 8),(R Z5438 u112 112),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2782,Z6018,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z285 72),Z3868,Z6953,(R u72 Z285 72)⟩,⟨Z1347,(R Z5100 u78 78),(R Z7751 u98 98),Z1347⟩,⟨Z2241,Z5558,Z2241,Z2241⟩,⟨Z2942,Z6182,Z2942,Z2942⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4250 u79 79),Z7208,(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1507 29),(R Z5209 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z5679,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6408 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z979,(R Z4449 u112 112),Z7368,Z979⟩,⟨Z1824,(R Z5322 u112 112),Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z5822 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3454,(R Z6550 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z6798 u104 104),(R u1 Z91 1)⟩,⟨Z1171,Z4672,Z7603,Z1171⟩,⟨Z2136,Z5479,Z2136,Z2136⟩,⟨Z2815,(R Z6060 u28 28),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z329 72),(R Z4130 u78 78),Z7039,(R u72 Z329 72)⟩,⟨(R Z1385 u28 28),(R Z5125 u78 78),Z7825,(R Z1385 u28 28)⟩,⟨Z2270,(R Z5579 u112 112),Z2270,Z2270⟩,⟨Z2992,Z6218,Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4297,(R Z7244 u28 28),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),(R (R Z5239 u79 79) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2497 49),(R Z5700 u112 112),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3260 u128 128),Z6440,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1002,(R Z4493 u112 112),Z7497,Z1002⟩,⟨Z1853,Z5351,Z1853,Z1853⟩,⟨Z2666,(R Z5846 u112 112),Z2666,Z2666⟩,⟨Z3500,Z6586,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R Z6833 u28 28),(R u65 Z129 65)⟩,⟨Z1202,Z4718,(R Z7658 u88 88),Z1202⟩,⟨Z2175,(R Z5502 u112 112),Z2175,Z2175⟩,⟨Z2843,Z6092,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4172 u78 78) u112 112),Z7091,(R u12 Z460 12)⟩,⟨(R u96 Z1440 96),(R Z5161 u78 78),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2314 109),Z5619,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z6266,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4349 u112 112),Z7313,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5272 u79 79) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z5768,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3320,(R Z6476 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z1040 u88 88),Z4565,(R Z7516 u28 28),(R Z1040 u88 88)⟩,⟨Z1931,(R Z5385 u112 112),Z1931,Z1931⟩,⟨(R u113 Z2720 113),Z5935,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3547,(R Z6620 u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,Z6676,(R u65 Z26 65)⟩,⟨Z1114,Z4608,(R Z7540 u104 104),Z1114⟩,⟨Z1998,Z5413,Z1998,Z1998⟩,⟨Z2770,Z5994,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z226 65),Z3818,(R Z6906 u28 28),(R u65 Z226 65)⟩,⟨Z1316,(R Z5079 u78 78),(R Z7718 u28 28),Z1316⟩,⟨Z2219,(R Z5543 u103 103),Z2219,Z2219⟩,⟨(R (R Z2888 u88 88) u128 128),Z6146,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4224 u79 79) u103 103),Z7174,(R u12 Z519 12)⟩,⟨(R u93 Z1491 93),(R Z5192 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),(R Z5645 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u60 Z3060 60),(R Z6370 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z933,(R Z4404 u112 112),(R Z7339 u88 88),Z933⟩,⟨Z1811,(R Z5302 u79 79),Z1811,Z1811⟩,⟨Z2575,Z5805,Z2575,Z2575⟩,⟨Z3382,(R Z6520 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z6748,(R u1 Z44 1)⟩,⟨(R Z1145 u88 88),(R Z4644 u103 103),(R Z7572 u88 88),(R Z1145 u88 88)⟩,⟨Z2083,(R Z5449 u112 112),Z2083,Z2083⟩,⟨Z2786,Z6030,Z2786,Z2786⟩⟩,⟨⟨(R Z298 u78 78),Z3876,(R Z6963 u104 104),(R Z298 u78 78)⟩,⟨Z1353,(R Z5106 u78 78),(R Z7771 u104 104),Z1353⟩,⟨(R u12 Z2246 12),(R Z5562 u103 103),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2952,(R Z6190 u28 28),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z574 12),Z4258,(R Z7216 u28 28),(R u12 Z574 12)⟩,⟨(R u96 (R u93 Z1527 93) 96),(R Z5218 u79 79),(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u45 Z2396 45),(R Z5683 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3183,Z6416,Z3183,Z3183⟩⟩,⟨⟨Z984,Z4455,Z7378,Z984⟩,⟨Z1828,Z5331,Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z5827 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,(R Z6558 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R Z6807 u28 28),(R u1 Z101 1)⟩,⟨Z1186,Z4687,Z7615,Z1186⟩,⟨Z2151,(R Z5484 u103 103),Z2151,Z2151⟩,⟨Z2822,Z6068,Z2822,Z2822⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4140 u78 78),(R Z7057 u28 28),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1391,(R (R Z5133 u78 78) u112 112),Z1391,Z1391⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z5586,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨(R Z2996 u124 124),Z6226,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4308,(R (R Z7249 u98 98) u104 104),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5245 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),Z5707,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3266 64),(R (R Z6452 u28 28) u88 88),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z1018,Z4499,(R Z7503 u88 88),Z1018⟩,⟨(R (R Z1866 u98 98) u104 104),Z5361,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R Z2675 u124 124),(R Z5853 u112 112),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3527,Z6594,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3764,(R (R Z6840 u98 98) u104 104),(R u12 Z149 12)⟩,⟨(R Z1224 u8 8),Z4731,(R (R Z7663 u88 88) u104 104),(R Z1224 u8 8)⟩,⟨(R Z2186 u98 98),Z5509,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2847,Z6106,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z471 12),(R Z4183 u78 78),(R Z7096 u28 28),(R u12 Z471 12)⟩,⟨(R u29 Z1468 29),(R (R (R Z5167 u78 78) u103 103) u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z5624,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3041,Z6274,Z3041,Z3041⟩⟩,⟨⟨Z883,Z4355,(R Z7320 u88 88),Z883⟩,⟨Z1734,(R (R Z5280 u79 79) u112 112),Z1734,Z1734⟩,⟨(R u49 Z2523 49),(R Z5779 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3328,(R Z6484 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u29 Z1056 29),Z4582,(R Z7520 u28 28),(R u29 Z1056 29)⟩,⟨Z1943,(R Z5390 u103 103),Z1943,Z1943⟩,⟨Z2737,Z5958,Z2737,Z2737⟩,⟨Z3560,Z6632,Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3568,Z6646,(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),(R Z4590 u103 103),(R Z7527 u98 98),(R u93 Z1082 93)⟩,⟨Z1960,(R Z5396 u103 103),Z1960,Z1960⟩,⟨Z2751,Z5968,Z2751,Z2751⟩⟩,⟨⟨(R u72 Z174 72),Z3793,Z6850,(R u72 Z174 72)⟩,⟨(R u29 Z1255 29),(R (R Z5060 u78 78) u79 79),(R (R (R Z7689 u28 28) u98 98) u104 104),(R u29 Z1255 29)⟩,⟨Z2198,Z5517,Z2198,Z2198⟩,⟨Z2852,(R Z6122 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z495,(R Z4192 u79 79),(R Z7126 u28 28),Z495⟩,⟨(R u29 Z1474 29),(R Z5174 u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),(R Z5630 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3046 u124 124),Z6288,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z920,Z4367,Z7326,Z920⟩,⟨Z1770,(R (R (R Z5287 u79 79) u103 103) u112 112),Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R Z5790 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3341,(R Z6498 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z6683,(R u65 Z31 65)⟩,⟨Z1120,Z4620,Z7546,Z1120⟩,⟨Z2032,Z5422,Z2032,Z2032⟩,⟨Z2775,Z6004,Z2775,Z2775⟩⟩,⟨⟨Z255,Z3829,Z6946,Z255⟩,⟨(R Z1333 u28 28),(R Z5087 u78 78),(R Z7735 u98 98),(R Z1333 u28 28)⟩,⟨Z2225,Z5550,Z2225,Z2225⟩,⟨Z2893,Z6156,Z2893,Z2893⟩⟩,⟨⟨Z531,(R (R Z4236 u79 79) u112 112),Z7182,Z531⟩,⟨(R u93 Z1496 93),(R (R Z5200 u79 79) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z5666,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u60 (R Z3076 u28 28) 60),Z6384,(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨Z957,Z4420,(R Z7353 u98 98),Z957⟩,⟨(R Z1817 u103 103),(R Z5309 u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),Z5812,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3433,(R Z6536 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R Z6756 u104 104),(R u65 Z66 65)⟩,⟨Z1155,(R Z4655 u112 112),(R (R Z7580 u28 28) u104 104),Z1155⟩,⟨Z2107,(R Z5468 u112 112),Z2107,Z2107⟩,⟨Z2801,Z6046,Z2801,Z2801⟩⟩,⟨⟨Z317,Z3881,(R Z6987 u28 28),Z317⟩,⟨Z1360,(R Z5111 u78 78),Z7789,Z1360⟩,⟨(R u60 Z2254 60),Z5570,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z2965,(R Z6202 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4277,(R Z7231 u88 88),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1535 93),(R Z5229 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u64 Z2452 64),Z5691,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3209,Z6426,Z3209,Z3209⟩⟩,⟨⟨Z990,Z4467,(R Z7489 u88 88),Z990⟩,⟨Z1833,Z5339,Z1833,Z1833⟩,⟨Z2628,(R Z5834 u103 103),Z2628,Z2628⟩,⟨Z3467,(R Z6572 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R (R Z6821 u88 88) u104 104),(R u65 Z116 65)⟩,⟨Z1194,(R Z4703 u112 112),(R (R Z7636 u28 28) u88 88),Z1194⟩,⟨Z2159,Z5493,Z2159,Z2159⟩,⟨(R Z2836 u103 103),Z6078,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4163 u78 78),(R Z7084 u28 28),(R u1 Z408 1)⟩,⟨Z1401,(R (R Z5149 u78 78) u103 103),Z1401,Z1401⟩,⟨(R u45 Z2300 45),Z5596,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 Z3004 60),(R Z6251 u28 28),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4318,Z7285,(R Z746 u16 16)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5251 u79 79),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u113 Z2511 113),Z5759,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (R Z6462 u88 88) u104 104),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z1029,Z4510,(R Z7508 u88 88),Z1029⟩,⟨(R u45 Z1873 45),(R Z5377 u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2680 u124 124),Z5862,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3538,(R Z6606 u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,Z6658,(R u65 Z19 65)⟩,⟨Z1098,Z4596,Z7532,Z1098⟩,⟨(R Z1974 u104 104),(R Z5403 u112 112),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2757,Z5980,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z186 72),Z3800,(R Z6858 u104 104),(R u72 Z186 72)⟩,⟨(R u93 Z1287 93),(R (R Z5067 u78 78) u79 79),(R (R Z7697 u28 28) u104 104),(R u93 Z1287 93)⟩,⟨Z2211,(R Z5524 u103 103),Z2211,Z2211⟩,⟨(R u64 Z2857 64),(R Z6130 u98 98),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4202 u79 79),Z7139,(R Z509 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5181 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z5636,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3050 u124 124),(R Z6356 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z924,Z4384,Z7330,Z924⟩,⟨Z1787,(R (R Z5293 u79 79) u112 112),Z1787,Z1787⟩,⟨(R u113 Z2549 113),(R Z5795 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,(R Z6506 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z6694,(R u1 Z36 1)⟩,⟨Z1131,(R Z4628 u103 103),Z7553,Z1131⟩,⟨Z2041,Z5434,Z2041,Z2041⟩,⟨Z2779,Z6012,Z2779,Z2779⟩⟩,⟨⟨(R Z273 u8 8),Z3860,Z6950,(R Z273 u8 8)⟩,⟨Z1342,(R Z5096 u78 78),(R (R Z7744 u98 98) u104 104),Z1342⟩,⟨Z2238,(R Z5554 u112 112),Z2238,Z2238⟩,⟨(R u113 Z2928 113),Z6171,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4246 u79 79),(R Z7205 u98 98),(R (R Z560 u76 76) u79 79)⟩,⟨Z1500,(R Z5204 u79 79),Z1500,Z1500⟩,⟨Z2382,(R Z5675 u112 112),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6402 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z967,(R Z4439 u103 103),Z7363,Z967⟩,⟨Z1821,Z5318,Z1821,Z1821⟩,⟨(R u49 Z2590 49),(R (R Z5818 u103 103) u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3439,(R Z6544 u98 98),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z6777,Z88⟩,⟨Z1167,Z4668,(R Z7585 u28 28),Z1167⟩,⟨(R u109 Z2121 109),Z5475,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2807,(R Z6054 u88 88),Z2807,Z2807⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4123 u78 78) u79 79),(R Z7010 u104 104),(R Z322 u8 8)⟩,⟨(R Z1382 u28 28),(R (R Z5119 u78 78) u103 103),(R Z7804 u104 104),(R Z1382 u28 28)⟩,⟨(R u12 Z2260 12),Z5575,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2989,Z6212,Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4293 u112 112),(R (R Z7238 u28 28) u98 98),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),(R Z5234 u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),Z5696,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3255,Z6434,Z3255,Z3255⟩⟩,⟨⟨Z996,Z4480,(R Z7493 u104 104),Z996⟩,⟨Z1837,(R Z5347 u112 112),Z1837,Z1837⟩,⟨Z2660,Z5841,Z2660,Z2660⟩,⟨Z3495,Z6580,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R (R Z6829 u28 28) u98 98),(R u65 Z126 65)⟩,⟨(R Z1198 u88 88),(R Z4708 u112 112),(R (R Z7641 u28 28) u88 88),(R Z1198 u88 88)⟩,⟨Z2165,Z5498,Z2165,Z2165⟩,⟨Z2840,Z6086,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4169 u78 78) u112 112),Z7088,(R u65 Z447 65)⟩,⟨Z1408,(R Z5158 u78 78),Z1408,Z1408⟩,⟨(R u45 Z2307 45),Z5615,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3011,Z6260,Z3011,Z3011⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4334,(R Z7310 u98 98),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5256 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R Z5764 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,(R Z6470 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z1036 u88 88),Z4556,(R Z7513 u28 28),(R Z1036 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5382 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),Z5871,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3543,(R Z6614 u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z6666,(R u65 Z23 65)⟩,⟨Z1107,(R Z4604 u112 112),Z7536,Z1107⟩,⟨Z1984,(R Z5408 u112 112),Z1984,Z1984⟩,⟨Z2764,(R Z5988 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z207 1),Z3813,Z6876,(R u1 Z207 1)⟩,⟨Z1304,(R (R Z5072 u78 78) u79 79),(R (R Z7706 u28 28) u104 104),Z1304⟩,⟨Z2215,Z5530,Z2215,Z2215⟩,⟨Z2863,(R Z6138 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R u12 Z516 12),(R Z4219 u79 79),Z7152,(R u12 Z516 12)⟩,⟨(R u93 Z1488 93),(R (R Z5186 u78 78) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z5641,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3055 60),(R Z6364 u98 98),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z930,(R Z4392 u103 103),(R Z7336 u88 88),Z930⟩,⟨Z1799,(R (R Z5298 u79 79) u112 112),Z1799,Z1799⟩,⟨(R u113 Z2555 113),Z5801,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3372,(R Z6514 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,Z6735,(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),(R Z4635 u103 103),(R (R Z7567 u28 28) u88 88),(R Z1142 u88 88)⟩,⟨(R Z2053 u8 8),Z5439,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2783,Z6020,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z286 72),Z3873,Z6955,(R u72 Z286 72)⟩,⟨Z1348,(R Z5101 u78 78),(R Z7761 u98 98),Z1348⟩,⟨Z2242,(R Z5559 u103 103),Z2242,Z2242⟩,⟨Z2946,Z6184,Z2946,Z2946⟩⟩,⟨⟨(R Z564 u79 79),(R Z4252 u79 79),Z7209,(R Z564 u79 79)⟩,⟨(R u29 Z1508 29),(R Z5213 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),(R Z5680 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6410 u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z980,(R Z4450 u112 112),(R Z7370 u104 104),Z980⟩,⟨Z1825,Z5325,Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R (R Z5823 u103 103) u112 112),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3455,(R Z6552 u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,Z6799,(R u1 Z92 1)⟩,⟨Z1172,(R Z4675 u112 112),(R Z7605 u104 104),Z1172⟩,⟨Z2145,Z5480,Z2145,Z2145⟩,⟨Z2817,(R Z6062 u98 98),Z2817,Z2817⟩⟩,⟨⟨(R u72 Z332 72),(R Z4132 u78 78),(R Z7042 u28 28),(R u72 Z332 72)⟩,⟨Z1386,(R Z5126 u78 78),Z7835,Z1386⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z5580 u112 112),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨(R Z2993 u124 124),Z6220,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4298,(R Z7245 u28 28),(R Z692 u16 16)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5241 u79 79),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2498 49),(R Z5701 u112 112),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3261 u128 128),Z6442,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1005,(R Z4494 u112 112),Z7498,Z1005⟩,⟨Z1854,Z5353,Z1854,Z1854⟩,⟨Z2667,Z5848,Z2667,Z2667⟩,⟨Z3501,Z6588,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R Z6834 u28 28),(R u65 Z130 65)⟩,⟨Z1205,Z4719,(R (R Z7660 u88 88) u104 104),Z1205⟩,⟨Z2178,Z5504,Z2178,Z2178⟩,⟨Z2844,Z6094,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z462 12),(R Z4175 u78 78),Z7092,(R u12 Z462 12)⟩,⟨(R u96 Z1444 96),(R Z5163 u78 78),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u109 Z2315 109),(R Z5620 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3025,Z6267,Z3025,Z3025⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4350 u112 112),Z7314,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,(R Z5275 u79 79),Z1723,Z1723⟩,⟨(R u113 Z2519 113),(R Z5769 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3323,(R Z6478 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z1041 u88 88),(R Z4572 u112 112),(R Z7517 u28 28),(R Z1041 u88 88)⟩,⟨Z1936,Z5386,Z1936,Z1936⟩,⟨Z2731,Z5939,Z2731,Z2731⟩,⟨Z3550,(R Z6622 u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,Z6678,(R u65 Z27 65)⟩,⟨Z1116,Z4615,(R Z7541 u104 104),Z1116⟩,⟨Z1999,Z5414,Z1999,Z1999⟩,⟨Z2771,Z5996,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z227 65),Z3821,Z6918,(R u65 Z227 65)⟩,⟨Z1327,(R (R Z5080 u78 78) u103 103),(R Z7724 u28 28),Z1327⟩,⟨Z2220,Z5544,Z2220,Z2220⟩,⟨(R (R Z2889 u88 88) u104 104),Z6148,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4228 u79 79),Z7175,(R u12 Z522 12)⟩,⟨(R u93 Z1492 93),(R Z5193 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R Z5646 u112 112),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6372 u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z934,Z4407,(R Z7340 u88 88),Z934⟩,⟨(R Z1812 u103 103),(R (R Z5303 u79 79) u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),Z5806,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3384,(R Z6524 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,Z6751,(R u1 Z45 1)⟩,⟨Z1146,(R Z4647 u103 103),(R Z7575 u88 88),Z1146⟩,⟨(R u45 Z2084 45),Z5450,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z6032,Z2787,Z2787⟩⟩,⟨⟨Z300,Z3877,(R (R Z6971 u28 28) u88 88),Z300⟩,⟨Z1354,(R (R Z5107 u78 78) u103 103),(R Z7772 u104 104),Z1354⟩,⟨(R u60 Z2248 60),(R Z5564 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2958 60),(R Z6192 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u12 Z580 12),Z4260,(R Z7219 u104 104),(R u12 Z580 12)⟩,⟨(R u96 (R u93 Z1528 93) 96),(R Z5220 u79 79),(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u45 Z2397 45),(R Z5685 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3205 u128 128),(R Z6418 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z985,Z4456,Z7379,Z985⟩,⟨Z1829,(R Z5332 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2614 113),(R (R Z5828 u103 103) u112 112),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R Z6560 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3718,(R Z6810 u104 104),(R u1 Z102 1)⟩,⟨Z1187,(R Z4694 u112 112),Z7625,Z1187⟩,⟨Z2154,(R Z5486 u103 103),Z2154,Z2154⟩,⟨Z2828,(R Z6070 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4155 u78 78),Z7061,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1394,(R Z5134 u78 78),Z1394,Z1394⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),Z5589,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,⟨(R Z2998 u124 124),Z6238,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z696,Z4310,(R Z7257 u104 104),Z696⟩,⟨(R u93 Z1592 93),(R Z5246 u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),(R Z5753 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3267 64),(R (R Z6454 u88 88) u98 98),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z1019,Z4500,(R (R Z7504 u88 88) u104 104),Z1019⟩,⟨(R (R Z1867 u98 98) u104 104),Z5373,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2676 u124 124),(R Z5855 u112 112),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3528,Z6596,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3765,(R Z6841 u98 98),(R u12 Z155 12)⟩,⟨(R (R Z1225 u8 8) u32 32),Z4732,(R Z7667 u88 88),(R (R Z1225 u8 8) u32 32)⟩,⟨(R Z2187 u98 98),Z5512,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u64 Z2848 64),Z6114,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4184 u78 78),(R Z7099 u104 104),(R u12 Z472 12)⟩,⟨(R u29 Z1469 29),(R (R Z5168 u78 78) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R Z5625 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3042,Z6278,Z3042,Z3042⟩⟩,⟨⟨Z894,Z4356,(R Z7321 u28 28),Z894⟩,⟨Z1735,(R Z5281 u79 79),Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R Z5781 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,(R Z6486 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u29 Z1057 29),Z4583,(R Z7522 u98 98),(R u29 Z1057 29)⟩,⟨Z1945,(R Z5391 u103 103),Z1945,Z1945⟩,⟨Z2742,Z5960,Z2742,Z2742⟩,⟨Z3561,Z6634,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,Z6648,(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),(R Z4592 u103 103),(R Z7528 u98 98),(R u93 Z1083 93)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5398 u112 112),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2753,Z5974,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z179 72),Z3794,Z6854,(R u72 Z179 72)⟩,⟨Z1278,(R (R Z5061 u78 78) u79 79),(R (R Z7690 u28 28) u98 98),Z1278⟩,⟨Z2205,Z5519,Z2205,Z2205⟩,⟨Z2853,(R Z6124 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4194 u79 79),(R (R Z7129 u98 98) u104 104),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1476 29),(R Z5177 u78 78),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),(R Z5631 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3047 u124 124),Z6350,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z921,Z4368,Z7327,Z921⟩,⟨Z1782,(R (R Z5288 u79 79) u103 103),Z1782,Z1782⟩,⟨(R u49 Z2530 49),(R (R Z5791 u103 103) u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,(R Z6500 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z6684,(R u65 Z32 65)⟩,⟨Z1121,(R Z4623 u103 103),Z7548,Z1121⟩,⟨Z2033,(R Z5423 u103 103),Z2033,Z2033⟩,⟨Z2776,Z6006,Z2776,Z2776⟩⟩,⟨⟨Z256,Z3830,(R Z6947 u88 88),Z256⟩,⟨Z1335,(R Z5088 u78 78),(R (R Z7741 u98 98) u104 104),Z1335⟩,⟨Z2235,(R Z5551 u103 103),Z2235,Z2235⟩,⟨(R u49 Z2895 49),Z6160,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,(R Z4238 u79 79),Z7202,Z554⟩,⟨(R u93 Z1497 93),(R Z5201 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),(R Z5667 u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6386,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z959,Z4432,(R (R Z7354 u98 98) u104 104),Z959⟩,⟨Z1818,(R Z5312 u79 79),Z1818,Z1818⟩,⟨(R u49 Z2587 49),Z5813,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3434,(R (R Z6538 u98 98) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R Z6767 u88 88),(R u65 Z67 65)⟩,⟨Z1158,(R Z4656 u112 112),(R Z7582 u28 28),Z1158⟩,⟨(R u109 Z2110 109),Z5471,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2803,Z6048,Z2803,Z2803⟩⟩,⟨⟨Z319,Z3882,(R (R Z6993 u98 98) u104 104),Z319⟩,⟨Z1375,(R Z5113 u78 78),(R Z7797 u104 104),Z1375⟩,⟨(R u12 Z2255 12),Z5571,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2978,(R Z6204 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4280,(R Z7232 u88 88),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1553,(R (R Z5230 u79 79) u112 112),Z1553,Z1553⟩,⟨(R Z2457 u16 16),Z5692,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3211,Z6428,Z3211,Z3211⟩⟩,⟨⟨Z992,Z4468,(R Z7490 u28 28),Z992⟩,⟨Z1834,Z5342,Z1834,Z1834⟩,⟨(R u60 Z2646 60),(R Z5837 u103 103),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3488,Z6574,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,(R Z6822 u88 88),(R u65 Z117 65)⟩,⟨(R Z1195 u88 88),(R Z4704 u112 112),(R (R Z7637 u28 28) u88 88),(R Z1195 u88 88)⟩,⟨Z2160,(R Z5494 u112 112),Z2160,Z2160⟩,⟨(R Z2837 u103 103),Z6080,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4164 u78 78),(R Z7085 u98 98),(R u65 Z434 65)⟩,⟨Z1404,(R (R Z5152 u78 78) u112 112),Z1404,Z1404⟩,⟨(R u45 Z2302 45),Z5597,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3005 60),(R Z6254 u98 98),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4320,Z7307,(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5252 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z5760,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R (R Z6464 u88 88) u104 104),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z1030,Z4512,(R Z7509 u88 88),Z1030⟩,⟨(R u45 Z1879 45),Z5378,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2682 49),(R Z5864 u112 112),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3539,(R Z6608 u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,Z6660,(R u65 Z20 65)⟩,⟨Z1101,Z4599,Z7533,Z1101⟩,⟨(R Z1975 u98 98),Z5404,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2760,(R Z5982 u88 88),Z2760,Z2760⟩⟩,⟨⟨(R Z191 u76 76),Z3801,(R Z6859 u104 104),(R Z191 u76 76)⟩,⟨(R u93 Z1292 93),(R (R (R Z5068 u78 78) u79 79) u112 112),(R Z7698 u28 28),(R u93 Z1292 93)⟩,⟨Z2212,Z5525,Z2212,Z2212⟩,⟨(R u64 Z2858 64),(R Z6132 u98 98),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4206 u79 79),(R Z7145 u104 104),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1485 93),(R Z5182 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z5637,Z2329,Z2329⟩,⟨Z3051,(R Z6358 u28 28),Z3051,Z3051⟩⟩,⟨⟨Z926,Z4386,(R (R Z7332 u28 28) u88 88),Z926⟩,⟨Z1788,(R Z5294 u79 79),Z1788,Z1788⟩,⟨(R u113 Z2550 113),Z5796,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3359,(R Z6508 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z6696,(R u1 Z37 1)⟩,⟨Z1138,(R (R Z4631 u103 103) u112 112),Z7555,Z1138⟩,⟨Z2044,(R Z5435 u103 103),Z2044,Z2044⟩,⟨Z2780,Z6014,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z276 72),Z3861,(R Z6951 u104 104),(R u72 Z276 72)⟩,⟨Z1344,(R (R Z5097 u78 78) u112 112),(R Z7748 u98 98),Z1344⟩,⟨Z2239,Z5555,Z2239,Z2239⟩,⟨(R u113 Z2933 113),Z6178,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4247 u79 79),Z7206,(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1505 29),(R Z5206 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z5676,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6404 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z968,(R Z4440 u103 103),Z7364,Z968⟩,⟨Z1822,(R Z5319 u103 103),Z1822,Z1822⟩,⟨(R u49 Z2591 49),(R Z5819 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3451,(R Z6546 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3706,(R Z6794 u88 88),(R u1 Z89 1)⟩,⟨Z1169,Z4670,(R (R Z7589 u98 98) u104 104),Z1169⟩,⟨(R u109 Z2122 109),(R Z5476 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2809,(R Z6056 u88 88),Z2809,Z2809⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4124 u78 78) u79 79),(R Z7011 u104 104),(R Z323 u8 8)⟩,⟨(R Z1383 u28 28),(R (R Z5122 u78 78) u112 112),(R Z7808 u104 104),(R Z1383 u28 28)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5576,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z2990,Z6214,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4294 u112 112),(R Z7239 u28 28),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1567 29),(R Z5235 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),Z5697,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3258 u128 128),Z6436,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z999,(R Z4484 u103 103),Z7494,Z999⟩,⟨Z1838,Z5348,Z1838,Z1838⟩,⟨Z2661,(R Z5843 u112 112),Z2661,Z2661⟩,⟨Z3496,Z6582,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R Z6830 u28 28),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),Z4715,(R (R (R Z7644 u88 88) u98 98) u104 104),(R Z1199 u88 88)⟩,⟨Z2166,(R Z5499 u112 112),Z2166,Z2166⟩,⟨Z2841,Z6088,Z2841,Z2841⟩⟩,⟨⟨Z455,(R (R Z4170 u78 78) u112 112),Z7089,Z455⟩,⟨Z1409,(R Z5159 u78 78),Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R Z5617 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3012,(R Z6262 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4336,Z7311,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5257 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5766 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,(R Z6472 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4558 u103 103),(R (R Z7514 u28 28) u104 104),(R Z1037 u88 88)⟩,⟨(R Z1920 u103 103),Z5383,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2714 113),Z5899,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3545,(R Z6616 u104 104),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z6668,(R u65 Z24 65)⟩,⟨Z1108,Z4605,Z7537,Z1108⟩,⟨Z1987,(R Z5410 u112 112),Z1987,Z1987⟩,⟨Z2768,(R Z5990 u98 98),Z2768,Z2768⟩⟩,⟨⟨Z218,Z3816,Z6887,Z218⟩,⟨Z1307,(R Z5074 u78 78),(R (R Z7707 u28 28) u104 104),Z1307⟩,⟨Z2217,Z5531,Z2217,Z2217⟩,⟨Z2867,(R Z6140 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z517 12),(R Z4220 u79 79),Z7154,(R u12 Z517 12)⟩,⟨(R u93 Z1489 93),(R Z5188 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z5642,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6366,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z931,Z4396,(R Z7337 u88 88),Z931⟩,⟨Z1800,(R Z5299 u79 79),Z1800,Z1800⟩,⟨(R u113 Z2557 113),(R Z5802 u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R Z6516 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3671,(R Z6736 u88 88),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),(R Z4636 u103 103),(R (R Z7570 u88 88) u104 104),(R Z1143 u88 88)⟩,⟨(R Z2055 u8 8),Z5441,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2784,Z6022,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z289 72),Z3874,Z6957,(R u72 Z289 72)⟩,⟨Z1349,(R Z5102 u78 78),(R Z7769 u104 104),Z1349⟩,⟨Z2243,(R Z5560 u103 103),Z2243,Z2243⟩,⟨(R u60 Z2947 60),(R Z6186 u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4254,Z7212,(R u12 Z567 12)⟩,⟨(R u29 Z1509 29),(R (R Z5214 u79 79) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),(R Z5681 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3158,(R Z6412 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z981,(R Z4451 u112 112),(R Z7372 u104 104),Z981⟩,⟨Z1826,Z5328,Z1826,Z1826⟩,⟨(R u113 Z2605 113),(R Z5824 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3456,(R Z6554 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3713,Z6803,(R u1 Z99 1)⟩,⟨Z1173,(R Z4676 u112 112),(R Z7608 u104 104),Z1173⟩,⟨Z2146,(R Z5482 u103 103),Z2146,Z2146⟩,⟨Z2818,(R Z6064 u98 98),Z2818,Z2818⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4134 u78 78),Z7054,(R (R Z352 u79 79) u103 103)⟩,⟨Z1388,(R Z5129 u78 78),Z7844,Z1388⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z5582,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨(R Z2994 u124 124),Z6222,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4300,(R Z7246 u28 28),(R Z693 u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5242 u79 79) u112 112),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2499 49),Z5703,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3263,Z6444,Z3263,Z3263⟩⟩,⟨⟨Z1008,(R Z4495 u112 112),(R (R Z7501 u28 28) u88 88),Z1008⟩,⟨Z1864,Z5357,Z1864,Z1864⟩,⟨Z2670,Z5849,Z2670,Z2670⟩,⟨Z3505,Z6590,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3761,(R Z6837 u28 28),Z139⟩,⟨Z1208,Z4720,(R (R Z7661 u88 88) u104 104),Z1208⟩,⟨(R Z2183 u98 98),Z5505,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u64 Z2845 64),Z6096,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z466,(R Z4176 u78 78),Z7093,Z466⟩,⟨(R u96 Z1450 96),(R Z5164 u78 78),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 Z2316 109),Z5621,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3037,Z6270,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4351 u112 112),Z7316,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1727,(R (R Z5277 u79 79) u103 103),Z1727,Z1727⟩,⟨(R u113 Z2521 113),(R Z5774 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3325,(R Z6480 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1042,Z4575,(R Z7518 u28 28),Z1042⟩,⟨Z1937,Z5388,Z1937,Z1937⟩,⟨Z2734,Z5954,Z2734,Z2734⟩,⟨Z3551,(R Z6624 u104 104),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z6680,(R u65 Z28 65)⟩,⟨Z1117,Z4616,(R Z7542 u104 104),Z1117⟩,⟨Z2001,Z5417,Z2001,Z2001⟩,⟨Z2772,(R Z5998 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R Z6920 u88 88),(R u65 Z232 65)⟩,⟨(R Z1328 u28 28),(R (R Z5083 u78 78) u112 112),(R Z7725 u28 28),(R Z1328 u28 28)⟩,⟨Z2222,(R Z5546 u112 112),Z2222,Z2222⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6150,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z524,(R Z4232 u79 79),(R Z7176 u88 88),Z524⟩,⟨(R u93 Z1493 93),(R Z5194 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),Z5648,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6374,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z936,Z4408,(R Z7341 u88 88),Z936⟩,⟨(R Z1813 u103 103),(R (R Z5305 u79 79) u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),(R Z5807 u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3385,(R Z6526 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3679,(R Z6752 u88 88),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),(R Z4648 u103 103),(R Z7576 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2089 45),Z5452,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2791,Z6034,Z2791,Z2791⟩⟩,⟨⟨Z314,Z3878,(R (R Z6974 u88 88) u104 104),Z314⟩,⟨Z1355,(R Z5108 u78 78),Z7776,Z1355⟩,⟨(R u12 Z2249 12),(R Z5565 u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z2959 60),(R Z6194 u98 98),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4268,Z7224,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u96 (R u93 Z1530 93) 96),(R Z5221 u79 79),(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u45 Z2398 45),(R Z5686 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3206 u128 128),(R Z6420 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z986,Z4462,Z7380,Z986⟩,⟨Z1830,Z5334,Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R (R Z5830 u103 103) u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3463,(R Z6562 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,Z6811,(R u1 Z103 1)⟩,⟨Z1190,(R Z4695 u112 112),(R (R (R Z7633 u28 28) u88 88) u98 98),Z1190⟩,⟨Z2156,(R Z5487 u103 103),Z2156,Z2156⟩,⟨Z2831,(R Z6072 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4156 u78 78),Z7064,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1395,(R Z5136 u78 78),Z1395,Z1395⟩,⟨(R u45 Z2297 45),(R Z5590 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,Z6242,Z2999,Z2999⟩⟩,⟨⟨Z741,Z4312,(R Z7265 u104 104),Z741⟩,⟨(R u93 Z1594 93),(R Z5248 u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z5754,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R (R Z6456 u88 88) u98 98),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z1023,Z4506,(R Z7505 u88 88),Z1023⟩,⟨(R Z1868 u98 98),(R Z5374 u103 103),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2677,(R Z5856 u112 112),Z2677,Z2677⟩,⟨Z3531,(R Z6602 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3767,(R Z6842 u98 98),(R u12 Z161 12)⟩,⟨(R (R Z1226 u8 8) u32 32),(R (R Z5057 u78 78) u79 79),(R Z7676 u88 88),(R (R Z1226 u8 8) u32 32)⟩,⟨(R Z2188 u98 98),(R Z5513 u103 103),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u64 Z2849 64),Z6116,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z473 12),(R Z4187 u78 78),Z7103,(R u12 Z473 12)⟩,⟨(R u29 Z1470 29),(R (R Z5170 u78 78) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),(R Z5626 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3043,Z6280,Z3043,Z3043⟩⟩,⟨⟨Z906,Z4362,Z7323,Z906⟩,⟨Z1736,(R Z5283 u79 79),Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R Z5782 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3335,(R Z6488 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u93 Z1070 93),Z4584,(R (R Z7523 u98 98) u104 104),(R u93 Z1070 93)⟩,⟨Z1946,(R (R Z5392 u103 103) u112 112),Z1946,Z1946⟩,⟨Z2748,Z5962,Z2748,Z2748⟩,⟨Z3563,Z6636,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3570,Z6654,(R u1 Z11 1)⟩,⟨Z1091,Z4593,(R Z7529 u98 98),Z1091⟩,⟨(R (R Z1972 u98 98) u104 104),Z5399,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2754,Z5976,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z180 72),Z3795,(R Z6856 u104 104),(R u72 Z180 72)⟩,⟨(R u93 Z1281 93),(R (R Z5064 u78 78) u79 79),(R (R Z7691 u28 28) u98 98),(R u93 Z1281 93)⟩,⟨Z2209,Z5520,Z2209,Z2209⟩,⟨(R u64 Z2855 64),(R Z6126 u28 28),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4198 u79 79),(R Z7137 u104 104),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1477 29),(R (R Z5178 u78 78) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),(R Z5633 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3048 u124 124),Z6352,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z922,Z4372,Z7328,Z922⟩,⟨Z1783,(R (R Z5290 u79 79) u103 103),Z1783,Z1783⟩,⟨(R u49 Z2531 49),(R Z5792 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3352,(R (R Z6502 u28 28) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z6690,(R u65 Z34 65)⟩,⟨Z1127,(R Z4624 u103 103),Z7549,Z1127⟩,⟨Z2035,(R Z5426 u112 112),Z2035,Z2035⟩,⟨Z2777,Z6008,Z2777,Z2777⟩⟩,⟨⟨Z267,Z3854,(R Z6948 u28 28),Z267⟩,⟨Z1336,(R Z5093 u78 78),(R (R Z7742 u98 98) u104 104),Z1336⟩,⟨Z2236,Z5552,Z2236,Z2236⟩,⟨(R u49 Z2913 49),Z6162,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z558,(R Z4239 u79 79),(R Z7203 u88 88),Z558⟩,⟨(R u93 Z1498 93),(R Z5202 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2363 109),Z5673,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6390,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z960,Z4435,(R Z7355 u98 98),Z960⟩,⟨Z1819,Z5313,Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z5816,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3436,(R (R Z6540 u98 98) u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3689,Z6770,(R u65 Z69 65)⟩,⟨Z1160,Z4659,(R Z7583 u28 28),Z1160⟩,⟨(R u109 Z2115 109),(R Z5473 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2804,Z6050,Z2804,Z2804⟩⟩,⟨⟨Z320,Z3883,(R Z7001 u104 104),Z320⟩,⟨Z1380,(R Z5114 u78 78),(R Z7800 u104 104),Z1380⟩,⟨(R u12 Z2257 12),(R Z5572 u112 112),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2979,Z6206,Z2979,Z2979⟩⟩,⟨⟨Z618,(R Z4284 u103 103),(R Z7233 u88 88),Z618⟩,⟨(R u29 Z1564 29),(R Z5231 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R Z5693 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3216 64),Z6430,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z993,Z4474,(R Z7491 u98 98),Z993⟩,⟨Z1835,Z5343,Z1835,Z1835⟩,⟨(R u60 Z2648 60),(R Z5838 u112 112),(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3489,Z6576,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3738,(R Z6823 u88 88),(R u65 Z118 65)⟩,⟨(R Z1196 u88 88),(R Z4706 u112 112),(R (R Z7638 u28 28) u88 88),(R Z1196 u88 88)⟩,⟨Z2161,Z5495,Z2161,Z2161⟩,⟨(R Z2838 u103 103),Z6082,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4167 u78 78),Z7086,(R u65 Z440 65)⟩,⟨Z1406,(R Z5155 u78 78),Z1406,Z1406⟩,⟨(R u45 Z2303 45),Z5608,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3006 60),(R Z6256 u98 98),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z748 u16 16),Z4332,(R Z7308 u88 88),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5253 u79 79) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R Z5762 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3278 64),(R Z6466 u88 88),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z1031,Z4553,(R Z7510 u88 88),Z1031⟩,⟨(R u109 Z1905 109),Z5380,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2705,(R Z5865 u112 112),Z2705,Z2705⟩,⟨Z3540,(R Z6610 u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,Z6662,(R u65 Z21 65)⟩,⟨Z1105,Z4600,Z7534,Z1105⟩,⟨(R (R Z1976 u98 98) u104 104),Z5406,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2762,(R Z5984 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z194,Z3810,Z6863,Z194⟩,⟨(R u93 Z1293 93),(R (R Z5069 u78 78) u79 79),(R Z7699 u28 28),(R u93 Z1293 93)⟩,⟨Z2213,Z5526,Z2213,Z2213⟩,⟨Z2859,Z6134,Z2859,Z2859⟩⟩,⟨⟨Z512,(R Z4208 u79 79),(R Z7146 u104 104),Z512⟩,⟨(R u93 Z1486 93),(R (R Z5183 u78 78) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R Z5638 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6360 u28 28),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z927,Z4388,(R Z7334 u88 88),Z927⟩,⟨Z1789,(R Z5296 u79 79),Z1789,Z1789⟩,⟨(R u113 Z2552 113),(R Z5797 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3366,(R Z6510 u28 28),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z6704,(R u1 Z38 1)⟩,⟨Z1139,(R (R Z4632 u103 103) u112 112),Z7559,Z1139⟩,⟨Z2047,Z5436,Z2047,Z2047⟩,⟨Z2781,Z6016,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z277 72),Z3866,Z6952,(R u72 Z277 72)⟩,⟨Z1345,(R Z5098 u78 78),(R Z7749 u98 98),Z1345⟩,⟨Z2240,Z5557,Z2240,Z2240⟩,⟨(R u113 Z2934 113),Z6179,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4248 u79 79),(R Z7207 u104 104),(R Z562 u76 76)⟩,⟨(R u29 Z1506 29),(R Z5207 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2384 45),Z5678,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6406 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z969,Z4444,Z7365,Z969⟩,⟨Z1823,Z5320,Z1823,Z1823⟩,⟨(R u113 Z2602 113),(R Z5821 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3452,(R Z6548 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R Z6795 u28 28),(R u1 Z90 1)⟩,⟨Z1170,Z4671,(R Z7597 u104 104),Z1170⟩,⟨(R u109 Z2128 109),Z5477,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2810,(R Z6058 u28 28),Z2810,Z2810⟩⟩,⟨⟨(R Z325 u8 8),(R Z4128 u78 78),Z7029,(R Z325 u8 8)⟩,⟨(R Z1384 u28 28),(R Z5123 u78 78),(R Z7810 u104 104),(R Z1384 u28 28)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z5577 u112 112),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z2991,Z6216,Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4296 u112 112),(R Z7243 u28 28),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),(R Z5238 u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2495 49),(R Z5698 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3259 u128 128),Z6438,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z1001,Z4492,Z7495,Z1001⟩,⟨Z1852,Z5350,Z1852,Z1852⟩,⟨Z2664,(R Z5845 u112 112),Z2664,Z2664⟩,⟨Z3498,Z6584,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R (R Z6831 u28 28) u104 104),(R u65 Z128 65)⟩,⟨Z1200,Z4716,(R (R Z7652 u88 88) u104 104),Z1200⟩,⟨Z2174,(R Z5501 u112 112),Z2174,Z2174⟩,⟨(R u64 Z2842 64),Z6090,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z459,(R (R Z4171 u78 78) u112 112),Z7090,Z459⟩,⟨Z1412,(R (R Z5160 u78 78) u112 112),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z5618,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3015,Z6265,Z3015,Z3015⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4340 u103 103),(R Z7312 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5271 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R Z5767 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,(R Z6474 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4560 u103 103),(R Z7515 u28 28),(R Z1038 u88 88)⟩,⟨Z1924,Z5384,Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R Z5907 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3546,(R Z6618 u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,Z6674,(R u65 Z25 65)⟩,⟨Z1111,Z4607,(R Z7539 u104 104),Z1111⟩,⟨Z1996,(R Z5411 u112 112),Z1996,Z1996⟩,⟨Z2769,(R Z5992 u98 98),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z221 65),Z3817,Z6903,(R u65 Z221 65)⟩,⟨Z1315,(R Z5078 u78 78),(R Z7715 u28 28),Z1315⟩,⟨Z2218,Z5542,Z2218,Z2218⟩,⟨(R (R Z2887 u104 104) u128 128),Z6142,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4223 u79 79) u103 103),Z7165,(R u12 Z518 12)⟩,⟨(R u93 Z1490 93),(R Z5189 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R Z5643 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6368,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z932,(R Z4403 u112 112),(R Z7338 u88 88),Z932⟩,⟨Z1801,(R Z5301 u79 79),Z1801,Z1801⟩,⟨(R Z2574 u98 98),Z5803,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3375,(R Z6518 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R Z6740 u104 104),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),(R Z4643 u103 103),(R Z7571 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2056 u8 8),Z5442,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2785,Z6024,Z2785,Z2785⟩⟩,⟨⟨Z292,Z3875,(R Z6960 u28 28),Z292⟩,⟨Z1350,(R Z5103 u78 78),(R Z7770 u104 104),Z1350⟩,⟨(R u60 Z2245 60),(R (R Z5561 u103 103) u112 112),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z2950 60),(R Z6187 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4256,Z7213,(R u12 Z569 12)⟩,⟨(R u29 Z1510 29),(R (R Z5217 u79 79) u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R (R Z5682 u103 103) u112 112),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3169 64),Z6414,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z983,(R Z4452 u112 112),Z7377,Z983⟩,⟨Z1827,Z5330,Z1827,Z1827⟩,⟨(R u113 Z2612 113),(R Z5826 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3458,(R Z6556 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R Z6806 u88 88),(R u1 Z100 1)⟩,⟨Z1174,Z4679,Z7612,Z1174⟩,⟨Z2150,(R (R Z5483 u103 103) u112 112),Z2150,Z2150⟩,⟨Z2820,Z6066,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z380 72),(R Z4136 u78 78),Z7055,(R u72 Z380 72)⟩,⟨Z1390,(R (R Z5130 u78 78) u103 103),Z7846,Z1390⟩,⟨(R (R Z2292 u76 76) u124 124),Z5583,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z2995 u124 124),Z6224,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4306,(R Z7248 u98 98),(R Z694 u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5243 u79 79),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2505 49),Z5704,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R (R Z6450 u28 28) u88 88),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z1017,(R Z4496 u112 112),(R (R Z7502 u88 88) u98 98),Z1017⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5358 u112 112),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2673,Z5852,Z2673,Z2673⟩,⟨Z3506,Z6592,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R Z6839 u98 98),Z141⟩,⟨Z1214,Z4730,(R (R Z7662 u88 88) u104 104),Z1214⟩,⟨(R Z2184 u98 98),Z5508,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2846,Z6102,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z470 12),(R Z4182 u78 78),(R Z7095 u88 88),(R u12 Z470 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5166 u78 78) u103 103),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2317 109),Z5623,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3038,Z6272,Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4352 u112 112),Z7318,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,(R Z5279 u79 79),Z1733,Z1733⟩,⟨Z2522,Z5777,Z2522,Z2522⟩,⟨Z3327,(R Z6482 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u29 Z1044 29),Z4576,(R Z7519 u28 28),(R u29 Z1044 29)⟩,⟨Z1940,Z5389,Z1940,Z1940⟩,⟨Z2736,Z5956,Z2736,Z2736⟩,⟨Z3559,Z6630,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,Z6681,(R u65 Z29 65)⟩,⟨Z1118,Z4618,(R Z7543 u104 104),Z1118⟩,⟨Z2003,Z5418,Z2003,Z2003⟩,⟨Z2773,(R Z6000 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z244,Z3824,(R Z6921 u28 28),Z244⟩,⟨(R Z1329 u28 28),(R Z5084 u78 78),(R (R Z7733 u98 98) u104 104),(R Z1329 u28 28)⟩,⟨Z2223,Z5547,Z2223,Z2223⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6152,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z525,(R (R Z4233 u79 79) u112 112),(R Z7177 u28 28),Z525⟩,⟨(R u93 Z1494 93),(R Z5198 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),Z5649,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u60 Z3066 60),Z6378,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z941,Z4415,(R Z7346 u28 28),Z941⟩,⟨(R Z1814 u103 103),(R (R Z5306 u79 79) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),(R Z5809 u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3390,(R Z6528 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R Z6754 u98 98),(R u65 Z63 65)⟩,⟨Z1148,Z4651,(R (R Z7578 u28 28) u98 98),Z1148⟩,⟨(R u45 Z2095 45),Z5453,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2795,Z6036,Z2795,Z2795⟩⟩,⟨⟨Z315,Z3879,(R (R Z6984 u28 28) u104 104),Z315⟩,⟨Z1356,(R Z5109 u78 78),Z7777,Z1356⟩,⟨(R u60 Z2250 60),(R Z5567 u112 112),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z2961 60),(R Z6196 u98 98),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4273,(R (R Z7227 u28 28) u88 88),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1531 93),(R Z5226 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),(R Z5688 u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3207 u128 128),Z6422,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z988,Z4464,Z7381,Z988⟩,⟨Z1831,(R Z5335 u112 112),Z1831,Z1831⟩,⟨(R u113 Z2616 113),(R (R Z5831 u103 103) u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3464,(R Z6564 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,Z6815,(R u1 Z104 1)⟩,⟨Z1192,(R Z4696 u112 112),(R (R Z7634 u28 28) u88 88),Z1192⟩,⟨Z2157,(R Z5489 u112 112),Z2157,Z2157⟩,⟨(R Z2834 u103 103),Z6074,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4159 u78 78) u103 103),Z7082,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1396,(R Z5137 u78 78),Z1396,Z1396⟩,⟨(R u45 Z2298 45),(R Z5593 u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3000 60),(R Z6246 u88 88),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z742,Z4314,Z7275,Z742⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5249 u79 79),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u113 Z2509 113),(R Z5756 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z6458 u88 88),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z1024,Z4507,(R Z7506 u88 88),Z1024⟩,⟨(R Z1869 u104 104),Z5375,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2678 u124 124),Z5858,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3533,(R Z6603 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3773,(R Z6848 u104 104),(R Z164 u8 8)⟩,⟨(R (R Z1227 u8 8) u32 32),(R (R Z5058 u78 78) u79 79),(R Z7680 u88 88),(R (R Z1227 u8 8) u32 32)⟩,⟨Z2189,Z5515,Z2189,Z2189⟩,⟨Z2850,Z6118,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z475 12),(R Z4188 u78 78),(R (R Z7107 u28 28) u88 88),(R u12 Z475 12)⟩,⟨(R u29 Z1472 29),(R (R Z5171 u78 78) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R Z5627 u103 103) u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3044,Z6282,Z3044,Z3044⟩⟩,⟨⟨Z907,Z4364,(R Z7324 u104 104),Z907⟩,⟨Z1737,(R Z5284 u79 79),Z1737,Z1737⟩,⟨(R u49 Z2526 49),Z5784,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3337,(R (R Z6494 u28 28) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1076 93),Z4586,(R Z7524 u98 98),(R u93 Z1076 93)⟩,⟨Z1948,(R Z5393 u103 103),Z1948,Z1948⟩,⟨Z2749,Z5964,Z2749,Z2749⟩,⟨Z3564,Z6638,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41907 ok41907)
