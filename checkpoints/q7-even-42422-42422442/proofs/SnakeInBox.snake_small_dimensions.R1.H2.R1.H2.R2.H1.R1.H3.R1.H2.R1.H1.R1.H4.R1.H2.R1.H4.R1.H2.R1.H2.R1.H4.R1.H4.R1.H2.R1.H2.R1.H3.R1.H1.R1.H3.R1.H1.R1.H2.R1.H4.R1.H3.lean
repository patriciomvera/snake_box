import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s29602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 91277957943850287122169894) (lf 7822338316140471222316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965257) (lf 1130534358420930582) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510795824) (lf 8560226106682844512324) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13422895238) (lf 819749701120606252) (lf 13422895238) (lf 13422895238)) (node (lf 828761849185206420) (lf 7822239241346715402292) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 2056413) (lf 1130538762775740532) (lf 2056413) (lf 2056413)) (lf 66528440377399)) (node (node (lf 117659959222406) (lf 112163273048140) (lf 117659959222406) (lf 117659959222406)) (node (lf 8389107765) (lf 7822338331533634011208) (lf 8389107765) (lf 8389107765)) (node (lf 15906676901) (lf 792711609138413580) (lf 15906676901) (lf 15906676901)) (lf 139105000128732)) (node (node (lf 31339370061863) (lf 1135006070465789992) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027399367) (lf 9372081028500401651824) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930637) (lf 6494001593950499291158) (lf 68727060930637) (lf 68727060930637)) (lf 3391803))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 8781505959783715651750) (lf 1144008871808598060) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8929188018558074372242) (lf 16845684774) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1085498367919390896)) (node (node (lf 11610988677) (lf 878301994572759086) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957927) (lf 954862083492184116) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353237) (lf 9530572808) (lf 16980353237) (lf 16980353237)) (lf 136905775440055)) (node (node (lf 19193643030) (lf 1135024766928781398) (lf 19193643030) (lf 19193643030)) (node (lf 1564849) (lf 7896161338824648720460) (lf 1564849) (lf 1564849)) (node (lf 16577798375) (lf 792714907807514644) (lf 16577798375) (lf 16577798375)) (lf 3318163)) (node (node (lf 89464347826477860678582280) (lf 1144024264971190312) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1663051) (lf 1130538755527983112) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 6494001601647080685604) (lf 139104396091565) (lf 139104396091565)) (lf 3457357))) (node (node (node (lf 11074117765) (lf 94568939094056) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 819750796135940142) (lf 11879702701) (lf 11879702701)) (node (lf 65426781003847) (lf 1130537659237564472) (lf 65426781003847) (lf 65426781003847)) (lf 66528306044981)) (node (node (lf 149538950479884) (lf 963869287243235380) (lf 149538950479884) (lf 149538950479884)) (node (lf 9076653868811560468630) (lf 9298276004821570879540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942147) (lf 90169080578056) (lf 942147) (lf 942147)) (lf 66528440393833)) (node (node (lf 88255274378863047984037892) (lf 1135043456478969976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 9372026965513663807564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 828753600431194150) (lf 62129453998121) (lf 62129453998121)) (lf 3424537)) (node (node (lf 59926403964941) (lf 1135024762163740712) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 137998776778774) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 96768163708966) (lf 69826572574767) (lf 69826572574767)) (lf 3473755))) (node (node (node (lf 10134610055) (lf 10939531304) (lf 10134610055) (lf 10134610055)) (node (lf 29140480991253) (lf 9371900848231422787630) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1130533262801600592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641205973)) (node (node (lf 14295408773) (lf 1135007169977434147) (lf 14295408773) (lf 14295408773)) (node (lf 136351858475188) (lf 9298113876334496874550) (lf 136351858475188) (lf 136351858475188)) (node (lf 8929278100447367282850) (lf 7305793433487435923464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1121531563521933496)) (node (node (lf 88859811084653856798556166) (lf 1135001672419213352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 1117010363385905238) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1117024664621465828) (lf 12349194296) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457321)) (node (node (lf 97318390243469) (lf 9150368781461153497132) (lf 97318390243469) (lf 97318390243469)) (node (lf 183625824469066) (lf 1130500273425743892) (lf 183625824469066) (lf 183625824469066)) (node (lf 9372026984762366017710) (lf 129754184122416) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3228021) (lf 1106053) (lf 1106053)) (node (lf 97318524510375) (lf 9371864818334892130348) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955422757064) (lf 1130500274499485732) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192107217) (lf 8560226107782356140102) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11476770955) (lf 954870334929666092) (lf 11476770955) (lf 11476770955)) (node (lf 1098979476296204436) (lf 9297978767246163886132) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728715) (lf 6493884492663606050824) (lf 1728715) (lf 1728715)) (lf 69826975260759)) (node (node (lf 3825377289) (lf 1144026468625399884) (lf 3825377289) (lf 3825377289)) (node (lf 516151) (lf 8855392028460266979400) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 9076473701182937939980) (lf 1892455) (lf 1892455)) (lf 1720444884832141374)) (node (node (lf 57728185999399) (lf 963870381587218472) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512009) (lf 1130484879457419272) (lf 13490512009) (lf 13490512009)) (node (lf 110016824881924623630630988) (lf 9002803823975835500566) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 9372062976718496792620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544200348022960848916) (lf 1130517867491098672) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16577896691)) (node (node (lf 95667109314694) (lf 963877534318641198) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802505339063) (lf 9371900851529957670964) (lf 135802505339063) (lf 135802505339063)) (node (lf 2072797) (lf 81372987424776) (lf 2072797) (lf 2072797)) (lf 135805995245751)) (node (node (lf 303139) (lf 136352529055840) (lf 303139) (lf 303139)) (node (lf 581699) (lf 9298113888429124780108) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 747680011045355542) (lf 16040911047) (lf 16040911047)) (lf 3482023)) (node (node (lf 3020251147) (lf 1080976068271767592) (lf 3020251147) (lf 3020251147)) (node (lf 1053954476615417994) (lf 1130494775330652172) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 6789194542823244169252) (lf 130307497500845) (lf 130307497500845)) (lf 3539279))) (node (node (node (lf 13221798021) (lf 98966985670696) (lf 13221798021) (lf 13221798021)) (node (lf 131953275027628) (lf 9371765740242601426990) (lf 131953275027628) (lf 131953275027628)) (node (lf 1540295949585891350) (lf 1130531062973005892) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 112434676557187077582389332)) (node (node (lf 10134659219) (lf 1116991674574110772) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 9150485880549023481910) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885)) (lf 1693419988264583224)) (node (node (lf 125906229502117) (lf 1144052854756982908) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 963886874932985940) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807456308923179341512744) (lf 828759097989333040) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440927)) (node (node (lf 90671650296583557193433100) (lf 138546787385384) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 138001058480184) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960495) (lf 114360350015526) (lf 7449960495) (lf 7449960495)) (lf 3375457))) (node (node (node (lf 13355901063) (lf 131952334995496) (lf 13355901063) (lf 13355901063)) (node (lf 93089501971846011145191444) (lf 9298122879135705120814) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16711852233) (lf 16846028880) (lf 16711852233) (lf 16711852233)) (lf 139104664461493)) (node (node (lf 188435) (lf 1144021519950659638) (lf 188435) (lf 188435)) (node (lf 516147) (lf 9298122883533751631926) (lf 516147) (lf 516147)) (node (lf 7047258181) (lf 107761266884616) (lf 7047258181) (lf 7047258181)) (lf 2072827)) (node (node (lf 127005875364007) (lf 918829986595848232) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 9298239994716249522262) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117024664621449416) (lf 15570419816) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3506477)) (node (node (lf 792728653582860428) (lf 7896017206044386557996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510223437) (lf 1130531059751780372) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 8560172056890246201400) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 97318524477583) (lf 9371900847131911159852) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839167571) (lf 1130511269750145062) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 127557308317776) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13624500363) (lf 1116987276527599660) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508519) (lf 9150485879449511854132) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810525) (lf 675618018558132232) (lf 1810525) (lf 1810525)) (lf 113038991888536552793096246)) (node (node (lf 153935386165256) (lf 1117009266760155220) (lf 153935386165256) (lf 153935386165256)) (node (lf 1040447) (lf 1117002666804510792) (lf 1040447) (lf 1040447)) (node (lf 7047274535) (lf 8707610877302113878028) (lf 7047274535) (lf 7047274535)) (lf 1148555360443678942)) (node (node (lf 57727649128485) (lf 1144014369366392872) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012101) (lf 1130504670667014152) (lf 15638012101) (lf 15638012101)) (node (lf 132507057873069) (lf 101165136543766) (lf 132507057873069) (lf 132507057873069)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688749) (lf 810743596881182766) (lf 62125695688749) (lf 62125695688749)) (node (lf 16443416787) (lf 1130537658700693552) (lf 16443416787) (lf 16443416787)) (lf 9224480056519836713138)) (node (node (lf 11678113926) (lf 1135002774548742190) (lf 11678113926) (lf 11678113926)) (node (lf 100617327796375) (lf 9298122882434240004148) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556802128) (lf 7305586267904576503816) (lf 193520556802128) (lf 193520556802128)) (lf 135805189939383)) (node (node (lf 1351843) (lf 139648916504672) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 9298122895628379537484) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1044917586452348950) (lf 15503777959) (lf 15503777959)) (lf 3391755)) (node (node (lf 15772000427) (lf 963886874261880872) (lf 15772000427) (lf 15772000427)) (node (lf 51132727140421) (lf 1130512367516958732) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855504637150434525356) (lf 101166076067876) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539285))) (node (node (node (lf 4764803079) (lf 109955994943523) (lf 4764803079) (lf 4764803079)) (node (lf 12282405043) (lf 918829987938271278) (lf 12282405043) (lf 12282405043)) (node (lf 16577716439) (lf 1130538759554515012) (lf 16577716439) (lf 16577716439)) (lf 136905641320661)) (node (node (lf 1220629) (lf 918834390481076278) (lf 1220629) (lf 1220629)) (node (lf 3825639465) (lf 7896125297933001785398) (lf 3825639465) (lf 3825639465)) (node (lf 1990887) (lf 7674638242969750470664) (lf 1990887) (lf 1990887)) (lf 136905775554745)) (node (node (lf 1026915284114751620) (lf 819749693805658152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 1144030862041153620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803303) (lf 1071953477867782192) (lf 136905372803303) (lf 136905372803303)) (lf 3178789)) (node (node (lf 90673421238057828838834188) (lf 1144046255204073512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 138004279705704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735787) (lf 8560118009296671146032) (lf 140203907735787) (lf 140203907735787)) (lf 3490145))) (node (node (node (lf 73735) (lf 138551552344104) (lf 73735) (lf 73735)) (node (lf 101716973740181) (lf 1135002771931267118) (lf 101716973740181) (lf 101716973740181)) (node (lf 16644751560) (lf 1130538761970434152) (lf 16644751560) (lf 16644751560)) (lf 9298276040563618513076)) (node (node (lf 5838921751) (lf 109964249792584) (lf 5838921751) (lf 5838921751)) (node (lf 1564851) (lf 1135007169977778230) (lf 1564851) (lf 1564851)) (node (lf 7852564517) (lf 8560226073697495678984) (lf 7852564517) (lf 7852564517)) (lf 2072701)) (node (node (lf 1035927981531652258) (lf 1116988373152940072) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535120453641) (lf 9372081014206750490710) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 96766955749396) (lf 15906726059) (lf 15906726059)) (lf 3522863)) (node (node (lf 1062946280693858444) (lf 9371756731943835041836) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7584096337) (lf 16845537300) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946225) (lf 114361557975096) (lf 62129856946225) (lf 62129856946225)) (lf 3260781)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 131403384971431) (lf 9298122878036193493036) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309199059) (lf 1130533259983028262) (lf 16309199059) (lf 16309199059)) (node (lf 132506789224625) (lf 129757942218856) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5167751181) (lf 1144008874291871788) (lf 5167751181) (lf 5167751181)) (node (lf 93696104730989123407855638) (lf 8855355988668131672116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241820749) (lf 828740405889007624) (lf 6241820749) (lf 6241820749)) (lf 140204444672231)) (node (node (lf 1810573) (lf 1144030866671910996) (lf 1810573) (lf 1810573)) (node (lf 12819292335) (lf 9298239987019668127816) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 8707800028486463782924) (lf 7986798663) (lf 7986798663)) (lf 9408965512754617893054)) (node (node (lf 31339370061833) (lf 109957605818408) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027399305) (lf 1130531058946473992) (lf 14027399305) (lf 14027399305)) (node (lf 139104396091621) (lf 127553416003606) (lf 139104396091621) (lf 139104396091621)) (lf 3293511))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 62125695672361) (lf 7379517380278345973806) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443416725) (lf 1130512370469748792) (lf 16443416725) (lf 16443416725)) (lf 68727329415253)) (node (node (lf 5436219405) (lf 1144021519413788718) (lf 5436219405) (lf 5436219405)) (node (lf 9076653869361651925158) (lf 1135006070466150452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 6125057697579801018376) (lf 843877) (lf 843877)) (lf 9150697582724241866934)) (node (node (lf 1351717) (lf 1117024662070427760) (lf 1351717) (lf 1351717)) (node (lf 46734412128261) (lf 1135019264605683788) (lf 46734412128261) (lf 46734412128261)) (node (lf 66527500738633) (lf 828752500919566372) (lf 66527500738633) (lf 66527500738633)) (lf 3490065)) (node (node (lf 1417261) (lf 1144030862041055272) (lf 1417261) (lf 1417261)) (node (lf 59929625468997) (lf 1130534357749841932) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 7231916401692590342182) (lf 1957999) (lf 1957999)) (lf 3539287))) (node (node (node (lf 9597689991) (lf 112155286634531) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 954858784957300782) (lf 16308953267) (lf 16308953267)) (node (lf 16577650839) (lf 1130537660177088582) (lf 16577650839) (lf 16577650839)) (lf 134706483601589)) (node (node (lf 12147925139) (lf 100062001127478) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 9298077847537477845046) (lf 12416639157) (lf 12416639157)) (node (lf 1925315) (lf 7674674271766769500168) (lf 1925315) (lf 1925315)) (lf 16712114409)) (node (node (lf 30239724216359) (lf 963864884028997672) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 9298276022413756923988) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 936849887092932664) (lf 132506789388489) (lf 132506789388489)) (lf 3162407)) (node (node (lf 130304007577771) (lf 6641611587432091074604) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 138005219229814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735727) (lf 8560226095687728234544) (lf 140203907735727) (lf 140203907735727)) (lf 3195235))) (node (node (node (lf 9195012228) (lf 139651063988264) (lf 9195012228) (lf 9195012228)) (node (lf 101716973625493) (lf 9372026949020989390894) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547454173258) (lf 16846258284) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 9298276040562678857908)) (node (node (lf 100065692762246) (lf 1135017070347386952) (lf 100065692762246) (lf 100065692762246)) (node (lf 2056371) (lf 9372026953419035902006) (lf 2056371) (lf 2056371)) (node (lf 15638241477) (lf 114358336749576) (lf 15638241477) (lf 15638241477)) (lf 14020088513050138345532)) (node (node (lf 26940786663461) (lf 954862082686615592) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 1135043453861691488) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 130851816718356) (lf 1941613) (lf 1941613)) (lf 3391797)) (node (node (lf 34637904994343) (lf 9150404810258172526636) (lf 34637904994343) (lf 34637904994343)) (node (lf 62128917192781) (lf 1130511268676403222) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 134152767569976) (lf 62129722695729) (lf 62129722695729)) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 286725) (lf 286725)) (node (lf 11142328842871013457958) (lf 918828888426643500) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 7584096337) (lf 1130537656955863062) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488242360368) (lf 8707800059272789360708) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13422895236) (lf 878301994438541356) (lf 13422895236) (lf 13422895236)) (node (lf 1098979476296319140) (lf 7896026217641687826484) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827027) (lf 16846323828) (lf 1827027) (lf 1827027)) (lf 69827109511255)) (node (node (lf 1543675913) (lf 1080976073842098252) (lf 1543675913) (lf 1543675913)) (node (lf 8389107757) (lf 918844281589432392) (lf 8389107757) (lf 8389107757)) (node (lf 16443547845) (lf 828740406157443084) (lf 16443547845) (lf 16443547845)) (lf 139105000063196)) (node (node (lf 26940786663433) (lf 1144013269854748712) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035271) (lf 9372081032898448162936) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930605) (lf 9076545764274534137878) (lf 68727060930605) (lf 68727060930605)) (lf 3440955))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 8781442908838841073806) (lf 9298239971626505338924) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 1130504673351368752) (lf 1744981) (lf 1744981)) (lf 1085498367650955440)) (node (node (lf 13758472325) (lf 918829992434565166) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957911) (lf 8855392017465150701620) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810645) (lf 6789068426640514777096) (lf 1810645) (lf 1810645)) (lf 136905775308983)) (node (node (lf 2342974) (lf 131952334995552) (lf 2342974) (lf 2342974)) (node (lf 1515697) (lf 954875277631717452) (lf 1515697) (lf 1515697)) (node (lf 15638257863) (lf 828743704826544148) (lf 15638257863) (lf 15638257863)) (lf 3326211)) (node (node (lf 89464347826477860678565896) (lf 954875276826345512) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 630859) (lf 16845438984) (lf 630859) (lf 630859)) (node (lf 132507057627309) (lf 6789149506826970382372) (lf 132507057627309) (lf 132507057627309)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 107213926793256) (lf 13221601413) (lf 13221601413)) (node (lf 132503030849709) (lf 8855256906177794457646) (lf 132503030849709) (lf 132503030849709)) (node (lf 65426781003799) (lf 1130538758749208632) (lf 65426781003799) (lf 65426781003799)) (lf 66528305913909)) (node (node (lf 149538950479880) (lf 98966986031156) (lf 149538950479880) (lf 149538950479880)) (node (lf 1515577) (lf 9372062981116543303732) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 6494001586253917896712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 66528440393785)) (node (node (lf 88255274414891845003001860) (lf 1135043458626453624) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943859833552900) (lf 9298276018015710412876) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500509225) (lf 936839991488282662) (lf 66527500509225) (lf 66527500509225)) (lf 3522841)) (node (node (lf 59926672416805) (lf 1144031961552699432) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 137999716302884) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 8560118003799113007142) (lf 7584210991) (lf 7584210991)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 6442999848) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 963865984212058158) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150857) (lf 1130534362313244752) (lf 14430150857) (lf 14430150857)) (lf 136905641205941)) (node (node (lf 14295670933) (lf 1135007172595253302) (lf 14295670933) (lf 14295670933)) (node (lf 516157) (lf 9371900852629469298742) (lf 516157) (lf 516157)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (lf 2056315)) (node (node (lf 88859811120682653817520134) (lf 1144008871808172072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 1135024762163822678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 1062963870799069264) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375405)) (node (node (lf 130304007577765) (lf 9297942734051098345516) (lf 130304007577765) (lf 130304007577765)) (node (lf 183625824469062) (lf 1130504671472320532) (lf 183625824469062) (lf 183625824469062)) (node (lf 1080995317913796782) (lf 134152230699056) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1138821) (lf 1138821)) (node (lf 97318524510351) (lf 954857685445673004) (lf 97318524510351) (lf 97318524510351)) (node (lf 16107839692) (lf 16845668388) (lf 16107839692) (lf 16107839692)) (node (lf 132507192107185) (lf 8707800060372300988486) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13624254603) (lf 94568939520044) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 9371765743541136310324) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 6789032397843495747592) (lf 2056403) (lf 2056403)) (lf 69826975260727)) (node (node (lf 1261038683465875464) (lf 116554675683395) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8523341879) (lf 963880277863219272) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 6493992581253686394892) (lf 7449944167) (lf 7449944167)) (lf 1720444884832075838)) (node (node (lf 57727112241161) (lf 100062001020968) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027399365) (lf 1130485978969063432) (lf 14027399365) (lf 14027399365)) (node (lf 110016382146554406048989228) (lf 9076590800270807924758) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 9372080991117006307372) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879316) (lf 1130531061630828592) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16443662515)) (node (node (lf 9597698182) (lf 95668451147822) (lf 9597698182) (lf 9597698182)) (node (lf 101717107859607) (lf 963869282746941492) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587351) (lf 6493929528659879837704) (lf 17114587351) (lf 17114587351)) (lf 140204310323415)) (node (node (lf 319523) (lf 138549404860512) (lf 319523) (lf 319523)) (node (lf 614467) (lf 9371900864724097204300) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 792716007319142422) (lf 16040911015) (lf 16040911015)) (lf 3514795)) (node (node (lf 7181017131) (lf 1117004865827602472) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 1130500272888872972) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 8560081973902582349860) (lf 139104127393965) (lf 139104127393965)) (lf 3162451))) (node (node (node (lf 1105927) (lf 107214463729704) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 7527172397661583638574) (lf 1466419) (lf 1466419)) (node (lf 1540295949585793046) (lf 1130533261996294212) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 112434676557187077582389300)) (node (node (lf 12013707411) (lf 1135006073083625524) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 9298059833138968330294) (lf 3825655849) (lf 3825655849)) (node (lf 1876163) (lf 91268592222216) (lf 1876163) (lf 1876163)) (lf 1693419988130267192)) (node (node (lf 125906229436549) (lf 1144052856904466556) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 1080980466318442580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751456828358694338600) (lf 882802293517877296) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473695)) (node (node (lf 90673421238059478307651620) (lf 139646433230888) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 138001863786564) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 127554489745446) (lf 8523735143) (lf 8523735143)) (lf 3408225))) (node (node (node (lf 13356032135) (lf 131954482479144) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593337380) (lf 9371909855430677545006) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14363033800) (lf 1130533264412213352) (lf 14363033800) (lf 14363033800)) (lf 139104664330421)) (node (node (lf 188423) (lf 918844288233209928) (lf 188423) (lf 188423)) (node (lf 516139) (lf 9371909859828724056118) (lf 516139) (lf 516139)) (node (lf 7047258149) (lf 7674737322161552801800) (lf 7047258149) (lf 7047258149)) (lf 2089211)) (node (node (lf 127005338427527) (lf 963865983540641832) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259987013) (lf 9372026971011221946454) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 15973073006) (lf 7449976939) (lf 7449976939)) (lf 3408175)) (node (node (lf 1062946280693907620) (lf 810742497369554988) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7583965261) (lf 1130533258775068692) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 8707746009480191049784) (lf 1974385) (lf 1974385)) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3277175) (lf 1138823) (lf 1138823)) (node (lf 131403519221927) (lf 963864884700430380) (lf 131403519221927) (lf 131403519221927)) (node (lf 7718215763) (lf 1130512369261789222) (lf 7718215763) (lf 7718215763)) (node (lf 132507057856721) (lf 129756331606096) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 909820592747806859) (lf 1116999921515298860) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 65424767508503) (lf 9371846808334429126708) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321749) (lf 738668413341433864) (lf 6510321749) (lf 6510321749)) (lf 140204444672243)) (node (node (lf 153935386148872) (lf 1135023665269669972) (lf 153935386148872) (lf 153935386148872)) (node (lf 1564855) (lf 1135017065582428232) (lf 1564855) (lf 1564855)) (node (lf 7986864231) (lf 96766418878476) (lf 7986864231) (lf 7986864231)) (lf 1148555360443678910)) (node (node (lf 31338833158153) (lf 918844280247222312) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495625) (lf 1130511267736879112) (lf 13490495625) (lf 13490495625)) (node (lf 139104127639757) (lf 9002947939163911618582) (lf 139104127639757) (lf 139104127639757)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 3288719401) (lf 8855247898978539700270) (lf 3288719401) (lf 3288719401)) (node (lf 134704470319253) (lf 1130538758212337712) (lf 134704470319253) (lf 134704470319253)) (lf 2007157)) (node (node (lf 95667109314694) (lf 1135014320159031342) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418983) (lf 9371909858729212428340) (lf 135801968418983) (lf 135801968418983)) (node (lf 23623114844) (lf 7674521149379438624776) (lf 23623114844) (lf 23623114844)) (lf 9372063017957968363734)) (node (node (lf 1368227) (lf 139646433230915) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 9371909871923351961676) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 1107967981235650582) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375377)) (node (node (lf 11745452171) (lf 116554675683368) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 1130517865075179532) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368015970476) (lf 114360215797796) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359063))) (node (node (node (lf 2617434119) (lf 109962102112296) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 8855355985369596788782) (lf 12148170899) (lf 12148170899)) (node (lf 14967038103) (lf 16845930564) (lf 14967038103) (lf 14967038103)) (lf 136905641320629)) (node (node (lf 3556941843) (lf 954863187500105782) (lf 3556941843) (lf 3556941843)) (node (lf 66524279119913) (lf 918834385984782390) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892547) (lf 8560081958509419560968) (lf 1892547) (lf 1892547)) (lf 16712130793)) (node (node (lf 1026919682161262724) (lf 900814488306286632) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 9150666041026793046100) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 1098975075632054320) (lf 132506789404873) (lf 132506789404873)) (lf 3195173)) (node (node (lf 90673421238059478307602444) (lf 1135043453861691432) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 138004548141164) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090799) (lf 9076626843361478115376) (lf 132507192090799) (lf 132507192090799)) (lf 3514795))) (node (node (node (lf 73733) (lf 139646432772131) (lf 73733) (lf 73733)) (node (lf 134702591025331) (lf 1144009971320225838) (lf 134702591025331) (lf 134702591025331)) (node (lf 16644735176) (lf 16846225512) (lf 16644735176) (lf 16644735176)) (lf 9298276040563618382004)) (node (node (lf 5838921751) (lf 1080973869248479267) (lf 5838921751) (lf 5838921751)) (node (lf 1564843) (lf 1144014369366736950) (lf 1564843) (lf 1564843)) (node (lf 6778560549) (lf 8707800026287440527368) (lf 6778560549) (lf 6778560549)) (lf 14020088513050675347548)) (node (node (lf 1035923583015338118) (lf 1135002771930857512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 1117024657037197408) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 7674674278363839266836) (lf 16040943819) (lf 16040943819)) (lf 3178801)) (node (node (lf 1433647) (lf 7527091331768779194412) (lf 1433647) (lf 1433647)) (node (lf 794705) (lf 1130494776001740822) (lf 794705) (lf 794705)) (node (lf 62129856913489) (lf 127555697705016) (lf 62129856913489) (lf 62129856913489)) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 131403384971407) (lf 1080958476085887020) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 1130534359494672422) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587536) (lf 135255500439656) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11610988683) (lf 1144021519279570988) (lf 11610988683) (lf 11610988683)) (node (lf 93696104703966975552176150) (lf 9150503893848021368884) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8389369941) (lf 936826796946096136) (lf 8389369941) (lf 8389369941)) (lf 140204444672215)) (node (node (lf 14765162636) (lf 117654187327555) (lf 14765162636) (lf 14765162636)) (node (lf 17114325175) (lf 9372026963314640552008) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 114358605185036) (lf 7986798631) (lf 7986798631)) (lf 3187075)) (node (node (lf 57728186064937) (lf 1080973869248479272) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035209) (lf 1130533257969762312) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057823949) (lf 130851950936086) (lf 132507057823949) (lf 132507057823949)) (lf 3342663))) (node (node (node (lf 10000343173) (lf 100066497421366) (lf 10000343173) (lf 10000343173)) (node (lf 7583703085) (lf 7527091332868290822190) (lf 7583703085) (lf 7583703085)) (node (lf 134704470204565) (lf 1130531062167699512) (lf 134704470204565) (lf 134704470204565)) (lf 68727329415221)) (node (node (lf 5436219401) (lf 819754099167117364) (lf 5436219401) (lf 5436219401)) (node (lf 9076653869361651925142) (lf 1144013269855109172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 6493992579054663139336) (lf 876647) (lf 876647)) (lf 9372063017957162926262)) (node (node (lf 29140078370853) (lf 1135039060579942512) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 1144026463994642508) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 57731139051561) (lf 1044925283033743396) (lf 57731139051561) (lf 57731139051561)) (lf 3522833)) (node (node (lf 26941055131685) (lf 117654187327528) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 1130537656284774412) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211051) (lf 7674638259462424887334) (lf 7584211051) (lf 7584211051)) (lf 3359067))) (node (node (node (lf 10134560903) (lf 112161125400616) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 8855392014166615818286) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122609976533143) (lf 1130538759688732742) (lf 122609976533143) (lf 122609976533143)) (lf 139104933028069)) (node (node (lf 14295408787) (lf 107214598307894) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297269) (lf 9371864823832450269238) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925283) (lf 8560117987306438590472) (lf 1925283) (lf 1925283)) (lf 136905641238713)) (node (node (lf 25841275035655) (lf 94564442800168) (lf 25841275035655) (lf 25841275035655)) (node (lf 118210990497927) (lf 9372062998708729348180) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899593) (lf 1044936278150021176) (lf 136904835899593) (lf 136904835899593)) (lf 3211559)) (node (node (lf 95119232770189) (lf 6715398563727063498796) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747527) (lf 2056334) (lf 7449747527) (lf 7449747527)) (node (lf 140203773485231) (lf 8707800048277673082928) (lf 140203773485231) (lf 140203773485231)) (lf 3228003))) (node (node (node (lf 109960357789828) (lf 783720904101576748) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025317) (lf 9298276001523035996206) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 1130537662861443182) (lf 1827037) (lf 1827037)) (lf 2023543)) (node (node (lf 117657878806662) (lf 1144024269602144328) (lf 117657878806662) (lf 117657878806662)) (node (lf 2056363) (lf 9298276005921082507318) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 127552476479496) (lf 15638241445) (lf 15638241445)) (lf 114852565098911132447113276)) (node (node (lf 31338833174565) (lf 963869282075574312) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 1144050653250650208) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930667) (lf 6493992586751244533782) (lf 68727060930667) (lf 68727060930667)) (lf 3424565)) (node (node (lf 61026184060967) (lf 9297978762848117375020) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510223437) (lf 1130517865746268182) (lf 6510223437) (lf 6510223437)) (node (lf 62129722499121) (lf 135252279214136) (lf 62129722499121) (lf 62129722499121)) (lf 3375473))))) (node (node (node (node (node (lf 548871) (lf 3178869) (lf 548871) (lf 548871)) (node (lf 11142328850567662002218) (lf 8855355984270085161004) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 132505178579145) (lf 1130538756467507222) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312604388730732592) (lf 114362363281476) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1197998185629450251) (lf 900827139401121836) (lf 1197998185629450251) (lf 1197998185629450251)) (node (lf 1098979476296319124) (lf 819754094670823476) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827019) (lf 16846340214) (lf 1827019) (lf 1827019)) (lf 69827109511223)) (node (node (lf 3825393685) (lf 1135019267223158860) (lf 3825393685) (lf 3825393685)) (node (lf 1564735) (lf 8855355999663247949896) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 936826797214531596) (lf 16443547813) (lf 16443547813)) (lf 1139548161054703836)) (node (node (lf 57727649128487) (lf 900819985864507432) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455614601) (lf 1130480481410842632) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722466349) (lf 91269531746326) (lf 62129722466349) (lf 62129722466349)) (lf 3506491))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715651726) (lf 9372026947921477763116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327135158341) (lf 1130511270421233712) (lf 64327135158341) (lf 64327135158341)) (lf 1085497268139327664)) (node (node (lf 13758734477) (lf 954858789453594670) (lf 13758734477) (lf 13758734477)) (node (lf 135802102669491) (lf 9150539922645040398388) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353229) (lf 7674512142180183867400) (lf 16980353229) (lf 16980353229)) (lf 140204310421719)) (node (node (lf 19193643030) (lf 131954482479200) (lf 19193643030) (lf 19193643030)) (node (lf 12752191664) (lf 8855392030659290234956) (lf 12752191664) (lf 12752191664)) (node (lf 15638257831) (lf 936830095883632660) (lf 15638257831) (lf 15638257831)) (lf 3416479)) (node (node (lf 1400875) (lf 963882476215304232) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 137998239891468) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 8560036937906308562980) (lf 139104127590605) (lf 139104127590605)) (lf 3359055))) (node (node (node (lf 11074183301) (lf 95668450738216) (lf 11074183301) (lf 11074183301)) (node (lf 16174686383) (lf 9150404811357684154414) (lf 16174686383) (lf 16174686383)) (node (lf 65426780905495) (lf 16845832248) (lf 65426780905495) (lf 65426780905495)) (lf 68727329300533)) (node (node (lf 1225023082331209736) (lf 98962489499700) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 31339772813353) (lf 9372080995515052818484) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892581) (lf 6789149491433807593480) (lf 1892581) (lf 1892581)) (lf 66528440295481)) (node (node (lf 88255274414894044026257412) (lf 1144050655733727352) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747322053) (lf 9372062994310682837068) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807751488355205487820872) (lf 1044926382545371174) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359007)) (node (node (lf 59926672416781) (lf 131948912312360) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 137999850520614) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735147) (lf 101166210285606) (lf 8523735147) (lf 8523735147)) (lf 3539291))) (node (node (node (lf 13355835527) (lf 13087014952) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 8855401021365870575662) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711868629) (lf 1130537660848177232) (lf 16711868629) (lf 16711868629)) (lf 136905641074869)) (node (node (lf 954862087049461892) (lf 1144014369366392867) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499763) (lf 963870382258569270) (lf 499763) (lf 499763)) (node (lf 7315726437) (lf 8560172030501967134728) (lf 7315726437) (lf 7315726437)) (lf 1024123)) (node (node (lf 88859811120685952352403462) (lf 819750793317302312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 1144031961552781398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425608) (lf 1098992667818098768) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391789)) (node (node (lf 130304007577741) (lf 9371729710346070769708) (lf 130304007577741) (lf 130304007577741)) (node (lf 183625824419910) (lf 1130511268542185492) (lf 183625824419910) (lf 183625824419910)) (node (lf 1144046262788374702) (lf 135251742343216) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 131403519221931) (lf 8855392013067104190508) (lf 131403519221931) (lf 131403519221931)) (node (lf 16107839688) (lf 1130500274633703462) (lf 16107839688) (lf 16107839688)) (node (lf 132507192074449) (lf 114362497499206) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476787339) (lf 107213927219244) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 7527172400960118521908) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056395) (lf 8707493781512778776584) (lf 2056395) (lf 2056395)) (lf 69826975162423)) (node (node (lf 153933104447496) (lf 116561319559252) (lf 153933104447496) (lf 153933104447496)) (node (lf 516143) (lf 8855401035659521736776) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 6789140486433576091660) (lf 7986815079) (lf 7986815079)) (lf 14093884496544902529086)) (node (node (lf 31339370061861) (lf 1116992771199516712) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035269) (lf 1130494775062216712) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091627) (lf 96767089967126) (lf 139104396091627) (lf 139104396091627)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 26941189365801) (lf 6715425586424339398702) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308434414017740820) (lf 1130533260654116912) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577880275)) (node (node (lf 95667109314694) (lf 107214061436974) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669479) (lf 8855401024664405458996) (lf 135802102669479) (lf 135802102669479)) (node (lf 17047478486) (lf 6789077433839769534472) (lf 17047478486) (lf 17047478486)) (lf 140204310323383)) (node (node (lf 352291) (lf 138546787385411) (lf 352291) (lf 352291)) (node (lf 680003) (lf 963882476886474828) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 828744804338171926) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 11745468587) (lf 1135019264605519912) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 1130504670935449612) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298240007368016167116) (lf 96768029491236) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391829))) (node (node (node (lf 1543577607) (lf 100066497314856) (lf 1543577607) (lf 1543577607)) (node (lf 3691421747) (lf 900815589428756526) (lf 3691421747) (lf 3691421747)) (node (lf 16577650899) (lf 1130534361507938372) (lf 16577650899) (lf 16577650899)) (lf 112434528969722038816768052)) (node (node (lf 12013723795) (lf 1144013272338382900) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 9371846809433940754486) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876131) (lf 6789194527430081380360) (lf 1876131) (lf 1876131)) (lf 136905775554793)) (node (node (lf 810742502000967812) (lf 783720896249823272) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 1117009263874277460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751488355205487591464) (lf 936845489046421552) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3490079)) (node (node (lf 90673421184014633310388236) (lf 1117024657037197352) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 138001998004294) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 135251071254566) (lf 8523735087) (lf 8523735087)) (lf 3440993))) (node (node (node (lf 7305658333200028598407) (lf 136350381572136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93091568025198314593337364) (lf 1080959575597514798) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16644751572) (lf 1130534363923857512) (lf 16644751572) (lf 16644751572)) (lf 134705544077493)) (node (node (lf 450583) (lf 954873085252239432) (lf 450583) (lf 450583)) (node (lf 417835) (lf 1080963973644025910) (lf 417835) (lf 417835)) (node (lf 7315693637) (lf 8560181037701221892104) (lf 7315693637) (lf 7315693637)) (lf 2056435)) (node (node (lf 127005875298439) (lf 95663954444328) (lf 127005875298439) (lf 127005875298439)) (node (lf 40136939708425) (lf 9298276023513268551766) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 7674521155976508391444) (lf 16040960235) (lf 16040960235)) (lf 3457327)) (node (node (lf 1062946280693907596) (lf 8855247897879028072492) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 663629) (lf 1130537656821645332) (lf 663629) (lf 663629)) (node (lf 62129856946281) (lf 8560226100085774745656) (lf 62129856946281) (lf 62129856946281)) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 131403519221903) (lf 8855401020266358947884) (lf 131403519221903) (lf 131403519221903)) (node (lf 102158438002440724053245970) (lf 1130517866820010022) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057856689) (lf 134154378182736) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1155085) (lf 1135001675037114412) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 7896125296833490157620) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 747675612596191240) (lf 6510321741) (lf 6510321741)) (lf 136905775538391)) (node (node (lf 1220749) (lf 1135023667417153620) (lf 1220749) (lf 1220749)) (node (lf 1564847) (lf 1144024264971386952) (lf 1564847) (lf 1564847)) (node (lf 7449927751) (lf 8707691942095406694412) (lf 7449927751) (lf 7449927751)) (lf 1148555360443547838)) (node (node (lf 57728185999397) (lf 954873077803057192) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 1130512367248523272) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639725) (lf 9076734915458884042774) (lf 139104127639725) (lf 139104127639725)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 7583703087) (lf 9297969756748374245422) (lf 7583703087) (lf 7583703087)) (node (lf 16443416773) (lf 16845766704) (lf 16443416773) (lf 16443416773)) (lf 68727597867123)) (node (node (lf 3288440841) (lf 1144009971319816227) (lf 3288440841) (lf 3288440841)) (node (lf 135801968320663) (lf 1080962874132398132) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556802128) (lf 9076473698983914684424) (lf 193520556802128) (lf 193520556802128)) (lf 9372063017957968363702)) (node (node (lf 1400995) (lf 139651063988320) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1080976068271931468) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 10067492886) (lf 1908841) (lf 1908841)) (lf 3408145)) (node (node (lf 15772016811) (lf 1080980466318344232) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 1130531059214909452) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 127554355527716) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424599))) (node (node (node (lf 4764917767) (lf 109955995164712) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 9298077843139431333934) (lf 16308936883) (lf 16308936883)) (node (lf 16577650887) (lf 1130517868967493702) (lf 16577650887) (lf 16577650887)) (lf 139104664576213)) (node (node (lf 3556941829) (lf 963877534855512118) (lf 3556941829) (lf 3556941829)) (node (lf 8120639541) (lf 8855355989767643299894) (lf 8120639541) (lf 8120639541)) (node (lf 1892515) (lf 96766150443016) (lf 1892515) (lf 1892515)) (lf 136905775456441)) (node (node (lf 8412526040113556504708) (lf 918828887084204072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5839069255) (lf 9298239993616737894484) (lf 5839069255) (lf 5839069255)) (node (lf 136904835915977) (lf 1107982274886811696) (lf 136904835915977) (lf 136904835915977)) (lf 3227941)) (node (node (lf 97318390292645) (lf 1144050653250650152) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 138004682358894) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735783) (lf 101166881374256) (lf 140203907735783) (lf 140203907735783)) (lf 3539297))) (node (node (node (lf 335881) (lf 139648916504616) (lf 335881) (lf 335881)) (node (lf 99517816152213) (lf 9150666020136072118318) (lf 99517816152213) (lf 99517816152213)) (node (lf 761939) (lf 1130534364192292972) (lf 761939) (lf 761939)) (lf 9150688575524852891828)) (node (node (lf 118209782145171) (lf 1080973874818842696) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 9150666024534118629430) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 9002947931467330224136) (lf 15906709733) (lf 15906709733)) (lf 14020088513050675347516)) (node (node (lf 1035927981061849222) (lf 1144009971319816232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 1135039055815114848) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 101165002326036) (lf 16040943787) (lf 16040943787)) (lf 3244337)) (node (node (lf 26941189349415) (lf 7896026213243641315372) (lf 26941189349415) (lf 26941189349415)) (node (lf 925777) (lf 1130500273559961622) (lf 925777) (lf 925777)) (node (lf 62129856913457) (lf 129754720993336) (lf 62129856913457) (lf 62129856913457)) (lf 3162479)))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 131403384938639) (lf 1116987273641721900) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 1130537658029604902) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367919587504) (lf 135255768875116) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13758472331) (lf 810743601377476654) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407757334) (lf 9298077846437966217268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369933) (lf 1044913188003184648) (lf 8389369933) (lf 8389369933)) (lf 140204444672183)) (node (node (lf 19193643030) (lf 117660831187030) (lf 19193643030) (lf 19193643030)) (node (lf 17114325167) (lf 9372062992111659581512) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 8707908114877520871436) (lf 6912794663) (lf 6912794663)) (lf 3227907)) (node (node (lf 57727649128457) (lf 1117002666804314152) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638012041) (lf 1130534357481406472) (lf 15638012041) (lf 15638012041)) (node (lf 132507057823917) (lf 134150485868566) (lf 132507057823917) (lf 132507057823917)) (lf 3375437))) (node (node (node (lf 11074084997) (lf 131954482479139) (lf 11074084997) (lf 11074084997)) (node (lf 7583703081) (lf 7822239238048180518958) (lf 7583703081) (lf 7583703081)) (node (lf 9003002017000365523092) (lf 1130533261190987832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727597867093)) (node (node (lf 149536802701320) (lf 918833290969448500) (lf 149536802701320) (lf 149536802701320)) (node (lf 9076626847213796245654) (lf 9298239976024551850036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 942187) (lf 6789140484234552836104) (lf 942187) (lf 942187)) (lf 9372058511608756486326)) (node (node (lf 29140078338053) (lf 1144046255204073507) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926090784102505085681668) (lf 9150666036628746534988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642313) (lf 11007016996) (lf 66528037642313) (lf 66528037642313)) (lf 3375385)) (node (node (lf 26941055131661) (lf 1080981565829988392) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 1130538755796418572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 8560081975002093977638) (lf 7584211047) (lf 7584211047)) (lf 3391835))) (node (node (node (lf 11208302727) (lf 112163272884264) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 9150539919346505515054) (lf 1482805) (lf 1482805)) (node (lf 135804653068439) (lf 16845946950) (lf 135804653068439) (lf 135804653068439)) (lf 139104933028053)) (node (node (lf 117110136283283) (lf 1080963977066709046) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622839) (lf 954863183003811894) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 8707691939896383438856) (lf 1990851) (lf 1990851)) (lf 16712114361)) (node (node (lf 30239321546759) (lf 1080958476085461032) (lf 30239321546759) (lf 30239321546759)) (node (lf 127007083520135) (lf 9372081013107238862932) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803273) (lf 1062950676659535928) (lf 136905372803273) (lf 136905372803273)) (lf 3309863)) (node (node (lf 130303739125925) (lf 7895990184446622285868) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449698375) (lf 1130485979774369812) (lf 7449698375) (lf 7449698375)) (node (lf 140203773452463) (lf 114361021104176) (lf 140203773452463) (lf 140203773452463)) (lf 3260771))) (node (node (node (lf 109960357789828) (lf 810742501865848876) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702591025301) (lf 9372062977818008420398) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 1130538762373087342) (lf 1810643) (lf 1810643)) (lf 69827109511283)) (node (node (lf 117659959222418) (lf 954875284275494988) (lf 117659959222418) (lf 117659959222418)) (node (lf 137451705614506) (lf 9372062982216054931510) (lf 137451705614506) (lf 137451705614506)) (node (lf 16443613413) (lf 129751499767816) (lf 16443613413) (lf 16443613413)) (lf 139104664527069)) (node (node (lf 22542605918217) (lf 98962489376808) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 1144052852273938528) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792478797) (lf 6789140491931134230550) (lf 68726792478797) (lf 68726792478797)) (lf 3424567)) (node (node (lf 61027123601455) (lf 9371765739143089799212) (lf 61027123601455) (lf 61027123601455)) (node (lf 7583965261) (lf 1130531059885998102) (lf 7583965261) (lf 7583965261)) (node (lf 62129454063665) (lf 7674737355146901635140) (lf 62129454063665) (lf 62129454063665)) (lf 3408241))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195253) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567662002214) (lf 9298077842039919706156) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14027423944) (lf 16845553686) (lf 14027423944) (lf 14027423944)) (node (lf 132507192107241) (lf 8707908145663846449220) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9597722763) (lf 918841537910636588) (lf 9597722763) (lf 9597722763)) (node (lf 1098977826827436180) (lf 9150404814656219037748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056415) (lf 639588122027458568) (lf 2056415) (lf 2056415)) (lf 66528440148023)) (node (node (lf 3825393673) (lf 1135019269370642508) (lf 3825393673) (lf 3825393673)) (node (lf 4228309039) (lf 9298077857433082495048) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 9530605580) (lf 15369543845) (lf 15369543845)) (lf 2089087)) (node (node (lf 31338833174537) (lf 918834384642424872) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012103) (lf 137998239858696) (lf 15638012103) (lf 15638012103)) (node (lf 68726792233005) (lf 6789194535126662774806) (lf 68726792233005) (lf 68726792233005)) (lf 3522875))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715618958) (lf 9298276000423524368428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135043605) (lf 1130512369932877872) (lf 64327135043605) (lf 64327135043605)) (lf 7986913395)) (node (node (lf 918828891447050372) (lf 954870335063883822) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091751) (lf 9298113875234985246772) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810637) (lf 9002677715489687502856) (lf 1810637) (lf 1810637)) (lf 140204310421687)) (node (node (lf 1335331) (lf 136350381572192) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 9150539935839179931724) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 9933275156) (lf 16577847527) (lf 16577847527)) (lf 3449251)) (node (node (lf 3154485291) (lf 112156629106728) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1130485979237498892) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 91270471270436) (lf 139104127590573) (lf 139104127590573)) (lf 3457359))) (node (node (node (lf 13221666949) (lf 107214061027368) (lf 13221666949) (lf 13221666949)) (node (lf 16174686381) (lf 9297978763947629002798) (lf 16174686381) (lf 16174686381)) (node (lf 1540278906820018198) (lf 1130512371275055172) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 68727329169461)) (node (node (lf 5570224147) (lf 107214464090164) (lf 5570224147) (lf 5570224147)) (node (lf 3825655861) (lf 900819987475267638) (lf 3825655861) (lf 3825655861)) (node (lf 1925349) (lf 7674593206973476683784) (lf 1925349) (lf 1925349)) (lf 66528306077753)) (node (node (lf 99517413499013) (lf 1144050657881211000) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 9372081008709192351820) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205487820840) (lf 11141234726) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408159)) (node (node (lf 59926403915789) (lf 136347495694376) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 138000521609264) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 108862791794726) (lf 69826438324271) (lf 69826438324271)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 131948911853603) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 9150548926545760272430) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711868617) (lf 1130538760359821392) (lf 16711868617) (lf 16711868617)) (lf 139104664461525)) (node (node (lf 1237015) (lf 1144014371850010678) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 8855401025763917086774) (lf 499755) (lf 499755)) (node (lf 7852597349) (lf 9002893888271801679880) (lf 7852597349) (lf 7852597349)) (lf 1040507)) (node (node (lf 100617059360903) (lf 900815587817930792) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 9150666042126304673878) (lf 1646665) (lf 1646665)) (node (lf 1117024664621465800) (lf 13959807056) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3457325)) (node (node (lf 130303739076749) (lf 7527082324569524437036) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1130512368053829652) (lf 1712209) (lf 1712209)) (node (lf 1144046262788341934) (lf 7674728341350577111096) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3162487) (lf 1335429) (lf 1335429)) (node (lf 105015240155303) (lf 9298113870836938735660) (lf 105015240155303) (lf 105015240155303)) (node (lf 131955422757064) (lf 1130504672680280102) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192074417) (lf 127556637229126) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624270987) (lf 1080971124496269356) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 900818887963639860) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126021967398977738) (lf 76974940848136) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 69826975031351)) (node (node (lf 153935386165268) (lf 1080980471888609364) (lf 153935386165268) (lf 153935386165268)) (node (lf 8523341871) (lf 1080973869248675912) (lf 8523341871) (lf 8523341871)) (node (lf 7047274567) (lf 6494001588452941152268) (lf 7047274567) (lf 7047274567)) (lf 140204310388959)) (node (node (lf 26940786647049) (lf 1135007169977434152) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 1130500272620437512) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057873101) (lf 7674674279463350894614) (lf 132507057873101) (lf 132507057873101)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 3288719405) (lf 7896017207143898185774) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262509764628) (lf 1130534360165761072) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16577880243)) (node (node (lf 11678113930) (lf 1116988376039227438) (lf 11678113930) (lf 11678113930)) (node (lf 135802102669463) (lf 9150548929844295155764) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520556802128) (lf 7231799291609604079624) (lf 193520556802128) (lf 193520556802128)) (lf 140204310192311)) (node (node (lf 417827) (lf 138551552344160) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 9150548943038434689100) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 936831195395260438) (lf 16577781927) (lf 16577781927)) (lf 3383707)) (node (node (lf 11611234443) (lf 1144026463994478632) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 1130511268005314572) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167084) (lf 8560118002699601379364) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3424597))) (node (node (node (lf 2617319431) (lf 107214597963816) (lf 2617319431) (lf 2617319431)) (node (lf 3557187603) (lf 9298059828740921819182) (lf 3557187603) (lf 3557187603)) (node (lf 14430134423) (lf 1130537660042870852) (lf 14430134423) (lf 14430134423)) (lf 139104933028083)) (node (node (lf 945853788350218387) (lf 1144021519816441908) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8120639543) (lf 7822338321638029361206) (lf 8120639543) (lf 8120639543)) (node (lf 1925351) (lf 7231916385199915925512) (lf 1925351) (lf 1925351)) (lf 16712130805)) (node (node (lf 1026919682631049378) (lf 810742494416699432) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670170696942895236) (lf 1135023662652194900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205353373736) (lf 1044931880103510064) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522847)) (node (node (lf 90673421238059478307651596) (lf 1135039055815114792) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 138002669092944) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361578709332567834670) (lf 7674674293757002055728) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3473761))) (node (node (node (lf 1122313) (lf 138549404860456) (lf 1122313) (lf 1122313)) (node (lf 101716973740197) (lf 1116988373153349678) (lf 101716973740197) (lf 101716973740197)) (node (lf 136353804878024) (lf 1130537662458789992) (lf 136353804878024) (lf 136353804878024)) (lf 9298276040563618513108)) (node (node (lf 712727) (lf 109957605818435) (lf 712727) (lf 712727)) (node (lf 11585104751533025017898) (lf 1116992771199860790) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 7852564549) (lf 108860778528776) (lf 7852564549) (lf 7852564549)) (lf 2056427)) (node (node (lf 819750800901554310) (lf 1080959575597105192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874311) (lf 9372062999808240975958) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 82473304375316) (lf 15906726091) (lf 15906726091)) (lf 3506479)) (node (node (lf 1062944631225090188) (lf 9297969755648862617644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 663625) (lf 1130538756333289492) (lf 663625) (lf 663625)) (node (lf 62129856946257) (lf 8707800052675719594040) (lf 62129856946257) (lf 62129856946257)) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 96218744414351) (lf 9150548925446248644652) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 1130531060959739942) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 135253889826896) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3020005387) (lf 1135014320024813612) (lf 3020005387) (lf 3020005387)) (node (lf 93694038668630720082395158) (lf 918833286473154612) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389402717) (lf 792711608869978120) (lf 8389402717) (lf 8389402717)) (lf 136905775538359)) (node (node (lf 1810581) (lf 1144030864524427348) (lf 1810581) (lf 1810581)) (node (lf 2089151) (lf 9150666034429723279432) (lf 2089151) (lf 2089151)) (node (lf 7449927719) (lf 101164465455116) (lf 7449927719) (lf 7449927719)) (lf 1148555359906676926)) (node (node (lf 57727112224777) (lf 963880277192015912) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638077641) (lf 1130517864806744072) (lf 15638077641) (lf 15638077641)) (node (lf 130307900154029) (lf 114359276273686) (lf 130307900154029) (lf 130307900154029)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 3288703017) (lf 9371756733043346669614) (lf 3288703017) (lf 3288703017)) (node (lf 14295802005) (lf 1130511270958104632) (lf 14295802005) (lf 14295802005)) (lf 66528306159669)) (node (node (lf 5435924489) (lf 1144009973803499566) (lf 5435924489) (lf 5435924489)) (node (lf 7010591510958326464662) (lf 1116991671688233012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23623114832) (lf 82472499068936) (lf 23623114832) (lf 23623114832)) (lf 9372063017957968232630)) (node (node (lf 1466531) (lf 1117024657037197347) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 1117004865827766348) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 792723703900536868) (lf 62129454227529) (lf 62129454227529)) (lf 3457297)) (node (node (lf 8633859947400709554314) (lf 1135023662652096552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 1130533258238197772) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007367613317292) (lf 6789194543922755797030) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490135))) (node (node (node (lf 4765048839) (lf 109964249595944) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 9371864819434403758126) (lf 12282388627) (lf 12282388627)) (node (lf 14430036119) (lf 1130531063107223622) (lf 14430036119) (lf 14430036119)) (lf 139104664576181)) (node (node (lf 5704687637) (lf 100066497658934) (lf 5704687637) (lf 5704687637)) (node (lf 8120639529) (lf 9150503894947532996662) (lf 8120639529) (lf 8120639529)) (node (lf 1990891) (lf 7231952413996934955016) (lf 1990891) (lf 1990891)) (lf 16712130745)) (node (node (lf 1368103) (lf 954857684640038952) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 9372026969911710318676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 11812323376) (lf 136905372803301) (lf 136905372803301)) (lf 3309861)) (node (node (lf 97318390292621) (lf 1144052852273938472) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 138005085012084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 108863462883376) (lf 132507192058031) (lf 132507192058031)) (lf 3162467))) (node (node (node (lf 598025) (lf 139646432993320) (lf 598025) (lf 598025)) (node (lf 134702322573461) (lf 9298239972726016966702) (lf 134702322573461) (lf 134702322573461)) (node (lf 761931) (lf 1130537662727225452) (lf 761931) (lf 761931)) (lf 9298262528114529304756)) (node (node (lf 118209782145159) (lf 1117002671837872200) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 9298239977124063477814) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 9076734907762302648328) (lf 16443580645) (lf 16443580645)) (lf 14020088513050675216444)) (node (node (lf 8486322024707295297670) (lf 900818886352863272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1144046255204073568) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 114359142055956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375413)) (node (node (lf 61026184060971) (lf 819749696624312364) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436448841) (lf 1130504671606538262) (lf 5436448841) (lf 5436448841)) (node (lf 62129722695761) (lf 130854232637496) (lf 62129722695761) (lf 62129722695761)) (lf 3244399)))) (node (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 7010555477762724118670) (lf 1135001672419639340) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430134419) (lf 1130538757541249062) (lf 14430134419) (lf 14430134419)) (lf 8892402629997261095088)) (node (node (lf 112711552835723) (lf 819750800632234030) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730988573316399126) (lf 9371864822732938641460) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14832804045) (lf 1098956383531728904) (lf 14832804045) (lf 14832804045)) (lf 136905775440087)) (node (node (lf 2342934) (lf 1080981571400237142) (lf 2342934) (lf 2342934)) (node (lf 1564857) (lf 9372081006510169096264) (lf 1564857) (lf 1564857)) (node (lf 16040927463) (lf 675621317495668756) (lf 16040927463) (lf 16040927463)) (lf 3293443)) (node (node (lf 57728185999369) (lf 1135017065582231592) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 1130537656016338952) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091597) (lf 135249997512726) (lf 139104396091597) (lf 139104396091597)) (lf 3391821))) (node (node (node (lf 13221568645) (lf 94560953106467) (lf 13221568645) (lf 13221568645)) (node (lf 11216124826914795126824) (lf 7896026214343152943150) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1761367) (lf 1130534360702631992) (lf 1761367) (lf 1761367)) (lf 68727597867061)) (node (node (lf 149538950184968) (lf 954862087988478004) (lf 149538950184968) (lf 149538950184968)) (node (lf 9076653869361651826838) (lf 9372026952319524274228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876611) (lf 8560027915313891016712) (lf 876611) (lf 876611)) (lf 2039929)) (node (node (lf 55528894341157) (lf 1144046259834699888) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 9298239989218691383372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 792724803412164646) (lf 66528037642281) (lf 66528037642281)) (lf 3408153)) (node (node (lf 24741897609229) (lf 1117010363385823272) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 16845471756) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523751535) (lf 9076590809066900946982) (lf 8523751535) (lf 8523751535)) (lf 3440987))) (node (node (node (lf 13355786375) (lf 116561319460904) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579237) (lf 9298113871936450363438) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 1130531063778312272) (lf 135804116066455) (lf 135804116066455)) (lf 139104933028021)) (node (node (lf 12147925125) (lf 1116992774085738550) (lf 12147925125) (lf 12147925125)) (node (lf 16711622837) (lf 8855392018564662329398) (lf 16711622837) (lf 16711622837)) (node (lf 1990819) (lf 101164197019656) (lf 1990819) (lf 1990819)) (lf 16712016057)) (node (node (lf 88858040197222780681601030) (lf 1116987273641295912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963880284776317062) (lf 1080981565830070358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150666052579048063176) (lf 1071957875914293304) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3326247)) (node (node (lf 130303739125901) (lf 783720899605282860) (lf 130303739125901) (lf 130303739125901)) (node (lf 183623811153990) (lf 1130494775867523092) (lf 183623811153990) (lf 183623811153990)) (node (lf 1144046262788374758) (lf 127555160834096) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3309923))) (node (node (node (lf 109960357789828) (lf 878300894926897196) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322458773) (lf 9372080992216517935150) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 16846274670) (lf 1810635) (lf 1810635)) (lf 66528440377431)) (node (node (lf 963870385950048390) (lf 112161125564492) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 9372080996614564446262) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 135249057988616) (lf 15906676933) (lf 15906676933)) (lf 139105000128748)) (node (node (lf 57727112241189) (lf 1080962874132037672) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512069) (lf 9298276037806919712880) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478765) (lf 9076536757075279380502) (lf 68726792478765) (lf 68726792478765)) (lf 3359035)) (node (node (lf 11142112670088899674150) (lf 900814489917128748) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 6510223433) (lf 1130533258909286422) (lf 6510223433) (lf 6510223433)) (node (lf 111225344864161882050265136) (lf 8560181070686570725444) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p29602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207e2fc8548870f01a41c3445f866201a422f83628fdb207c3f6481189de109c32647f790221fda7b9c1c509da0eec7924f71886a11ba79dc4f9086e3cea3bfc82f0efe0bba7b7c20d05f93db631486b29ed7135c2f14f69851e3cf27b3c03b00f53d960998e5e9ec71a8c15e4f61887211ca748c1331d210d3e197834e9ebf00ec03c4f5d8a4215827adc56109c206d42e982249dcf00e403c47599dce1d627acc03900f53d3e19780431e9d3d5e22c82af01f93d5613e84390ce909c613882fc9df304ac77c4f258ad6162a1c3c52306620e1c7924f5384223a3a7a8c329052a0afc79e8f359e6a1e627a7c3cd0699023610581d9011a06da7a6c69309c13b4e30a85608fb3207c3ec84c28f273b4c2d84175826605d2390c7210f25203e40e880e9e9704ac0278ef98a363be27a4c2ad02e93d1e193802d06813d162b685e29e87181c28f85e29e830a2c07f4f3b865e3cea79fc1b505f93cee0238f3a9e7b04ac28e81628e63149474b40858e62021279dc391069d02ce0f980b29e73002400c8503086a0d3a0ebc1d705f93cde3c787969e6b1f1c3ae4f318f323cc42a24f33890a0f3a229c4d70bd1113e229844f091d3cbe797854a9e631f1c3f44f2f8f2a1f8a796c1fb02c139ce0358e729e5718a428184e08bcf0cbc2f34f1f852a3c7a15fc519088a0d5a15ec2bd05e20afa794c4f70db21592793c4f70db61592768c1291da13c7e0958f1e9e4b115c1b14f23801a002407c4f21801203ea78fc51100a6058a368c6290da21ae278ec39d01010d8603283609e3738940904e5f80d6397a78cc48108f60c6c38a4101807201e400980a681fb040400a80fc8cf31a7474a4673826201040a645b78cf2132433945b38b6e131c2d94f178dca127404c8eb90b0e073c78ac8290ecf20043b34f138a1e152a788c1a704093c3e31486709e1b140c33842a985520a9417e4d1981323462785c319056d3c2606480fa9e0f038c1424f05810e02a2781c087014d1aee72182fd0c5e096a35bc6b709a21aea75bc3151d6d3c0641c878785de1e2c3c34833853220cc3bec81b0ef93bfe20c8630900f207c4034efd810e02aa77dc135035e009277cc29102c53bde00b84e09deb0ca402b835690171fe44054ef384a20bf2778c1330a561382777c0591d9d1dd640887749ddb1524775c1611dd317943f14ee7903a1dca772c1ad043d3b8e41387af90361eba770c32f072600fc1a7462d89c21bb4316848e9047147c2b0472590461c943e584b29033209c36487278e4e206276fc4970de50cfe193833e9dbb1d443cac81d0f293b6e1488984828304a40a046f58dca1bd276cc05b00f53b5e37283010de93b5619384e906ea0cfa769c1d905f93b4613184eb0066050a767c1ad011a02a2766c66b0e013b2e1fd80c09d93127c1a283d09d8f1bac25586af0e293b1638982ad044d3b0e1848ec181da048275fc30d02453af62ae84050c493aee333865509c13ae618185870df13ade0d6824104493ad637583170e2d3ace077811f1d63112472c87488e0712943814eaf8dd21c04381862909fa1382756c2450c39020e098803d0a0a09ec0a94081810600240404eab808e0d2a754c01b002a02aa753c57307513a9637586930e2a120c3184ea3896a1c2c750ce230f913a7e3e6874190361d0274ec31d0e313a6e2fa850b0a993a6627581409d2f04cc74b4e7b866239ea74bc2ab02e93a5618d87129d2710e42364e918a4a05d2747c1330a4a05ca746c08d042e02a2745c25905f93a2612882b89d0f011c07247198dd61c621afc33106bd203620b848e8feb20743fa47218e422032742c7530fc93a0e283804906993a063e387929cff03e400d80a88ea7207c3a94e7d8c521ae21afc45707020d7a73dc45707020d8a72dc04504fe0392107c20f04120bf2047c08f01551d1672d87449cf30cc41b04e73866239ca736ce6d0e8939de1ef8e758e521d2a397c72f0e891bce37286f2906b02ac00d80f88f4f20d43d34e738a620d820bbc13302ed39c606680f89cdf032407c47a58f4a39b641787c89cd7038406d80249cd3135c3384e67835a08921b2c33106c9397672e84b49ccb04cc29881769cc720bc3d247ef90221fba730c6e90e051e3e40f878e9cbf14c40ba47b3905e1eca394c7290f4d1d9641287648e5f1cbc3e484b49cbb38bc3e54e5b905e20823dbc7d30f6d396639387b49caf1e4c3e387568e271bac3894e558f1e207c3f24e538c7e0c0437b4e5180ea32ea727c53f027636aa3fdc7fb0c0139363bd881b104d392e0d682208ad3131435a44338866123a2b3c567098a15a2724c4d109ae177a723c4c5098e177a722c1e905fa04e4125826a905b149c35a47fb905a20bc3fd47ff8e521ffa721c135026e0bf2720c1ad03d938fe00580aa9c7b018405547398e521cdc060472b8e561ce23bcc8250ef138ee1998335091d38e6208842a9c6f10442244e3584de1f5a718ce310c0938ce12887d7835a0bf23b8c0d1021d179e281834e8bcb20743ac40b18bca133c2f340af815e004c058472d8e5a1dc238dc71b0fae130a41ac80110691db6400876c9c631ff4717c825104538b602c80aa9c531b9c7144e2b905e1d12714c5bf06221c2c713c1231c4b20dc3a6c7d30e99388e417882c9c4320b441a872f0e5220843d386f908ee0f8270fc3f10969) (ReplayFast.packedGroup 6 0xbcc0f55041893618f437b503f862a089281ec68f0e1140ee18586850e1140e628f8562a06f055c110472d8e5a1ea281ac727104d1ede3db88368f131e2441550338a0a053a818c8290f420ef2817c4d70b5940b621c85b6a05701140a6502981ce19ec15d502789f6053a812c14f029a131400481729d97026411781231d96408e39b874aa04300f40a8501f8a3a058280ecef30ce9406e065825aa00f401c17e501980c203ea7ccc0651f313e962138fa48f771ca43dd50178a0e0e2c40d4ecd80c63b3280ac77f0ec6073a7b5c4d11ed5404e0208150a003141c8004fff808a3ffa808c62b04b5403e022850504fe054a806c04306953e8e1bf8fa288b7116c1b2500b8a0e01241a84ea781163a9a804c1b705f9401e2ba81b6a00b032413c80e4a00709ec0a9500180920d3a796c37d10350e3627c838d1035179e02385e69037010c40d45178a2e3cb27ffc4fb1ffb09e40a94ff984ca3fe27fdc4f3067d0e0e29183829ff313c40a14f7389e63dca7fbc3a50aed3fd629185629fe7094415d4ff18dbe0e5c2b3438387060d827f7c53102e53fb60ea82fc9fd717f41b785489fd310fc2384fe7867e39542a44fe5873a00f476c405380a60a3c7bf47bd8f5e1ef27f1c50502a53f3e7e787e49fc3094418c82ba9cf3131473c4fdf807a01fa7eec4fb02a1395e27981411cae0d02719c17502e6054c71981509fb7141c0a94fd985e607b27ebc39901013f5628381509fa707840a84fd1807a05327e7c75302853f3601e80789e8310e407243d98a22062c0b043d387a611fc1ec40b38bca02cc79e801b1e8102ce28e80570bca02cc0b04f7589d23dd47764ecd843a3b327aacf551dd93f2e3f2878f07da3b5273ec52f1cf93f2632784e09cfb0ad473e4fc783be15c62b88fbc9f8b0c4c1924fc3836a138221dc43b06a13f0617e8fbf8aea3ef604481b69f7739542a24fb99c8e208a7dbc51f09ea181c2b04fb587663b527d9c1f304913ec618d82fc9f5f079430582489e6313942fb8f309f5b13fc2d64fab89ca17dc2a24fa980b63c2206ec0dd019d3e9e27386c70a953bb60188eec9f4b13bc1a04fa3886e0d3a7b6c5210daa159279bc03f00be01ea6d7c05d00f9369629086cd1ed9153e6d28daf1b4606146d4454d9e6e0d5a25cc54f097215327cfc7e30a89179e21d85e681270e9c0494f878e3e1d727b9c3b5067d3da636c843c9eab395479a4f519e6a13a401a87e50f1e0d0279ac4e90a913cae36085469e2f3cd479e4eed876a3b52775c4e70d8e153a6d2ceeb1b5606046d24eeb8312066c6d04ed384263b3629581729d8b14c41b14eb98a460d8a3c9c4fd0f2538863728e209d330c6c7624e7f8a223bb240fc4e5103d394e2888eea906b14447c3482f86063c5a412c0611cfd2076030883490370cbc7cf481380b201e2400c5f11ee51fe627a8ed28fc30cbc79547df8dba3d523eec0571ea10afe19482be8fb7015c7b447d382523a623e8c6e51d711f1e3748ecc8df71b9437d4145825205120a1c12902850cee193833a867b0c9c19e4343864e0d0a0b2c12b02c9057e095815e86af0ca41ab416182560582386c6e70e191c2637387088f171b9472946f78dca1bda37cc6e50df11c2e373870a8e9f1e2c3a747438f161d0a39dc78b0e751e163e987848f471f4c3e847898fa61e8a391c7890e451c7e3e3871e8f331f1c3cc47a190021e823b0c8010ec11cde40087368ef7206c3bd4783904a1e0a38ec8250e39021641280848f3f20943cf47ab905e1eaa3e2c7f91025105640e841489871f8426147c38fbe130a3e0c7dd09851efe3ed84c288f31f1423c47bd8f7e11e23ddc7c108f11eae3dd84788f0b1f0c23c47838f7a11e220ac7ab08290bbe3c282ee8f031e0c177471d8f020bba003c71d000d1c7e38f80068e471c8c0034fa180b63b9a79ec0571e790d8619883609dff1bb477f4ea786663a9a381c6e90e053b460ca8ed09d570cbc755435f80d20d7a74bc0671d2d39ee0348e7a9d1b018c74646318dda18c20dbc135036d1c4637587108e2b1bac38a47178dd61c5a0b9c13302e505c6099817087530ccc1d44155826205520a9c13102a5053e098814e82a304c40a8416f826605ba1a5c32f06950d4619783508aef1bbc2bb47018dd21c0237fc6e90dfd0d8e198836284b704dc12d4421866a10820a6c13102991c163748704869b0cbc1a64349865e0d2222fc52d08bd1cc60338730811b04d40464f5380c63d4a763c31b1d8d39960358e649d070cbc7414f9f87920d327cec2f705e60ae27c2c02509a605ca0b1c51102563e140b14f9b8bda1512776c1851dd93e662948e789f2f017403c4f4f89fe3d3a7cac05b00f138ce18c8e329f2701747a4475f8f121d7a40fc19b103d03fe21f80fe9f230a8417e4eeb830a04ac74d81fb1dd53e3e02c807a9f1b01e400580ac9ddb04ac0fd85f51dd93ba677485489f1700fc1c98ed89f13149c2b684e08f6b11e43da84489f0f06243628ef91f0b3ba42a54e3f9c7e01e273ec6cf1cf93e0e09982ad0a5e05c27a4c1331e911eb641287ac9f0314bc15686d086830c9c1a04f718dba3dc27bfc12b02c502362b8808c9cbf04cc72f4f2d82563cb27bec43708dd1ed63da881b0f7d397e1558e5e9ef713a428585f50a913d262978f489ef30d142364f7783be0bf27bace551e25)) (q (ReplayFast.packedGroup 6 0x6b48c090651df9466612a82fc91ff127447f51978992131435c51959d7e25b28c9c3ed166d464603a89c6a31f01e41cf518d84de3fb28c5c04306a146261e5840aa30f05646e0518580ba05ba8c1c5b90e3146060d68e3503d145fe0528b34a2fb0d141e7517b83d645e613782fca2ef26cc4ad91758936160c37c517381c6046a8b8c4a7014a046c13c81f0a2df1774270516d8d4e13828b5c3ed018545a604c907b87da41ea8a7c587229d459e04c80c0a2cb02940f651638bb63fda7e9c0411fa5458607981209c6316041fe8e312131457e07180a5023542662c09098a2bb04541e9515b822a0f528acc4e122a205a415c515784ea07ba8aac6390fb1454e2c18de0a2a31a5c35084e0a29f02640e7514d822a0a028a5c243029206b40f55149813243328a1c5d30bae1382860c4a721813b2e1868eca9d471b9c75151258946452287fc51121fd41fe17f907e9eeb0dbc7ba4feb8a1e3faa7aac3751ea943c633290f0a247140c8a14f9b8a163e6a879c4e7224913c62789122a1c714948794ee386023b8a3b3c2d30ecd3dce27c90e2805f00bc7b94e57806e395a20ac32d082940f6185903c9ff700dc7fd501f80ae407a0a7c505029d41ce24d90729f4b00d47d2445b8a52116a841c303210539f622c8e7c9f47011c7d147f98a4a1fe215fc055057d44c62809130a25b09dc896443b8a0610ea7eac0491fa93e2625487009d8b01ac7624ea1862e3ad47c487149c3f41c47508e1ea293442c2808153228f038408d50f184a2038c878514586221c228a1c349069f129c1a751418902046a758ceb1024144fe0919023018544f60778120a27712cc7508708a0ab197c37f4087844208940439054a273030439991379c56048a89ac5ab0e0544ce18e85d90e253d3634c8f4c851b0a340ff51318082079c0aa429d89fa43aa14dc29d05d20a6a2e7c56b0b9d44be73b811ea25b032c80843d9809e0f6221dc04708753e6e2728f9a9a8b14843698564992b32546a2819d031634fa6a2cd4f0306351264acc95192e061464e512b9a6e34fc0be8c96a25308cc1878204a24f14a42ef51258a1a1b042a5512384ce050a4bcc42704ce25e2774cee902c144861478162a23f0f1c2d6511d806e13cc0a0511b80c63bf277bc0191ded44660278e7ea22f13a419f51138d5e11821bec37d2225445672e86f8a2270f1c741510b8082442a888c0452135443e024909aa21b202c32648118c164432390c7211021443629582131e89442e28081e702a13d7636a8f5ca213185427a85b09feb185427a8ff4a20f149c2f151058c263fc284dc1e32135400e2829002a1df140c87751038c323fc2880c215015d43fe272818b0a9143f62a28e551dd93fbe0358feea1f740ec7128ec2a073183481c4ee381ae3b8a87cc56d1e8543de3278630a1eb193c38050ef871643ba734ce690b5d43ce36d8560a1e30b6c142427f808a09fa877c435069143b602b8e7e80a301441ab50eb8ada3bc2874c14703d1439e27f838b078e0d32870c5af21c21c02872c4cf0b69157e27a8613072e157a871c3910dbe1592870c4f70db2157a86fc3bb06f20cfa3f9c7f31d020cfa86ec4550575436e0bc8db2a1b303bc08f47c789421f1a0a7c27b029d435e2c7859b09c1435625487011cc2193c86945738dde15cc24750b5826a04cc10f427f84fe42d2218c43108d9434e2cc858d09c1434632b866909c1433e81d8ea10965433611b90cb80ea0312864c4d1098a19d2863c3f30246431673684b6a18712dc06087d58e761f52860c11b0bce0f4a1a7c5030bce0d3c85fc0a3023542f609181d39cda12ca0e6c1d305ce0732700ce0119e20db4704465d894619743804ee38936191c37d8ee31c7142ee7119070a1733a9c2475031893a40c484150b78952398285ac50502a942ce34d822789561c52111c22705e6088a3e8c4951cba1f42858c5d9215942be33d8714a15b0c7438b50878b9a08123b3c63f0606160c37a882710521dec3b39086a06f069481b50ab849a41aa854c50502a1429e2978170a14b125c3c550a3834e08bc417441f883e033a710c31107ea3882850c06302dd41d683a8826a13f0c44385509d8a7e08e46ef505f89563ad2710c5bf1c42417a84dc50102a11cb6102872d07c1426624e86f8a02b069c80a4e4f8472393a780c6e70d0a09347808708a12f059c17050959e361c32849c77f0ec6072a845d08b040942466d68de1211f14040a7508d8d3a1c52845c74d0edd42260ac81fe9c9b39341355087847204ec0e582ed04d542160a785050a021c12841c587093a1bea840c49d0fa141e63b2877920f141fe17681bb04d541f62ec8678a0f70e8c1de5079839e0bb413650778cbe1c0283ac7af085516462ce859109c141ce18086470ded1ede3db8448a0e30c4482f506f890a0f52836c0e7057940d624d86c9206a1bda825c30120961bda835c30901e61a1c092c125053241a63be8748a0cf14ac0b850658bb20c7411080630449418e711870aa0c305f46de505f8b7e1c2a82ec6830e11416e0f490598a02054a302c53f047a181282bc3a307c141560318024a05f077c17e825b099240ba829c5a11cc11fee3fd870a9ceb39d41f050518622389c384504f8746411a826c5cd0e15412e726826ca09320c4717878aa08f1c2c3d383e0a08b0a1c17b81eaa087) (ReplayFast.packedGroup 6 0x3b9c03c83671a1e009c01f8db909e605143ab8e81005e0e646dd527f8466056466141dd83ba0bf293dc233248149e61198075171d49ae0eb83249a03325c68080b71a99498e92e8b9103362e6292ecb8f1846067c6155259846a08cc4e24d4f992e47940cf8d4ea457271c8f9c0ed059e35244128d869047208c2b085210e31463616b8aeea2bf271c87d89ca83af0c8c0eb5141a31a0784853c279228135a6251915e83af091c0eb81331ad2094485391f3057614bc0b9801900c601749154c9d992632640ca8c9ca457094468f922b0ac249560a484f7050548ae12891f504a249528f9c1d71ad2429c12880671d1e05cc269926324a2453417e81d524563bea8a6cc4518e6067c5d150a784a2055c123822b12da2714186924913961bac8ca874b0eda49726b4c1d7048e05c483390a7230a42842928d1f0e2649c268fcca11ad2067c6b041d79a3e09440eb91f3056e48c415c867b24d61bac35382fd229a07548e491730cde13dc9369258a4d74144932cb7b00ea49928f9c25105720adc34b86a30d4209448f9923123ea3bdc07d926b004645420ebcd1f04a20ae433d824712da271492489cb0dd61abc4dd81d722e649e268fcd1f24fe49ec577807505ae3e366b08f8d19bd4a162b088230a421c4a940c5210d6949fe68f898b138e03b41678d91104a358268fc2470456347c93f90b301fa4a0457280af250703bc69a5281859603b46c8527f8456091c68f927da4e649ee03a82cb01da364491e8cdea4e749cc5204d1f92da262c93880ed060e42cc08e80fd13761d2c39b80af1a5234b41488d1f01c649e68f489b29a3f34b43b48d1f134e04248b552778622364409082910e9a20dc8a25275862240f40798f1aa4e72bb45799249861a4922938c96d138a262c4e58307249149be6f9926da4ce06240c38cfaa4d7390c03a8ba2a4d309d417e523180b648c403c52679b8a332c0c98da6a4cb0b5c66f52639f2e48c60a39230a4ab47cc8a85251828e037c1404f8d80b23e32733c2510d3a0ae214dd251063e495492882d905be2de41918af113920b0c076830924c608f45ba8e6716fa491c761868502ae0a6a931d25124aa06b419189c900ea496c92882d915e20c2407692550646272403a924716fa0474733874b16ea498639b91caa4b7335402e90e9a1d201e292ad25105b20c8c92a51ef824617048f7874aa4a34944189832524a20c4c1288241048e29c45ba830d24922df492d869d0cf20aec15c925f80ce3b4a92dcb79048229c4186824716ea4924904822b24a20c4c1288ebf0e961db492d815724bb07fc0d282fca4b7272412882b705ae49666b082fd00c23b3a928d25124aa495e18a8324a48f392c2dc9246a4ab27245389065046637048508d56a4a32bc41848241048e29c45ba924916fa0c5c832925124a7419c8538712a4a302bc6a3524f844a087c295924d80ba05d2874cee721d1492e8a585d30bae46d48a14df78a7e0b5c6f98df70a3e17828dac6ed236949262e092478246389484f5223863a488a922ca5102b22b4a921c9c514da2bb403a815919aa46146e0524180ea335291fc769014a09e40f4523d9e463e528a5c59d229548ee3a5876d03fd40a68148110a47303b414c5173894645ca7cfc71b1f3d48de03a8077133148d61f780c2a46707fc1768296a46300ec140522f81da2bc2916cec115e148ae12980c9050141968328af0a4531abc38c52278cbe3e22845c5c1211545368a682fca44b168482a52238bba176c8da52218b0a2ce290fc0950132046c2538b38a43b168c0f8521b8e26486625586b8a42f0fd41f6917ea42b0a0417e8139034a0722909c79f20f548461fe9138a41f38ec757520d94b2056456e520b87ea0302904c6eb0dd22df2903c59f0e0541964e4815914e1399e12185d920ca399a8f8d1f113ed481678d9144a40745148148120a40304dc8dc51ff848606b418e85d9226646942978e4aa3fb271484c89a6a3f7039c15d506f88f641ba8fcc2f1050147de1f380c2a3eb1bbc0d882fca3e705243318282a3e340ec50e51ef8eda081a3b4c0a5235d1ce639c874a8e571cac3b451ed812a46ba14fc1ff05da0a7a8f5c5350bfd47a62088eb2a06b18f481a4789a1021e248d350bf81be42fa8f3c2cb02b247966a490a11b6d478e78291e180123c0a8a6c1db229942e62ce814903dd046608c80a52171477e0338172a3bb19bc14251db81b2037c01251d9893638e2752c31b04a2157475286790d3a46dc76385d10baa0ae415d8ef71de2008c07d51d788f6046a8eac34507a5474e3198f06a3a30cc48c751a7893a161c8b45175a132280c8ba91a6a39f18cc33286f709362d2a8e6c2f71f85472e1fa80c2a3930bdc14151c781de2b928e1c6330cca470a8e2c2550c61470e37a86f70b06126c50547218e423e928e0c283050a01140a851bf9116223427051bd8b06280a752c2550ca63a928ddc3d707160f528dcc253004946de33186e0a36b1f5c721825509c146ce75f830d211546c624d8e2f0df546be253811aa35b442c14351ab8bb2188a8d4c741022145b6356916ca34f2c8c8408a0aa34b08848ce8224874f0e941d381b69f87390c7e182fca34701047ee51a1940601d48b5519f815e355a8cec06302e9466e03a80c2853741a414d51878466461a733c31d1ccd419637580af063a))) (q (q (ReplayFast.packedGroup 6 0x45cc528807514b2129c24d811b06421bec06882771042209c71587410f5e38e453191b114de0b5c08951b1915a22ac32990b321ae29cc34f83111d8604848fd8a40978729c41a784fd0af200bc4ef8303115a22ac1c7822b0c1625b403a8bc314de4b0416b91b10b1e4b4438992cd22da0c2452052d1a14e09446228d17253b15c417e51b1805e277c538863314a23c5417592cc978700bc4ef83030c66199452c849b0df620a439b80bc871f18cc1928313258229043328ec314b246c43a3434f805e277c96492d1012a02648b98a51094e046c13b8a590936277c04c8a51012a0c0c31980af069e071c37d88211c563b0c86c81231482298c1888ec714e50d3e253811b04fe2f0c94e82fd12da0e9c03a83d707aa324c1c7834ea5a34b24968896d00ea4b3405e83090e6629047158ec721b2298a968ca7312da0c4496492cf80ea4b3609192cba04602f2964c02f24954b1e8d0895aa58b0b5c03a8112a587069c0e452c1862e0c4c85352bf859601d408552bd8d3a0aea843c30f210d4aee5bd8b73061e170410252b980ea25b295bc49f079d100620080c4a56b0b5c0884f158606420c78a914ea567054414052b1860e0c3c57952af8b8646ca956c30d226d4aae0ab81fea55328849248a1aa54f08d41178a1aa54b42840918157247547c618b83249c4b28840918e2523e10a363a3874b0e3a1db414652a3832a36f2950c4fd09ee186a94fccc519720654664529d864234da94dc0b71931492e925822f0466256a925c96d046e277a906c5a1216d418690689b28e43189c3904daba49636ac8308cd2a53309e408d524ba496062c0cb8da0a09f17341f6904ea52f0c2489f52958fde1f9a949c16b04514a469408df2a51f016402e821ea50f05d410f523f83ce046a821c5a1059b410c192402fa47e0b347bb802ea4ff01d493f4f778dd212a47c48f77216d49f629f8dde9eef09f41398f77023549de66a8dc102fa36b292dc26f03b9492e65d817f198548fe18f82cd859a075e18a81d6a463134c26c85dea447488c4e54d4f859e262a3c9d1350dd21e4a166c2cd062e353c19242cd859a272c4b6802f2462091c92489c4a46325b4192831313163e2485b865f0b424964915518d85964632166c2cd1a9f091c01786e9226a0c843c9c4a91f1242dc2ca81e50f2609dc08d42cd864a0c4c0178f89216e197c2d09273059a20940ac82cb1a9e36da166ca73059a2902902c5250ac142861888251057249ac33d80e72409353e017815702e2419c85091850a4a48c44128d4ea463168430e42cd904a48c41668dd4a46320941848b7314de485e0ac91ee904b08cc11e8a6c805f00bc18a88248de7126c3795181833206740c18dc2904b00bc18b8824a1731a0c8284825805e0c7c41250a794e6290487d8a6e904b00bc189882502ae429c0b890a102de46142928067062643a452090b9131543a60768d34a17308cc6a74825a302429c0178313060a0bc44128a41131608cc091874b0e6e49444c5830505e601d489f80bd012a07b485c91730b460d4456983b5199e352c02c90e8a36b107434a8653238920960178313104a00bc17882cb00ea03b46c8923119bd20964e5905101da46d44128d47052235828dad2771b094606017831324fa49c2853c321005d3e0e1658dd49e370c4478d909e828f0e6c040402f805e06b412081471f0648fc8da852b02d63adc77e81e9214e46028dac2d905be04cc12081ad1d2e05d48d2801900ba492c205928f236a05240f581e91f6e485c9438db324b6063c6ee528f8dde4a2a92dd25b251b33ec0c88cc0a51715b48bd52899c56047293dcaef0d062b92911ce29138946d68da8ef08ba738a45764147805e09040d68e4b043e3e0c16f82d9028e452c2eb85d324f63bdc055801d003e492a0a3c147005d33ae1b58cea828f06b491f821f244601640308147250f102c4c589c501da0fd46cb5223835a087c72590e92446051c923c45d1395488e0d686eb01563bf400f81e90292488a71ac311248d051e03a8147174638d293dc4dd09be492a93cc075199633540c28cfaa4d7094415b4f83805e075e1208324805f075c935802f05be0b648c28f8320ce05bc0339279148229bc87d871314e549e693c871313962bcc1198cab80ea03b46555279a4f6117277dc0ed1a5511764e390fb131500be93581d705be0b64017845d00ea3bec52082332483335402c8d56a35304746b8d1a90e911176161896d138e262c18380ed1d821d2c3a4874d0e521d0441b903b1396044403780af0ee21da44d383ed074644bc1f083530b7201b438b871308ba03f214dc67b044d051e6658cc102f233520a2c10317e100fe66a8d7102063632017d26b05b20b7c0eb829b005e051401f807524822904119928724f2051c64b52879dce07a47678d56a483075c935803f1df701d41618db981da0444687c73d193f38ac76141479d9e0bf201fc2df05b200bc4b689c713160c1c0768ec10e9a20dc81d89cb0dd60bf47678d3505b203f4255803e828b051c13d8079028a49041198a6f00ea2e8c17e8ecf03b645cc52c863d193d051613c814710ca25b44e3898b060e3b043a688372076272c37582fd03b63bec08d847d08f6033c01fcf570e2900be0dc825d026e0bdc129826f03d2026c0508025115a236c43280750466056493f8da10102) (ReplayFast.packedGroup 6 0x2f403a922b13152f0e18684fd14422874091874b0e921db43a08bc30626407419281a50456421a5e1c9f701da0b3c1c781108fc302447c4865f005e277c5398a6f0fc20c94124822b0622481c5288099259e25b23f0c313148203b476182cf0e921d0495c8110818338ac86c4091812200bc0608317069f092419242ef834e056e186815a818300bc04880c082b7422c09140c1a49609241928313018225b47c18a40818349c48f392728123030405791f10456056c1a7802f0122182c6448eb50496094425580fd1a2225b452080ed059634b20e0c74d05dd0246060831723e208ac375815b069e00bc0e081a7061a4ab43b18091139248b403a8251236644fc14191c10b720f9c27d861a81230c340d380af005e1b94181914f0122092c08bc2ef0e9a048a048c283050a470417e8fd5022a045c26384fb036e004c0488f5f07ae347c4d341c1815e08ac0178a7112da1b9418180750fc2092c1288a4106123b0c16592cd0e8e35740e0871c8fc325b4141828523820bf40228fd5022a045c26384fb036e2f0c04883d714a103061a7815b01824b240178c8904960bc412887e11a23069c1868123245a1d1c37283030e391f865388a7312da290418180750fc203b4646c2cb1ae13226141850123812f0e04c85871a3a345464681891f2e3442379c30320810306379830d02b6069c1a7802f2496048c3a3874b0e921cdc3b6877d040a16e45e182510506470427d861b07ce0304061809924652f0e3b281a7005e48b43728303229e1c74894824b05060a147ea811507a60f9c202923701851bce1a7815b005e492c5388a73060600bc4b680750de61f843a3874b0e921d9439b874117860944141828502723f5408a8c8914a247dc1e94c898132161c0e64bc3948203b4591c2cb02211f861888ec3024244f452080e714c6094415d8f070cf61a8c52c8a6f05ae40d2379c2f106260a1452080d101da3b0c165858f8e92042e3a0810a87ef20dc386415b869e00bc4ef815b0dd60c5c8f8822b17863afc04a874b0e9246843b6877d07ed056e017834f13be0c34091874b0e921db43be815b25920fde186895b232a27dc128831305060a14888832482b700bc1a7924b005e277c1868a2102461d3441b87490efa1d2c3b68bc312b6025403a9195227e27dc1f38251050647047ea84e309f60f4c30d8a030b720edc1da83f7040e1c346f58e0702b620d21a7c633069e3224379831723e208ac30586171d6a1c4c23d8485095641840d386290dd6390c27e85790c660c34956873310423c5404a809922e619bc59186990b1e1f841e84f159e2a02f4860c075139141860178a1f1786284c1868123012a1d1c8b9811b0f5a282c06891d896472c8c59c849b06061bea379c633069e32242bc86f3218202548b98099034e08bc18684fd20c209441898ebf0e961d243b68e5903fe055c15c926b0cf618a4073866f0d461a8490a84a70b1e48ee08d8ef71e1148565918e37165941860d3822f061a048c91687470e960c0c717876d0df607fc24d9060a183069c117830d24763c5618181cf226e1d8a379c34f061a32242bc802f0c66287c09187471c5e3c5404a91730de53c561a7802f17860d3c186802f02461d1c7178a1f191215e4319822b064a0c4c71286650de71bcc5054c8999120d3c01780951e2a1bac18b91f10456468404c81a722e64ab43999215094e430408d840504ee0e9c1ea5215861a269c03a91b3227e16e41f387130c364a8431486cd0cdd4686017895b061a3afc03a874b0e9244fc39b876d0efa0f9c8d09195094e27dc1ea8251074f0e9c17e4f1599123c5404c834f034e4b24186809522e64854952825106263afc3a5876d03fe055c15c926b0c5219bc26284590d654a960d3830d0246491c3a587490eda1df48ca908715e54856186921504a20c4c75f874b0e6e1db40ff820502ae16e415c86cd0c360f9c061923380ea48dc20289a6a42b048c3a587490e6e1db43be82050b7244a4860855d080a186a894c9a7232a2b4a860d23723ee430278ad2c9069e0c34644809522e618cc0178a1f1442282c091849b0e8e1d2c717876d1e2a389418986f721420b9c9554f15805e048c3a4877d0e961db439b87471c5e02548b98a0b093618cc78a895b00ea030c1f38321232a27dc128921503fe44a40ab85b905721b3430d521587ce02540d282e705fa1bec240848d076e0f54501519581da056416592329e2b0c9418989f723ce256a644c34f005e322411592a5062e2f0c0d386eb0c660c3495687330ec602f4060807507ce27248ca86e506063c543a391b3134e1c742dc84a704963ad490a848522b54a969608c8904560d3c0178bc3034e0c348fd8313254a4b4605e92ad0e654a9603a92a5139547ee18691faa5833224115802f25820d3a959d2b31d7d4b061868bc3034e3afc3a587370eda02f40608205246e0f9c2dc855d0c3548ee18692cf139148b6916906524754ace03a92ca99130d3c8f8832505e20c4c644802f061a389411791fba26e1ccc05e8075248d46c659d8ad321f62cda644c633005e198c9648bc323623af404092371912045405192b2a363069c8f28f1515e241948d889c8a3cb2b4c8f389a6a3630b2c8f24bc3861a048c3a58737017a0e3e03a895a869f18cc0178a7113be0c0c1a78579071e2f0c04a809912da)) (q (ReplayFast.packedGroup 6 0x47cc18189231d6601d42c1822b19fa2492759d1d9104245da67ec02f07ba0944417808906321b447598c8918f233f41078f9524d53ace368822b005e3c549308828924b0c0c8ba8821105234448ec8737167601d475949238112094418c8f3f005e2494491918723d62dda8f9c08904a20c6479f802f111a222c1c78a2123d7194c85091c1029646c61078f971745399e375820f1ccd453e2c38b349d670ff404c80c4889311d42244093836602740494e21812a3aca1eec6d1045602241228e210da20c8c1ee914f012246446a780ed1b2220746b0514f8da208ac1918089048a0f748d7802f229e160c7ad8d4f19be37d42d9882f00f201646b051afa30e468457643dd81121b44122822b07ba388657890c123262dd21eec0890da2091418a8323045638848c3809107ba01d491143dd805e0e3c2c183030dca42cc03a80ed13760fd48888ec3012a1d1c3a587490e9e45cc71787ff1cb226cc24d84110df6112422384790c6619ec1ee91eb0dc1461e03a89c49c4302243688245062a08ac8a78303235e2bb42c18e2123962bcc39990b31c56461a8d7c22b011209148c991a1938a0c240768ec30e924a5c8f9874107da025495f8ec11669453e017914ea2a713d4942428989f613dc144514f93ee464c50d46d1a14e0b6436848db8b66454c59a46d1a14e236c18f86d1229e01d44c580ed1b1a20746ab514f8da20b7c0178f5b229e3354040923d1b1a03b44fb898b15da42748ccc3f5073637728c9c3f5252d453e36880892266176466a8f931c5b088411181b31c5942fe81190d89eb72bbc4e3830901da3b0c3a491f3252e1d0404a9193257e3b062538eb381a2046a46dd0a7063e1b4416188db15e243045be83111d8603b43a487411d8247ca46dd0a705be491c03a802f214e0b7c8a79247063e1b4475988db1eb6160c84e90bf1bc13d6e57690fb16ed236e85382df063e1b44017914f1d66236c6f1863d1eb645cc8d04f5b99aa490477348db8112429c16f831f0da200bc8a7830311b6491c319827b04fa46bc61a8dad1a2633547218ee700b201741118dc10b72175c0bf91b12332377c33686591eb547ce05e902302393ace9238aef1d8603b43a587490e6e1d0495f80d1235e02f2368c2df05860224017906123e647ec89985d91d6a19ec241847b09561b44901802f071e08dc4c589bb01da3b0c91b87470e923acc3cf87410822469c3b889b3134e0d1421e5203a40608dc6dc898aa40736e44fb46d184fa09cc368811b1e7e13142908ead0c460f2c2da51fba48e08dc8a751f788c602028f9ca1f046e27228f3c3ef161d42b627e85ae8297037c0a58288a05342b438984ab0a5e1ae280ec02f143a40748144d1d938e26cc8ec8d1ca3cb04d40998220a3b334444e5502984a200bc5108a1d1a221cf440a895b071e0b5c81486c8a39f12ac38c4d4fa31a353a8e1d17301c63892834d069052d46c65798e27a13e0c447135199993e208437b849b23322d3288dc2252236088285ac0ab216924a614087e102a1236e494893521f6236a8d7c0950132046c25391b0a3432b748ccd0fb16a1461e86c8ae4a2cf016477e514f93ee288487d8a1ca25314042d746638d1e1c32329c2510cc6194c8ac4f3f8dde3cfa3fdc5bf07ea1fea888c3f50e723b0a85fc4f50ac2133c2d750a7a4ae0222846c6ed2331422e5108e291435421e77e9034a0c341844ad823b1389418611b823d143540d6112821f0a5605d2406c49f1019407631e8a0a812301d44c5408981121ba4048802f063e12a485b8f8904fa09cc94e811a9d8300bc50f901d243d2f0e31a871a905f129c85f44d79ebe3b9c08d4089812200bc16c831f0646492c4179253178640d40d38089061a48b2044c1a7005e024492582d905860c0c044898b00ea4ab4399873d0ec602f48a7809515a60816253901d0235022618186e5034e024418f82d924a61bac017924b05be0b0c1839061255a3b04076873d0ec61d1c3a58771229e1c743b689a70496081425382fd0b72046c04481b71d6a1c4c26b84cf243141861919186a06b0c8c16c90349787492c4b68075148203b40578c97247a34aa417c02f0122492c19182d905be491c5e190a7034e0c3403a922d23f620bc66a9241012a46c47af91ae97872f0c4ef503593ee461c4ad45698c5215a4337501d81a2044a809c41101de3ac27c1c7490e82043a78ad1c3239d38963f090130501381e41086f89bd73b0c5204d118622344268ec821208134467158e2324052f0e1868e2492030c6c84647e1850214141424299861e17341f683a30e5902460178299062e0c9404882488ae316e475a434f834e4aba048c299062e0c9411580910dd2390c7c490b709fa1f1c903858d0c163ad438984ab0cf600bc1a78ebf061a1d2c3a487370eda1df49638571120245b4894457187da459a1a7ca5923d2298a14cc02f0fc20a6495380911f12197c95481a7069e0c3418981230e961db495d9273064247ca14cc7e101223e2432b865f095242dc3e386e9005e481c2c68bc31a220c9430a8bc3061a13f42bc8299203a15c404681b70236004c13f8f5f1a2a269c04c8d069a2b01d464e4299834e08bc09187470e961d243b287370eda1df48948099039e02f417280751396271c4c5868501da0b3c14c4d1186260c34091874b0e6e0c8411791e50132) (ReplayFast.packedGroup 6 0x640118cfd8d4603ea177d06104924a948db8cfd1f1242dc32e86330af20bbc4ad89df242e27da177d203236e1b9c17f82ef0276424c0d38dea85df0bbc4b64c8b938a286c09d831305ba0c94124918705a2322c04a8099166a129c08d902b197a3d7c0b3805b1af9322e6868673029a00f46454d0d997a343401c8f971f4235f66be8f6301de2d7a2ffc5b90bfd4a9618991eaa543079408d529d808a07a2948c0a50ed207a4068813904d149ee14a8120a443453c9108a1ea4e71a5434f859083eb07d414b462d8a5a18b2938cec30d0a49ae3a4877d24714996184831115e549660d382ff0e39494e180924b8c7e1bd2923c5a322c948e612682c7247149062e691e88df70c0437d523ba36e048a91bc4d108a537ae52089df14b237ac17f80d7058e48ce3a3877904d948b606b82c704d9480e176824d24062902210c4211c4312b424747fd85fe16fc1fa87fb0c020bac17487fd0eca1de40e78e2104d937e66fa8e691bf146f68a78b39143e16145ba514fa29e16048de514fa29e286a915c77d052d42d600e80172169209e24f83d7104e0f52914c5010b59391600e8017015102b600d80150159209e1a2840c8ef70c0472281ed0ef615e44138ed68787127c24783c308792d3e3218b4ea4370344134521984b20ae268dc24d04d5344e6478cd51a2602dc6ee4c8f9a3602e405d8c8e9a37346c05a8cf8a42b040c6cb521389ba008c12d504b8c8e126c06b904aa4132b4c576909915e135462e080af01623542901c23502b547ee73191e8a3e74a542c551eb85ba0c928f4c3a307da0f828f3c5cd0b7e29b2419c0f110653e1e1948f86a3c303bc08751d9894a16948eac65b0e093f2618d92288c83129438187010b2616947e446378c6e190426151d18a4613828e0c00901591e063bd8780a36f4ac4520830b14e546c613081c89f0f015c7c3901ea35f16e42bc861c8833106c20c825aa3430bb412f81c8a31b01dc086483386161a3c419903c9cd313f4734501d827640728bbc1ad1c8245d60f5916f8082458627d8152a2bf09643288efea22308247ce50a79a2619cc6d642079c56353a101c20705d6080a6afcb77015e02c42e68d5ea14313ec0f850658e8a1e2a824c40523a940ee0c98d3aa03b33347e88da8a0270b4416b8ab68cc3198432880de9fc70c248b04fdb90421e2a7c0d04920753dbe4be82c71315345e68b86731b613d6e0248fda824b03cc0924f23848a495a78ac2cb05a22a12759c4f70ce13a86006801500f137ee33084e099fb29c45be830f08ba29c48328b7d23de2dd2655c1ed03d6174e0208fe288bb4964412896c87bb0f7493d8af287bb0f745bd868716c90f76342868f16c1083622e847081bf176c8b7408989d6050a017c3dd0dd2022401783151956037c19182d905be418472184a9216e3e24334827d04e6046c79f82fd012a16c441783cb079a083494291af0ba6335488880908ba70204773805919fa01742ee8222841b0f747c4802f011209ec830820d19aa02446ab915f042e49da106c02f20c248f42e980ed1b19037e044831507ba1ba401780df064a08341288ec71d663cfc107870124d60ae449186570cd21ab491d420d81120c541ee80df0f8e1ba47218cab005e12a491390b71f12195c33492851d4216c4417820d05ee09dc08d83cb079a11cc22e8cfd0bba40a41144cfd8cd2195c8688ef723a1117677e806500b20e7a106c3dd1f1219a485b802f01120c543748e430cae489c75085b1105e0c9417e8929041a3ad42558e9281bf117412883dd005e022425483150dd2248c08d80df01b2429c1078cfd214224d267ec31504a233f4935865f0dd20bf40d98e43004a03dc7494cfd99121c12491c1151c4911761ee845d1f111b461fa83ed166911766fd825501120c541ee8325045632ac32f85d319fa248c22e86d08027004c00480a69bf70f740178f1519121bfa2e9c5d315e51176791868508ba37ec29f92909e47272c03a91929a1f343c0894f1581120c541ee83250cbe248c37482fd04163582750c31509b2133c2ed921b1d413ace18a847b1ede3ad2733c311024136e633584a10e09353e18881229957022418a83dd0dd200bc1229207064a32ac2ec91331d6a12a47c484ab04fa09cc7c0811b05fa088c0d991e1015532ae0448315048a0c9416f82d907ba1ba472182c3240e1f1c044802f095242dc7c485790b32163432b827d04e6046c17e8095020206cc053801100123c8c86891431a9e36e45798cab139536e601783dd240e12a47c4827d023604040448efd19fa088c2978cd501221a146aa4d4f9a9e08dc4c589b3134e3b0c24c92130e8d353e4fb838f1b7134761fa91e699fb46447ad49239a9e46344e346d1a30e46821eec92301120f7418c82510da200bc16c91c3169e33f49048b7d041e3b1c15c8b630cf647a267ec25106323cfc4e48d1d19fa2de268ec311125e24ac18c82510ca6470414184fb236e19ec351901316c524960c48cca924702241ee82510da200bc16c82452386248c4928ec708d9249601782512386022418c901d0606347473380890632094401791c3203a0c0c68e80750456249441791b101120c6493590a11f2a4992733c31904a22dcc5bb8cfd85ae4284622820e92470f7416c8089063209443688e6707ba0b64044831904a200bc36891c3048a)))) (q (q (q (ReplayFast.packedGroup 6 0x7bc05281150da2102c69281051a5d1ff60488901090a1a7478c8679062e0c9412480af1d8e1ff405287691a063a1c15e82b91e1203347d480091932039405b8d5908d21032743ced3102200544138e8707ad3dbe0579187138a2ad45af82d101de1ff46968c991f521da278acf151edd3e76809897d05aa271a6b8c0ef1ae12cd68f48b349f1b19ec18b86eb1d5217fc17e821b035a3ad44fb89eb095609340928a129ddf1ddc5768e31156939c607691c69c7f102c6a64e358952483a718c30924d52d3e282867091b7236c5a78ab891b718fc46d4b759c8a2dd42704df9863a1bac7c4865b0c9e390c17e921301bd37de25492a1216d376e00d8257200d16ce2d9922108161b446ed4df580b238fa6bdc00b2381333e6678e410a02054c68bc00b001202aa667c0411dfa32760a980150992096a5bbc4ab0e2d2dd677b801f01512d2e64e819f20752a8669c8d5b032e3272536cd411a7205fc6ad49358ab613e420683ce904b3aa412d45a78b4e200e32d86fe8ffb102c3688d588ef70c5c94284f709ea1bfa3bbcec315d91cee2c98eae8bff18bc12d4125861204921c7c21705810bbe27e8676812302445bb82ef071e44d459d83fd216e15e47c484a90dd2272c11e8931126a01d43bb81ad04820c5417e8d51012a028406287330e76200c64f8af323d6095c5bd80870a7e17fa3bbc9cb00ea0ff411e8a730ecf0c3489f438f81222df41778b77139608f40178abb00ea0b441c781ad04820c5461a8cd505fa092c8258b5102b60e6e9478078871f00bc55d89cb05a201d4180823d14e60c341c783131f1a0b745bd853f0c7e38c459d80a5064630d46ab8cd51dde1dea1c7c02f15760b445798123049a03b40ac906885df02445bb82ef216e15e40178deb1576272c510813b047a0b446d683231be90bbe01780911576272c510813b16ee08f416882ef2126345a177c02f01222aec4e582d100ea2ddc5108b7d0ece2dec09d823d012a026459d84a7023640ac17782dd06462bcc65d80ed00763e546bd42ef997a00ec03c80591a710b9e6f58dac812300bc048838e83b3102c550415b894602848a3409185de1ddc374802f0122056c0d6831504820bf4536832482b7024417787770ffa42dc2ca9135005e117441282e7202601d429f815b064633546ef91990101056e29f80751bee337c6f985c101020e6c52883fd1be1024617787771f1212a4374802f012206b418a824105fa4a946a8815b2021024617787770cba1ff485b84a90dd200bc04881d903ca0c8c19082fd0236032c072803b104a01d41688cde95431b446f847778ffa0bbc55081ad062a09041928777169608f44e389c90c7e0c04103882123fa1bd42bc9164969700bc17081ad186a0bf41508e348eef0c54120832505864a943bb823d00ea2d2a5b9c0671ce11dde0d689c913160c04103824d0eee208494891fc96970b0c66a923d1b1a48bc0d68c3505fa092c18082070eee208494880ed24112a8605891e7015e35aa412d24912d91ff63fe86e9138a0bbc0178ccf154220940d6831505fa0c945a58a6d9c6a0a8417047fd96ea0c0417787fd16e618fc5368241040e20843c586f5093a15e48bf8e4094db29b46afc30f02461d3441b904c8ffb271416882ef0ffa0c5412092a515da09341858ec31c6a03b43a4815724551ff622e87fd254a490a6a8c11b201e07a2331c30b0cc50b9e1779135166e0ff411e8a6f061e464489f415b802a421a048d2a5240646dc22e8f890c6619746a88091257248ec0ad91ef0e8e0b9c0ac8779245a26ca6a8c45d05de42dc7c484a9226a1ba4952802f1abe3c546fc86db063e1174177802f1aa2046c0ef81e705fa404400a816f1dce36aa6a8c02f1e2a03446a88d0f1481354622e8d509bf3333404091851b6e49141fe83991b9d357e4b68d5f134d378639980c29abf0ff4187913e9a970c3c0914ccf95423e2425482ef226a0bbc8c38311166a048c89f874b0e6e02f404a83b50236403c21d81e9199e3bbc6a54b4b8cba4a945a58aed138a0b148c380d71a1d2a8617789c5048229b419182d11abd1ff6177824114da0c3c091874b04561d243be876d138a0b448ca8aed05ba357a177c2ef0ff9236e31e8aa08ffb00bc1c7ce2915690bbe177908b20c200bc46d8deb071e0b0c3fe813b1a1b0c8c6d647fd91b642dc2bc8f890c6612a483087fd13890e3e01788db1bd6488c09d838e91b7418401788db143604ec84980950132429c59a8b370ece2ce250dc9c5138e272431f85830646378c7348de091b700bc3fd813b2026345a3fdc9c5138e272431f858305aa37e21c7d0131b610bbe830802f2446236c85b8deb0af20bbc1c7813b143627dc18587fa871f42441918f151b610bbe46d8f890c9e196c0178deb0cba1ba4378922306260b7464592a505de343412b8f9d14160e3c06b82d11aea337c01d80e49f3b04ec1688db091b7488c7ce908b20c200bc09d90332126025404c90a70646236c59c50a7894e046c191902b1b59424e19190a6a06704ec0178f151a2f345c6d88df5012a40ac90f811b094e453a7ced08b05ba488c017813b1f3a0b4468b8db12056487a7ced22302760b740178c8b0b060b446facdf5211e36c27afce2b227937ae819908f0dfd35f67af803b002a03922c7c58f024134367218f3f05fa083c8ac8f9d1e16) (ReplayFast.packedGroup 6 0xc4482e4ebba0e6191c83a4ccfa4b612046674ea585b63a92743c1b522c5393e187904c89e300cc2784dfb89ee438a22dc06908b502ce03080b2810f47940434df985fe41e26f7c30b1e0136f624b91149b77476c9008286999b3334259436388ae0d8a6d1cc9f0f9135c618186f69ac704cc7c24d5d99a205f46dd4d5b886e4ada6a0c435050934960338f08990f02ec05c8c8686c701a41b14811902212d268ec53109c133761888ea2926b0f3449a4cd3892a124c4d14ccf84f248fa666d0630f91112604c8448998f006c00680a6998b05e40c78cc6998704c46614347873e0cbc1a384e0966b36ac8bc8c2b171e106e0c58c0c8333066492e40dd8836037250dc255143506669318199033a30ea3b5cb350ed5330e09a81ea922b125c2498914995b14042da47c58f8a1a42645c4f709f60a0a5a5d0d10e092cd68c08b35030a066c6624b35a30233240c08cda9653480414282830262476a583c4a7079d2ad6397811e84a703043e440dd84a60372550c501204129b626290e49437196477f434989fe0d2249ac4ff231520c618d86a72431209e02f8fde902339b409047fd83a604823fdc6eb04a23ec23bbd26f24da1ddc0bf8197253d1dde65e818b1b451dc628585488ed71dac6db8dbd033e330a3b5c76b19a60624666476b8316061c6e8473b892e12545a1470d87fe2c1a368ce4323720bf235dc4d1098a19ba356c4b51cda048a330c185203d194618690bc8b83125c24a8493165116ce32c843c8ab70a1431487e123b911763d184b68893161c181903085670c3494442a58ca237ea106c4490f1508067ea908f0ce60f4a0ecc13b047236b20b1c4a11d761c02092c0ef1f0644f2066c5c1049a0c2c373823124b2069c41887470ed61c3493d82008123093492c405b805e024418b805b019a0b0c0b182e1216603f473881d9041a049411e8d2b00b603340b18091062e0b8485981d903720b0c37580af1d5206b47c682fd0e26333c6fc81e903d6029481741259ce20c5c4dd897d13163b0c126874b0e92049439487410cf61c4c2dc91e9134e1dc43b4420d80b603340b18091062e0b8485981d91ce20b0c57687771dde461c184874b0cf6163c394871301a216e43b48b3483b339c407e90611b19058e19180cd80b6024418b8325019a3c546b040cd8dd602bc880820b1d521aec389405b81220c5c375805b019a058c0ec820d035a086e17e82a1043d08360b181d920c2355a0ecc091062e058c763805b05860b742ad80cd0dd6390c106915303b206b417e82a104b208842dc85db0bba086c152823d24f90a9643289bb09c243642d4874b134e1ca48f4421b938e08f415941d981220c5c02d82dd041a454c0b18ec70586156c06686eb1c86418484782a50bb6177410d82fd04b20acc0ec8f8909fa037c8df88651c9e231a0ecd06124fa0762159d19116c242fc8e542a5841a423c8308091062e016c16e915302c603343758e431d2a3ad435682ad054a11ec1108f3f036602ac00c80591d5e36ac0ec420d8122058c763805b05ba033415981ad22ee39040f591650142054c283840b04190ace85b8091062e058c763805b05860b742ad80cd0dd641842d9845d043a086c17e82a505661c5222ec16320c242dc0488ec700b60b0c16e855b0b663a5475a82ad056719840048059029a49dc0ecd06112fa286c4ad41638646016a066c05b08ba0c8c8cf405b81223b1c18b86eb064a033412081631f3a156c02d8e951e32444438a85db0bba440410982fd090a0af490c825701f6002477b814d03b23edc27e8f8914da1fea0eccf9d216e1b440ec88271569016e0b1805b01220c5c19291010ff907665bc8a1d0b06357202dc0910d4e1ab4763831702c63e742ad8325019a090475a847b1022016c39d81d880b7024418b8163064a03341208ec71f3a156c35686a71d6a20448a9908f08f61bac1598e4304520bdc0da8f0b154203ec00c805b12692a860488f9d0dd60c5c72180231d4224d67578aa10ff51cee048831722a63e742ad86eb1c863aa480c8b4b0032016449a873b15692d2e04883171d5240648a98f9d0ab61bac72180ab1dfa002c00f811b00f2039449a8ab51f12164c75d4ab59f3a1fec29f8df2926b46445b080ef195920467ce90b70da220446b046d18da2102c55a4811a16e1fec242847b1f3a082c330857700b23bdc408853f1be6209e2b384f9072e0f3a408d19116f228742c18cdc8ff725f43fd895a8cc33aa4242847b01563bf4005882702350ace159820e8ab7461c5af8d7121b1058e0488317064a03341208ec70dd6390c34e89010cf23c6488884850bb61774880821305fa0af490c825701f60064004804b00b63bdc0a68811191642dc0b186610ab624d42068d1d237a358a330c6e1169619844dd89c912fa256c4d985831dc5322e27a84fd0dc1058e27180911202121434e8f19216e058c2ad8935081a347455ad1bd1bdd058e33c869d0d7e3b1c14586e10cc211ac1b38d411542058c6ad481199162ad2066c0af019a1ff67ce8d60819b02447638317064a09247b780af0d3a240433c8f19090a1ff440882bd0572033407d800900b634947d7856d1e86046c7a086e09a4b42dc69286d10816326c6a18d63030e43042c089a69a4b02943b48827904e0392408c2491da62044295800900ce178c263857502a6)) (q (ReplayFast.packedGroup 6 0x206c7414877a1822e541b58b92903700147c6836710ee2e541b5881b172521de002836706f20dcc623881b9faa3d6c405cd69200120262a08e82898304ac7c3400586ce13044138004900b0bec0a681530a0207b23f8d1911e5915062468481221e3e141ea44c1a43e3f7c1b3837b09821efc1be8541033e062c3f88e7318211fc619883530dde12342438481026201247ea85071eb63a6c741900103723474316825d0a520eac211914f181e307c60d90031e4a30743f8862722191efe35f853b1d361efc36286c121be46fc64147bf890e0cc409884810dde1234283862d190914ee35f86ed0dd614dc8ee8c508a6f1afc36286c1186e46fc627437d86620d4c377848d090e12040988c531faa141c7ad8e9b1d0640040dc8d1d0c5a097428485290756108c29b837d18c631f421a8c7b0c4e193440285e50a733c7c1af8c0086fb3a6c284850706fa151c85f85eb0bea447c8878c7886fb013c74183ab1faa06e43f287e30fda17941be85178ad617b42c5437d86a60df4630910f0a2d0df6243833102621204377848d0a0e18b41be8e1d1e3e0d7c5ff4537a29e306c2b585ed23e642fa260cfdf06a60d9c6299001086a471a25fc291131900167ef919106ce2e645c98fd51eb63a0c80080050a76139427385370a722e6c5cf85a30cca2732002cfdf17263a6c2948b9d090e0cc409884810dde1234283862d174234745c683672002108c74183ab0a123d6c12e8fd5037246445cc86eb0f7e12fc260880b172e17cc21a8b9f0d8219344028809100e17943f787e50b1648ac002480b8f7e13047ef8b931d3614a45ce8487066204c424086ef091a141c3168ba11a3a2e341b39001084614247ad825d1faa46445cc82fb0dd60df440d922303da1fac3f887ed2202179440587e5000a150c0c4864d172209ec5cf4005800a3dfc2a3868510ed1efe0988fdf1726141c68e8b8d02563a6c2948b9d090e0cc424086ef091a18b45d0850906ce40048c88b99245a2e5c1be922317361fbc2b587bf0c4e10d45cf522d82560d9c80084231d3614247ad825d0be610d45cf86c10c4e193440288070e361f942b5854724572e6c0c2910f171d488e74d8529173a3a0c1d58fd50372141c8c88b9905f60df440d81ed173644047924fdfa43e0de47ef806524453f7e90f837906ce3f7c5d14e79898a0d8473c922380be2e1a910c75f02c9487e6399191826213ec8c851bd8dde1bac29491bd243318442ef50e39ce60b0286ec6ed0dd614b48714ec59eca43747625217805a3ed268ec6ef0dda0cc468e51558fda45542c4520388b2480a909c57d00061f626a0d001086e350288fc6ef0dd230b488f8c2897df00b41b9850f0dc604240838bdd1cfa2fbc362901b0fca1f8c3c7879523a2445c0288499082210ac1d187bca41f406c904ce5523a1480e37686eb0a5e0ad435e51ef8dda1bac8f751fd8a1e3e9c62251ef8a5e1aca802c0452009479e1bc8b4f183a47ac60f90f30fca1e3c8f351eb8dda1bac36b91dca3cf3e945ef8115016a2ea28f2c36b1f4946fe37686e9237d477629684550d65474627483791e8d316e62c86c118b5145e614851718c631547cc8bcea02f012417d9016a38f13942738c7718ca0df462c4b4f8dda1ba413d86dd169d470627486ed0dd209ec2828677169e108c35f83411caa41328dfc27b169d46f637782fb05ea1bac2948f99043e17a280bd01721ce07b2796c507185646e45da8f2d0176317a8dcc0b51855439630590e4a36f1bb437586b30d6a10fc1458f16a3333aa480c51958d06321278bcf171001464637786ed066247428c5c3ab1e0701040f08f02a30f185c87251818dde1234243848118a2311c198862ca2ff13a4629516382122faa86fc6e90d7e1b0462084350d7500a601484e521bd454e1dd833ea29f30546088c1306fa30628a3c10717fd449e0278834a1cb1bbc37490e4a2031bbc37485eb0bda2e6c872c1e32251320602783310dde1bb437581311d361384271850521ca44048718c0519021b1c8905101820e2ff2872c6ed0dd643948718c70a1cb1bb4375837918a2438e22a86bca1830dcc1bc8c46a17f13942f68546a14f3174849cc5306da2e8a848c4390cdd422e211846aa10f31143628c84a0eb1bbc3759074a0f330e402b8c0ea0eb14a42f44e9b8dde1bb4098832f0a0e138240fc6ef0dd6207c6078c370a223dec79a8c3f0bd6449a40fc3310dde12343768487090204c440f862d09c214242949075189a31443628e9aa0eb13a47bd854b0d8a31f2775cc751ef6312a40fc5010a0a207c2888c19183a17e4775481f903e3e9c63b4c5798ae31241b68b98a0c713a42738c4ea0c3061402b8ee8a0bb0b7c791501b89d20dac789427584ea406a826c5110a9540ee3668f0ea06709e43394ee98a223ba21fbc30f1d7e17343a683f6a063100c809502f8b461882810c3030b0636f2809c4970d59401e0768ec3058e3e0a7fbc02d09da0d027d8c3991eb1174e13d85d29f5f0a2c79e4fa9a4ce061c0bd8cc08eb3015c0fd85170eb208fa7cec17b1b813e361b38080872b0e540404f8583c23f5277ac1e12345200628e8ef48fe70eec01887f310013dbe01d8dae9e870ffc1fd8b049e3301dc4cd4f1585e60c92785c0ed06121ff2784c6010ffe1f3a780c31d0e253bfe2c98ff68ccf169433387049ddf) (ReplayFast.packedGroup 6 0x1466584854888830a2c0b285cd0b862d5a0b7c99f132a191c4bb4029807a09e475080e4804f1b1431c80270bd614640a38329000a2d3c1cc8c5300522e645cf84e90d8215143f287e30f1e1e548f282bf17122e2c433900508462c5a014c0270c721b146298519028e00140b7886709c6140422086610fca1f8c3c787951e8e0afc211900517fe00a408a8ba68883219c28084e3005a0014635844117fa0afc3cb878f067e0eec08a8bb488832d3c6378867098a09e481590051d2e20d42348c170f1a0b842f28247051630ac0c18f3c82df009c31c8c53028e31cc0168b4f058614641f380050dc613a433087e50fc61e3c3ca8f47067e0afc0288499074611040b78b0f23ca1eac39e810e961f1b8c5f687ab01ae1f24258802f12f905be002818b033a2f747d28c03183a30c474b82ab00ce461c262816f161e31da5eec19d03162f745ef8be11d2e0aac0339187098a05bc5f58b0f9fa608440148ba48d8b18e40138c53169e17ac28c8147000a1b1403f810b09d22c3c211900517f22e7c33087e30f2a2fba330c5eb000a19842a24bef8a322fba5fcc42309d217ac28c86c1084e15143f1879517122fbe028843f08d52c3e08584e9028e17ac362807f169e146419480050902122c58b8867087a2c3c5cf8b890d823eec7d24b1789d2001426285011d2e19245cf8c77183a3d1c72a90fe8c9313a431386c10a8a1f943c7880723a20d0419d864924262e6a587c075132920d627780051f4a3d1c5f4842320091b166398487000a19ec245835308c2146427486610a8a1f943f1878f0f2a0afc362908b23a11b160408b8a8c73042c6298027161e13a42f58519000a31143628639033e15143f18795057e20d45d14b0f988a001428c85eb1e6a1f8c3ca82bf09d218e441a8c0717b62e8c028843f233120d603f8834961b3b345ed48358e422fca31cc057106917e65cd9187171d01fe01e83991db1009e03f8147000a1bbc3758c7318fe314c274863918f219840138c350bf202c42ef81f30a56418461040278c7231e43758e4709d200140138fd3177e0eec88b878d0f1e1e543f282bf1e26301c5868b0f24be3082587c18b1f2a2e8a586c6ef0dda004401e8ef116132e8c49bc18b1841009e013803102a2202e0f08bbe8cc319ec49f8b4f210d18e627480050dde1ba4375910b0a02461c2d68bbf186a0eac018833f0f1a17945ed8ecd016230840f9866080ff042c03f85f50bda20f461a407f828e01fc262810b000a202c49b8b4f0c722c5c4e68399229924de28c8147000a24fc8318b17139a15141cc87e5126e4532405c14700fe131408585190cf6001435f880b20c61b842a287e5126f1e3c43388f39906314c8f28bf090cf01147fe480b8d7e0d4c0a3807f098a042c33d85b90a66146400286ef0dd218cc8078b4f18a62fc462284e9006a15143f287e30f1e1e5419f82bf0756301c2d6806718f20eec5df8fb1229a2fbc5d14721807a0e646d7410b828e31ca03fc1470dde1bb4098810b09c23bdc3908c73169e146419480050dd618e403f84e5101518e633d908680ff2d3c807814700fe18e4479918722c630f203fc01100fd1c8609886ed0dde138400881531dee14640a38329000a1bac49f8c7320c6202c433872100fe23ce5cd91870c711c863758005065214640a3893f20c6202c12e82790e4223d41cc8ba28e43051c49f80050e41219e3758005065214640a3893f20c6202c12e886704f223cc390cc790bea461c5f08c250e4230c2479c86b1272062c16d81751841202e2f6880b1272119c47a4867828e01bc31c883da30e31e231cc6eb033221ac2df887880ff0e6403f410b828e14040858c790bda31ca085c1470a0a24fc28084e30a3200140858c6b189631dc2a287e50fc61e3c3ca91e5057e2fac5ff8bd30192018480c8fcd087e01445cd410b828e141449f84e30a320ca4002856b0216312462785450c4e1f943f187d90f2a04ac4798867057e30441cc8bf917963a5c8ef82110331042e2b581470a0a24fc27185190cf60f9c1a98329000a121c245883d08c2039c33d86e90c72119c23286e11632266c5848b0f05863a5c24d84af184231cc64187cd0316109c08546398dd22c5c49b8b7f08c62d4c6398c830c723e7a49fcc73123f1b04641483d8a0a138c0a3800518e615ac28c83290dd615143f187950fea0afc41e871b0c4e300c5eb8061123e1a2458d85cf13a20e640f98b9f02e6062c60e491f961a01441cc8b9e907b14642a287e50f1e000c88b83ab0815202e2f6856b107a24fc48f86830d123e7a0a3c397028d10260c38f4a828f051c62b8ef50c32202c2044ef589f640e400286ef05f61bb417a813100ea215c2708c350a4a08844c68c2098c330840c18c3498af13ec81c8c7e983f170c2e68b1a931b07ec4b34147828e2e8a002c3671f1a0014741898c9017206c2468481230e3bd41eb40059f1a00141b3880b2002429a43bc6df08e5206e246848107a2442c1e7480b9f1a0014853881b1e76202a40dc80b09f60d9c43b85670aca147c40d910b2346078460f838d0c41307e7c6898d800a429a40dc48d0902206c7ea83d10c260f5a43bc80b0902122c43b8f5b1ed121de17c86650dbe0a1240dc2fb091a12042d183d50c3207b2405c81b1f1a00141b38c571faa3d6c4058e82903700147c6887706ce))) (q (q (ReplayFast.packedGroup 6 0x5bc282843d067a143c1fe8c65084e26dc4d185811ea10ff67da8e550a990cf662f8c6f0766109c4d1416f828e13b40148035004e206c19480050dde1bb437486eb026205bc19e8c5f076626b442e8859135e0cfc4d4857b09c21e342f785090bca31b438d8ef10a4e305c638868b1e790cf60b78147004e206c19c83b30bee26a20b7c1470af200a401a8027000a17ac639816f1fa618920b7c4ed0a1e15243f2878f1f6a042c5d94147804e31a40148027103600140b7833d07fa13bc3908427132a217c2fe8c6b176e110402081468bfb1bbc37686e90262442c2808bb509c2154c2d644ef81a2120404a811a87fb009c40d816f067a00a428783fd076a3d544d185fd0be6109c6188c7b21ca31da1fec029004e206c0b7833d0a1e0014390842713460ff47a8433d8dda1ba4282866f0d7e1b646398f7508de31e20b7c02901a2009c40d80050902122c21e850502de13bc19e8661132611a44d54661800a13bc19e83e9133218e623489c689df118c4c983e913310cf635f86eb067a13bc31c83e9137518e6375868307d2272a277c9af0d06269219ec5050dde1ba419e910b0b6a078c2778bbd017230ca277c6ed0dd63694359852707b631b219ec6eb18d6369470e416f88461bbc374850f1ea217ac2d68c788053009c40d80050dd600a4211833902de00c41da899310ba26bc19e846908c61e343c789ab134a269c2f287e50d0618e433084ef0a1e0fc47aa46618dde1bb4374813109f6138429085530b5a387231cc0050a9a18e4277c6eb18e247bc35b8faf182d05be19c8bf1201e00a421180271036001433084ef02de0ecc19d878f0fca31cc2a6c50f0bee3cd20b7d00f0cc213bc211800502de219c13c850120562edc63581e1185a3fac3f2878f07da0cea0b7d00f0e4219842778423008a00142a6808108d21eac8858f9502dd1eae61e8c6b0d8e26ac1f489c68a9b153461e8b9b18d61b1c907454d800a442c5c2854d17691c8663b910b177513be27484ef18dd198602283530c72051c7ff84fb000a121c17a86eb05f2122c1ce8fe51342351423082bb132e2614077868f180918e627d80050dde1bb437581310766264c42e89af08d2118c27089ab134a14848ca454da41247f224cc1e1020100a60148339804e31a2085c03122a500a65f8810b07660ed40148339088211be8858bbe888313ec00286ef0dda04c422084e10a3e0f6c63a4441873a215a19cc045028f13ec0a3910b1fa62e6c05d8c2c828f2e145db909b01762eaa014c3b50766403c0028029028e265419c8115175a2eec5da86c71f96406a0b7cbad17762ed40b78ba6828f009c1a98147073d05be363805522420f6c5d28ba91d9a2ee20a3c3b5008a01e402c8115174900a6807802706a60014374886704f2140463b816f00520e7a085c02710360fcc4d3407f973606746164027821601fc2208027000a11bc1cc814717463114273850f1f4e1f943f1878f0f2a12620a3c46f073211040a3914c8933314c371849888df042c2208147188a11bc0c48721229911be01380050dd21bac4cf89a11332125c188913a80ff042c8bf8441004e001437187ab0fca1f8c3c785e50f2a15346208c4f0c7212645cf807f18061f6c23744998a1e00b47a3810700a20cfc20883a309321ed22a6c441004e00140988505201e19842a68c51186e2f9441a839902122e4a41ac5e50dde1bb43758857134213842978527182231342e6901e8a9b403c28280050dda1ba441a866f08460d048e880350a9920d63678c848f57143c22080050dda1ba46418505201e19842a586bf0cde108c6298c4517e200d41a0878d0bca04245d1807f180e1f6c390c7211841198680785050a1e110401380050dda1ba43308c43186e2f8c36780350cde108c1a0878d0f2a1eac73e91ef17ee10fc02a83568f57143c1a9800505ea1bac17c9079181e0d5c0c5843f17221adc03f82b68cc3067c0c487ab201e1c845d08b891cfa04145c54639833e06245cf846f8e423072220cb4f1906009c6428b4f028e001436b844108de059431c8be88b93060c6154165989213bc3628c1700ae1474095832909021ba4375848b01a2109c7d2843d0f1a17943ca86611002149c21f8c6d0d6e0a2c0b285cd0b922d6c5e18b5c88df1b5c362846f18411eae7eb8b8c8d8b1bb4375852f055a1ad2237c5eb02ae2d3c831850f0dae001424086eb091618e421e8835100210fc35b828b0f563cf40c5854d0d8a47943c787e50a320e6423746c59fae2e4a2a6cfd71711110636b8b4f028e001437786ed09021bac2458639087a110428788f30d661ad421f845905160ab42a680570d8a20042f0879b03e648822a6cc1117be2fcc7d280550a9923ce2978c210a4e14bc5a78005028e1b5c31c8481091610f422086eb0d8a0a2c35b843f106a2002362cb4f0f561b1241ac8350f2d1eae41a875a8d8b015c5a790630a1e00140b287ab0d8a1f9441ac78f11e51eae2e18c7e8d8b1bac28c8399183e31fa220c6eb18922fa47d284270f1a17943ca86610a1214bc2938c1718da015c400843f08821ada330c6ed0dd61acc35a843f055a200460b46398dae051c00286ed0dd6219c13c902b09c6131428082e10d660ab421f8fd70c7231245cc8c6b182e00b48db880103061e5c615878f03c20cfc1dd8bb48c732e8c610818b236d) (ReplayFast.packedGroup 6 0xc9c09581890e362e4431a8b4f173d033e01883e710363c0c5c340878062066c5c983b3064e2e6428584e50bde16e42bc833107ce206c00282fb05ea1ba417c848b04560ebc3f9861f14a62e144d48b3f03c60884020819900ca397c7a48087169e033c5d08b9f04f219243238a9883c726a411585b905f60bd41128fef0679066e02f8fcc82173e6c94a851680630ce490f8c5318d200c40138c5d03362e8a018c339021631a401884e506a6078c63f421583160df20f1c6ef0dd614a42f485df042a07cc2f581e30702067420d4381800a0df48f38c0c86fb013c7744353821631a401884e5070201fc1c08535000a0bd417c8c3f033e0d4c73d8ec5056e300460d8985052632021a9c5310a5a306c8938c7c842b1bbc37585292431042e634803109ca14d4002856b0a1608541a983b907b2042c6128b8f184606641938441020e2fd4375838108ae2684428845f132e1f643448c32821731a410a83d907720d4c01884e5000a1ba45d184410f1e0e041c2819f133e0df4016810b222e161c405895286fb1efc1be43858062139400282f9186e042c1c28bac8883142c2f684e5000a1f942a490ff033e078c60743d987720d4c28580310bda139400284410fca1f8c3c785e5186a2d3c0f183d917262e7c0858fa5170a2e240f0903287b300c42dc878f09da2d3c2728005093213bc095818b08de0f62277cc11178a042c0328f05175113b6272800505f60bd40f9822907b23044085802d1752462c88b449989ca307424c81f307b112666278bd7021601947828bba88df07cc285856b23d61e3c272846f0c4e1f641c0885488df31445ec810b00ca3c145de4441806213940028545082647ac64244138d7e46fc48f43b986a6142c01885ed09ca009c0028c47184e2e541dc84130f1e1f9487f854518261afc36291bf18b5104e002810b176207842e9867318b209e47d28be68773142c2f684e5000a0be461c819f1e6a1f943c7810b17620e160f089230ce50d4e013819b18b900f601e8f8f179908566348339033631a419c850b006217b42728005042a2e4c0ce85490fc617941a981e318210d4e0fd83d8842b31a419c850b006217b427280050fe60d4c1c28b850ba62e7c1dc878f0fca3dec2a282150d7e1b043628ba0877300147d28b8910ce0e0473c4385800a06747bd87e50f1e0014016911707560e042034353870a0014115853503323dec3f187f50fca1e3c63483390a1600c42f682fb05ea3fdc1a94385800a08ac29a81991ef61f8c3fa8c690672142c01885ed05f60bd41c28353875e173c1c08352875f07cc0fd8fef17190e160028f7b0fc61f943c7832718d2142c018856b09ca009c37186eb005a445c1d783b9070a21cc38d83df08261eea1c2c00518d20ce41c0822b05f60bd41a9c5b90b9a39cc11089668673009c62e4031804e31748c8803118d6442c8c38bb5185602d40cd8b9880630cc437786ed026200c429484e10a0231e203fce73237900c641e813100620ce468e85011ce60e1403f4339842a30340c5819b0bf108560c2819d171a066e1c28826806300c4013800505f60bd40988c4b189a30942808d1d23023044110853703f6394c4b3804f070a2e4a018c331000a1bbc2468487090204c40cd8c351dd63dec88585011772347431680311836207c63e91c121e631ea0cdcc350fc6179419886ef091a121c2408131033631d42808d1d0c5a306c29c8c7c83371f8c2f2819b03c70e04739419b85f60bd41108005184207ec1ec8967070a2e8a0b2c6ef0dd232b2014c02912aa20fc2be871a805315fc2c388590e35009e19c8029004e206c37786ed0dd604c40f1816509f6147c77b84e100223f740cd85df05f6183c0f68bdb1d9a31847738ba283371bbc37486070b590596629816507660ed40cd8c6b22162ed20cdcc5302ca0ed423781e3042a11040cd8028842b314c0b283b3076a009c40d8147176e06067818bd282cb078c013881b06a600140b2816f030231ac10a83fd185617ec5828035073d08563758bd1042a02c20c0c165004e206c1a9800509da2c141cf803d1026059427681e309321bac7238fd303022e92276c165004e206c0b785f718f112660b281e308820ff637782fb05ea1bac2ef80b10a56087a0b2c1e3004e206c0b283fd2216051c5da84411749066e287800517a60cf45e3852b033a066c5c38bc91f26020c74b8bd917ae2f043608f31057d11060148ecd088230340ce803517191106014818b030a00d45c743fd82ca078c014802710361bbc375862507fa31cc2208f031752062c01a8b8488832f145d2818b09322e1a0b2c5eb004e05943128c7303031bac37781e307fa314c776878f0fca06021fec2130a5617a20c0cc5309d2143c0028bdb006a14620b2cc530bd600140b28c730a1e13a487e4165804e206c0a3850103c600a45868c2102ca062c2e44165984200a461a818517321afc0148005030a060461d808310ce31bc49f8be902ca31c219ecbd1178e06145e241e387b631fa0b7c6ef0dd248a20a3c6ef0dd214040f185b4806b00f4409402998a6009c40d8329000a1bbc37686e90dd604c40148035028e13b40b784fb06720ecc4c989ad10ba21644d7833f09c21e3428485550a3e14842a989ab135217bc2bd8c7d0cfa1c6a0b7c147005200d406880271036001424086e90916)) (q (ReplayFast.packedGroup 6 0x104c6418c7909ce042a01ac0011d36009c29280031faa00d480b8c5e804f000c0008e9b1faa00d480b802718be147c1c886df1d0640bc2b34027804e000c0008fd5006a405c6338f5b04f631943138c150a0e30a474d850904ba001427381850d8241343f287e3100e17943ca864d1e3e108c5e78bfb20023b841bf8b9718aa014421f80b2806b00047ad82f522823f52013c0011d36148463980011eb609ec013910f1d36149c2968031184231fc095800107163a0c7ad827b1d3614247ea81b9000a00d4000838b000a1ba44cf818b007b02045d14035875631746418c790652139c2b585170fd61fb438d87e50c6a3e6a018c00318d1009e0008e9b0a4e148429680031faa001480b8c2918aa319460a8c5f18c6139c87640038002000c1c980808007000c00080271f0a443c5cd80b7176d009e0138029817630d2013c00317362e3c88580b91709000e0018ba3033600d45e680310002009c01a8e9b0a4e14ac0148005178a2f6419e87dd1f162f02018c03d006a00c201ec0010726209c01e40298002000c74d91910a3e0e54014403187b62f52014cb9507b62e72013c00107ce202400183931745000e1f380011d36009c1c880310a56000c0148f850a8201ac027893718e501ae2fb8c72809f26a41db8bbe8053000c0008e9b006214ac01383911eb600a42fb804f07e62712014c001004e0e44014404f80de0bec17a8199033a2cd2001c001004e15e41f3800308d2402c2a08ebc8007000401380031ef2000401383910af20f9c7ad900b22e63e1431240318002009c1bf802d98fe0f6c62e402780de15e41f380011d363d6c283800505f6123417a82f902623a0c80088091ab610d4142802723221fc468e85290c3e17dc05d8b351335009e0009001091a15e41f38e831ab6202401380bb17c2040c5fa402780020f9c40480270176309c1ed8c2e804f0004246857907ce3a0c7ea848107aa027c4048e9b0a3e189471e83fc800700040018fd5091a12042bc83e7014a0f52001ce8308c6402a000c005026200c400083392322000c0138fef0a6201ac68e8505005a3b4c108836508aa2f445e592170f1e1f945eb8bd517b21b047cd402d8672009c7b2806b0a62464400082f505f200b41b2845708aa2ff415d810317d2011413c8115100900b60988339004e347428284e31eca000c8c8800100de00c400285f7005a485c3c787e5017630c40278199055a30cc28686c10a89013e25c90f30d8e30cc8f58c22805b00c400080bb1849009e0018339232200040188005004e00a42fb84e5005a3094608804f042a39fc0f99075189900b60188003000a000419c9191004e00a42fb92170f1e1f9487f8c0d033a479c40f4029817630aa013c339232231cc001800100620f9c40d80050bee009c60885110316013c87f87e30bca3dfc01483b7175e3c0c5e5402985160ce401883e7103600143758993135e437429d8c5113561a3c23389a4804f00140008003006217dc90b878f0fca43fc6104003800200c41f3881b0006009c62583b5176e02ec0c08c2c804f000c19c91910662000401883e7103600143768131221614040a3816f02ca164468e8529004e0ed45da8bb917562ea42749118804f04c419c85011a3a00c41f3881b028e46440008027000a31240149181184a304429b804f1ca5000e19c803107ce206c17d82f5026200b462580290a02051c2dc8d1d184a000c1108c1103f625a2016c08706724644198800100620f9c40d802d18d6051c8dc85fc805b0004016833900620f9c40d80050dd613a476a878d0f1e17943f281e1135e078c0b780cf0bd61dc20f1c4e903c20ce4000800503c63064288804f209a3dfc145868521ba38720f1c4e903c20ce40008005026234742828c7721e638748f59203228e30f20f0c339000200c41f3881b000a000c0cf818b028e30f460c8b4f23d601ac7698c771c3a31d428686c10be61512043c3392322000401883e7103600144c98003028e31ac0c58e731831000e0018339232200040988c2b185a062c2808d1d1819000e19c91910662000401883e710361bb4098819d030631ac60b816f02ca14c42c84001804e00048c88c5c80030ce401883e7103604c4000800303362e6c5c9910b0a02051c0b780cf170a34745c785eb0a16021c5c640cf866200c41f3881b0dde1bb4098910b0a02051c0b78d1d09c217ac2848529177230bc60d8087830a3d52014c3310dde1bb40988c4b189a140429484e080070004198803107ce206c00286ef05f61bb417a813118d631245cc910b0a02051c5da8d1d09c230ac1da8c170a5231b411081fb0712292a000c19b010e15e4198803107ce206c00286ef0dda04c45cc8b9d172613942fb8529064e0ecc2708505173e033c0f18b8506a63eac3f287e30f1e201c4078fb51f4a0cec00180011712455425e837d171a0e045c781e10ce6097413c864b172206240144381830a3ba40f9907486fb14a47b2806b05160d9421f84550d222e821a9cb990a2214345c68ba100d63b4c7a481990c4a26a20f1c3b30bee139477687910f1e1fbc3f28545097614442c58b8d038a01ac7698b8e819f1b043638ba123d62e42043c031000a15ac2f7819b17322e4c272850b0766021c5c780cf170a3d54776878d0f221e3c3f787e50b123eac5c381e3171a08447f741e39726) (ReplayFast.packedGroup 6 0x15ee25a87c91c460dac84f88fa86d70cc4197807719d20dac67744e989d200dc0c88fe68a8308bc69544af819e0fcc257436b86d633ea276c4d9099613b42d842a7854e24ec44b8585120d12be91880cf09ca12bc23980cf09ca1bac2518e3b095611c2257c4af2462033c2728510895f48c437584af0a811516421885d0fa221c2257c4d909a6178c91880cf09ca1514265801109561c3c2578213081a05441cc84d309961584011801901f60c8c15e8777109e15ae18490c6895f48c438784ab08f6136426985e3019e139418b85450dd6008c00c801f064a1034055839708da03ec2a482fd04320b04197833505c2038c3e3843d0c66153424b84af0f921f2c7158e2f0dee155617181228a9b24ec44b8943213a21c22a4c4d300320bdc10d92868a8b48c437584d909a6006400f83170bc606b412083250156086c81a45418836102a288c4d309960cc400c8011065e144229dd17b064914e678484b68a6f00040f5452d8622333228cc331065e3814706836b1c2114462b0918e8a171f243e58e231c5e427c19d894a8a13000417d824103d5141675f88b289df09040f144ed894a16ba272c173003e00640558023062e42cc07d84e5250643a446a44e589b2134c34e867905ba4a9415e82130bc512f620183ff11e912ee2018f4289330cc419784991c020dac25cc37319c51266198832f1bfa051c704445d86660cbc3068607160d0e1607787fc804f0d9c2394005804e00120b9c3f3003e006405584d3099600441c28247048a05440b9845d108e210c765885d240e11ba22ec245045611740619297227e1ccc1868e2b11423b1c86c88a888bb01bc22e8d43064618643bb445d82fa062c6d986191a750e1600c801f01561174008807906fa11bc24c8385194112661198075192d11be42388711d7e125c397445d8bb244cc1118f4923e1115624b8495120d110606b90068837129c71d4413865e0cd424f843c87f3125c78543b785be0c921dac2d923e10d0621c811a819b0df41a0801f09b244d40db84d309960064008824902e602a403c80cd076a0edc95285610836210c435823b1aad0ed67c486e904e60ed21dbc6e90046137412d83b5863e0bf2066c01900223e2489a824900f2134c0b984cb02a20c9418b83130826489c06686d90ed50336421884b108e213c43580cd10f10d061be90b71f1212a437484d909a6132c0118019002213742d883b50682046c04a8fc703ce0edc1fc92a504b605dc17e830500f21b6420d884710ba21ac11a921087f3134c00c83f9064a0c5c18981770827134c2658019002201e42b0877708250fe600c801f0152033c26984cb0046004426e831f05fa096c15080790ac2106c423885d10d60fe411a8e3e8837006400f80a91929104e43c8847249221aa1dbd0b70952046c0f383b7063e3dda1dbd1f906490d061be90b709b2132c2d883b51f120454265802309ba10e43ef8e5b06810ed67c48023002237dc19087931e810df625483310032004419790b71f120edc08d837d0c2e185403c839f08250df69038f89216e168425483b70236033c1da8f23064a0c1421c837d092642f2209c023002210e47b0922701c90ed67c484a9076e046c26584dd0fbd05560008e32819f033c12e83b500b6132c00890b70b4205521fec5a10dfd0f660d391b2876b132c00880cf04ba0ed40aac88d02aa0064008886500f20f5609d807505a208dc65e83b9864632ea1dac0cf04ba016c265801102a6091c12e83b500460064008801f10ca01e403a82d107aa128c1dc811503d206b476788ad1ac608cc89543b9865e0cd421e8ca30dba0ee21eac25d125e0ed4265802300221374486867701ca191c65343b98996137433886750942414a1a7c78104d108c6118834e876b0ee425183b48773034419a832f019e035c486843d005e0f6426583310046006426e83b907aa19c4234846511e2247407d807701de32c41b58cae87ab03441ea43b981a2046c19a832f01ae243421e84cb0032004426e807b08d20ee433843d981a2033c06b890d09460f54008801907b201ec06884cb09ba0cbc19a84a308d210f4017867087b30ed41ec80d106620cbc19a84a308d2119421e88f1123a1b6403b835519d90f6606884cb09ba0cbc19a80cf04ba035c48684a3087a19c41eac11b0773016c1dbc011003e481c90680a6876b243406b80ce875f0b647e24395894a41da1c9c25106364af21c5c24d059241aa1c4c6e9095238ea1c2c075108d0a1612882d905090e0618982b686ff1574312437d91fa229c765888886cb0fec25a435389a6132c2b143419e2a07a219ec2411c810cee484908111350ce61d18448854f0a9c4818587111d0a9e2c08583110d0856188904683c70c5477241e1838644720cdc019003e02aa0ccc45d10550606255848e82df0c24408416586da33e20a3c37919d504be00c801100f504b6096812f0e3904ae1869030821700640088078819f00bc463409f89124ada043c5270c163d12035c2a71f21013e26284cf0b6101262758548806b24d421d811a80630c0c2c184970df1009e0c88005032a373a002cded031a3762001c037068100060008f5b05f2000c018838b1a81000e0018c690002009c377832f0dda141c7788c7f00023a6c013852f190a00140008f5b04f60124873838b1d060eac01a8fd50372))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a0213bcf0f08720a02131c00118161ba412e826504c6320c5f886cf2059073617a82f90cf60ae476d41778002302c0bb8c3501022e8c0cb817d18e630840cdcf5317b505de0008c0b031e05e45d18f6f184105d618b91ce82e70bdc14040cf82760732066c0110a0243aa006c00d1e41009e1288d10803f0c6c38b40198622431489e4011804e033c24b801108aa006400f83f301563adc25b87c91c5603342824165847a466a013c011019e115400c801f07e602ac25a8eb70f9238ac01384b50f9238ac198833502462ad4186830901ce228486c88a90956444a011c313004501f616c8e8880f70c541208e4a804f004422a8019003e02ac75b8d4f1d7e22e2011c2d91fe50046013837d0826009c2548e6100fa0f2c01380110682008c254811b01ca489c1c4837d00fa0f9c0cd80cf09a6132c00c8f89019a09fc13b827d062a01e42b0832505fa11b4228820f222212dc3bb87c9193e213a013c027067620ac3d180cf068224542c4807c804f0594013834100fa134c01180190022129c202807b02e60f2c309861702364a94072905d05be05dc3b5817482e7004400c816500fa101403d84a708aa132c0118333065e007c1eb809502e618747568d6302a214640bac36b10ad05ce00c816500fa009c0678173068224541f3845509a6007c30c92a5015612d40ba87cf04461cdc24c90cd08dd0cee26c84cb0b6a059406781730682245403e83e7096a1f247158d4f0b15009e067816502e60d0403e83e7004e12dc3e58e2f0836101448a833a8837221447c88f70de623b20b2c0cf06822454209807d07ce12d43e7873706660cbc26c84cb0b5e129c1eb809502ca0d0420d80cf00fa0f9c25b87c90f9638ac71784af112e22244498555208112be067807d07ce0d0420d84b70f9638bc26984cb095e15842a644af80620c0c48790411271059603e83e7019e08ac86581648837104c03e80cf09ca066c20d840d08ce12b2209c40b00f90d061a0819b094638ec067807d081605cc203846309590d4e188913c86830d4c251807d1cc23e241e5834086a70d4c251807d07ce033c26c84cb06660cbc2d783d7022a104c31984af08c612dc3e487cb1c5638bc25e84970dee0b8c86344bda1b22482257c40d00f90d4e0cd84a31c7601f4067817306a612b224cc45d11350d4e0088019080a01ec1a943d1892e35c21a9c40502e60f9c1a9888511f60c4442b836d80ea08dc89f4353880a134c26584650aca0daa0c6c54f06a606340c881791b850d4e257817b25450596421886b204221c208bc6e70622045a097c3170e2501f6097807d09b2132c199832f06da05941a98b0686db01f41b6812f019e0ccc197920702e6225c44d8497094e2c1c1e88579097a224c25990cf0f96220c717878b1dbe21fc319863d04a20b64783888886db01f4199832f06da129c1e8436d825e0db424c84bd86620064197855d1dce0e7a24cc36d00fa481c199832f160e15e4067849912860fcc24b830322291266097836d019e05cc03e92070336106c25684cb0032137400f80ab08c611743378919129618f41f98d6486db01f4199832f160e04bc26c84cb06a716bc1a9836c88bb0c44863436d8a2204ba1a9c33100320cbc7c48ee70db20e7a097c07d019e04bc0b2809506a6221425e836d096e033a1b6c7cf0e6e433442b435386a604bc03e80cf09b2134c2658333065e12f42538b0721c212621a9c07d025e059400c8f5882cb0ccc19783d109da0f4a097c353019e0ffc0978331065e05921a9c0cf00fa481c199832f110a23e424b8303160e15e42f942a7892e042e1f984b480fb033c08585ef02160cc400c8011065e0a9c22e8e0b1c0601f4679836d06a5117626c84cb0b6a0df42d8435391d62214008801f014e3462153c10b08aa15e41a9861b0b920a9a1a9c57908aa1174310810b06a5117608584d30996158c2bc810b09a6132c2b2845d0db21bfa22ec011099605446d98019021601f42fe845c854f2214475858511e9042e26c84cb021616c485b810b0bf6136426585b1054e384a085c0cf0bf6115426c84cb06620064008832f06fa16d4085839f02a236cc2a286210bfb09147478cf902fa37222fdc3f3019d0cee85e84b306221f2c4a58e2f067517e61d185f7861e1734823419b83362f6a2f9c7250df114de17d853686df0dbc1bd8ce08af736cc6628d5c88ab115406745498936104406b8eba8a330c8c3bb450b831e05e40c88cc8895f36dc0bf8dd088bb217443885871085115628c84af048a0c542bd83f318d211740b985b90032007c055837d08aa3c8c25a85490fae142a2f7c3fb07fe23aa2e9d0910501059670281651c19172609784988b5b01e47d4458b867642dc4a5458987ce12d22bdc57b08ba12bc30485890c220f9c0b985b919ba0ebc4748da3096915ee22e84af0c1216241f381730af6162c4a388cf216e252c72e878a8b17117425786090b120f9c2dc8cdc8b1342dc22a45839b5a15f66da81851b4d15ee22e857b08aa12bc30883e702e616e495284b70f92388c785909f11d115ee2578609216d1466257817309b2134c2f444e9846e04ec685445d87e60eac25785eb06620ccc197845d094e15ec58383d10c1638147068ddd1c22146428784e9221636ca2bdc4af08ba0fcc20284af0c1242dc0b985b9025e15ec24b836b11f1) (ReplayFast.packedGroup 6 0xf64008357184201543988c06806f00444cb802b18e600a462e80530002302c37786ed090e1ba4245851f10a6267c79384e11906138c27c8c5300061e5c4008c2100671cc423086d30d89000e01b878f0ea6000c3238142805700f4029805f0dae1b146108033005231742878001181600ac1b991b7098a149c63f80491fd20142024c00118161bbc37487970f321d4c3f487d3009206e42f585ed0b5e31e202fc03300523174243848b190a02045d1837300be301c2308445132d017e0148c5d01022e8c1b98001181600ac64280330a1e13ac29a832902521ba4375805f1842022478980490d7e24fc03f85eb051601a479e8f1718f21d6c3af86830cfe1d4c2618b1f0afe1f4a044c3730a1e1f8c3ca8051087e02cc5ed407f805231741b98001181600ac28784eb0dd601fc05b86870112014476e8140816f3c5c3418acc811306e429a893f0d7e0dcc0008c0b0056143c275832902521ba4343868100a21e5c3cc87530fb21fa40a1857f0092097463c85eb1cd101fe37486eb163e1a1456540698002302c37786ed0dd213f4856866f0372108c21a8e5718a5017e0008c0b09d600a462e80530dd60aac1b9850f1342261434786851e5e0142019c0011816065c01e40298002302c014803318e605fc0344033805205dc5f88089190a014c0008c0b05ea120437582f90916148c7938c83050e099c7b98c53087a109c55483870dbe2a9434290e3150100a60298029006631cc2918f72806700a405b803318d20dec79b8ba28067014c0148001181613ac02f8bf100661d4c3f287550fde0224642807f18fe03241e480c7177d03262868001181613ac29a86ef0dd243bc49f8547217e17ac7d68c78818f000460584eb07560f1c63c81c70a2d02de0008c0b09d600a40448c8500a6123424080b7018e301c064803317e23e8c21b84ff22b63aaa064c7510ea617943f28f1f21e6308464181330a063472019c001181600cc37686e9028613c412e8c830dba3c32063c02901123214029800118160d8c22b84c51ee23e8c6418bf121e63a1427840b781022e8c1af8c07028a017e0148fa3098a0d845ed402981123214629805f01022e8c01480b718e6031c1af8c06818f14340008c0b09e600dc0818bf1018e1afc2a587e50f1e1d4c19f911d01320322063c001181613cc2398f610846320c0018e5521e502de1c18bda805302045d18c69005231a40408ba300be314c0448c850dde1b8c37480b7177e267c07f899307620ecc1d68c7903ca29b42da8ff512a60d8c27e8c732102301c641882b0c4e43cc3c287e3018e1094221841481ff017c0408ba3016e2efc0008c0b18a613cc01b8089190a1bbc24684810dd20eac1e78ffb03ca3fd43c78c730fca14347f390f30bd642b464140b7816e31a202fcc5300be31cc1bc803c80bf00046058c5309e600dc0298523070e1b7c603805f17460ddc634855f220631e461a81e10eae3a040818bf110ee108c1a183bb019304545df405f8a46314c0008c0b09020be4245805f1ece3ca45f88287190610f44bc4089a3d6014a034ce731841014e6228081174601a4044826518e6014c0648c5d08be0cd2064c001181613ac0c9802b06e63c4c3f2875304c5014e0008c0b04ca31cc27580690112014c62280811746064c642850d039a39cc62e83731e26041c08487e3180e2fc43ca80c901fe01420e6c265190a09dc3708c73188a000460580811746064c6108409039a1d6c1bc875318a63b442f38bf084ef09946398069011202045d18c450002302c13b8c5d1eca0224622800118162e8c0c984bf184109de275819300560dcc7898ac9058e3f3a132c06904ca3214369827e84cb01a40298c450002302c0408ba3032600ac13286d919063fe43a885e508123a4461042658022311419880690112020400086ef0dda0be4197828315222a1c464829105263084603852506c6138462e84f92125022662286bf011209fc64286c3065e320a044c6bf188a000437686e90dd60be463986c7210e320c35a8569098a09da034c069011231742988081174631140838363180d0226008806902661bbc376808918e6149413284e0811331140408ba301120cd2131c263028502262878001181613ac0408ba306e601a40298c4503260ad48438f1302121f8c5f887950192014421f80fa80d30a2c6228001181602045d1819300560bd437582f918420ae415b845f18ba3cf43ad87531ff2320c1318459028636942758c7280a731140008c0b01022e8c0c9802b05ea1bac17c805305160ccc19d8c21056e03dc0348c5d1e7a1d6c3a98ff919063694131808918e50cee0318bda84cb31140008c0b01022e8c0c982f909ee13e46458c83212609944bb433385ea0be415c80670575014e62280811746014c033833480a70ccc642805321ba3172029cc21188a000460580811746064c28e833b0eba014a19dcc210a3a0ccc6428c450002302c0408ba3032600ac740833b19063fe43a885e500a7014c603806117b50cee37486eb0d9e15a479c827f0846314c8e88c72866730840258c450002302c0408ba3032600ac77c875b0ea63fe4641833b00d2317419981cc867731140408ba3066b041c60343339e72424a197c0010dda1ba417c832e8663000460586ed0dd209741328c830db23aca197c4f70ba63aca13fc6ed0dd6)) (q (ReplayFast.packedGroup 6 0x197417f81171a6e03941308d20884b00840148313002e03e418a801d01520c5c18284d509be1ad4212888111be22ec11782d5063e3522212c133086a08bc212887c886b34fc6aa82951a55109e43d8313062a227c44e86e7002e008407c80ed084e1d1c733442786260c5444f82c7049a0bfc18287790e3a41fc18f8d86884b49c4448412780520c541898317060a0f5c09388951292232c47183eb1161049e014831506260c5c18286e5024e233444c88e7116e0c040d3824d0e3a1d1c761412780520c5409383c7913a0c4c18a889f002e008407c80ed058e0c7c6c84127884a125c1e386bf00520c4c1828127002e00842138709213e189c28985c7086a191407c843910761f041c287c4887304cc21c8dc1052a363221cc13303f603b46c244379aae07ec6a3443580520c5400b801d10fa02a41178d56884f20dc3a68d4a884b00a418a8313062e0c14445893111ae22ac1f588c287af18cc7c443c780520c4c18b8305078e226443e889124e222021e3c3c700520c5c1898315060a0f5c464894511be22bc1f5c6e7049a49643a38d4a87af18cc18a8313062e0c141f587010922128421283d711761a1489d43d785fe190c45283d711a510964668643122d0fae49888d711560fac46143c780520f1c18b8313062a10941dd8435084e233431f8944886b237c31f88ba884f125c1818315086a18fc45781a7084d10d686788c8884f1b94182824d0f0e20e472744259292250446588e311620fae17f83d7834e37ba0ddc40522f900a67218003037600a41eb86e90dd610941f584270c7e251485a8d5f115d109e46488cd2172118c460442587ae133426f8e430dd200a43388c828377390c37486eb1292117449540299c8606ec01488408377390c1eb832505ba00a437186e90dd604c4424886f10ea21844268301092e09341858c0b186a06ec0e1877f1c0d0f5e1db83251c8610947218029826604c40148c2102f2302a014c13307ae00a2212c2d910da213426f86eb09aa1ad443a868519090dae099813106d50fae1f589411196190c48943eb87d622fc31e88c88837061465f4413826604c42c14409858a36c21f5c63f0c8e24421ebc00f002e01e21ddc927118618fc495438185ba04cc00b8021026e0c4c1dd8133026e0e021e7cc451c850f263748e42878f224443e863f11290eee67e82b887670c4c72143b1846e08cc43d831521690eb62c683ad0e2e11ec73043ad85e6398423f85768757031c74a4225863206b411282fd04ae0964066809b014200921c6c3eb20ad0e262ec8718870f34046438c9b016a34121c1c1071966363c0848d6c820f0e0c65281071ae50e0e082810319b10df611280b3043d0dce85c8afe86d706344204363836a3bfa1b0c3ff096d0d7e08481071add074e0e98d4e86af2bb41f984b70f921f2c7158e631c5e3afc521831511ba048c6a790d905c62be457386eb216612ac57a87150e2e149c2dc85db1c6a47a41f08af715aa0e8482084a7091e105c56f43558faa030a1a1cdf90e8d0d0614e871484e309c4170433f8d561a94019433b89261c9483942939c720a4c89e433585fa18ac38040cd835a087c72080cd03d10cce7c1812086633aa4808432f9cea3afa149c7af0e910a3e149828f1b7d0a466c582911b010bd67ae86d5232d0ad626782db04a21344262806885573f5455083d2854b43d42d38e610b2a00ca14ec5271cc215b401b427f8ada14a40194277a0260b8c6de4267892612ca132c3a307da44ba131c6b90ff61aca021c043126a0d442818704811715bc04583a88023004459441e1802236ea0e6c0111695066e00892008327004436841638022058a0bbc01123b5058600882a4828b00449394143802219020a0c0110ca5037e00880de81ff00447e140c980224732063c01122d902de0088f4c81670044875408980220a7203fc0110b2101a6008915880bf00448a140578022454202ac01121a9014e00890d280a3004486b40498022434201ec0111cd500de0088eae80670044270402580220092016c4ab0d361c42015c50d09ce3caa014c001181a30240be8b8e8007000c0158c730002302c0408ba302fa063c610819b1869000e0158c7300a61b7c016802b18e6014c0148c5d000600dc27c84870dd6122c7b68c850066301c2308445138500de0008c0b05f61bac629836918d2440c8828c3503d631e40e18962805b000c0158c7300523174029802d0a4200f2016c003005631cc0148c5d00a6121c245802d08c200dc019cf8b17460dc46349103071a30d405a8bbe805b014c0148c5d005631cc001802d190a00cc17a82f9137e1a144c482c10a4a00f67b98036806700b40158c73005231740298731184226fc3428f3d0eb61d4c001802b18e600a462e8033006f3c74849403380a600046058f711efa320c2788bf0805b00a462e8355000700ac63980530dd600cc21f86df000630848f789a1232a2672001c011005631cc0168c7f0a3e00cc21f802918ba014c0008c0b0dde1bb437486eb10a6267c4d08f2709c2320c27184f918a6000c3ad8f3d05161a3c35e8c84805b00ac63980290dd616e44d08037005a16fc6348619133500de2dc815705f60bd461a8221131900ce0158c73005231740298997006e31fc28a803d0f361d7c0198c2100ae058437585cd134100ce243848b0065) (ReplayFast.packedGroup 6 0x2d343238b78834708ec3ff87610e6e14fc03a90cd05ae18140e381a2875712541b24299834e08bc14c400f862e12940074381805e2a3a1a3c04522c10a3627e856f0065003e007828c8683003c1d9433f801e0d0215ac00f07010a9600783aa84ff003c13f429d801e0cfa148c00f05390a3e00782a4844b003c11241f7801e0ad20f0c00f03c1073600781cc82ef003c1a34163801e058a0b0c00f02ed051600781608287003c0a24141801e050a099c00f0281037e00780de818f003c06340b7801e02da03fc00f00fd01a6007806880bf003c02f4057801e015a02ac00f00a9014e007805280a3003c0284049801e012201ec00f007900de00780368067003c0194025801e0092098c1dd02a1049e2e683d88043063c665401d83063302007c021003a003c14881270dbe0074099800f026249dc14884d5099a0e742b241378f92099a00ec28f10de003c00e813710ea07dc052886110b6121c1b283c7840e1f220fbc00f03ed05f67d48dc51b6205f466f417b82f6372a00bcdf31b8a05fc6d8400f879e0f1c12083230266003c00b81310b5a11ba1e7c323079d121e24b88fe878f137c26684db09aa2dd419083c689033afc23fce2b0f920a9a1e7c321079d11be430828f10de210409a845f10d20fcc25a87c9048a38ac75f884488bf100c8104455849a1c72228c6230ada1892221d1650af236f221cc27b2261107e12b841e85771a5c12c82ba886f090c7204435892e18fc40c878a884f3d6c1e94005800a36ca0a0c2db028106ee24f81ba83bb00040ee414786ea051a1c4c31d071101f6189807c87270b6c1c9442589ee40ea064c2f30191022e1e2808a84370c6410d429f860e0a7a034c31900d1104e18e902882830c640a043d1861249c2172c2e523410f26000917887770c2491c40c985f603221c0c4ab1d3a0d8c19f434189560cfc38a4295852a04d414784930922481c1a089b5070238a41d989b887030a5409a920709260d044da840303c626c21a0c135052a1244333865d240e0a3c1c0834107670c5c255828c86830d0422e89d086830fcc71484630102159c20689a100ee0d0467843818cba481c1d9838103f238a44e143b3a40e0a3c89a90b70af2164c0fc89bd12b2100c11d90c70a720c242dc83ab13110ec612c8630870327344de90b913a10d064e8853d13a90a5624a81f9134a431c1888309135e3b1c4c3428d86823ad209ac497026a27040fcc3f303c7094c25b4135892e11dc22e89d709560c5c1f984b7218e1f241848e63131e0f84357918282430c5c85940f9835a491a010c29503c60a3c01040a9886e35aa010c22b198615e409a813103d202940548021116222744518301093a1be441587a306ca22aa010c0210766133409b813309be39141c08671024203e41dd8bd6824307e45e240f98466216c0998233076221d2010c1370266005c01080f91c8a0a3409088e711a2235c18783b082430c1c09081331292241449583b1892a0ec2090c57901da0c1c209849702421d1c71783c907a222f2209c13312623c6c0fd8d2887a30c0437c428d9162228c44f828d115612741e4c3fb02dd02a61158135026207a408a8e4501520c7c1e3cbdb1c8504de09a81370dd60c5c17e43b184560fec21b8ea283c70a540998135002e04c411581e31dfa07a21b5c31d05f90a56115801c852304cc20981911b8205fc6ef419182f206446e5428f87920a4414784db09aa04cc00b802102620c7c19083150626410c0fb8e450bc2045405480f9052a10dc6b08d9b020a35e214ac315078d0a4618b83c8851f0f24190801c851b03b444f42618f4241ea0fbc135026207a400e418d8c8a18ec26140a9826e04c41404079892e0e12014c4a902350076014801d062a0ec4422822f10810076014831300f2007409b813105be0a0c14082610cbe02a418a8317060a04cc0fb86cd031a0dac43a884510de069c373830301da3b0c1468d8684c3005c737401d815200a418a8313062e005c0108261003a2262130c4df00520c5c18984d50d6a02a418a83050266005c01080f904c20a3c422886d0d0a03b46c181fb21290a3e0998131051e1a140768d7f02f2360a147c891045a22ba130c133051e098434288af02b203b46c0428f90da1a14130c0ed1b1507de0fb82610522361a130c295051e36da0fbcdd3051e362a054c07900520c4c44080a91099049e09981311b5a3e746ea40a986260c5444f822d026e04c409380a9063e0a0a093c1311b5902a618984d5062a227c11681330262109c0bf817b24ee37546ef839d1e4d01e603c86e5024e00a418a8317060a1094054889910fa21ec44588410602093424b81590dee109c4108e230efe07dc38540a9884a00a418a83170152233445b826110e902a603c8303084a049c01483150152227442288ab049a04ec1628e4d07a102a621280a902b208b4213c1331b8102a621280a9109110960148315062604c444088bb113e213411683eb827636b2054c029060a0faa03cc079015109860998131045a056409d8da0815300a418b831511320c4c47380170042007607c80ed116e005c00e80a90a8101e60938029062a109c01080290626005c07c8315003a02a41308079045e3bea03cc00f002e01e4099927f108109862128029062a005c00e80a90626003c01081311102238c45d81a7045e))) (q (q (ReplayFast.packedGroup 6 0x8dc50a45118a22299411d89dc8a2308d41178a148a1f143c4b5823d14c9143e11a823313790a7e287851084070564101829f0b7219ec097451d833e249228cc72f1d7d13ae1f684ea84eb1bb474541ef8ed2029413a81ef09924234022c04502a509d6052876905fa09d40f7418d80ee48d2023c0470319145e0238636800f011c0034513808e1c8a288c0470f85143e023871e8a0b02ec65041cf8132069c11781ce89ff091c8f8440180ee1002279cd4f09e3408c05f44eb8e72353a271c0b91a0d13562a9816d0a65121e2d180a5209111fe12180f88887029490e4435a4821e9c72743d780ea08f466a43b7848213521c4c34508e1098e16a843483434234131414f848e0eda0a6c49701070f1c25a4059829e01645b2808300b600bc55586eb0bb2091479191330cf6136c5728e99055226ec0d681b300ea138c509408380b2016c02c8a63005e2aac0578ebf0e961cdc041822b0646091c4dd8a1300ea10641688487027602f41f38c99165a34e404a82aa810701640a78b651d7e1d2c39b830d16c600bc55591f109e62d8431f89bb00ea08cc2438c97017a354c5968081012a020c2db90491a6e168c09d8a1280b3053c02c847f03420f5c0a68323048208ac24b838908863c2c2784389892e100c22f84b507122562221c22b137a01d41f9929701862b9c39986790d3a38ac109906d023d053624b84431e1613c492b8497080612d43e7873709d6053411e8075239513ae24b8403096a1f2c71787c91c56117c16c84eb035a09dc09185790b020b8c8b286f7165e18fc54a44f1892e26f45738b6700ea12cc16b87cb0f9a38bc3a0878b02224b1455680e701a20b643fd82510046076c2ad4443892e0c541db92a509fe100c22f84b50f921f2c7158e2f1d862a0c4fa8301035a110c84c8ad087af125c5b58403096a1f3c39b8165138506865b48403034208ac4e0807523961cdc3e784b68343100c4e0823d00ea0f5c5b684b705ae14fc3e787610ffe068c0d086031432055c2dc807a87af4a948c98ae887131f3c03a926080b3053c23f8505092e09141c485d900b247fc0a680751e1613c411b89f4829b125c785898880b344cc33d824523e20b0c2ec86eb254a0ed474c82a9055a06b40d980ab001201640a6850f086a0f5c93b897a8a1f26fc50b8aaf00ea143611b813b19750e264e1807507122bac0768c8d1d850e2624b8245254a2dbc15387cb1c5e1e2c1c48ab28a0b2dc41f989c100ea141457491ff06120db450c4505938244cc2ec824523e21bac1da8e99055a0aa4558807b03662864271c0ab027608dc0048059029a32ea23fc14f08fe138c1158497090225ac03a83f301861cdc3e784b089c7125c2408a6b07e6042c55a87cb01da38bc51f92a5076a138a23fca6907e6270420cc30d00ea08cc89f414f829e11fc5b184191c522d7a20cc02f15560c041238d5f14c606b418a80f9165a127410388210dee1e2c83986f90c662d845a48579254a128c19e853703d6045417e8f5b083210f2279c7490efa4a945728e71058e093414b8159137511fe23f84f289c7138c533447f829e11fc276824701f22cc410387c9075511fe0a785050a1a11fc6a58ec3147d143624b8247254a0a9c3e487cb1c56388c7178d4b1cce4514533878b01ce19ec0118a2e8a0b357c534414f88ba2d8c02d8a130a0a09140a780fd1ce2363411b89ba829f09140178aab14264a944dd8b61046e01d4168813b0c7e053c80e45059abe298a279c4ed09e513fe7858ae689e738a45b4414f9bc6053c6d644f199aa3f5c78e862289db125c0e943d789d608dc4e0897b026a0f5c4df44eb9432285c21689e889cf36b4272cfd119a9138e3c58a2e89c313844ee823712d51386117823312b1137e0498024881304ec20444dd8cf6008c692807c808301fc02041f58e8e1d2438e877d03e9136e7188ec289b31fec16c80c702924722237c46f2081135616f9256886f06b418e85d9048644cc725911b0c5e14bc03f8436899b0bcc68844cb848e4a92261c5590c4912fe332828487631b842ab83b1006510a60a286e10aae457c01943e58d3e1a54019438985b2495a1a8c41d23890cb62e883ac86571abc1c443299c5e420a051c09d01460092023c329008e0c4425f404786520d4448d804710c60b442664327882e128c231866b1b72038c8b98f4f0879011e193890b008e035c26643278622118c26188ee808f1b9c193832b125a011c3d88743022601d4431432b865a0cac24d87bd064e0cb424d842886530d4419483e5125a246c499844789520d021f2c3f309aa132a194c4d9088e24cc2558eb51d8e16e446c832906560f943d4874f1d851366223891a805b175401644d58f4a12da265c32906560f7a25fc3f3097d111e195832d0dca125c3c187cb054d10b624b83d78e4a1e2a1a8c4cb088d011e1eb842c808712a40218029008e10ec1a884ff0dfd134e36e8700899b00bc46244cb8f721d3c86c44c387de12fe194832b1cee048a223c32d065203bc223442f80ea0b44089442d885a11d421744bd822a4a7407241dba2e6038c8e181db050112be31986ca894312dc3ea90cc893336e433591ac830f37cc67d81871b9501060d6825703d610dc020802489171c3459c4487846645aa0ffc30702b208cc0ff446f90561e8c13343cf80ca3ae21d9c8db156e) (ReplayFast.packedGroup 6 0x9640b4804083031bac0c0443b892a124c593443189ea4282210c47b1e65107e06892c4881f04d428c840e883712ac7e443b79e162b6a1a3c567026a0edc1a384b700ee1f246788e2b0a7a3afc4b7440f826a103a19ac1d30669103e0e98974876f14644b343478a3225c219ac51914f90c1625b87d5017d07b635882bc832b03dc04d418b86b601b204dc09b022a03d420f4189a2ea07b20bfcdc11bbe05fc6d6417b8dda10ec29b4017802e05ec0c481951b4d061e0c3842119be062c6e242f3868e07541c1417b82f636d20f2c241035a416c19e41079f9a07a2015c3f3026a12d428c87c912de42ec4ba400588ce00ac0f284a91f1242dc89a865d241a103c25d86dd0db20c9417983050102354408a81e7000a334c083881083cb119c01592270cba42dc0f28029226a483412080ad066900ae233802a83bb17040ee434b80ea106a0eec5190a41053e31184510bd103e617b82fb03be11f430e402b83ba091c015905d029e02bc1799247080e0e6a015c1dd048e00ac19282f3248e0fcc2038f230a8d00ae23281dd048e020426585eb024206e41a581f301f2101c1f9802b00ea33e2015c55b00ee334411f86dd0dae1b7c3ba8cf519ee33c43f3802a86970b0c123834b0b461da4923844310ce06c47ff84c508610d2e0578081048e101c1f985c10a220d2c2458561076e39940b8852506f9142e25b87c91c563b0c5168a3d0676291a245c5c10a160fec2458a8d06762c02285c5191e1628e220dcdab0a16106c65c45618ab612c403b87c90f9a38ac3a081111d7e03b44b2455b92ee267c19d8994876f14441c3857b22de416431240b59aae328405a8d0683bb07741db855a83bb077405287690ab606b412081d70abf07a42a688668ab702bc2338555881a0e6e1f98d66815b02b46bd80e483bb04842a581ad04820c5495283f308160774634815b05fa0e6c6ee8c8f2236359c72488248a9f4a3c773454d83da14040f4454b87e6102c2a3c0af1acd12f66e4818319f10e360b380f71ec507762e083f3024207742dc84b50f9238ac73182071d860d5c1c68ada83bb0c5412081ad1d6e446c40e8ea903ba12f48eb4541892e125452a4521896a1f247158ec30a3b074c5244511814235ec1c3450f865a0a7401985d502e910be06b842f09610fa625590b0839b12940e643df87460fa41ef44e181be0ad2195c4ab065512e680081f0821337c46bb810919f10dae37581ad06d511f617e91f5035a17a2230c2f722ad10ee2d48597006510e623f80ae886317a430e442b8d621aa477b44218a3a061a1aac355096d0fd631e842a87070004934437d9c02051c25c8dfc866b103c25d8d66818b12dc3ea80c483bb06b425e8e4103d2046c0ee847d066a1a8c2ff433588c2119c7398f991c950cc61468032807700ec014428d883a18c209fc00b01ca00a204dc09b027d083e249820e844306b412181e8841f1254595408b82b20a5a034c06b02d201fc28440218042369a027c08b00d208ac02c804f095239842c685991f12414c90384e1041e004c110846d0caa058c77e805f02d2088a110c4e1066a3c8a107c0591f12022c7498028816f01ac13a805f0441022e027805900d212a4829833109c101a602c804f095239847c49053240e022c05b82451e4601a421c810107e60df205bc08b00b2013c2548e6120a6481c03481150026331c8f1910b020203ec14692070b1a0c8c88483f31a2a26ea045c059009e3e242548069041e02dc045437d805e2aac4dd8a1302763942045ce611e4616342cc86e9066a03fc218808b1c410cd617087c708d90cc62698f22841f016402792070952414c0348cc7002603ec08a8e6123c60404107828d9a4234ac0818c96841f0c8c30b838280d301647c4802900d23a4a07fc0c7226501a602c804f00d202de79180158952134a004c01500120392046c0b70baa04ba034c0590052467c02c8f891d260164374804f095239842c690530642006c90391090c2e0c8c7c4843b0b32197491380e51afa002c00681b705fa44b402b82bd08d63fbc1cf404f87ea01642548e611f1213f402d808d009e00a437480ff0a42143c05281df03ae0c5419a82fd1eee0df4107828d05c212dc03587c900d20884731823d0b7247a44d2428da54a0cc2107c31501be446a07fc059011a12a4730804f005246246ee40cb820635d2046c05b00b2013c01483f504560254861404f80b2013c7498f8880d338ac6a78b6a809f15042888315022a0164254865d244e3e242a38d7d009e134c192404f8c9e398427e900f0cba0c543748323009e164c0a08069225a0bf4107808d02fa35844c482c712f501a602b806902d2032c15e800d01c9013e27e804f051a03fc06584208a8f09040d68d508a83144402c84a90e023a4c12dc4a904b514462a080af00b244d428882491aad151612492a48a8302bc1fa840b1acd006e00d80cb201110be74f842e87eb0fcc1fa8b5e8a6b017c31044eb813213aa1d6c5d9075a42c423d91330d321a4c29a805323a914d605b8f00853f124c24a8b20851f46c492c413f8142009209ec13d027e0a7a12dc28f063a1ba491385351f1242dc327865b009e037c07f8679225a096c66380288a6b3e248ec81410c9e14d2147c5a7051e43d429ac0df0d323c02291c07505a20442290c52112b208ec4de4521847a)) (q (ReplayFast.packedGroup 6 0x20c1f48245000e09dc5048b45096e1f243e58e2b1c5e3b0c56d83af153e26bc852823702760b9c5a34277878e12da0f3c2ff046e04ec0e541958b72106a075c41d21ed005611b80ce800f12541fd84b50f9e1ffc00384ab010600540758585047615c430040eb8106001400380151d8e111c24a83fb096a1f247158ec303ce06544fd4015895642c424a83fb096a3b1c13b4007875600540028083078e001a05ac7cd0e4e1f3c3ff86050a7e0b5c2bc82f2800f0fec24a81f3000e1f2c3cf80b50132161483d40b58f9e1cdc0b28962800f0fec3e787370f961e7c3e48e631c56125449e8a250746048c8f483df01320bac08f80bf0a2a0ef404280eb01d201cc2e787f7000d005624a8365016a020c3e48e2b1d8600141228f23254a00541fd8e2b1a9e0d1a05ac3ab07f61f247158ec30f961e7c002849501060a842548e610af20f1c05a916913f902d62548e610b1a16642bc8f230e021ba412283150f9238ac3e583af016e0bdc19a90c9006e0b04122879f092a059c10b84d7016a025483d4335862a058c19a86b105830b04073811e8543020c12287c91c563b0c3e787370f9638bc0028495078e0d1c1d782a1145645244eb434795fe1f444fe43358f8e058c0b482e083b7175c0ed430fa43600a2179c4af0dfd01060008040857f0b6c7f042b19c3e27f2150d08114521e2c4f842778f9238ac761835684e3081c7ed425b93e6280422089e684b3115c7b14091861e1b9c0484083810607f412c84910a820d0422e8a5684b3020c0fe81d314ae3b1c7858a3a8437100c8628ebe83fb0c34863419f833e12a459f41fb860611ba0eacb451d8e2b5a0cfcb3f06822d02041c3fb0106067c00281d503f612ac75a8ec70b72125425d41fb94fe1e244f24083892a020a0fbc4150ee507be6a681fb1a85079e2c0858513f50776191817c83b7154c311419f87f6111c24a8005216e020c0cf41d5892a14620cfc0af1ace102c30b86091aae35ac0cf89e5046e25d20cfc1fd0d59065e1ae84d4826314040984195880609da0c7c3ad04b50236267808c82f71bc402c416d85ee076a0b0c3131de5057e1588b72829f001402740f9863207da066c0490e0102c624a84931649026e52383931469021e076849302dd00ee0b08028807300e401d406984820c5419281ad016101060d6804080c3327481a404b832e36b2015c7410f9a12c2002c0050056021c02584390135012e015831503ae021c0d6800501f2053c1708069000a00ac0eb808704820c540d680f9029e0b8414580cd0bd607cc0dc807b0bae017c03f854d0a1245dc04a8efd05521894025806500c20f9c2038367060a430c0af819d0306372a0afc23f0ee617943ca815f1b8e373415f8d84829f075c18a8241035a452c0a48ccf00be446c11040cd83ae3adc2eb8315048206b407c80cd00fe0b84284917a820f06740c78db481f309d484682e0810f00ac0eb8241035a021c058c769014a157a04dc1d7062a090475b84ef0a5605ec0d6821b04e21da2043c02b0482102c1f98315010e026c6898cf9022a3bf46bb80612429021e0d6928f010d026e015840b0482138a043c1ad0a9e041a02ec5d10a1500ae057805d013600ac0438399014a122a043c08100bb02bc015809b014a02d2015c247013644d405880f90646021c01584a70ed20c8426b805d04b207541c184631af903e604d8247000a02c40578323010e44d401583210ed2029407c8463226a00ac68f8e8f0ff24814004846124a903e60c382f302f9021e12386eb09560c5c76387150e2e021c88381b103dd032e0658d908163091c1f9840d064637c41f9840d000a159c708809b226a020467c819f068d026e0a7809b075e02c482f80af07e603e48c2854b241a103c7eb8621091637746e481e721b503e60a7809b075e02c482f83f3015e138c2058407241a118c0ee409b866a053c058854b01363f5c1ce8622813702c40a783350a964834057905f17b6138c05a83e705420c4c04d8195064a0d6c036806b02da0e5c07c42a188c60a8219fc4bd1bb90cd6040814f080e02bc27142a18b821414258422780fe14da0a7c0af08a102c605780b0823337247068d971c22385c6ee81850fb902c622880b121f2147c08c83af1d8e17a40d88188823302c428f90f908a20014113860d023217a42638565073a138a0a4c5370a75046618b91f10ba20cfc21884fb09ee0b8408a904481630524040839908a2046476380b1241a48dc1d780050c4a053c2ce85270ce20cd20a4c1191d8e02c42288313064a48dc0a484070c1214dc05a809b032a0d6c036852b054211f20a4c625070e1674059827f01360654036411988a20014113811908a605240408005241a0e64231814f0d760cd61f983351c22385c3608e14829304640028451044e419c90684e307ce49e42074119800a114411386eb09560c5c8f887150baa174419f82e10d4a01fc0a481f1089a0462113c0b10dd60c5c192822705c206c4945450b862e0cfa25dc4b10f9238ac73191e90975114e416852708a514163e48e2b1d7e142a19ac73b0669138e6b385051aad12ee75f8ec31475122e6b384e31aad10ae21582c088a3091c205839a844f02c4883822684b305f478e80168083059c02082fc819b0c541208eb709de03340b3809a844b09042778167044907b60b481ec8083) (ReplayFast.packedGroup 6 0xb0422e8a7e85833b1c0ea4011832e0cd40088a7514f6100c22f8497096a27843e487cb029e35a43b48e2b0f5a067c52e80d11fc629f471c82c1148900461d5814f1ad21da41db80d109661f243e587cd1c56388c3d987ad1c5e1d047f18eef06160edc077838523c20b8c1f286330d86004471b8a6087cb38e437b8a5e8617291c1858a3c87570f941fa90fb07560c4c12882d91a221f2415384b7080629da1fac9e514f2117c53f43e587ca075214fc0ef053d0f96175856b07550f7e8628ec2877b436402c42eb8dd60bac20d43b7892e124c52f43ab948e0e9e4ed845f14850cd619a8a75074e38a453e43a78f8e0e9a19ad1350f8e0cd413384b70806296a19ac3a70dd21f247158ec30756124c5308a3d05b20cd40b043ab8f9e0e9c0e989e514f225d420181a2874f12941a0846c86bf01dc0c6c18d038a0c12065c35f01950e4e6c68dd7088a3792082ccb719be0414654438982fa409c0c343838912127c1c4843c86db0fcc1f0410b860e042a1b5c40509850bae175857502c1042e11781a707e63c44396876f08ee1e8c0854365891a0e9a058c0b115f50d761b08267149e11a452f435b959611a457041f581da07d408e420d8c7e1b2440a88170f6638bc10641458d3a19e437085d10baa05121a7c24d060e0d3a1aac4251e1e13f430e4353a11e409c30e40f39fc603cc8344037806e14bc11141b78b1a166402983e501d5039617e81b701c90d464be824d13150cb620b818082b329cc579815913950ad615a85930b4a138414e865706a10ad625287051d0e073433485dd0569031e2c985a5018d00de1969133216211ec01b43478276262a19ac2f709990c3e2de85bb0a2d0c2e20883f485e71c5c38a8f6b0a4e441c35c844d0ae50bb62ec91330d324692173d0651a9506de00581b685430bb47f142779d6e446c13b4149835a0c5412385a107fa052465542779a2e079209fc30108a903fe85b8599241a12a419686eb063609dc07f813e853f0a7c23a8f0a84ef0cb406680f1898a03c2107c2d90d3a4a9433c91110aea0baa0eac1f900b1065e0fc82e681e317541524055848a17640cb4043800e09dc02a8b3300862b6c07881d515b6001c59983b708ea083c14f865d1689079e1868f5e8087001c13b8055008607545a081e7244e0a845a2820f0966100c17941e796822a7c0f3820f0cba2d1420184b705e702d44d741e7966603bc25987cd0e82148c4d741d5800e09dc02a8b33168e072e24b823881630c2c34781cb08ea44ea02ac05500860b9c13b80b106a6100c86240b1833e42e4058865d1679015613b8043000e075424b8b3f166203bc2df8f1a808709dc02181e7092e2d1c107865d168a001c5998475092203bc14f805515b50a7e18486871d61015632e8b4505422a7c16a920d1cc228244d79125027608dc6868db080870bcc0f3849308ea09dc003830f0cba0a7c02180ef06223ac43478055159d0c3e17981e7000e09dc0278335061e49d485c8ad6866b42e421d430f854203bc1a990b90e922a6c4d587410a450bce0f384970b8211d417941cba07a03c40e542f3800e09dc59880ef06223ac4341868f16862b648788277153a001c59880ef06a61d243a085231359079e17984a91cc216642bc81d504ee483450484b30dd219440f38a5685e709dc0ea8b4705e62d1413b830f153e001c13b8b3309661f2c71783b7070a094416c82e308de1bdc8e98b2a861f09dc179842d16890bce003827716660edc0a582dd1e46295a16dd22505e50af612283ae81170934045413f854a17546ed816300a609d47df813f036d0ae634e86791d4a0b6c2e885d5085211aa12bc22d2585065e74c91f080ab01542a890b70952197495282dd06261a84305861708d6065c26b80fb873e14c415e82b904ae03ea179c65f20aa0b6c1288c8885db1d3441b866281ff0cb407f85991cc10bae88385e30a5601f2173c007009d0b9603a92b4858318cc00842bf886e0daa129c25309610a8612880e3093245ca0d7d0b709521c0427e808d00a9022e183808a8307060c6c2401186361bac12882fd035e47d416c925109b2004401180671d110a0e172925881170b2c0454277800e013c24a823984a612ca0eac007033e013a0e5c68f0f6d033e17f823905a204ec06781cb012a0bb418740cf8472033a0cfc3110709052e186838481f31a8c18c82db01f209448da82bf071a3cfc01980f502661f840a58025050606cc1c1414d80ea08dc1aa408380ea2c8a003c14d033e04840028083000e2d04504840308be2d1c32e9227041e2cac54f842f135d05360038083033e38a41f9814d03a62cfc32e80b0833f001c041800508ba067c1f981d5096e1f247158ec305422b6c22f82c083ab001c041845d07e600140cf828b03aa12dc3e7827708be068c1738447135d0b9e7638b4684ef12dc3e7873702ca25520cfcb41167a067c50286eb0956125c153830308de3c2c3e58b2515aa38bc20b84a3083609dc2478ea722e50b062238ad884ef067c8528a9884b708dc6d6408387e6020a0f3cf23048a0c543e487cb1c561d947618adb075e02dc54f89af034a079a041c08304ee0914002905d07d2001c12d8a9f14120b044d7425b84ee020c12292a5000a417400381d3092e0a54188836d140e197412d42c180ea08dc09d84e685433b0c4f94277800a)))) (q (q (q (ReplayFast.packedGroup 6 0xc624f8417095606041e183a50cda196414e80df02e9001e236825d000201b40038ec7063a2ddc109882f06460ad4018814b00de12ac239822b00763f5c00b82ab012a019a036c46d04ba0004003831d064a11cc03e82c3094e0ebc25580310e2a01b47ab844d0582060404780cd1bb9023e2538ff107320f0494c804a80fb111c236406d847a08dc1ab8a0d07e6021a033c3f30189012609a82388077208c1cb8391051213d48ae403187e612dc3e487cb1c5638bc091830906ae2544018898e800f11b412e800100da0c54003825105b2248c253882f0236036401d82b708b201f201dc21102ce137a003c82f04ba00040368315000e084410588130166052c1e481dc800f09740008093105e01b4191803b000e012403384b7019a34d2033c7cb1c5e02c46b082d7059627e457a803115f50126033815f1cde24a2003c209105e0c543748007032500ee036822b00760fcc25b87cf0e6e01bc061403b80da0c8c239882f04ba00040a583f301620c8c049882f094e0c5438187012136164c0248359007605841e583cd1f720e7a01dc6e9094e00ec6b3818b077e113a003c315042608240b5800680db09740008315105e0ebc192806d103a046440984a708e6043c746919d043a018c26284cf2236023c2d791ba821f02c493c8fdd1fe2043c93b4119875e0974000831500da20744178813094e0c9437487030e0209f4139802905fa0f2c746803f816600fc087c33f019a060c65b4007a11a0d8c00340cd81da100c1ab40b387e612dc3e48e2b1d86353c4c8406d84ba000418a8325075e01b481f822305ee06d44178f9704ba00040598473105e129c06680b1021e48147ee84f909ea0a1c08a8ff107a5043e7b2804b04f205448948507023613141cf80951d2e0f9c01f84b70f921f3c7158e230e6e043c1eb90cd1449043e761909f06ae17d42f88e18816302c409a82670f92388c785835720e22642066c6bb04f637ec926804b026a3c2c0e989908167129c3818701019a09f40b5802909ae0f2c271406d84ba000418a832501660ebc0368219249e0f247dc804b0162099c3e4820713a2275c22f896280db09740008315043e06d417b83250166024c41782c302323ee472385df02a214a40f08287020e034405882670f9a1d04089810f00de039c0364119862a087c0da86bb0bbd02ce25386e90e061c0414885a51f6e195c13e827f016600a41e583c5089e11cc1b383f30231041e0bf81070af904c681f822302d60322083c19102fd027e24f826f04f204c47ea809f08790416082819d19fe33bc2228cb6820b386c70784451b31012e02581072519012e6ef804b19a9032e06581048213020420683f3021105ce20281db00a20dac29a4161822a248c0b992930335052e0c38fdd02f902c64db89b508be255a003c1cd0b4a00ca000c0070006065c00083950296125c24980b1062608c400684bf04a502c6077843f004703f40578d34801b1bac15c8160800310fc18680ef029611d4758867b01620c4c12882d90462008c00683af050200047f6892881630c3489e8e2b0f9212dc1f380ef029611d4758867b0926125c0cb843f05e6481c175830b053e02c45c1429f853e0dca185c317025e1c5423885d5090a06ec76480511f8e4232179c30d227a38ac3e484b70296125c17987c706160a7c2018b7e8617100c57b42f3887e11b2175cb59053e2b82160cd8d06463642118c0d1061a10fc0a580ef08ea0ccc75882c30cf63fcc6928e88800f001c027410d944e08c45bf40078006043400182eb0582001c9038ebf1c561f24328849706c2357c2318b1e8583000c003920705820bae2558eb50b723afc3a587290ca211dc1b6410d821a0baa160c2c10ca10bae057800505d6118c2aa42eb89020c2a086c32705d6194423b8493021a170c1f8832e85d7001c17584a70956048418b82f286170c340918e2b0f92099c5aa8231141d0b7e20f8928845b069c11690888583125c24982539abe2d72107c49709262d52086cd5f16ad026e18d85e30e25009e24983f104a5004690381968007000c0138003032e00449038a35092e3c2c5168ec703a628da008c0030022009e0fc8a2e8023000c519843f002228d422f814f13b100460018197094a0d0451b8e291465000e008809b0006065c1608026800710fc0cb84a7004e053c24b80031e161472001c31304a2119c35183650006113c011409b8022065c086839505be048415c80fd00b203bc6c881cb01360b2c4b9410d841e065c1ca8027092e12cc78587cd0e820c2c0a7876901de067c068810d00ea25d2185c49709661f2471583f5062244ec733867b01ce008c1d34027872a0b7c53f80270f920d72013ce2b1d86291c1898026841f083c09082c1839605ea107c197072a1bac1ae87c91c563b0c5238161841e058215ccec7057100460cb8011240e0b0453d849706162784123814f0b4645c48f8819f14f90c2e9038a7b092e0fe4522825105b20c2c3e4882104ce35c48e98a5c86170c4c7158d11066a29f2160c2c1054e1f24715830b21b2053a185c2c1054e1f2c71787c91c56481c185831304a20b646888335092e27941818d7108de18cc7838a60866b3b1c1de430b85820a9c3e787370f9238ac24b8f0b13b60c0c2378a3d22e6038c04a80af07e6047c05f81031a4d0b06903856b148e) (ReplayFast.packedGroup 6 0x400b8001001e04840c781d4801f00940078033080601a4003845f054e1f3c39b8165129d00ce007803300d2001c4f682a70f9e1cdc4bf806d846e01d406c4069800e00cc55e8ac113de100c25b87cf03462602007c00f004b111c075400f832e0004034800f02420164078800f0242016401981cb1446273c1f9814c801f003c201802500da125c201845f096a1f3c39b816512bd00960128059001e100c0398a27029a274a039c403096e1f247158ec3011227ec470804d84760bfc20184b70f9e1cdc3e587790f9238ac16a90c701b2482c08f82e9020601cc026809701d209a41368513038e0c3c29c4089880612dc3e78737083616e4044816512c1022620184b70f9e1ffc39b87cb0ef20b5417f823b0346180409a90c701b2482c55a82e90206071c134402581e2003e007805907e612ac0cb80330dd6009424b833b085a12d45a987c9217a2034731830907420f840ca8356804b00cc511814d139d003e012803301de1f343a08523139a10b44e74005835a090413b4001800a000c0008197001e12ac02783f3096e079c3e440058002065c00784ab226a00cc0578005009e1514071400584ba065c00280010e0616942c98579226a00cc12491f105c20a942dc8403016e14e2002c001032e44d412e8deb00021c0c2d28593094a1c0489a80330ef609248f882e1018e026c15284d10b720224083895d01ba25ba000c00500060004019848104362af2002c09f000a016407790d90e9238ac3a087c90a460a54259409f813e048402c81cb013e048402c80df01e3100c0f140df8066037a04fc03301e203cc201806d08be027a079c497085a194453a40f18066037c078810d14f503c620184b70f9e086c4f181a312e5037e0fe8a76813f04ac4f0406d83324292019c0df062e01b404f91330bb2091483e8f2305da1a4c36a81b5006618742cd8196813f037c090804f035e02bc0cb809f01c703f4941409f8166027a06fc01101c6001427f8247032e1da42d184431ffe037c31240e3800e038c79182e101c60fa40cb824522661a9c0b9847081c7001c071800301d63b1c82f85b9090227bc0858a8881d707e402740e3862e038c763905f095616e438a867b01d6098c07884db148903c606e84db13f103ae0718ec7062e12ac38a867b01d6136c57d40eb9d8e001c05782d505c23582071c0af032e0e6c06fc40508e1037611783d881b30fcc06140cd89e23b0a065c23702760ee2062c6732056046a05bc235047608f44a640b38cf20b74952860f0289027e18b806d024219e448082dd0d3a4a942e886110c16183c24183b1013e41bc235845b23be3e8441881768163090c725407d8c4213d4311402d805a42cc178807d036e200c287409f9fe60aec33b80510a06108204ec30901e5024e183822c811f166c1b5408d899e03c203ec69501d501b6262808c80cf000c518400184ba0002030c2f700c1018e18c80b68093124c217402b892600aa01fc1d3145100ee164824d24663b0a01bcaa9027626e2018c2ff02760b1468d40278052009c0098efc804f176401b8f00800f001c12e8001002f01a40cb400d802600a2003c197000e097400082bd001a125c25987cb1c5e001c12e800120ba13b400b917301c60254013804f070a0b8c37c86f70af218cc1c181bb08e1009e78583e908c62b341f980770609005e24b8f0b004e005c57e402787d211b200bcae303f627f2006c007001a09740008017004b0fcc25b401785b209141da8251105e481c82e87c90f9a081c3a08b8305be275a006c4a704ba0004122905d001a42c41f4848308e211b41a2817301c616ca006d2070ad6117457f4007802e001c012804f01de009c01d8497033e0e142598f0b05c61f243e583570f6638bc878800d0dee2d5c3198030807700ec10790f108d20d5c58c8ec31cda0d8201dc19f1e162e040068356804f009402781cb004a013c00b8007004e108c8b990f1012a100c25b87c90f9e38ac39b8ec306b627ec11d8400804f03bc01d8493080612dc3e48e2b1d86399c013800d16b900ee077825d00020c540cf84b31e161f243d9802704a2003479f8b5d026600c671b84dd0509009e0138ae0804b005c003825d0002048423280f9004a083c7858356804b00c424b802508be0ac2018c031092638a45ae4031804a387c57f402581da100c0b74017832e0e54003c197000e0974000831522e6038c41787c7004a0c8c712816d05f2094412a803b0062013c031804902960204409834504523f5c1ce85dd002e068484d803e80c7084c209403b800e45cc41780e304ba000401283231c4a09440b687c7007603f40278323062a01240658f97102608a47238fb91fa6005a01dc46302110096417800722e602741d7825d0002038c01d86eb006203f406e8025009e1f1c0248315064a0ebc238834500ce018c7cb8fd7020e42a404f4063862a0c941d7927900960f240a8826f0432465c0314067a50a0bd47f884f5007f108438a403b875e001c3e39173013a20bc01d804f0d6e03f406e802504ba000418a8325075e1f1c07191730092019c88d82f7007e018e50d83af1eca018c7cb8393026219b414384fb020900fe033825d0002088c40992791fe200fa033cfb91c8e05440838f97009500ee231840d07e602042b38ddd1c2233e40ce8f19026a17d4296823b12c5)) (q (ReplayFast.packedGroup 6 0x4d209bc13701da3b0c3a487410106038a0cec10721f6042a0cdc7470e921df414b90370e39066624e90810f1603ca010c02105a20b540634021833203c200ec02124ee05e400e419985ae042a0cbc1070532019a0cac06900da18fc051417d845e05f20c9c6e70dca026a010c0211b81051e0c9837d028e0dba0c9c37d03260ddc1b48cec832733941b88dfe831f0b540c74191869212e20c7c6830419063618891a8820303cc09d810a81cb0394122803e81cb03ac072802b064604048128fd107110406072816501d600ac033813b015e34f2072c247007d006e2548e610b1a1c0490386e9003600a418f8cc71f7a0bf40c682dd2021006e2548e610b1a1c04374831f0036040416e865d225a0392080c4a91cc20c8c06887010c6615e490382c305c203fc08080f101be03ac06c80e91a9602641178342831b0b8407f8323063e12a47308579240e1ba417e824b020203c406f80eb01b203a418886e701320bfc1179014820302bc6f58075007204040b2850d00cd04061198c96807300e401584a9007e00bc380920702023a847a08028831734e41918d36808703b476184db0e921d040c380830316010a095c11f0d0a04aa0c5c65d01b9061e12680ed06120b1c76187470ef2035c2c78075030712a401787010c6609b417f80e8830342bc1dd417f813e021c3c4809a82fb08cc0744177886a02c2000c00106a10566000815882eb00041d9416f80020e020b6c0010c7105ae0008e7082cf000493241658002277a0b0c00114e1057e0008b7882ab000459c415180022cda0a7c001148105360008a8482970004569414580022b1a0a0c00115dd04de0008af0826b0004579413380022b72098c00114b104ae0008b4c823f00045a8411980022c2a087c00113d504360008a968217000455b410980022ae2083c0011575041600089f68207000450f40f98002280a07ac001141503ce0008a1c81e300044be40eb800225b2074c00112b5039e000898a81c700044e440df8002272a06ec0011365036600089a6819f00044cc40c78002271a05bc00114a102d60008a628163000453740a380022c4a04fc0011675026e0008b7c812f00045bd4089800229ca043c001144101e60008b1480e70004581406d80022c42034c001151d016e0008a4c809b00044ff4049815e325a022c00116f62bcc1648aba808700044e389cb0d0a262a020c00114e22df48278b38805f0004017403f8002016a01bc49d0e8e1d2c71787290df646bc8f4402fa0a6016a015c001005d006618086e5049a07047f1400f8002003a00bc00107b900460d383010dca1d94147400f868e27da003c7650505000e17f81ce8003117400380030002010c007847f002e27c40088ac50606125c00c84b30f961f3c71787370df200dc027846300562a4a01bc017000e0004007801103962b1200cc00f003213b40078019002e001c0088aa70926074a00cc0030002010c23f8017000e2aa44f88011048a124c5628f0b060611bc54592a51585003e00784ed001e005c00380010086000c55f845f003227c2007c45d001e005c0038001157e2b14201865d158612dc05a8982801f003c1e38017000e099c25b84031545003e00b80070002010c0018abf158a2aa4201800f010e099c4f88a8b130602d42508ac3012a050416e802902d235f41c4401788ba005a015c07707e60632012c38f04e9005e0008043094e001c00180170676009423f8245039605ec01580c508ca000450889b9006e096a015c0030002010c23f833b00560c0424b8001085a00fc1f982a70f961f3c71787370df2118c1af8b1c805700042168b5a804b005c180833b092e00040e5817b029e00941f984b50f961f3c7178737214a1be4231802b08be0d7c58d402b80021194514402580022d5c22f8a10802f005c1f980010006010c23f8011145605344eb401787e60004012801707be2bfa00bc0010086129c001800f0056197473085790002005c57c844116ad005e0038deb0002010413389b915c6005c508404180021f243e58e2b0eca1de476189fd019e2642015c00100560f7c57c402b896e000c0008043001e1f247158ec315fa239402689fc804b000402184a7000e000c012802b05ba078c0a7804f14560e344eb80c509ae0b4403a8033827632f2015c001004a2e045c184b70f9e001c00080430006006451581a313ad009600380010086000c0078deb03c6013c012865d02820b740b481ed08ce0e3407380f50102028c0be802913722684068802b2319009600180010086003c0128a25096e1f3c39b806d13a1009600180010086003c0128a29029a2752012c4b700060004021800f016a258c439804c803306b43b480a5048207a42a68044802f102419181d8801f02942d5833c801702c4007911b02ce05a400582210a9a0552007c243035a0c6413a80b102d2010403f81ea80071174012800f03fa005c0278003000229fc216846514f9005e00b8311006611a403c8a4f07fe0062019c19f2172125c53d40178002005a012c00f004a00cc1db81d28067003c01984810002094a019cebf1c5604da012c001004a000c53f833b14c100960008ebf1c561f2413382a716b9003e0cb920708ba07f4001800114f222d40078a6103f2053c4f283f5009a197453e4017839629fa007c4030002000c02489748003) (ReplayFast.packedGroup 6 0x1ec05080e7046608dc0a78005020901ee03d8ec30e921d04076802b010603c203dc0030de20284202812700b20b1c12680031d8620cc26d809d0e8e19ec0ab879f016604bc043807b02b1001618a8004824f000c3788467005603162318174814310141f385b90c12183405085d9216e01b427f80b700560b84833812100b202bc0b580fd21b234c4694874b030a1ca48f480d8816f01b411583af0996010c11980b501b102862dc840507ce028409b8233016e031404440a18c1216e4202822b07ce00ac09492a5026e08dc0938061867a14dc0d680a100f207ac0a9806109922092094d0b7025204c619e8095026201d409bc0d9018a037a098c4f3017e027c8fd8732825303840158117024e08dc07180d90c7e0ce2093c0f9018a021a08bc0f1046e043a070c09702a203161d18214816708dc8d380d881630b1c16880e6815b44dc41040939a2e088a036c17d01d608dc0b24057812e041c31f809a808702c40218066803f37d492740118c524664012400781ca024c11584a700ae046c04a92b301ca091c00f830d0456038404984a700ae046c04a83230dca091407480af1d7e1d1c00380111a45015e0688247003e097404984a7018a038418080e5048a02cc6be80ad00da01dc191805700420b4407480dd061a069c24d86470526324c027825f0242045c06f405780ee015a036c01f04ba091405980ad1afa03440498405024e0c8c0364127803e097407080e500420b4406e830d0936191c1498467009d01b608a806c8167034400f825d01ca02cc2348021061a118c092804e816701dc0408247003e0394122822b02520c8c02b82d1058e03a407380b3024e037a094c0770102007c12e824500420c8c02b401f805603940498247045603c40878075003e049c083401f834e4ab475f83d90e661d9c3a585b9017a0f9c3b6809503fe007c0a640e1848e024c90382450206038c072822b00ea129c01580c502120b4409d82ff0252025408d8323031602b40708813197904a605e872b04ad024e0498247045603941f6830d2272106408ec09901d1024e12380f90456039406c8ebf024e0f6420c874b0e9216e41ed876d1cb2024c04f814b062e3b1c389804f0cf603bc225405188d2046200fc08d003e3a5483786a700a100561bc801482330fbc00a410b86ee0052080c375002903ee1b48014819f0dec00a40cb8a86005200cc30900310306806819081470c1c0fa408b825204f2030c2f100c101e60d6831505f901de03b801480e701247cc862280db356494d8d0280d718fc07140438086058202dc101018d01360a082c7021501261cf8147002900963158024807b0cdc00a4033807a046a00ac03f002a00ac0b784a7019e00cc122847f009a031409d823701023942019c033019e016c119808100ea0c8c0244033819e020403a816f006601b406782d300af02bc64c4033802a129c0b7802b007e033c040807505a2015c02d806b048e0c8c02680c50065015e00a80cf00ea020401f802b02de129c791847f009a031406540158116016c072803f00e605bc02b849d002a013415f807904e201b49528f23028a033c16180ed00ea063200ac16f005602642c380a3254a05140678015193e1d8a051c5870132127437881952106098441440578116039401f807301460034254920d00da013404c8056811700fc039816f011608ac12380cf009a04ec04c82ff034e07249568762811700fc039808b009a026485180a3001a12a402b806c811705bc186920d01461274035806d0116051406080ef02323b1c1738078818301b4832811c811705bc076838b1f02047408c80790e9212ac18b877d030101ae0b7830d254a0514076811d0e921df404580ce80d31274138405782de09740dc80cf210a08dc09d82d309d236a40098ee700ea0ee2029c0c10e790036378800d000500d60b48fc700d5003685b82dd0b32163402b92a50c2a1b8432780530dfa0b6c2d0908f0c2e0c8432e859f026200d400684d701f6119c09b8531028e013403483d5019d04de12c853281f703ec2354131a16e1bc4001860b254902d61d1832e80871afc12e81370086053c09883172156136c14d80b4826f04c476380b521b203bc3a4874105ca03aa098c089217202d409b813101d601d405791f7194104de8398207104104ae03d80ea81eb003c0a64091825604ca021c14f01620b24033402d82a205dc04b400d8cba481c004800c800700fc09b802d240e010c0158149000648343839207012204340cb810e81234834048865d030e04c2048c2c7049a3b0c3a4877d0e8e1de4076865d0122022c07a80d70305000e0a5814f029a352c3a38765241a42dc08285790005052601680430056481c0a48ec30e8e067c058810b01224834079419f87a21a141fb80668293052c21a814e808700ac2548f2309a60b84791402d805a009c09a802b0086041a013cf89048a052490383ad07d23a4c013402d805a067c0d1802b0341068e35f9207035e0b3c057802b05c234b422380fc805b068c076816b026a00b40a041a3a40e00ac0d081a3035f052c0a780e707da10620d1c309005604743a587490eda1ca43be81a300ce03c4119820283470c5c90383bb0cf604bc38a85b90baa11ec8f48e610e02054432780528343059c09a810702b2047412682c720d1067e076816b088e))) (q (q (ReplayFast.packedGroup 6 0xb404780111b1234ac3388f0f004a02ba008c0bb00da364c697801102e500860b68020806b006c03b80750012016401580f101ce0e2c220816d01b900ce041804d059e0532017c0db022a40641c34029803600a4236800900ea038c01580f1018e18fc02c80ef031e037c006803f0012006c02c807501c600ac07880ef00ee001c24391f1057e036405780eb21b20fb401b80b51a5e1cc40f74029803601dc03a800900b211a401580f101c600862a480dc8037006c03b8467001200ac010807501e2038c06e904b20e60ba4056401b88c601da009c04b08150036002803e801300fc00290b7005e0214254870109fa1ba4378800306260c9401f802b0036018c17b858d001a002400980f7212e10aa009c02f005600fc3788003216e02141898325003612a438084fd0dd2018c0d980390156138a004c02f005600fc3788003216e02141898325003612a438084fd0dd2018c0d992070b1a0034004846d216e12a438084fd0dd21bc40018313064a00fc03181b30b1a481c32a803302c6017c05380350125002607f84a90dd2004c01483a9095a10cc004402f895200ba02ed2cb1a9d011e07280071f6500661638110800b012c00c8007003a0f9c00092a5000a017439a873f0e8e353c04b807705aa02fc0238112800b001c00092a50056012c9038019003a0f9c083831100ee44fc7138d5f0b72010c002811680bb001c00092a50096481c00c801d07ce01740af809b00ee353c16a84f30e9202543a0820480bb38bc00c830100ce0bdc17d805d061a0c4403880790111019e18080070096491c03380718ef2001c00092a50056012c903801905d20c4404b805705aa030c1354067800e012c92380a11c5e0004952801d07ce019a02ec01d00ee001c00092a5003a0f9c02e8067860200ac010913f02461d2c3a487370e4e02fc03380e9018e07149254067846e03cc31f80a880bb001c00092a505f600ac025920700320f9c03c8043227e08cc029cd5f01bd000601580190096481c0c98007003a0f9c001816700ee048c3a38001248e06940d6913f016604fc06540018032059c0918747003a01dc015804b07ce00040878105019a0b1c6878047812a3b02000c0030606007403b801902ce00ac025920703260f9c023871d227e08dc0004047803a01dc1f38047037a08dc06680e6808f007403b802b000e0f9c038404181da01041598de08083093416380a2804f041c013811f0c8e339a00cc0190082000c378801d048a0fa48f8816b00b20b0c02980468083006400e832b20fa11c200cc3e70096481c00c804102c1006602580f50b46033c11591f10ed2110c7ff861d0b72034492381a50586481c015801d00ba0f9c033804301160062033c4a3061a0cbc1d0832d024a016200cc0670086053c090801900b103d603680cf815e02146ab40cb829e00f66af8134804f047c01e809e80470c5c003805d004e0c942368007003a157416e91ab02d6008a02ec46b004f009c7638002804f00ac37884ab024205d42db8317000e3ad48588ec70086017438a867b019611cc057804b0ab2354c6b28625045e009c2ce84db0209032e003808f08e5030e04380df0276041a00ac0150186042c0808cda802b379c66c80151bd9030e66b80cf1bd102a606586ca808f01dc0884031858e093409d803102ba09a402380d501a6144a050c01d00ed02660ce814c8117001c9524085800e00fa041c2d50099018608c83e280ab0fb404f404b803a101a013c3ed02190076202802b07ce009c00e82bf000a16e43048130803b001c00e919e808310640714027805601840108405000e00741f38027015e352400d8043061a106489c811d01b1009e1f38405003a00ac0308021000e012c01386f100820fa402a8059233203bc16040418de2010403a913f01860c4439a8057013e0ca404340418de20102013c02b0106009c2ec80e3020604241a983ea81070f9c791807b0dd200e46f58f89216e184c27e8063010601d406c80e909d6037a041d13f192e085c1888dab01bd01ee0aa810309d6026a025c2e123e2012a030c4050056001c00e83e7001a4a948cf806100e201d401680e7193e1e72038c4e51b5a4a5c07a4061800a1824030404b809603cc0a884eb012d012e00186f102fe43ec0a58789020900b607480d9234e038a00ec07b0142101411592a506260f9c015802d003a1ba407f8deb1f1242dc19284fd0af2184c08b806d0072018c02581a501d2031c06c813701be0bfc04c83a31a9e17142e586e70622414427987470cfa01c43b280850e3a0744127808a803b08ac016802b254a00740bf806b8056045c1888041046e040c07c81230e8a0662020c0e901c61e2406c401d84564a94189841b23e204bc02c8355055e0ab408b835300da38b4077801d1b3a01ac063402d80564a941f38005241a02bc021802d23e204bc15680a8805b0c34016804102461d1c71780830f1611dc24e85f7013d020e08685f9020d002e18c81ad001501ee0158003014210141f3807b0106052c1d18127029e00142248104824f020c11980e6810700ac00180a1080a020c0868ec30e8e1e7c8d3810f000a02ce033823301e102760768ec30612066a041c4050142000c03d82c7049a0c0437280ed1d860c2405187470e921de43cf877d1a3602cc14b815702f204ac074407b8056) (ReplayFast.packedGroup 5 0x3b4091858f0e8e1d2c068879f0e6e469c00a8117021a47b405e40158612048c3a4877d007e0a2c001801306061b943a3812d0ef20044003800b062a0c9416180ed0b1e003412684db01ae04fc14b81a5035606a40ab851b003e087c018881d01ba01446594013800200ac087830902461d243a0801101da0062005c0f5000300ac01f800700020c4c26580090022002c01182bf23e23b1c251808d00860b0c027830d01de163c00980d100fe046c0ef8274802700fc003802b00160004011815b0996003400a801300120afc02180110c4207c42dc809525a208cc05b83ed01b1005682c91610c49004e2d18443014a109a005c013007e001c00084cb0056002c004804300a608cc6ab400b8626002c0d682250bae09d4113401380020c4c015803f000e10e40578d170026002c0d681e50bae09d44098efd00fe017c032917703d6141c0244001807e000c015800105c213fc01986f1004a075c015803f000e010c05782331a91000600e8467003a00fc00085a302420044001802b000e02040148015058600b423280c1004e00140c68073009203b41c38f6501ce442c1a5402d8dba005601f80070056007400080290102050c00186f11e461b84232912305de13440b8876b000a03c405880148053050c2a8807f0dbe0c9417886d90519000600e803f0056001c01480010aa2155c36a86db03120bdc0d88330800300fc00380010c4900a6015803f000e0c941668fd922de0014312401d802200fc003816b01fa00a400e8081196d007600e837e805300fc0b580fd005a0074003855d0c4616e42bc804f08d200fc001802b004600a4150814d1dc604ca016c03f0b4616740088007010211ac0ad834d195e0014648807319660f3c07d8cb08053041c771811e802f10fc0b580fd002e1adc6cf4025802200fc00380290026009421f816b01fa005c35b8d951b1632d405c8d3322ce3422014c03f000600ac04c830100661bc437280070ed2110c23f924701a204e402181a5069e00f2012c003005602640128141029601a409a4025807e17ac001802b01320c0400886e50372009431f90fb00aa027c761803b00824a5c24e83a309b61d3c06b80d3047e11e434081f6804b00fc2f5802b013209340088033037205440b380ed1d860fb4132874901c24a5c3be8759052d008611b80e68037037483980e28023006c004805901de00d41898029003601dc03a800900b201bc008802b01e2038c02380210d7e063c236803f001a037c25186eb23e200bc7ab82a302363a548998fc08023006c014802b006a0c4c03b80750012016407880e3008e008435f863f007e003486c87470f3e)) (q (ReplayFast.packedGroup 4 0xac01f8007000603cc02d8009018d000e00280010006021c008802b007e001c06f80c3001308dc2734005800a0004015803f000e353c3a38e271c5e16e4004810f0c7e006476b4009800a389c2dc8009217201646a787471c5e0c44008800f00560c0c005801300ba44fc0e38119018a1bd2009c0010056045c0e192528017003c01580090002002c08b823700d6006c1008db308c60462005c02b000200fc00383531b5900160018009000200ac01f8007020604240718237027601ec1008dac8007000c01f800b0bb204bc353808d0dd6001c8f882a9001a01f406440038026059c09187490efa1d2c39487470ef2005401f80030dca003c005831503e600040158007002200cc04c801702f60c040968005028203cc1268d0f01da136c09f809d01a6035406b82970d1a06ac0d485b9012200c4260846300c1001601f8003001e004c015809902ce048c3a38e2f002a0014003863f1c4e3b5c2dc80198af2188200ac01302ce000c37886e5001e00040158045026a015c04381071d860bfc3a3874b00221de409f87371a3641fc0df80bc802700fc003800f00560b848f8400f802600fc0008007001e4a940108104801f004c01f80010056001c952814d001e00442734013807e001c0058315064a0b0c00880130516000c000802b0612) (ReplayFast.packedGroup 0 0x34008800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29602 : (runProg 6 (evenMask 217) (s29602,get4 s29602 0) p29602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h64 h72 h76 h79 h80 h84 h103 h108 h112 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u80 Z777 80)
  have u78 := (R (R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80) u112 112)
  have u96 := (R (R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80) u112 112)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u96 (R u93 (R u78 Z1529 78) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1170,Z5474,Z1170,Z1170⟩,⟨(R u8 Z2049 8),Z6280,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2864 u64 64),Z7742,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4322,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1354 u94 94),Z5591,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2316 109),Z6704,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3003⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4604 u112 112),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1507 29),Z5754,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2555 113),(R Z6889 u7 7),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z994,(R Z5350 u84 84),Z994,Z994⟩,⟨(R u108 Z1849 108),Z5871,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2748,Z7320,Z2748,Z2748⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1196,(R Z5502 u112 112),Z1196,Z1196⟩,⟨Z2133,(R (R Z6448 u64 64) u128 128),Z2133,Z2133⟩,(R Z2890 u128 128)⟩,⟨⟨(R u78 Z290 78),Z4376,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1388,(R Z5633 u112 112),Z1388,Z1388⟩,⟨(R u109 Z2361 109),(R (R (R Z6747 u7 7) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3034⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4688,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5796,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u113 Z2603 113),(R Z7041 u7 7),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3326⟩,⟨⟨Z1014,(R Z5381 u84 84),Z1014,Z1014⟩,⟨Z1871,Z6024,Z1871,Z1871⟩,⟨Z2775,Z7489,Z2775,Z2775⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4254 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1229 96),(R Z5527 u112 112),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2203,Z6524,Z2203,Z2203⟩,Z2961⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z4446,(R (R u8 (R Z377 u7 7) 8) u16 16),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨Z1412,Z5650,Z1412,Z1412⟩,⟨(R u49 Z2502 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3054⟩,⟨⟨Z906,Z4722,Z906,Z906⟩,⟨Z1736,Z5813,Z1736,Z1736⟩,⟨Z2647,(R Z7096 u7 7),Z2647,Z2647⟩,Z3434⟩,⟨⟨Z1105,(R Z5406 u84 84),Z1105,Z1105⟩,⟨Z1954,(R Z6108 u7 7),Z1954,Z1954⟩,⟨Z2796,(R (R Z7577 u64 64) u128 128),Z2796,Z2796⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4294 u84 84) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1315,Z5571,Z1315,Z1315⟩,⟨Z2241,Z6612,Z2241,Z2241⟩,Z2986⟩,⟨⟨(R u78 Z503 78),Z4505,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1463 u76 76) u84 84),Z5691,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u113 Z2521 113),Z6839,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3100 u128 128)⟩,⟨⟨Z959,(R Z5325 u84 84),Z959,Z959⟩,⟨(R Z1814 u103 103),(R Z5854 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2676 u84 84),(R (R (R Z7127 u7 7) u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3512⟩,⟨⟨Z1133,Z5428,Z1133,Z1133⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),Z6188,(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,⟨Z2835,(R (R Z7681 u64 64) u128 128),Z2835,Z2835⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3845,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1175,Z5480,Z1175,Z1175⟩,⟨(R (R Z2079 u72 72) u103 103),Z6356,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2869,Z7770,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z226 65),Z4344,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1359 u94 94),Z5596,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2322 109),Z6719,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3011⟩,⟨⟨(R u12 Z579 12),Z4620,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5770,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2575,Z6930,Z2575,Z2575⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z998,(R Z5357 u84 84),Z998,Z998⟩,⟨(R u108 Z1853 108),Z5964,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2755,Z7340,Z2755,Z2755⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1200,Z5507,Z1200,Z1200⟩,⟨(R Z2158 u44 44),Z6464,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4400,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1393,Z5637,Z1393,Z1393⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6763 u64 64) u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3041⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4700 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5800,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R Z7055 u7 7),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3335⟩,⟨⟨(R u29 Z1050 29),(R Z5386 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1920 u103 103),Z6052,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,Z7501,Z2779,Z2779⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4262 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5531,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6548,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z2967⟩,⟨⟨(R u65 Z434 65),Z4458,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1417,Z5669,Z1417,Z1417⟩,⟨(R u113 Z2508 113),Z6812,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z927,Z4730,Z927,Z927⟩,⟨Z1759,(R Z5838 u112 112),Z1759,Z1759⟩,⟨Z2651,(R Z7107 u7 7),Z2651,Z2651⟩,Z3463⟩,⟨⟨Z1116,(R (R Z5410 u84 84) u112 112),Z1116,Z1116⟩,⟨Z1963,(R Z6128 u7 7),Z1963,Z1963⟩,⟨(R u39 Z2803 39),(R (R Z7611 u64 64) u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4298 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1328,Z5575,Z1328,Z1328⟩,⟨(R u108 Z2282 108),(R (R Z6628 u64 64) u128 128),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z2990⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4512,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u29 Z1473 29),Z5696,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2525 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z980,(R Z5331 u84 84),Z980,Z980⟩,⟨Z1819,Z5858,Z1819,Z1819⟩,⟨(R Z2680 u84 84),(R (R (R Z7162 u7 7) u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3533⟩,⟨⟨(R Z1142 u94 94),Z5437,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u39 Z2032 39),Z6212,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2839 u103 103),Z7691,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1180,Z5493,Z1180,Z1180⟩,⟨(R u45 Z2084 45),Z6412,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2876,(R (R Z7807 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z239 65),Z4358,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,Z5614,Z1369,Z1369⟩,⟨Z2329,(R Z6732 u7 7),Z2329,Z2329⟩,Z3023⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4662,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5780 u112 112),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2579 49),Z6966,(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3258 u128 128)⟩,⟨⟨Z1002,(R Z5362 u84 84),Z1002,Z1002⟩,⟨(R u108 Z1858 108),Z5988,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2764,(R (R Z7352 u64 64) u128 128),Z2764,Z2764⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1205,(R Z5516 u112 112),Z1205,Z1205⟩,⟨(R u108 Z2165 108),Z6484,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z2942⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4414,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1400,Z5641,Z1400,Z1400⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),Z6770,(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,Z3045⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4706 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5805,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7062 u7 7),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3363⟩,⟨⟨(R u93 Z1077 93),(R Z5397 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1935,Z6068,Z1935,Z1935⟩,⟨Z2783,(R (R Z7521 u64 64) u128 128),Z2783,Z2783⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4273 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1281 93),(R Z5554 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2221 108),Z6564,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z2975⟩,⟨⟨Z459,Z4478,Z459,Z459⟩,⟨(R u12 Z1427 12),Z5674,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u113 Z2512 113),Z6821,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3082⟩,⟨⟨(R Z932 u84 84),(R Z5315 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1763,(R Z5846 u112 112),Z1763,Z1763⟩,⟨Z2659,(R Z7114 u7 7),Z2659,Z2659⟩,Z3488⟩,⟨⟨Z1120,(R Z5414 u84 84),Z1120,Z1120⟩,⟨Z1972,(R Z6148 u7 7),Z1972,Z1972⟩,⟨Z2815,Z7637,Z2815,Z2815⟩,Z3762⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z4308 u84 84),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1336,(R Z5579 u112 112),Z1336,Z1336⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),Z6668,(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,Z2994⟩,⟨⟨(R u12 Z522 12),(R Z4572 u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1489 93),(R Z5700 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2531 49),Z6857,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3158⟩,⟨⟨(R Z984 u84 84),(R Z5337 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1825,Z5862,Z1825,Z1825⟩,⟨(R u113 Z2714 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3543⟩,⟨⟨(R Z1147 u94 94),Z5442,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u39 Z2038 39),(R (R Z6232 u64 64) u128 128),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2844,(R (R Z7711 u64 64) u128 128),Z2844,Z2844⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1187,Z5497,Z1187,Z1187⟩,⟨(R u109 Z2115 109),Z6432,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2885,(R (R Z7836 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨(R u8 Z263 8),Z4366,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1383,Z5621,Z1383,Z1383⟩,⟨(R u45 Z2334 45),(R Z6737 u7 7),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3030⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4672,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u93 Z1590 93),Z5784,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),Z7011,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3263⟩,⟨⟨Z1006,(R (R Z5377 u84 84) u112 112),Z1006,Z1006⟩,⟨(R u108 Z1862 108),Z6008,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2771,(R (R Z7387 u64 64) u128 128),Z2771,Z2771⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1214,Z5522,Z1214,Z1214⟩,⟨(R u108 Z2178 108),Z6500,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z2952⟩,⟨⟨(R u8 Z369 8),Z4420,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1408,(R Z5645 u112 112),Z1408,Z1408⟩,⟨(R u49 Z2490 49),Z6793,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3049⟩,⟨⟨Z883,Z4712,Z883,Z883⟩,⟨Z1730,(R Z5809 u112 112),Z1730,Z1730⟩,⟨Z2642,(R Z7084 u7 7),Z2642,Z2642⟩,Z3397⟩,⟨⟨Z1095,(R Z5402 u84 84),Z1095,Z1095⟩,⟨Z1941,Z6088,Z1941,Z1941⟩,⟨Z2787,Z7568,Z2787,Z2787⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4277 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R Z5567 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2225 108),Z6592,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z2982⟩,⟨⟨(R u78 Z491 78),(R Z4495 u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u96 Z1440 96),Z5678,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u113 Z2516 113),Z6831,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u108 Z3092 108)⟩,⟨⟨Z941,(R Z5321 u84 84),Z941,Z941⟩,⟨Z1799,Z5850,Z1799,Z1799⟩,⟨Z2666,(R Z7120 u7 7),Z2666,Z2666⟩,Z3498⟩,⟨⟨Z1125,Z5418,Z1125,Z1125⟩,⟨Z1976,(R Z6164 u7 7),Z1976,Z1976⟩,⟨Z2822,Z7661,Z2822,Z2822⟩,Z3767⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4312 u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1347,Z5583,Z1347,Z1347⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z6688 u64 64) u128 128),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z2998⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4584,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),Z5704,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2551 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3182 u64 64)⟩,⟨⟨Z990,(R Z5345 u84 84),Z990,Z990⟩,⟨Z1834,(R Z5866 u112 112),Z1834,Z1834⟩,⟨Z2734,(R (R Z7289 u64 64) u128 128),Z2734,Z2734⟩,Z3564⟩,⟨⟨Z1153,Z5451,Z1153,Z1153⟩,⟨Z2044,Z6256,Z2044,Z2044⟩,⟨Z2853,(R (R Z7731 u64 64) u128 128),Z2853,Z2853⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1171 u7 7),(R Z5476 u112 112),(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨(R u8 Z2050 8),Z6284,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2865 u64 64),Z7743,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4324,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1355 u94 94),Z5592,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2318 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3005⟩,⟨⟨(R u12 Z567 12),Z4608,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1509 29),(R Z5756 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2556 113),(R Z6890 u7 7),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z995,(R Z5351 u84 84),Z995,Z995⟩,⟨Z1850,Z5872,Z1850,Z1850⟩,⟨Z2749,Z7330,Z2749,Z2749⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1197,Z5504,Z1197,Z1197⟩,⟨Z2136,Z6452,Z2136,Z2136⟩,(R Z2891 u128 128)⟩,⟨⟨(R u78 Z291 78),Z4386,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1389,Z5634,Z1389,Z1389⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6753,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3035⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R Z4694 u112 112),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5797 u112 112),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u113 Z2604 113),(R Z7042 u7 7),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3327⟩,⟨⟨Z1015,(R Z5383 u84 84),Z1015,Z1015⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6028 u64 64) u128 128),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2776,Z7490,Z2776,Z2776⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4256 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1231,Z5528,Z1231,Z1231⟩,⟨Z2205,Z6528,Z2205,Z2205⟩,Z2962⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),(R Z4450 u112 112),(R (R u8 (R Z378 u7 7) 8) u16 16),(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1413,Z5651,Z1413,Z1413⟩,⟨(R u49 Z2505 49),Z6806,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3056⟩,⟨⟨Z907,Z4724,Z907,Z907⟩,⟨Z1737,Z5814,Z1737,Z1737⟩,⟨Z2648,(R Z7099 u7 7),Z2648,Z2648⟩,Z3439⟩,⟨⟨Z1108,(R Z5407 u84 84),Z1108,Z1108⟩,⟨Z1957,(R Z6116 u7 7),Z1957,Z1957⟩,⟨(R u39 Z2797 39),Z7582,(R u39 Z2797 39),(R u39 Z2797 39)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4295 u84 84) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,(R Z5572 u112 112),Z1321,Z1321⟩,⟨(R u108 Z2270 108),Z6616,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z2987⟩,⟨⟨(R u78 Z504 78),Z4506,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1468 29),Z5692,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2522,Z6840,Z2522,Z2522⟩,Z3105⟩,⟨⟨Z960,(R Z5326 u84 84),Z960,Z960⟩,⟨Z1815,(R Z5855 u112 112),Z1815,Z1815⟩,⟨(R Z2677 u84 84),(R Z7147 u7 7),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3527⟩,⟨⟨Z1134,Z5429,Z1134,Z1134⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),Z6192,(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,⟨(R Z2836 u103 103),(R (R Z7686 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1177,(R Z5489 u112 112),Z1177,Z1177⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z6400 u64 64) u128 128),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2870,Z7771,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z227 65),(R Z4350 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,Z5597,Z1360,Z1360⟩,⟨(R u109 Z2323 109),Z6720,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3012⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4655 u112 112),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1566 29),(R Z5774 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),Z6947,(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z999,(R (R Z5358 u84 84) u112 112),Z999,Z999⟩,⟨(R u108 Z1855 108),Z5968,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2757,Z7341,Z2757,Z2757⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1201,Z5508,Z1201,Z1201⟩,⟨(R Z2159 u44 44),Z6472,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4402 u112 112),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1394,(R Z5638 u112 112),Z1394,Z1394⟩,⟨(R u109 Z2420 109),Z6767,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3042⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4702 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5801,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R Z7056 u7 7),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3337⟩,⟨⟨(R u29 Z1051 29),(R Z5387 u84 84),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1924,Z6056,Z1924,Z1924⟩,⟨Z2780,Z7506,Z2780,Z2780⟩,Z3697⟩⟩,⟨⟨⟨Z88,(R Z4264 u84 84),Z88,Z88⟩,⟨Z1254,Z5542,Z1254,Z1254⟩,⟨(R (R Z2214 u44 44) u47 47),Z6552,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z2968⟩,⟨⟨(R u65 Z440 65),Z4462,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1421 12),Z5670,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u113 Z2509 113),(R (R Z6817 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨Z929,Z4732,Z929,Z929⟩,⟨Z1760,(R Z5843 u112 112),Z1760,Z1760⟩,⟨Z2652,(R Z7108 u7 7),Z2652,Z2652⟩,Z3464⟩,⟨⟨Z1117,(R (R Z5411 u84 84) u112 112),Z1117,Z1117⟩,⟨Z1966,(R Z6132 u7 7),Z1966,Z1966⟩,⟨(R u39 Z2804 39),(R (R Z7622 u64 64) u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4300 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1329,Z5576,Z1329,Z1329⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),Z6656,(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,Z2991⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4556,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u29 Z1474 29),Z5697,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2526 49),Z6848,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z981,(R Z5334 u84 84),Z981,Z981⟩,⟨Z1821,Z5859,Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R (R (R Z7169 u7 7) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3538⟩,⟨⟨(R Z1143 u94 94),(R Z5438 u112 112),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u39 Z2033 39),Z6216,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2840,Z7692,Z2840,Z2840⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3855,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1181,(R Z5494 u112 112),Z1181,Z1181⟩,⟨(R u45 Z2089 45),Z6416,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2878,(R (R Z7811 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z244 u77 77),Z4360,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1370,Z5616,Z1370,Z1370⟩,⟨(R u45 Z2330 45),(R Z6734 u7 7),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3026⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4666,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5781 u112 112),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u49 Z2586 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z3259 u128 128)⟩,⟨⟨Z1003,(R Z5373 u84 84),Z1003,Z1003⟩,⟨(R u108 Z1859 108),Z5992,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2768,Z7374,Z2768,Z2768⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u8 Z1207 8),Z5517,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2172,Z6488,Z2172,Z2172⟩,Z2946⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4416,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1401,Z5642,Z1401,Z1401⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z6771,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,Z3046⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4707 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5806,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2626,(R Z7066 u7 7),Z2626,Z2626⟩,Z3392⟩,⟨⟨(R u93 Z1082 93),(R (R Z5398 u84 84) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,Z6072,Z1936,Z1936⟩,⟨Z2784,(R (R Z7545 u64 64) u128 128),Z2784,Z2784⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4274 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),Z5555,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2222 108),(R (R Z6568 u64 64) u128 128),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z2976⟩,⟨⟨(R u12 Z462 12),Z4486,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1428,(R Z5675 u112 112),Z1428,Z1428⟩,⟨(R u113 Z2513 113),Z6823,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u108 Z3086 108)⟩,⟨⟨(R Z933 u84 84),(R Z5317 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1765,Z5847,Z1765,Z1765⟩,⟨Z2660,(R Z7115 u7 7),Z2660,Z2660⟩,Z3489⟩,⟨⟨Z1121,(R Z5415 u84 84),Z1121,Z1121⟩,⟨Z1973,(R Z6152 u7 7),Z1973,Z1973⟩,⟨Z2817,Z7641,Z2817,Z2817⟩,Z3763⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4309 u84 84),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1337,(R Z5580 u112 112),Z1337,Z1337⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R Z6672 u64 64) u128 128),(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,Z2995⟩,⟨⟨(R u15 Z531 15),Z4573,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1490 93),(R Z5701 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2532 49),Z6858,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z985 u84 84),(R Z5338 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1828,(R Z5863 u112 112),Z1828,Z1828⟩,⟨(R u113 Z2719 113),Z7240,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3545⟩,⟨⟨Z1148,Z5445,Z1148,Z1148⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6244,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2846,(R (R Z7722 u64 64) u128 128),Z2846,Z2846⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1190,(R Z5499 u112 112),Z1190,Z1190⟩,⟨(R u109 Z2116 109),Z6436,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2887 u128 128),(R (R Z7842 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u78 Z281 78),Z4368,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1384,Z5622,Z1384,Z1384⟩,⟨(R u45 Z2335 45),(R Z6740 u7 7),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3031⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R Z4675 u112 112),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u93 Z1592 93),Z5785,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3318⟩,⟨⟨Z1007,(R Z5378 u84 84),Z1007,Z1007⟩,⟨Z1863,Z6012,Z1863,Z1863⟩,⟨Z2772,(R (R Z7394 u64 64) u128 128),Z2772,Z2772⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1217 8),Z5523,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2182,Z6512,Z2182,Z2182⟩,Z2953⟩,⟨⟨(R u8 Z372 8),Z4422,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1409,(R Z5646 u112 112),Z1409,Z1409⟩,⟨(R u49 Z2495 49),Z6794,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3050⟩,⟨⟨Z894,Z4716,Z894,Z894⟩,⟨Z1733,(R Z5810 u112 112),Z1733,Z1733⟩,⟨Z2644,(R Z7089 u7 7),Z2644,Z2644⟩,Z3399⟩,⟨⟨Z1096,(R (R Z5403 u84 84) u112 112),Z1096,Z1096⟩,⟨Z1943,Z6092,Z1943,Z1943⟩,⟨(R u39 Z2790 39),Z7570,(R u39 Z2790 39),(R u39 Z2790 39)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4278 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1304,Z5568,Z1304,Z1304⟩,⟨Z2233,Z6596,Z2233,Z2233⟩,Z2983⟩,⟨⟨(R u78 Z492 78),(R Z4496 u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1443,Z5679,Z1443,Z1443⟩,⟨(R u113 Z2517 113),Z6833,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3093⟩,⟨⟨Z942,(R (R Z5322 u84 84) u112 112),Z942,Z942⟩,⟨Z1800,Z5851,Z1800,Z1800⟩,⟨Z2668,(R Z7122 u7 7),Z2668,Z2668⟩,Z3500⟩,⟨⟨Z1127,Z5419,Z1127,Z1127⟩,⟨(R u39 Z1983 39),(R (R (R Z6168 u7 7) u64 64) u128 128),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2828,Z7662,Z2828,Z2828⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4314,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1348,Z5584,Z1348,Z1348⟩,⟨(R u109 Z2313 109),Z6692,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2999⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4588,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1497 93),Z5705,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3183⟩,⟨⟨Z991,(R Z5346 u84 84),Z991,Z991⟩,⟨Z1837,(R Z5867 u112 112),Z1837,Z1837⟩,⟨Z2736,Z7308,Z2736,Z2736⟩,Z3566⟩,⟨⟨Z1155,Z5452,Z1155,Z1155⟩,⟨(R u8 Z2045 8),Z6264,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2856,(R (R Z7732 u64 64) u128 128),Z2856,Z2856⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3842,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1172 u7 7),Z5477,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z2068,Z6288,Z2068,Z2068⟩,⟨(R Z2866 u64 64),(R (R Z7747 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z218 u7 7) u13 13),Z4332,(R (R Z218 u7 7) u13 13),(R (R Z218 u7 7) u13 13)⟩,⟨(R Z1356 u94 94),(R Z5593 u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2319 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3006⟩,⟨⟨(R u12 Z568 12),Z4614,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1553,Z5757,Z1553,Z1553⟩,⟨(R u113 Z2557 113),(R Z6893 u7 7),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z3209 u94 94)⟩,⟨⟨Z996,(R Z5353 u84 84),Z996,Z996⟩,⟨Z1851,Z5956,Z1851,Z1851⟩,⟨Z2750,(R (R Z7331 u64 64) u128 128),Z2750,Z2750⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1198,Z5505,Z1198,Z1198⟩,⟨Z2144,Z6456,Z2144,Z2144⟩,(R Z2892 u128 128)⟩,⟨⟨(R u78 Z293 78),Z4394,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1390,Z5635,Z1390,Z1390⟩,⟨(R u109 Z2363 109),Z6756,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3037⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R Z4696 u112 112),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5798,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u113 Z2605 113),(R Z7045 u7 7),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3331⟩,⟨⟨Z1042,(R Z5384 u84 84),Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R Z6032 u7 7),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,Z7495,Z2777,Z2777⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4258 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z1236 96),Z5529,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2209,(R (R Z6532 u64 64) u128 128),Z2209,Z2209⟩,Z2964⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4451 u112 112),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1415,Z5652,Z1415,Z1415⟩,⟨(R u113 Z2506 113),Z6807,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3061⟩,⟨⟨Z908,Z4726,Z908,Z908⟩,⟨Z1749,Z5815,Z1749,Z1749⟩,⟨Z2649,(R Z7101 u7 7),Z2649,Z2649⟩,Z3460⟩,⟨⟨Z1111,(R (R Z5408 u84 84) u112 112),Z1111,Z1111⟩,⟨Z1960,(R Z6120 u7 7),Z1960,Z1960⟩,⟨(R u39 Z2801 39),(R (R Z7587 u64 64) u128 128),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4296 u84 84) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,Z5573,Z1322,Z1322⟩,⟨(R u108 Z2271 108),Z6620,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z2988⟩,⟨⟨(R Z509 u76 76),Z4509,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1469 29),(R Z5693 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2523 49),Z6842,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z962,(R Z5328 u84 84),Z962,Z962⟩,⟨(R Z1817 u103 103),(R Z5856 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2678 u84 84),(R Z7149 u7 7),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3528⟩,⟨⟨Z1137,Z5430,Z1137,Z1137⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u47 47),Z6196,(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R u39 (R Z2003 u7 7) 39) u47 47)⟩,⟨(R Z2837 u103 103),(R (R Z7687 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1178,Z5490,Z1178,Z1178⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z6404,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2872,(R (R Z7775 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z232 65),(R Z4352 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1362,Z5608,Z1362,Z1362⟩,⟨(R u109 Z2325 109),Z6726,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3017⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4656 u112 112),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5775,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2577 49),Z6948,(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z3237 u47 47)⟩,⟨⟨Z1000,(R Z5360 u84 84),Z1000,Z1000⟩,⟨Z1856,Z5980,Z1856,Z1856⟩,⟨Z2762,(R (R Z7342 u64 64) u128 128),Z2762,Z2762⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1202,Z5509,Z1202,Z1202⟩,⟨(R Z2160 u44 44),Z6476,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4404 u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1395,Z5639,Z1395,Z1395⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6768,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,Z3043⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4703 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5802 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R Z7057 u7 7),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3339⟩,⟨⟨(R u93 Z1070 93),(R Z5388 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1925,Z6060,Z1925,Z1925⟩,⟨Z2781,(R (R Z7511 u64 64) u128 128),Z2781,Z2781⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4266 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1255 29),(R Z5546 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2218 108),Z6556,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z2970⟩,⟨⟨(R u65 Z446 65),Z4466,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1422,Z5671,Z1422,Z1422⟩,⟨(R u113 Z2510 113),Z6818,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3080⟩,⟨⟨(R Z930 u84 84),(R Z5313 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1761,(R Z5844 u112 112),Z1761,Z1761⟩,⟨Z2653,(R Z7110 u7 7),Z2653,Z2653⟩,Z3465⟩,⟨⟨Z1118,(R Z5412 u84 84),Z1118,Z1118⟩,⟨Z1969,(R Z6136 u7 7),Z1969,Z1969⟩,⟨(R u39 Z2807 39),(R (R Z7632 u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3760⟩⟩,⟨⟨⟨Z139,(R Z4302 u84 84),Z139,Z139⟩,⟨Z1330,(R Z5577 u112 112),Z1330,Z1330⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6660,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,Z2992⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4564,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u29 Z1477 29),(R Z5698 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2528 49),Z6850,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z982,(R (R Z5335 u84 84) u112 112),Z982,Z982⟩,⟨Z1822,Z5860,Z1822,Z1822⟩,⟨(R u113 Z2708 113),Z7180,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3540⟩,⟨⟨(R Z1145 u94 94),Z5439,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6224,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2841,Z7706,Z2841,Z2841⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1184,Z5495,Z1184,Z1184⟩,⟨Z2107,Z6420,Z2107,Z2107⟩,⟨Z2879,(R (R Z7816 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z247,Z4362,Z247,Z247⟩,⟨Z1380,Z5619,Z1380,Z1380⟩,⟨(R u45 Z2331 45),(R Z6735 u7 7),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3028⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4668,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5782 u112 112),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u49 Z2587 49),Z6987,(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1004,(R Z5375 u84 84),Z1004,Z1004⟩,⟨Z1860,Z5996,Z1860,Z1860⟩,⟨Z2769,Z7375,Z2769,Z2769⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1211 8),Z5519,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u108 Z2176 108),(R (R Z6492 u64 64) u128 128),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z2947⟩,⟨⟨(R u8 Z365 8),Z4417,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1406,(R Z5643 u112 112),Z1406,Z1406⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6777,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3047⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4708 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5807 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R (R (R Z7067 u7 7) u64 64) u128 128),Z2628,Z2628⟩,Z3393⟩,⟨⟨(R u93 Z1083 93),(R Z5399 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,Z6080,Z1937,Z1937⟩,⟨Z2785,(R (R Z7556 u64 64) u128 128),Z2785,Z2785⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4275 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),Z5557,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2223 108),Z6572,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z2978⟩,⟨⟨(R u12 Z473 12),Z4492,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u12 Z1429 12),Z5676,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u113 Z2514 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3087⟩,⟨⟨Z934,(R Z5318 u84 84),Z934,Z934⟩,⟨(R u39 Z1770 39),Z5848,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2662,(R Z7116 u7 7),Z2662,Z2662⟩,Z3491⟩,⟨⟨Z1122,(R Z5416 u84 84),Z1122,Z1122⟩,⟨Z1974,(R Z6156 u7 7),Z1974,Z1974⟩,⟨Z2818,(R (R Z7642 u64 64) u128 128),Z2818,Z2818⟩,Z3764⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4310 u84 84),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1341,Z5581,Z1341,Z1341⟩,⟨(R u45 Z2298 45),Z6676,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2996⟩,⟨⟨Z554,Z4576,Z554,Z554⟩,⟨(R u93 Z1492 93),Z5702,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),Z6860,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z986 u84 84),(R Z5339 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1830,(R Z5864 u112 112),Z1830,Z1830⟩,⟨(R u113 Z2720 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3547⟩,⟨⟨Z1149,Z5448,Z1149,Z1149⟩,⟨(R u39 (R u8 Z2040 8) 39),Z6248,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨Z2847,(R (R Z7726 u64 64) u128 128),Z2847,Z2847⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1193,(R Z5500 u112 112),Z1193,Z1193⟩,⟨(R u109 Z2121 109),Z6440,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2888 u128 128),(R (R Z7848 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u78 Z282 78),Z4370,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1385,Z5623,Z1385,Z1385⟩,⟨(R u45 Z2337 45),(R Z6742 u7 7),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3032⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R Z4676 u112 112),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u93 Z1594 93),Z5787,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2591 49),Z7022,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3321⟩,⟨⟨Z1008,(R Z5379 u84 84),Z1008,Z1008⟩,⟨(R u108 Z1864 108),Z6016,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2773,(R (R Z7396 u64 64) u128 128),Z2773,Z2773⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3958,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1220 8),Z5525,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2187,Z6516,Z2187,Z2187⟩,Z2958⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z4434,(R (R u8 (R Z374 u7 7) 8) u16 16),(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1410,Z5648,Z1410,Z1410⟩,⟨(R u49 Z2499 49),Z6795,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3051⟩,⟨⟨Z900,Z4717,Z900,Z900⟩,⟨Z1734,Z5811,Z1734,Z1734⟩,⟨Z2645,(R (R (R Z7094 u7 7) u64 64) u128 128),Z2645,Z2645⟩,Z3432⟩,⟨⟨Z1098,(R Z5404 u84 84),Z1098,Z1098⟩,⟨Z1948,Z6096,Z1948,Z1948⟩,⟨(R u39 Z2793 39),Z7572,(R u39 Z2793 39),(R u39 Z2793 39)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4280 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,Z5569,Z1307,Z1307⟩,⟨Z2234,(R (R Z6600 u64 64) u128 128),Z2234,Z2234⟩,Z2984⟩,⟨⟨Z495,Z4498,Z495,Z495⟩,⟨(R u96 Z1446 96),(R Z5688 u112 112),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u113 Z2518 113),Z6834,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u108 Z3094 108)⟩,⟨⟨Z944,(R Z5323 u84 84),Z944,Z944⟩,⟨Z1801,Z5852,Z1801,Z1801⟩,⟨Z2671,(R Z7123 u7 7),Z2671,Z2671⟩,Z3505⟩,⟨⟨Z1128,Z5425,Z1128,Z1128⟩,⟨(R u39 Z1989 39),Z6172,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2831,(R (R Z7666 u64 64) u128 128),Z2831,Z2831⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4318,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1349,Z5585,Z1349,Z1349⟩,⟨(R u109 Z2314 109),Z6696,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3000⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4596,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),Z5706,(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R u113 Z2553 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3201⟩,⟨⟨Z992,(R (R Z5347 u84 84) u112 112),Z992,Z992⟩,⟨Z1845,(R Z5868 u112 112),Z1845,Z1845⟩,⟨Z2742,Z7309,Z2742,Z2742⟩,Z3575⟩,⟨⟨Z1157,Z5453,Z1157,Z1157⟩,⟨(R u8 Z2046 8),Z6272,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2859,Z7733,Z2859,Z2859⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3843,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1173 u7 7),Z5479,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R Z6292 u64 64) u128 128),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2867,Z7754,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z221 65),Z4336,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1358 u94 94),Z5595,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2320 109),(R Z6713 u7 7),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3009⟩,⟨⟨(R u12 Z573 12),Z4616,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1564 29),Z5759,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),(R (R (R Z6900 u7 7) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3211⟩,⟨⟨Z997,(R Z5354 u84 84),Z997,Z997⟩,⟨(R u108 Z1852 108),(R Z5960 u7 7),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2754,Z7332,Z2754,Z2754⟩,Z3596⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨Z1199,Z5506,Z1199,Z1199⟩,⟨Z2156,Z6460,Z2156,Z2156⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z296 u72 72),Z4396,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1391,Z5636,Z1391,Z1391⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6761,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3038⟩,⟨⟨Z830,(R Z4698 u112 112),Z830,Z830⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5799,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R (R (R Z7052 u7 7) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3333⟩,⟨⟨(R u29 Z1044 29),(R (R Z5385 u84 84) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z6040,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R (R Z7500 u64 64) u128 128),Z2778,Z2778⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4260 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1242 96),Z5530,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6536,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z2965⟩,⟨⟨(R u1 Z421 1),(R Z4452 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u12 Z1416 12),(R Z5667 u112 112),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u113 Z2507 113),Z6810,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3067⟩,⟨⟨Z926,Z4728,Z926,Z926⟩,⟨Z1750,Z5816,Z1750,Z1750⟩,⟨Z2650,(R (R (R Z7106 u7 7) u64 64) u128 128),Z2650,Z2650⟩,Z3462⟩,⟨⟨Z1114,(R (R Z5409 u84 84) u112 112),Z1114,Z1114⟩,⟨Z1962,(R Z6124 u7 7),Z1962,Z1962⟩,⟨Z2802,(R (R Z7604 u64 64) u128 128),Z2802,Z2802⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4297 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,Z5574,Z1327,Z1327⟩,⟨(R u108 Z2276 108),Z6624,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z2989⟩,⟨⟨Z512,Z4510,Z512,Z512⟩,⟨(R u29 Z1470 29),Z5694,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2524 49),Z6845,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z979,(R Z5330 u84 84),Z979,Z979⟩,⟨Z1818,Z5857,Z1818,Z1818⟩,⟨(R Z2679 u84 84),(R (R (R Z7151 u7 7) u64 64) u128 128),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3531⟩,⟨⟨Z1140,Z5434,Z1140,Z1140⟩,⟨Z2030,Z6200,Z2030,Z2030⟩,⟨(R Z2838 u103 103),Z7689,(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3850,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1179,Z5492,Z1179,Z1179⟩,⟨(R (R Z2082 u72 72) u112 112),Z6408,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2873,(R (R Z7786 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z233 65),Z4356,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1368,(R Z5612 u112 112),Z1368,Z1368⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3018⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4660,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1568 29),(R Z5779 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2578 49),Z6959,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3254⟩,⟨⟨Z1001,(R Z5361 u84 84),Z1001,Z1001⟩,⟨Z1857,Z5984,Z1857,Z1857⟩,⟨Z2763,Z7345,Z2763,Z2763⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u8 Z1204 8),Z5515,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2162 u44 44),Z6480,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4410,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1396,Z5640,Z1396,Z1396⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6769,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3044⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4704 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5804,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7060 u7 7),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3341⟩,⟨⟨(R u93 Z1076 93),(R Z5389 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1930,Z6064,Z1930,Z1930⟩,⟨Z2782,Z7516,Z2782,Z2782⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4268 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1260 29),Z5549,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u108 Z2219 108),Z6560,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z2973⟩,⟨⟨(R Z455 u77 77),Z4468,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u12 Z1423 12),Z5673,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u113 Z2511 113),Z6819,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u108 Z3081 108)⟩,⟨⟨(R Z931 u84 84),(R Z5314 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1762,(R Z5845 u112 112),Z1762,Z1762⟩,⟨Z2654,(R Z7112 u7 7),Z2654,Z2654⟩,Z3467⟩,⟨⟨Z1119,(R Z5413 u84 84),Z1119,Z1119⟩,⟨Z1971,(R Z6140 u7 7),Z1971,Z1971⟩,⟨Z2809,Z7635,Z2809,Z2809⟩,Z3761⟩⟩,⟨⟨⟨Z141,(R Z4306 u84 84),Z141,Z141⟩,⟨Z1335,(R Z5578 u112 112),Z1335,Z1335⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6664,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,Z2993⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4571 u112 112),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5699 u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2530 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z983 u84 84),(R Z5336 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1824,Z5861,Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R (R Z7187 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3542⟩,⟨⟨(R Z1146 u94 94),Z5441,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6228,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2843,Z7707,Z2843,Z2843⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1186,Z5496,Z1186,Z1186⟩,⟨(R u109 Z2110 109),Z6428,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2882,(R (R Z7817 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u8 Z250 8),Z4364,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1381,(R Z5620 u112 112),Z1381,Z1381⟩,⟨(R u45 Z2332 45),(R Z6736 u7 7),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3029⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4670,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5783,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2588 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1005,(R Z5376 u84 84),Z1005,Z1005⟩,⟨(R u108 Z1861 108),Z6000,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2770,(R (R Z7376 u64 64) u128 128),Z2770,Z2770⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1213 8),Z5520,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2177 108),Z6496,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z2950⟩,⟨⟨(R u8 Z366 8),Z4418,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1407,(R Z5644 u112 112),Z1407,Z1407⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R Z6778 u64 64) u128 128),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,Z3048⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4709,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R Z5808 u112 112),Z1723,Z1723⟩,⟨Z2640,(R Z7083 u7 7),Z2640,Z2640⟩,Z3395⟩,⟨⟨Z1091,(R Z5401 u84 84),Z1091,Z1091⟩,⟨Z1940,Z6084,Z1940,Z1940⟩,⟨Z2786,Z7567,Z2786,Z2786⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4276 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),Z5558,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2224 108),Z6580,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z2979⟩,⟨⟨(R u12 Z475 12),(R Z4494 u112 112),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1433 12),Z5677,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u113 Z2515 113),Z6829,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u108 Z3088 108)⟩,⟨⟨Z936,(R Z5320 u84 84),Z936,Z936⟩,⟨Z1789,Z5849,Z1789,Z1789⟩,⟨Z2665,(R (R (R Z7117 u7 7) u64 64) u128 128),Z2665,Z2665⟩,Z3495⟩,⟨⟨Z1124,(R Z5417 u84 84),Z1124,Z1124⟩,⟨Z1975,(R Z6160 u7 7),Z1975,Z1975⟩,⟨Z2820,(R (R Z7659 u64 64) u128 128),Z2820,Z2820⟩,Z3765⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4311 u84 84),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1343,Z5582,Z1343,Z1343⟩,⟨(R u45 Z2299 45),Z6680,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2997⟩,⟨⟨Z558,Z4580,Z558,Z558⟩,⟨(R u93 Z1493 93),Z5703,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),Z6861,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3181 u64 64)⟩,⟨⟨Z988,(R Z5342 u84 84),Z988,Z988⟩,⟨Z1831,(R Z5865 u112 112),Z1831,Z1831⟩,⟨Z2731,(R (R Z7271 u64 64) u128 128),Z2731,Z2731⟩,Z3563⟩,⟨⟨Z1152,(R Z5449 u112 112),Z1152,Z1152⟩,⟨(R u8 Z2043 8),Z6252,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2852,(R (R Z7729 u64 64) u128 128),Z2852,Z2852⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1195,(R Z5501 u112 112),Z1195,Z1195⟩,⟨(R u109 Z2122 109),Z6444,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2889⟩,⟨⟨Z283,Z4374,Z283,Z283⟩,⟨Z1386,Z5624,Z1386,Z1386⟩,⟨(R u109 Z2360 109),(R Z6745 u7 7),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3033⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z4680,(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5788,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u113 Z2602 113),(R Z7037 u7 7),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3325⟩,⟨⟨Z1009,(R Z5380 u84 84),Z1009,Z1009⟩,⟨Z1867,Z6020,Z1867,Z1867⟩,⟨Z2774,(R (R Z7397 u64 64) u128 128),Z2774,Z2774⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4253 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1223 u32 32),Z5526,(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2189,Z6520,Z2189,Z2189⟩,Z2959⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z4442,(R (R u8 (R Z375 u7 7) 8) u16 16),(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨Z1411,Z5649,Z1411,Z1411⟩,⟨(R u49 Z2500 49),Z6800,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3052⟩,⟨⟨Z901,Z4720,Z901,Z901⟩,⟨Z1735,Z5812,Z1735,Z1735⟩,⟨Z2646,(R Z7095 u7 7),Z2646,Z2646⟩,Z3433⟩,⟨⟨Z1101,(R Z5405 u84 84),Z1101,Z1101⟩,⟨Z1953,(R (R Z6100 u64 64) u128 128),Z1953,Z1953⟩,⟨(R u39 Z2795 39),Z7576,(R u39 Z2795 39),(R u39 Z2795 39)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4288 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1309,Z5570,Z1309,Z1309⟩,⟨Z2235,Z6608,Z2235,Z2235⟩,Z2985⟩,⟨⟨(R u78 Z502 78),Z4502,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u96 Z1452 96),Z5689,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2519 113),(R (R Z6838 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u108 Z3098 108)⟩,⟨⟨Z957,(R Z5324 u84 84),Z957,Z957⟩,⟨(R Z1813 u103 103),(R Z5853 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2675,(R Z7124 u7 7),Z2675,Z2675⟩,Z3506⟩,⟨⟨Z1131,(R Z5426 u112 112),Z1131,Z1131⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),Z6184,(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,⟨(R Z2834 u103 103),(R (R Z7677 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4320,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1353,Z5586,Z1353,Z1353⟩,⟨(R u109 Z2315 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3002⟩,⟨⟨(R Z562 u76 76),(R Z4602 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1505 29),Z5707,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z993,(R Z5348 u84 84),Z993,Z993⟩,⟨(R u108 Z1846 108),Z5869,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2743,Z7318,Z2743,Z2743⟩,Z3589⟩,⟨⟨(R Z1169 u7 7),(R Z5468 u112 112),(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R u8 Z2048 8),Z6276,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2863,Z7735,Z2863,Z2863⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29602 ok29602)
