import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26415 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 98965710602256) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 127005875364007) (lf 137999715434504) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504451858438) (lf 6494001589552452780046) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 15503777959)) (node (node (lf 112709673787531) (lf 139648178307096) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957880799342247591950) (lf 11811553307) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898083468) (lf 17180917816) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577650871)) (node (node (lf 12013707411) (lf 95669054717996) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574676) (lf 1130531062973005892) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108007568553951430) (lf 1062957271447273528) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3490077)) (node (node (lf 1253401) (lf 139650057355316) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 891803990382395400) (lf 4094009373) (lf 4094009373)) (lf 17114603743) (lf 3539297))) (node (node (node (lf 11074117765) (lf 116557896908816) (lf 11074117765) (lf 11074117765)) (node (lf 3825606693) (lf 138004682096648) (lf 3825606693) (lf 3825606693)) (node (lf 4899528713) (lf 936830091722686484) (lf 4899528713) (lf 4899528713)) (lf 130307497500845)) (node (node (lf 7527046280383705464964) (lf 98966515908636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 17181139072) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 130855843250256) (lf 53331750395977) (lf 53331750395977)) (lf 1040507)) (node (node (lf 99516339626131) (lf 7822338316140471222316) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418967) (lf 1130534364192292972) (lf 135801968418967) (lf 135801968418967)) (lf 1549285556453179416) (lf 3522863)) (node (node (lf 1253526) (lf 109964048269376) (lf 1253526) (lf 1253526)) (node (lf 4228243487) (lf 140746078748680) (lf 4228243487) (lf 4228243487)) (lf 140752589652176) (lf 3342711))) (node (node (node (lf 11208351879) (lf 6641602569237720039448) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 1130531059214909452) (lf 11745452171) (lf 11745452171)) (node (lf 114362699792580) (lf 936831191234314262) (lf 114362699792580) (lf 114362699792580)) (lf 1990771)) (node (node (lf 96217938911367) (lf 117658213859356) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477585) (lf 1044926383417786406) (lf 4362477585) (lf 4362477585)) (node (lf 16309199059) (lf 7231871364596804927524) (lf 16309199059) (lf 16309199059)) (lf 70927023611969)) (node (node (lf 7822230218758660702340) (lf 100067235512366) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542169) (lf 891794094777597960) (lf 35737953542169) (lf 35737953542169)) (lf 1728715) (lf 3178821)) (node (node (lf 846763051944411276) (lf 7896161336625625464904) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 96718788228421268288241712) (lf 90169349013516) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 7852630117) (lf 7379382255796850196496))) (node (node (node (lf 11476770955) (lf 7822239225953552613400) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 1130533258372415502) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 130853024677926) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443547861)) (node (node (lf 44533509398541) (lf 9371765731446508404766) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308953267) (lf 138001863180344) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 891803990382542886) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211529)) (node (node (lf 100615582834823) (lf 1425454) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564843) (lf 13959299080) (lf 1564843) (lf 1564843)) (lf 14832804045) (lf 3408207)) (node (node (lf 999903581552459918) (lf 139652204838996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940561512800755716) (lf 7674638245168773726220) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7449944167) (lf 7822131135164449013776)))) (node (node (node (node (lf 1138823) (lf 100065222246416) (lf 1138823) (lf 1138823)) (node (lf 126456052375686) (lf 138000520839176) (lf 126456052375686) (lf 126456052375686)) (node (lf 117661167575174) (lf 1044913185855307790) (lf 117661167575174) (lf 117661167575174)) (lf 15638241481)) (node (node (lf 86321394720901) (lf 7379472334386467536924) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318524510351) (lf 1269816) (lf 97318524510351) (lf 97318524510351)) (node (lf 7449665551) (lf 129755526299716) (lf 7449665551) (lf 7449665551)) (lf 140204310192311)) (node (node (lf 7748434236364146507923) (lf 98967589650476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1130538759554515012) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1062963868517138488) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3440927)) (node (node (lf 31337759301641) (lf 7896107283534492270646) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 96760781733896) (lf 12685058221) (lf 12685058221)) (lf 17114587295) (lf 3211625))) (node (node (node (lf 13221798021) (lf 123154966773776) (lf 13221798021) (lf 13221798021)) (node (lf 7046897701) (lf 138005219033096) (lf 7046897701) (lf 7046897701)) (node (lf 44535120437257) (lf 91269531746326) (lf 44535120437257) (lf 44535120437257)) (lf 130307833036972)) (node (node (lf 1171471) (lf 100066027552796) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 90170355810340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724066449) (lf 129757942218856) (lf 114912724066449) (lf 114912724066449)) (lf 2089087)) (node (node (lf 99516339658901) (lf 116559775957036) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974220161190) (lf 738667307118723080) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 761931) (lf 3359035)) (node (node (lf 221195) (lf 9371864829330008408128) (lf 221195) (lf 221195)) (node (lf 12953575599) (lf 1062957271447273480) (lf 12953575599) (lf 12953575599)) (lf 1594336947366314084) (lf 3416479))) (node (node (node (lf 13356032135) (lf 9371720692151699734552) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131661) (lf 1153006726154289164) (lf 26941055131661) (lf 26941055131661)) (node (lf 630859) (lf 114360215797796) (lf 630859) (lf 630859)) (lf 16443662515)) (node (node (lf 783713206245908618) (lf 139648446742556) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 106114751766673) (lf 1130534359494672422) (lf 106114751766673) (lf 106114751766673)) (node (lf 1089988771796639890) (lf 882795691481956388) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 17248821441)) (node (node (lf 17044108140563) (lf 9371810776238875213870) (lf 17044108140563) (lf 17044108140563)) (node (lf 499755) (lf 738672804676943880) (lf 499755) (lf 499755)) (lf 1663131) (lf 3293509)) (node (node (lf 8117414155484147122316) (lf 1638472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806492703664571351088) (lf 108861046964236) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 15906709733) (lf 83572547584016))) (node (node (node (lf 7453250302387237781643) (lf 7527136356769936703512) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 747682760227078164) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 108863462883376) (lf 112713566560397) (lf 112713566560397)) (lf 2023543)) (node (node (lf 10035389090457605750792) (lf 7527172388865490616350) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864357) (lf 127553751547960) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 8560226090190170095654) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178765)) (node (node (lf 118208171532435) (lf 105565196386356) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 16375513096) (lf 1466523) (lf 1466523)) (lf 1826911) (lf 3211609)) (node (node (lf 99517413499013) (lf 1835104) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 81373390077966) (lf 112713432342661) (lf 112713432342661)) (lf 7986798663) (lf 7084324422609508073488)))) (node (node (node (node (lf 1089541) (lf 105562780467216) (lf 1089541) (lf 1089541)) (node (lf 2617548809) (lf 138001863180296) (lf 2617548809) (lf 2617548809)) (node (lf 1646665) (lf 107762072190996) (lf 1646665) (lf 1646665)) (lf 15906726091)) (node (node (lf 112710479126669) (lf 94568469331996) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015240155279) (lf 16846028880) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920488879407022094) (lf 140750642741316) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 17249001705)) (node (node (lf 15944596496389) (lf 100067101294636) (lf 15944596496389) (lf 15944596496389)) (node (lf 65424767508519) (lf 1071965573368102982) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167513) (lf 8560226106682844512324) (lf 5839167513) (lf 5839167513)) (lf 3195173)) (node (node (lf 1677893641) (lf 9371864823832450269238) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 1044931877552914440) (lf 1564735) (lf 1564735)) (lf 12987084341976450695248) (lf 3244399))) (node (node (node (lf 4764803079) (lf 7379400274593406222360) (lf 4764803079) (lf 4764803079)) (node (lf 7046832137) (lf 10403020812) (lf 7046832137) (lf 7046832137)) (node (lf 7047094345) (lf 114359276273686) (lf 7047094345) (lf 7047094345)) (lf 13503584176538450182190)) (node (node (lf 3154370575) (lf 9371810766343270563868) (lf 3154370575) (lf 3154370575)) (node (lf 35737416622125) (lf 1071946881670430756) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229187940496) (lf 130857722298476) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 115457101795695841518534718)) (node (node (lf 117110136316053) (lf 117659287601196) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 747675606019325960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810643) (lf 3350935)) (node (node (lf 1269899) (lf 117660629778496) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 1044949469739221000) (lf 12819292319) (lf 12819292319)) (lf 1925351) (lf 3441023))) (node (node (node (lf 40133852274697) (lf 95667712540696) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926672416781) (lf 792718756098211854) (lf 59926672416781) (lf 59926672416781)) (node (lf 128656552321162) (lf 135250937036836) (lf 128656552321162) (lf 128656552321162)) (lf 9224480056519836713138)) (node (node (lf 9346855575561) (lf 95668115193886) (lf 9346855575561) (lf 9346855575561)) (node (lf 864788446912544912) (lf 1130511270421233712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7852433429) (lf 1107975676205924388) (lf 7852433429) (lf 7852433429)) (lf 3219847)) (node (node (lf 47832447000599) (lf 112161863598126) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 936831191234035720) (lf 417835) (lf 417835)) (lf 6510321741) (lf 3260743)) (node (node (lf 10551960982613777399830) (lf 9371900864724097204300) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231151792) (lf 130851279847436) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16443613413) (lf 6641530507245635469328))) (node (node (node (lf 42333143965709) (lf 7822338305145354944536) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 1044920335634071572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 135251742343216) (lf 130306960629957) (lf 130306960629957)) (lf 13798732086115580952630)) (node (node (lf 114910844559501) (lf 112160789856286) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025196665124454420) (lf 138004682096696) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839052823) (lf 1044931877552980016) (lf 5839052823) (lf 5839052823)) (lf 3375377)) (node (node (lf 118209782210711) (lf 109963242962996) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 90163711868936) (lf 2056347) (lf 2056347)) (lf 6510338079) (lf 3391835)) (node (node (lf 125356406571173) (lf 85221680726024) (lf 125356406571173) (lf 125356406571173)) (node (lf 117111747289221) (lf 9529917454) (lf 117111747289221) (lf 117111747289221)) (lf 16577798375) (lf 7084333429808762830864)))) (node (node (node (node (lf 4630618117) (lf 109960827043856) (lf 4630618117) (lf 4630618117)) (node (lf 7046832167) (lf 127553751547912) (lf 7046832167) (lf 7046832167)) (node (lf 40136939708425) (lf 135249863294996) (lf 40136939708425) (lf 40136939708425)) (lf 9224444023324234301610)) (node (node (lf 112711552835717) (lf 95667980976156) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 16846274670) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448785) (lf 135253218738246) (lf 5436448785) (lf 5436448785)) (lf 17181884660)) (node (node (lf 46732801187861) (lf 105564659515436) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 1071984265065775208) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510256201) (lf 3359023)) (node (node (lf 10268885140) (lf 117659958689846) (lf 10268885140) (lf 10268885140)) (node (lf 8523358271) (lf 114354578456584) (lf 8523358271) (lf 8523358271)) (lf 123709958095056) (lf 3309941))) (node (node (node (lf 2617434119) (lf 7526983234382605828120) (lf 2617434119) (lf 2617434119)) (node (lf 10994736874783114616842) (lf 882790748511567884) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 128106595147973) (lf 792716001547780118) (lf 128106595147973) (lf 128106595147973)) (lf 1144045712696983726)) (node (node (lf 87420906365063) (lf 112160655638556) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416622097) (lf 882796796832153638) (lf 35737416622097) (lf 35737416622097)) (node (lf 1008921229187940496) (lf 140753461313646) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 9445881521099733975230)) (node (node (lf 117110136283269) (lf 98967723868206) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543159) (lf 738671705165299720) (lf 4362543159) (lf 4362543159)) (lf 1827027) (lf 3473729)) (node (node (lf 10478164998020038606868) (lf 139650862661696) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17114325151) (lf 8781289767206029213708) (lf 17114325151) (lf 17114325151)) (lf 1876069) (lf 5756068777307456864272))) (node (node (node (lf 1138699) (lf 7822230218754297856024) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 882790748645785614) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 107763280150566) (lf 44535388872717) (lf 44535388872717)) (lf 13724904574675183108148)) (node (node (lf 44531361898505) (lf 7084369466302363254814) (lf 44531361898505) (lf 44531361898505)) (node (lf 12282405043) (lf 1130533260654116912) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 7305703377987562766374) (lf 134705007206597) (lf 134705007206597)) (lf 3482023)) (node (node (lf 118207768879251) (lf 9371900848231422787630) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548459) (lf 11811553288) (lf 1548459) (lf 1548459)) (lf 6241755165) (lf 3391821)) (node (node (lf 122606218043535) (lf 139651667968076) (lf 122606218043535) (lf 122606218043535)) (node (lf 140750441906352) (lf 8781388846397831544844) (lf 140750441906352) (lf 140750441906352)) (lf 16443547813) (lf 85771570872336))) (node (node (node (lf 81000834017446539126980612) (lf 116558433779736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 1130511268676403222) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117504253868195217548) (lf 13959299128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114783959)) (node (node (lf 114361021636750) (lf 139648580960286) (lf 114361021636750) (lf 114361021636750)) (node (lf 134702859460757) (lf 140747891277880) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 7674737344151785357360) (lf 135804116164807) (lf 135804116164807)) (lf 3375389)) (node (node (lf 7896026205551489900690) (lf 116560312827956) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575917) (lf 1098968476816801800) (lf 4362575917) (lf 4362575917)) (lf 1040479) (lf 3408225)) (node (node (lf 1368103) (lf 137998775795720) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404100) (lf 130851414065166) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040911047) (lf 95667175669776))))) (node (node (node (node (node (lf 1106053) (lf 7084369458605781860368) (lf 1106053) (lf 1106053)) (node (lf 100067236438150) (lf 91269867290632) (lf 100067236438150) (lf 100067236438150)) (node (lf 127008023060679) (lf 747675607227482126) (lf 127008023060679) (lf 127008023060679)) (lf 1908841)) (node (node (lf 95118293049483) (lf 139648178307096) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943850287122169870) (lf 11812429872) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449747527) (lf 108864805060676) (lf 7449747527) (lf 7449747527)) (lf 140204310421719)) (node (node (lf 14161191059) (lf 7527082324569524437036) (lf 14161191059) (lf 14161191059)) (node (lf 1098977826827436180) (lf 1130533261996294212) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 999917328870719638) (lf 1098986069003108408) (lf 999917328870719638) (lf 999917328870719638)) (lf 3522845)) (node (node (lf 13745439023113) (lf 7527136373262611120182) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559221) (lf 936839987327189000) (lf 12953559221) (lf 12953559221)) (lf 15101321375) (lf 3195235))) (node (node (node (lf 13221601413) (lf 116557896908816) (lf 13221601413) (lf 13221601413)) (node (lf 3288637449) (lf 134150821412872) (lf 3288637449) (lf 3288637449)) (node (lf 57729259986953) (lf 1153002877057695764) (lf 57729259986953) (lf 57729259986953)) (lf 130307833233612)) (node (node (lf 7527046286980976582794) (lf 98966515908636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715651750) (lf 17181925504) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395921) (lf 134154378182736) (lf 53331750395921) (lf 53331750395921)) (lf 2089211)) (node (node (lf 117108525670547) (lf 112161729380396) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 1108016360619688046) (lf 105015642742935) (lf 105015642742935)) (lf 1549291054145536024) (lf 3424565)) (node (node (lf 1253524) (lf 7822338327135587500096) (lf 1253524) (lf 1253524)) (node (lf 8523341871) (lf 891820483057057800) (lf 8523341871) (lf 8523341871)) (lf 843877) (lf 3449251))) (node (node (node (lf 13355835527) (lf 7822194189957278826520) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 1130533258238197772) (lf 15772016811) (lf 15772016811)) (node (lf 127556839325892) (lf 91270471270436) (lf 127556839325892) (lf 127556839325892)) (lf 7986913395)) (node (node (lf 6420178585566483398790) (lf 117658213859356) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751783085) (lf 1130531060959739942) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 8560036937906308562980) (lf 14295916691) (lf 14295916691)) (lf 17249067233)) (node (node (lf 7822230220957683957892) (lf 9371765740242601426990) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3825639449) (lf 1044916484389896200) (lf 3825639449) (lf 3825639449)) (lf 2056403) (lf 3195205)) (node (node (lf 990878240020267148) (lf 116561655005256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705601592) (lf 96766418878476) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7315693637) (lf 7526956208386795044880))) (node (node (node (lf 13624254603) (lf 7896026202248525037592) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 1071941932995690510) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 135251071254566) (lf 114912724082885) (lf 114912724082885)) (lf 16443547829)) (node (node (lf 44533509398537) (lf 7527136360068471586846) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089971177462849682) (lf 108862053597240) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1098999269653364884) (lf 1044926379994841126) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260681)) (node (node (lf 118207768879239) (lf 139649654702126) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564827) (lf 15570108424) (lf 1564827) (lf 1564827)) (lf 14832803997) (lf 3440975)) (node (node (lf 8191210140077751713934) (lf 139652204838996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565910847266820) (lf 882782497342423052) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7047274567) (lf 86871082516496)))) (node (node (node (node (lf 1204359) (lf 100065222246416) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 10402332680) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 126457260597382) (lf 8781541969884674048014) (lf 126457260597382) (lf 126457260597382)) (lf 128108541542600)) (node (node (lf 95117487743109) (lf 7527046286976412385308) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015240155303) (lf 2056248) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920488879407054918) (lf 130855037943876) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 9372058511608756486326)) (node (node (lf 1220629) (lf 9371756731943835041836) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 936857584546742342) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1071984262045827128) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3473695)) (node (node (lf 1677910025) (lf 109963377180726) (lf 1677910025) (lf 1677910025)) (node (lf 12685058205) (lf 882802288551657480) (lf 12685058205) (lf 12685058205)) (lf 1144037465621446814) (lf 3228009))) (node (node (node (lf 882795696851353733) (lf 1179664) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 7046733833) (lf 140747891277832) (lf 7046733833) (lf 7046733833)) (node (lf 7047028805) (lf 96767089967126) (lf 7047028805) (lf 7047028805)) (lf 130307430383788)) (node (node (lf 25840603766799) (lf 7822284264148849655836) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 891802896575283236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 130857453863016) (lf 123709085556881) (lf 123709085556881)) (lf 70927023792239)) (node (node (lf 117108525703317) (lf 116559775957036) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161174) (lf 76969572139016) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 778267) (lf 3391803)) (node (node (lf 1286299) (lf 116561118134336) (lf 1286299) (lf 1286299)) (node (lf 12953575583) (lf 1071964470836232200) (lf 12953575583) (lf 12953575583)) (lf 1892581) (lf 3359103))) (node (node (node (lf 891803995751956615) (lf 6715398552731947221016) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 59926403964965) (lf 698139315632504846) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 127554355527716) (lf 15772262603) (lf 15772262603)) (lf 16577880275)) (node (node (lf 783713206245908614) (lf 94568603549726) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 864788446912544912) (lf 1130538757541249062) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 1044925280483213348) (lf 1744981) (lf 1744981)) (lf 141304291655872)) (node (node (lf 17044108140551) (lf 7527172397661583638574) (lf 17044108140551) (lf 17044108140551)) (node (lf 516147) (lf 792716001010696200) (lf 516147) (lf 516147)) (lf 9224371956932425629850) (lf 3342661)) (node (node (lf 1302559) (lf 139651399532616) (lf 1302559) (lf 1302559)) (node (lf 141300197744817) (lf 114358605185036) (lf 141300197744817) (lf 141300197744817)) (lf 16443580645) (lf 83572547584016))) (node (node (node (lf 1155085) (lf 105563317338136) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 85222083723284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323589) (lf 114361021104176) (lf 130306155323589) (lf 130306155323589)) (lf 69826975031351)) (node (node (lf 10035389090457605734408) (lf 109961766567966) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864341) (lf 138004279394360) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 882802288551723056) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 118209782145171) (lf 105565196386356) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 16509747208) (lf 2056371) (lf 2056371)) (lf 6510338135) (lf 3277145)) (node (node (lf 125906229502117) (lf 2080894) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 675618013189423118) (lf 125908377215173) (lf 125908377215173)) (lf 7986798631) (lf 94567664025616)))) (node (node (node (node (lf 872488965) (lf 9371810759746200797200) (lf 872488965) (lf 872488965)) (node (lf 7046750245) (lf 108862053597192) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453701) (lf 108861583835156) (lf 44535120453701) (lf 44535120453701)) (lf 15906726059)) (node (node (lf 112711552868493) (lf 94568469331996) (lf 112711552868493) (lf 112711552868493)) (node (lf 131404458762415) (lf 15570526312) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 114362497499206) (lf 1712209) (lf 1712209)) (lf 17248985321)) (node (node (lf 29139004497941) (lf 100067101294636) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508503) (lf 1130534361642156102) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510272585) (lf 9445669823322025230406) (lf 6510272585) (lf 6510272585)) (lf 3326247)) (node (node (lf 3825410069) (lf 116560447045686) (lf 3825410069) (lf 3825410069)) (node (lf 4362592311) (lf 1107982273275625480) (lf 4362592311) (lf 4362592311)) (lf 141302345490641) (lf 3285391))) (node (node (node (lf 1543626759) (lf 7822122132363240767512) (lf 1543626759) (lf 1543626759)) (node (lf 7046897673) (lf 747682759690207244) (lf 7046897673) (lf 7046897673)) (node (lf 5436416009) (lf 135249997512726) (lf 5436416009) (lf 5436416009)) (lf 140203773485231)) (node (node (lf 81604190059559036492267526) (lf 7822320292945868685340) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941189365777) (lf 1130500274633703462) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912656949392) (lf 135255768875116) (lf 114912656949392) (lf 114912656949392)) (lf 141304358953199)) (node (node (lf 99516339626117) (lf 1409068) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 78069083783176) (lf 35737953558581) (lf 35737953558581)) (lf 1810635) (lf 3375425)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 1153035862406725640) (lf 17114325175) (lf 17114325175)) (lf 1990887) (lf 3473791))) (node (node (node (lf 4899086345) (lf 6715425574329711493144) (lf 4899086345) (lf 4899086345)) (node (lf 59926403915789) (lf 1130500273023090702) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 140748495257636) (lf 1679437) (lf 1679437)) (lf 2007157)) (node (node (lf 26939175854093) (lf 6715425577628246376478) (lf 26939175854093) (lf 26939175854093)) (node (lf 105564995960976) (lf 891809493645049904) (lf 105564995960976) (lf 105564995960976)) (node (lf 134704470319301) (lf 1153011673150717988) (lf 134704470319301) (lf 134704470319301)) (lf 3227907)) (node (node (lf 47832447049751) (lf 112161863598126) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 1044917583901540360) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 6510321693) (lf 3293511)) (node (node (lf 10551960982613777399822) (lf 117661435084876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441922748) (lf 135249326424076) (lf 140750441922748) (lf 140750441922748)) (lf 15906676933) (lf 6715317483540607893520))) (node (node (node (lf 42334217707533) (lf 112160387203096) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 1130531059751780372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 140749300564016) (lf 121509793800333) (lf 121509793800333)) (lf 17114783987)) (node (node (lf 96766755192972) (lf 116558836432926) (lf 96766755192972) (lf 96766755192972)) (node (lf 99517816152213) (lf 134150821412920) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667543) (lf 1107982273275691056) (lf 7986667543) (lf 7986667543)) (lf 3408145)) (node (node (lf 118209782145159) (lf 7896125296833490157620) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 882795691481792520) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 778327) (lf 3490139)) (node (node (lf 125355869642884) (lf 85222083428360) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026937276964864197) (lf 114358739402766) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15638257863) (lf 7379481334988652527632)))) (node (node (node (node (lf 4630683653) (lf 112159850332176) (lf 4630683653) (lf 4630683653)) (node (lf 3825524745) (lf 138004279394312) (lf 3825524745) (lf 3825524745)) (node (lf 5436416071) (lf 7231871355800711905300) (lf 5436416071) (lf 5436416071)) (lf 1941613)) (node (node (lf 112711552966797) (lf 95667980976156) (lf 112711552966797) (lf 112711552966797)) (node (lf 131404458746023) (lf 16846323828) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223433) (lf 140750776959046) (lf 6510223433) (lf 6510223433)) (lf 16510779624)) (node (node (lf 86321931657363) (lf 9371810775139363586092) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 1130534363923857512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510256153) (lf 3408175)) (node (node (lf 10268885140) (lf 1490998) (lf 10268885140) (lf 10268885140)) (node (lf 4228309039) (lf 127550328602632) (lf 4228309039) (lf 4228309039)) (lf 140752589668572) (lf 3252619))) (node (node (node (lf 4764917767) (lf 7822131139562495524888) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 891797947766325260) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 7305703369191469744150) (lf 128107132035271) (lf 128107132035271)) (lf 131407344877742)) (node (node (lf 96216999387271) (lf 112160655638556) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362477613) (lf 1130511269750145062) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 135256305746036) (lf 1728595) (lf 1728595)) (lf 9445881521099197104318)) (node (node (lf 6641530511650192507012) (lf 98967723868206) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 747678904554258440) (lf 35737953558553) (lf 35737953558553)) (lf 1827019) (lf 3506497)) (node (node (lf 10478164998020038606860) (lf 139650862661696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 5534689831825006821388) (lf 1581121) (lf 1581121)) (lf 7315726437) (lf 5829855753602429288464))) (node (node (node (lf 1006739467) (lf 98966247473176) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 1130511268139532302) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 108862791794726) (lf 59928820162573) (lf 59928820162573)) (lf 1675403389523623988)) (node (node (lf 44533509398543) (lf 7527091324072197799966) (lf 44533509398543) (lf 44533509398543)) (node (lf 12148170899) (lf 1071953478740197424) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 8560081975002093977638) (lf 121510330671253) (lf 121510330671253)) (lf 3514795)) (node (node (lf 87421443301511) (lf 117659421818926) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548443) (lf 458760) (lf 1548443) (lf 1548443)) (lf 15101305045) (lf 3457357)) (node (node (lf 855771350710796430) (lf 139651667968076) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 9002749775282748817420) (lf 1613893) (lf 1613893)) (lf 15369543845) (lf 6715326490739862650896))) (node (node (node (lf 81000834017453136398098436) (lf 117657945423896) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 61026184060943) (lf 1130531059885998102) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707800064226900869260) (lf 15570108472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114783927)) (node (node (lf 114361021636748) (lf 139648580960286) (lf 114361021636748) (lf 114361021636748)) (node (lf 134702322458773) (lf 891820488761327684) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 8560181059691454447664) (lf 118211661586583) (lf 118211661586583)) (lf 3391773)) (node (node (lf 7896026202252887867526) (lf 117659824472116) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 792724797103849480) (lf 4362575901) (lf 4362575901)) (lf 778271) (lf 3473761)) (node (node (lf 3691372583) (lf 1269768) (lf 3691372583) (lf 3691372583)) (node (lf 1026937276964839556) (lf 135249460641806) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040911015) (lf 95667175669776))))) (node (node (node (node (node (lf 1138821) (lf 7527091316375616405520) (lf 1138821) (lf 1138821)) (node (lf 126456052433063) (lf 137999849668616) (lf 126456052433063) (lf 126456052433063)) (node (lf 118210990497927) (lf 8781397854696597929998) (lf 118210990497927) (lf 118210990497927)) (lf 1621353597059760200)) (node (node (lf 112710479093899) (lf 86871887822876) (lf 112710479093899) (lf 112710479093899)) (node (lf 91277957943850287122137102) (lf 11812167728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436399631) (lf 114362363281476) (lf 5436399631) (lf 5436399631)) (lf 135805995245751)) (node (node (lf 12013723795) (lf 7896017206044386557996) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 1071964473856475204) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 1071965570347876408) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3359007)) (node (node (lf 31337759301653) (lf 105565330604086) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559213) (lf 1044926379994693640) (lf 12953559213) (lf 12953559213)) (lf 17114587351) (lf 3228003))) (node (node (node (lf 11074183301) (lf 9371900831738748370960) (lf 11074183301) (lf 11074183301)) (node (lf 7046832165) (lf 138005084798984) (lf 7046832165) (lf 7046832165)) (node (lf 5436416069) (lf 7674728321559367811092) (lf 5436416069) (lf 5436416069)) (lf 130307833233580)) (node (node (lf 7527046286980775231620) (lf 9371756723147742019612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781442908838841073806) (lf 747687708499165220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750363153) (lf 135253889826896) (lf 53331750363153) (lf 53331750363153)) (lf 2056435)) (node (node (lf 117110136283283) (lf 112161729380396) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968320663) (lf 675616911396012040) (lf 135801968320663) (lf 135801968320663)) (lf 1549291054011318296) (lf 3359031)) (node (node (lf 237595) (lf 112163071557696) (lf 237595) (lf 237595)) (node (lf 8523341855) (lf 936856480001851400) (lf 8523341855) (lf 8523341855)) (lf 942181) (lf 3187075))) (node (node (node (lf 11208417415) (lf 94568200896536) (lf 11208417415) (lf 11208417415)) (node (lf 1053937981860438154) (lf 1071941932861472780) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 127557309112518) (lf 96768029491236) (lf 127557309112518) (lf 127557309112518)) (lf 16577896691)) (node (node (lf 711647915559436422) (lf 1277980) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318524526737) (lf 1130533259983028262) (lf 97318524526737) (lf 97318524526737)) (node (lf 16309215443) (lf 9002758795676143108132) (lf 16309215443) (lf 16309215443)) (lf 17249067201)) (node (node (lf 7822230220957885309060) (lf 105564793733166) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543129) (lf 1153002877057400840) (lf 4362543129) (lf 4362543129)) (lf 1728667) (lf 3227973)) (node (node (lf 990895282651873428) (lf 117661166649416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806492703664705601584) (lf 9395699724) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7852564549) (lf 7822104113566684741648))) (node (node (node (lf 11476787339) (lf 100065759117336) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 1130534357884059662) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 140748629475366) (lf 114912724082829) (lf 114912724082829)) (lf 16443416757)) (node (node (lf 10035389073414974177288) (lf 105563719991326) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482805) (lf 138001997414456) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 1071947978161717286) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326217)) (node (node (lf 118209782161559) (lf 7084369478396991160372) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056383) (lf 15838576648) (lf 2056383) (lf 2056383)) (lf 14832738461) (lf 3457359)) (node (node (lf 3557138469) (lf 1753174) (lf 3557138469) (lf 3557138469)) (node (lf 117111747322053) (lf 936825693676175372) (lf 117111747322053) (lf 117111747322053)) (lf 7986864231) (lf 86871082516496)))) (node (node (node (node (lf 1204363) (lf 7527136352371890192400) (lf 1204363) (lf 1204363)) (node (lf 3288653861) (lf 16844783624) (lf 3288653861) (lf 3288653861)) (node (lf 1035945575462789254) (lf 82473304375316) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 7449976939)) (node (node (lf 112709673787525) (lf 7822194192156302082076) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524477583) (lf 16845946950) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322848423588385046542) (lf 134153572876356) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 17249001717)) (node (node (lf 15944596496403) (lf 7084369473998944649260) (lf 15944596496403) (lf 15944596496403)) (node (lf 65424767508531) (lf 1130531063107223622) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510272597) (lf 8707755023276515573828) (lf 6510272597) (lf 6510272597)) (lf 3490079)) (node (node (lf 3825410071) (lf 112162400469046) (lf 3825410071) (lf 3825410071)) (node (lf 12684992669) (lf 891809487940616200) (lf 12684992669) (lf 12684992669)) (lf 1843297) (lf 3309929))) (node (node (node (lf 1006706695) (lf 139647641436176) (lf 1006706695) (lf 1006706695)) (node (lf 3825606665) (lf 698136016963354636) (lf 3825606665) (lf 3825606665)) (node (lf 4899512329) (lf 10066788374) (lf 4899512329) (lf 4899512329)) (lf 1957999)) (node (node (lf 2080514063) (lf 105563585773596) (lf 2080514063) (lf 2080514063)) (node (lf 1450033) (lf 1130512369127571492) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 135255500439656) (lf 123709085524113) (lf 123709085524113)) (lf 115457138711704186634616894)) (node (node (lf 99516071190661) (lf 9371900847131911159852) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986125593821334) (lf 9529573384) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 104576584825608356753915930) (lf 3473723)) (node (node (lf 1302683) (lf 116561118134336) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 1062958370958917640) (lf 17114341567) (lf 17114341567)) (lf 1925349) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 7895990173451506008088) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055082509) (lf 16845488142) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 129753378816036) (lf 13758980235) (lf 13758980235)) (lf 16577880243)) (node (node (lf 783713206178758790) (lf 7084333437505344225310) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105564995961004) (lf 96767425577008) (lf 105564995961004) (lf 105564995961004)) (node (lf 7852433477) (lf 1071946878650089508) (lf 7852433477) (lf 7852433477)) (lf 3162371)) (node (node (lf 30238650343447) (lf 109962840309806) (lf 30238650343447) (lf 30238650343447)) (node (lf 516139) (lf 82467130359816) (lf 516139) (lf 516139)) (lf 1810525) (lf 3162439)) (node (node (lf 10551816850382935736334) (lf 116561923440716) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 141300197728433) (lf 127552744914956) (lf 141300197728433) (lf 141300197728433)) (lf 15638241477) (lf 9371630615761105649680))) (node (node (node (lf 42333143932939) (lf 7822320290746845429784) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707655931444491223180) (lf 137998641856532) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 127555160834096) (lf 114912724033677) (lf 114912724033677)) (lf 13798732086116386258998)) (node (node (lf 97316511015053) (lf 7822338308443889827870) (lf 97316511015053) (lf 97316511015053)) (node (lf 64324987297813) (lf 138004547862584) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839151175) (lf 891809487940681776) (lf 5839151175) (lf 5839151175)) (lf 3244301)) (node (node (lf 100615985488007) (lf 9371810779537410097204) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 17180917768) (lf 1400987) (lf 1400987)) (lf 794719) (lf 3293529)) (node (node (lf 125906229436549) (lf 85221546491912) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111478853765) (lf 91268994875406) (lf 117111478853765) (lf 117111478853765)) (lf 6912794663) (lf 94567664025616)))) (node (node (node (node (lf 4630585349) (lf 7822320286348798918672) (lf 4630585349) (lf 4630585349)) (node (lf 3825606695) (lf 138001997414408) (lf 3825606695) (lf 3825606695)) (node (lf 4899528773) (lf 114359142055956) (lf 4899528773) (lf 4899528773)) (lf 16040943819)) (node (node (lf 95118293049477) (lf 9371720694350722990108) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403519221903) (lf 16846225512) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448841) (lf 127556637229126) (lf 5436448841) (lf 5436448841)) (lf 140753999134952)) (node (node (lf 46731190542357) (lf 9371765739143089799212) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 1044949473161969744) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272537) (lf 9445840965605423759440) (lf 6510272537) (lf 6510272537)) (lf 3457321)) (node (node (lf 3825410057) (lf 116560447045686) (lf 3825410057) (lf 3825410057)) (node (lf 4362592303) (lf 107756703383560) (lf 4362592303) (lf 4362592303)) (lf 141302345474257) (lf 3482023))) (node (node (node (lf 2617368583) (lf 85772107743256) (lf 2617368583) (lf 2617368583)) (node (lf 10920940896786848202788) (lf 85221546852364) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 7047028745) (lf 140747555733526) (lf 7047028745) (lf 7047028745)) (lf 140203773452463)) (node (node (lf 87420906365067) (lf 109961632350236) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477615) (lf 91269867438118) (lf 4362477615) (lf 4362477615)) (node (lf 123159329734800) (lf 140753327095916) (lf 123159329734800) (lf 123159329734800)) (lf 9445881521099734106334)) (node (node (lf 117108525670533) (lf 139649520484396) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655861) (lf 1071934784021839880) (lf 3825655861) (lf 3825655861)) (lf 2056413) (lf 3408193)) (node (node (lf 10478020865789331144716) (lf 123158187999296) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819226783) (lf 1108013059601661960) (lf 12819226783) (lf 12819226783)) (lf 1990891) (lf 3506559))) (node (node (node (lf 4899151881) (lf 7084360455804573614104) (lf 4899151881) (lf 4899151881)) (node (lf 97318390292645) (lf 85221681070094) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 96768163708966) (lf 42336231399437) (lf 42336231399437)) (lf 1675403390463279188)) (node (node (lf 44531361898509) (lf 98966650126366) (lf 44531361898509) (lf 44531361898509)) (node (lf 105564995944592) (lf 1130512369932877872) (lf 105564995944592) (lf 105564995944592)) (node (lf 117112149942421) (lf 792724797640802342) (lf 117112149942421) (lf 117112149942421)) (lf 3285391)) (node (node (lf 87421443301523) (lf 7896161322331974303790) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564861) (lf 11006148616) (lf 1564861) (lf 1564861)) (lf 6241820749) (lf 3342663)) (node (node (lf 86441664369572064459407374) (lf 123158993305676) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1153027620231151792) (lf 140746884644876) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15906676901) (lf 7822122127965194256400))) (node (node (node (lf 42334217805837) (lf 112160387203096) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 1071941933398343700) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 13153894456) (lf 130305886822541) (lf 130305886822541)) (lf 16577880279)) (node (node (lf 114358941237388) (lf 117658348077086) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702322573461) (lf 138005084799032) (lf 134702322573461) (lf 134702322573461)) (node (lf 47834326425623) (lf 7305793455477668479024) (lf 47834326425623) (lf 47834326425623)) (lf 3457297)) (node (node (lf 6715326495144419672198) (lf 112162266251316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548349) (lf 891802890870751240) (lf 1548349) (lf 1548349)) (lf 8523604055) (lf 3318163)) (node (node (lf 125356406513796) (lf 137998641561608) (lf 125356406513796) (lf 125356406513796)) (node (lf 954875284611965060) (lf 127552879132686) (lf 954875284611965060) (lf 954875284611965060)) (lf 15638257831) (lf 7527055287578597376016)))) (node (node (node (node (lf 4630814725) (lf 112159850332176) (lf 4630814725) (lf 4630814725)) (node (lf 7046897703) (lf 138004547862536) (lf 7046897703) (lf 7046897703)) (node (lf 57729796874311) (lf 8560036929110215540756) (lf 57729796874311) (lf 57729796874311)) (lf 13429720636300764741676)) (node (node (lf 6346382602072256233604) (lf 7379508363183486566428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 16510050422) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436416017) (lf 127557308317776) (lf 5436416017) (lf 5436416017)) (lf 17181884648)) (node (node (lf 99516071190675) (lf 109962706092076) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730988573316399126) (lf 1130537662458789992) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 5704851481) (lf 3457327)) (node (node (lf 10268885140) (lf 139650191573046) (lf 10268885140) (lf 10268885140)) (node (lf 4228309023) (lf 130849266139144) (lf 4228309023) (lf 4228309023)) (lf 1153045214564942032) (lf 3277175))) (node (node (node (lf 4765048839) (lf 7895918115857467949080) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 936833944040112140) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 9076590800270807924758) (lf 128107132035269) (lf 128107132035269)) (lf 139654017663150)) (node (node (lf 96217938927759) (lf 116558702215196) (lf 96217938927759) (lf 96217938927759)) (node (lf 3288702993) (lf 891803996086911014) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 140753998184566) (lf 5839167571) (lf 5839167571)) (lf 9408965512754617893054)) (node (node (lf 7822122132367603810436) (lf 7822239238048180518958) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825655833) (lf 792714901499052040) (lf 3825655833) (lf 3825655833)) (lf 2056415) (lf 3522881)) (node (node (lf 85837127663780156267462668) (lf 7822338331533634011208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 70922862534705) (lf 7674512144379207122956) (lf 70922862534705) (lf 70922862534705)) (lf 7852597349) (lf 6420151563962208682000))) (node (node (node (lf 80396297311661228071944203) (lf 7084369463003828371480) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 103915728511141) (lf 891797947900542990) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551661581) (lf 114360350015526) (lf 59928551661581) (lf 59928551661581)) (lf 16443662549)) (node (node (lf 26939175837705) (lf 7822239229252087496734) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308936883) (lf 1130534360165761072) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 9076590809066900946982) (lf 134704470204565) (lf 134704470204565)) (lf 3547567)) (node (node (lf 100615985504407) (lf 117659421818926) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056381) (lf 13153894408) (lf 2056381) (lf 2056381)) (lf 15101305037) (lf 3539277)) (node (node (lf 999886538786652302) (lf 117661971955796) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 46734412161093) (lf 9076536751577721241612) (lf 46734412161093) (lf 46734412161093)) (lf 9003074085041038983332) (lf 7084261372214724771856))) (node (node (node (lf 86321394720907) (lf 123155503644696) (lf 86321394720907) (lf 86321394720907)) (node (lf 91276186993368266130636814) (lf 16845668388) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 15972810808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577781975)) (node (node (lf 1543675923) (lf 7084333445201925619756) (lf 1543675923) (lf 1543675923)) (node (lf 846776247694688404) (lf 1130517868833275972) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804653068487) (lf 9076689893756261417008) (lf 135804653068487) (lf 135804653068487)) (lf 3440925)) (node (node (lf 7896026205551489900678) (lf 1474612) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074925) (lf 91263223513096) (lf 4094074925) (lf 4094074925)) (lf 8523603999) (lf 3490145)) (node (node (lf 10847144912193109417990) (lf 2056200) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 140747018862606) (lf 1630279) (lf 1630279)) (lf 16577781959) (lf 7822230214356251344912))))) (node (node (node (node (node (lf 1204357) (lf 7822239221555506102288) (lf 1204357) (lf 1204357)) (node (lf 126455515504774) (lf 96767425511432) (lf 126455515504774) (lf 126455515504774)) (node (lf 126458200129735) (lf 936826793187803150) (lf 126458200129735) (lf 126458200129735)) (lf 15638257865)) (node (node (lf 112711552835723) (lf 86871887822876) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510375) (lf 16845766704) (lf 97318524510375) (lf 97318524510375)) (node (lf 7449747471) (lf 127556503011396) (lf 7449747471) (lf 7449747471)) (lf 140204310323415)) (node (node (lf 14161207443) (lf 98967589650476) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319459988) (lf 1130534361507938372) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1108003719927611542) (lf 1098987168514752568) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3408159)) (node (node (lf 1677910037) (lf 105565330604086) (lf 1677910037) (lf 1677910037)) (node (lf 12953559197) (lf 1098969576328445960) (lf 12953559197) (lf 12953559197)) (lf 14967038111) (lf 3178857))) (node (node (node (lf 13221666949) (lf 117657408552976) (lf 13221666949) (lf 13221666949)) (node (lf 3825508361) (lf 135250333057032) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874309) (lf 8707800032884510294036) (lf 57729796874309) (lf 57729796874309)) (lf 1067481769849749676)) (node (node (lf 7527046286980976582788) (lf 7084369465202851627036) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959783715651726) (lf 792723704772952100) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556937) (lf 140751448047696) (lf 123709085556937) (lf 123709085556937)) (lf 2056427)) (node (node (lf 86321931657349) (lf 9371864818334892130348) (lf 86321931657349) (lf 86321931657349)) (node (lf 855784546461073558) (lf 9395339272) (lf 855784546461073558) (lf 855784546461073558)) (lf 778333) (lf 3424567)) (node (node (lf 253979) (lf 112163071557696) (lf 253979) (lf 253979)) (node (lf 12953575607) (lf 1044942872669356040) (lf 12953575607) (lf 12953575607)) (lf 942183) (lf 3219847))) (node (node (node (lf 13355901063) (lf 94568200896536) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 1107970729880502284) (lf 1417261) (lf 1417261)) (node (lf 127557309112516) (lf 11006312484) (lf 127557309112516) (lf 127557309112516)) (lf 16443662547)) (node (node (lf 783705509597364358) (lf 139648446742556) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 106114751783057) (lf 1071947981182058534) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430134419) (lf 792723698129174564) (lf 14430134419) (lf 14430134419)) (lf 141304358772929)) (node (node (lf 1237015) (lf 105564793733166) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 10066509832) (lf 516157) (lf 516157)) (lf 2056395) (lf 3260741)) (node (node (lf 990895282651873420) (lf 117661166649416) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806492703664705568816) (lf 107761535320076) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 6778560549) (lf 7895891089861657165840))) (node (node (node (lf 13624270987) (lf 9371765728147973521432) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 1107970730014720014) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 11811618864) (lf 130305886871749) (lf 130305886871749)) (lf 1103514964915290292)) (node (node (lf 10035389090457605750796) (lf 9371810767442782191646) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987412517) (lf 114359611818040) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1098969576328593446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3391755)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 15972810760) (lf 1466539) (lf 1466539)) (lf 1008927826794610844) (lf 3539279)) (node (node (lf 10773348927599370608644) (lf 139652339056726) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125907840344261) (lf 1062926485121597452) (lf 125907840344261) (lf 125907840344261)) (lf 7449927751) (lf 6420241635954756255760)))) (node (node (node (node (lf 80273610948740) (lf 105562780467216) (lf 80273610948740) (lf 80273610948740)) (node (lf 3825524773) (lf 107762541953032) (lf 3825524773) (lf 3825524773)) (node (lf 126458200121478) (lf 9932570644) (lf 126458200121478) (lf 126458200121478)) (lf 16040960235)) (node (node (lf 95118293082253) (lf 7895981168451274506268) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403519221927) (lf 13959913552) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322920488879407054862) (lf 135253084520516) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16577896681)) (node (node (lf 46731190509587) (lf 7527091331768779194412) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772698647) (lf 1130533262130511942) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167561) (lf 8781541999571487998020) (lf 5839167561) (lf 5839167561)) (lf 3522847)) (node (node (lf 31337759285257) (lf 112162400469046) (lf 31337759285257) (lf 31337759285257)) (node (lf 864795044384964764) (lf 936845484885409800) (lf 864795044384964764) (lf 864795044384964764)) (lf 8657838161) (lf 3244397))) (node (node (node (lf 1543577607) (lf 139647641436176) (lf 1543577607) (lf 1543577607)) (node (lf 7046897713) (lf 698139315498287116) (lf 7046897713) (lf 7046897713)) (node (lf 57729259970569) (lf 108861718052886) (lf 57729259970569) (lf 57729259970569)) (lf 8523735087)) (node (node (lf 3154255887) (lf 105563585773596) (lf 3154255887) (lf 3154255887)) (node (lf 3288719405) (lf 1044925283906158628) (lf 3288719405) (lf 3288719405)) (node (lf 123159329734856) (lf 140753058660456) (lf 123159329734856) (lf 123159329734856)) (lf 115457138711704186097745982)) (node (node (lf 117108257235077) (lf 117659287601196) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220062870) (lf 738668406630367240) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1827037) (lf 3522875)) (node (node (lf 1269907) (lf 117660629778496) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 1153030364848504840) (lf 12819292335) (lf 12819292335)) (lf 1990885) (lf 3408255))) (node (node (node (lf 1677860873) (lf 95667712540696) (lf 1677860873) (lf 1677860873)) (node (lf 59926672416805) (lf 738675560569667598) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772246155) (lf 130852890460196) (lf 15772246155) (lf 15772246155)) (lf 16309182643)) (node (node (lf 1187857) (lf 95668115193886) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 138000520904752) (lf 97318457409680) (lf 97318457409680)) (node (lf 5704818709) (lf 1098968476816965668) (lf 5704818709) (lf 5704818709)) (lf 3195139)) (node (node (lf 47830836387863) (lf 7896125293534955274286) (lf 47830836387863) (lf 47830836387863)) (node (lf 1007679) (lf 891795194289242120) (lf 1007679) (lf 1007679)) (lf 6510321749) (lf 3211591)) (node (node (lf 10551960965571011592206) (lf 116561923440716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115624304816) (lf 129751768203276) (lf 106115624304816) (lf 106115624304816)) (lf 15638241445) (lf 5829873768000938803216))) (node (node (node (lf 24740957921293) (lf 109961363914776) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 891797948303196180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 129754184122416) (lf 130306155323533) (lf 130306155323533)) (lf 13798700558169410289718)) (node (node (lf 114910844559503) (lf 112160789856286) (lf 114910844559503) (lf 114910844559503)) (node (lf 93091568025198314593337364) (lf 130852286480440) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7986667591) (lf 936845484885475376) (lf 7986667591) (lf 7986667591)) (lf 3211535)) (node (node (lf 118208171532423) (lf 7822320306140008218676) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 747687700647411720) (lf 2056363) (lf 2056363)) (lf 8523620447) (lf 3359067)) (node (node (lf 98967590576260) (lf 137998104625160) (lf 98967590576260) (lf 98967590576260)) (node (lf 125908377247941) (lf 96766553096206) (lf 125908377247941) (lf 125908377247941)) (lf 16040927463) (lf 9371720687753653223440)))) (node (node (node (node (lf 1409392645) (lf 109960827043856) (lf 1409392645) (lf 1409392645)) (node (lf 3288653833) (lf 114359611817992) (lf 3288653833) (lf 3288653833)) (node (lf 57729259987013) (lf 134150351650836) (lf 57729259987013) (lf 57729259987013)) (lf 16040943787)) (node (node (lf 112710479093893) (lf 7895990175650529263644) (lf 112710479093893) (lf 112710479093893)) (node (lf 96218744414351) (lf 15838961772) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223437) (lf 130855172161606) (lf 6510223437) (lf 6510223437)) (lf 140753999134952)) (node (node (lf 46732801155093) (lf 105564659515436) (lf 46732801155093) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 1130533264412213352) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 5839069209) (lf 3244331)) (node (node (lf 10330428896601853558792) (lf 117659958689846) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592287) (lf 108856349229064) (lf 4362592287) (lf 4362592287)) (lf 1153045214564942032) (lf 3195253))) (node (node (node (lf 4764852231) (lf 85772107743256) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 137998104985612) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 738672806019235862) (lf 114912455614661) (lf 114912455614661)) (lf 139654017663206)) (node (node (lf 96216999387275) (lf 7822338307344378200092) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719377) (lf 137999849816102) (lf 3288719377) (lf 3288719377)) (node (lf 123159329702032) (lf 135255903092846) (lf 123159329702032) (lf 123159329702032)) (lf 9445881521099734106302)) (node (node (lf 117110136348821) (lf 139649520484396) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813337) (lf 9932275720) (lf 31339772813337) (lf 31339772813337)) (lf 1810587) (lf 3440961)) (node (node (lf 10478164980977407000588) (lf 1572928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325167) (lf 78074720927756) (lf 17114325167) (lf 17114325167)) (lf 133056612319460) (lf 3539327))) (node (node (node (lf 79791760533807327459983364) (lf 7379508360984463310872) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 137998239203342) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162629) (lf 11140530214) (lf 59928820162629) (lf 59928820162629)) (lf 1675403390463148084)) (node (node (lf 26939175854089) (lf 98966650126366) (lf 26939175854089) (lf 26939175854089)) (node (lf 3691421747) (lf 1130531061630828592) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319253) (lf 7231916401692590342182) (lf 134704470319253) (lf 134704470319253)) (lf 3318163)) (node (node (lf 100615582834835) (lf 116559910174766) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548467) (lf 11140382728) (lf 1548467) (lf 1548467)) (lf 6241820701) (lf 3375437)) (node (node (lf 105014031999119) (lf 1671244) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441922736) (lf 7231862344203410636812) (lf 140750441922736) (lf 140750441922736)) (lf 16443547845) (lf 85771570872336))) (node (node (node (lf 81000833945388945089052676) (lf 116558433779736) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189316623) (lf 85222217941014) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 13288128568) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577880247)) (node (node (lf 936845489248256140) (lf 1294366) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103915996881045) (lf 138005219033144) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003799) (lf 8560172052492199690288) (lf 65426781003799) (lf 65426781003799)) (lf 3424537)) (node (node (lf 7895918115861830975622) (lf 112162266251316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 1044925280483049480) (lf 4362575925) (lf 4362575925)) (lf 6376054815) (lf 3375457)) (node (node (lf 1026919682631049348) (lf 85222217662472) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026932878649892996) (lf 129751902421006) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577847527) (lf 7822203192758487072784)))) (node (node (node (node (lf 10000375941) (lf 9371864802941729341456) (lf 10000375941) (lf 10000375941)) (node (lf 7046750217) (lf 130852286480392) (lf 7046750217) (lf 7046750217)) (node (lf 7047028807) (lf 792714902036152340) (lf 7047028807) (lf 7047028807)) (lf 130307900154029)) (node (node (lf 7526974222789667537028) (lf 7896017197248293535772) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131404458745999) (lf 16846340214) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223377) (lf 129756331606096) (lf 6510223377) (lf 6510223377)) (lf 17181868264)) (node (node (lf 117108257235091) (lf 9371846803936382615596) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 1130538761970434152) (lf 100617327796375) (lf 100617327796375)) (lf 6510157849) (lf 3506479)) (node (node (lf 10268885140) (lf 139650191573046) (lf 10268885140) (lf 10268885140)) (node (lf 8523341879) (lf 134148203675656) (lf 8523341879) (lf 8523341879)) (lf 140752589668560) (lf 3309943))) (node (node (node (lf 10134610055) (lf 86871619387416) (lf 10134610055) (lf 10134610055)) (node (lf 15772000427) (lf 1044920335097200652) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747652) (lf 891795194289520662) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139654017630382)) (node (node (lf 96217938911371) (lf 116558702215196) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737416605713) (lf 1130512369261789222) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 747687701855387684) (lf 14430150867) (lf 14430150867)) (lf 2105473)) (node (node (lf 7822230220957885309074) (lf 100067235512366) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543157) (lf 81367618715656) (lf 4362543157) (lf 4362543157)) (lf 1826971) (lf 3547567)) (node (node (lf 103914386137229) (lf 112163608428616) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806208975238779568176) (lf 675616913677795340) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7047258181) (lf 6641512492847125954576))) (node (node (node (lf 9597722763) (lf 7379517368183718068248) (lf 9597722763) (lf 9597722763)) (node (lf 97318390243469) (lf 1044920335231418382) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 127554489745446) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662517)) (node (node (lf 44531361882121) (lf 100066161770526) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282388627) (lf 107762541953080) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 882796790993584166) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3383707)) (node (node (lf 118208171548823) (lf 123156980039726) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564851) (lf 13288128520) (lf 1564851) (lf 1564851)) (lf 15101304989) (lf 3359055)) (node (node (lf 999903581552459926) (lf 1736788) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953868503918762827780) (lf 792710503989641228) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1892455) (lf 7379409277394614468624))) (node (node (node (lf 95117487743115) (lf 1245208) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169894) (lf 16845684774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 16509747256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781943)) (node (node (lf 10134659219) (lf 95669054717996) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574692) (lf 1044942876092203076) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804116066455) (lf 936856480001851448) (lf 135804116066455) (lf 135804116066455)) (lf 3473693)) (node (node (lf 7896026205551422750854) (lf 139650057355316) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 882796790993436680) (lf 4094074909) (lf 4094074909)) (lf 15101321431) (lf 3514795)) (node (node (lf 100617059360903) (lf 90170355646472) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839069255) (lf 738668407972724750) (lf 5839069255) (lf 5839069255)) (lf 16577781927) (lf 98965710602256))))))
set_option maxRecDepth 524288 in
private def p26415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c42744743899e006c29087690eda1e9c3ba87430f3e0f8c2d2866e9cfb1a042834e7b8ac6070a73cc5ad0c7539de2a0853b0a0139ce0118e728c3b183430e4e75851a3752739c47507ed11ce23984690a9539c627c854a9cdf05940d04e6d8c1e39ae31b86730b6d39a601885e88f0710e430546d78f4e1e0c2d44655802a133428486550dae1d22338c67100ad189e30786269ccf183c31d4e658df61c1a707c24306e519c670787428cdb06fc0a145a78ce2169c33646e7802a142202ec6e700b917a62f484ef0801398e1478dd49cc30ee4131c58903bd095e131825706e5397672e86049cbf14ec23b4e5d8eea1e32284c5c5099a0f8a283c5070a7214226d1c0491b45396e25f8504865f133c1f1432d865a0d7c1974e59800e000c0ba4e57800605da183c04308150c0e1838357060539562ad8e538afe16626c1c0491b0539460af85870a09393e095856309c539364b58c0f86ee0de4484417d832a0644607417982fa002c0bc44d98cf61362625ce4d1c9e312c1138c7a9c9f08ac1198c469c9b2d8c5ad822916a9392e01081ee90bb0d0c19a833f10b930367258c0f031a3032725c193030e30b2724c0ff027535262ad85988c5700340428d488c5318ac2d686289c8f070c07f8d489c8b08dc1414e438bb607da720c4d50a9507861ad83550b06078271fc3af064d38f607f81769a7b0a0c3508d3c9c7703fc0a04e39826e0c0271bc05f014138d629e83729aaf06b46ab854a9c53048c7144e338bfe082a718c6c90b3d37be1d48dee9c5f031c11e805f04e116862ad855d07f5167e2d0852f0b3d1cbe3db83530e7e1cba716c7b10e4f1e8c3934e2b8bae0fec2b184dd078d38a62b183c69c4f0c9434d41c78356071a712c5830b31388e02f809e9c4313043284e1f8e9e1e5e3d387969c3b017c0624e1b847a003a70cc3a9079d385e01e84009c2b0b641b94e13804e04f2708c5fb0b6d383e3d386e09c1b002c00680c48c9716dc352864b0a95382e1ca83c09c130dec1e1474d8f4a1d32703cc6d1c0e317c1068c4a9c0f089410c8c4298db3114636821318a9381629b854908f1191e35286469c0718ec11d83728c8f191c2a54e0181fe04f26ffc15f0b0e078a053c58907721aea051c0a3000a029a6fec4a301cd18fe1d8863e9bf715841f284789bf31a8c2c286890d7137de0d3839d029a07426fac1a7074202c40e94df38b220f146f8c77d0efe1cea0efc1ad03bd37b62c08dec9bdf08ec16182a69bdb1a8c36383d9875a1aea0a2c5370a5e078209fc13f000e05121ebc3d906aa0f5a368c02707e91b3e00086d10d9d37ae30a84509bd3018c23280a09b27011c6c94de78d4619cc35c85390ca137962c886af1bc71eac3bb4d69858635a237bc7a30ded364e27f8d929bc30edc35e4ddf8b9a0fca6eec5cf0c15376e0128dd984c217540f944d987661ada269c4d309b2152a6ebc5f5041137562fa82069ba70b841b94dd18ac211f26e7c6650d35373621d8dcb8be610326e4c2d906511dae01381408dab1b543b585208d7b1a8c35e4dc784c2189a6e2c58d0969370e014800e9b8312fc2a54a65887236ea3ccc5d308e20fea36bc6d70f31298e5328a630a9536fe2ed802907ed1c463d387109b7b10ec6ddc5f3081536e6267886c9b6f04041b94069836201a26dac5211af60f8a6d9c07100e622426d8c7930ed536be03380c49b5b17e430082a28dbb1c3c2c886dd0f01366e006817e8e0b366c3824dab8c5a0a9a6d4c48d1a831b6438547659a821d926d3c60f0c6d3696351820b0bf617fc35e4da38c02102a6d0c5ff0411367e07f81749b3b129c2cc4d258abe34926cdc7ad0eed366609a8123001d365e08f812f001d07162b181c49b2b15842704d938bfa103a6c8c601081d35fe0d58d7e9b1f18041054d8d8aba129c23c4d8b870a0f4a6c4c4bf09cd1bb63cd86ec9afb06ac6be475f8f5a1d7a3c7c79b0f1d361e2ae84789b0b1e9c3a14d838c0208226c0c6fb0ef11b6636c87648dbf1b7c3af84908ec71c9c3d187629aff15946bec387038d35ee3a187a70ed1349e2b28d269af31c8c3d186fc9aef057c0d046b78d461ada6bac1ad036203126b9cd6d1ae3183c3124d6f8b6616d431b4d6d8b5616b431b4d6b82720fc42744d69870a0f3a6b3c33106ce0aaa6b2c097038d358e11d826e9ac311342a54d5f807e03126a3c3931a8d357636c86f501cd356e39a86fb8f521bea6acc0c103c1355e08381de9aab02640f482709aa717e4023840a9aa30b646a7c23b07120dca6a6c38b02520f1a3efc0b10fbd352e169826e9a93071c0e1838b0281351e16b831a9a8b04c40d1463f835a05740ef463d8bae0fe2065c63d0b6218fa064c0c90012032a6a1c7b707821cf636e873c8e431b743904d3d9a7a1aba6a0c7950f6534fe0b081a09a7b1ecc38ec7950e391c663d687189a7703fc0074d39835a078269bc4bf09c534d63998d338f5a1c12698c7b50e1b1dfc38647ab8f5a1eaa697c383079d34b61c4826a9a570f14694c7ab0f5a1cca693c1ab013634961c681c68e030e541bd81a505620f14037873b03761b6e36d87009a47069403781bb1a43039c68fc6fb0f521bca1e4c56d0b2107160d5812b03890f1e0d581c4868f0f241a383c69a3b06942a9837b0371346e0d38571072e074268cc44b08ed345e19d8393078d) (q (ReplayFast.packedGroup 6 0x44c163887f09c613842eb8e9f01e6066c05480bd028e075447b4f3f8d92339279ec55b19ca3cee29c84de9e7315fc2cd491d923a16043638763095612b42498ce513ae277c224897d0eb715544e488c507ba01d479c875b08bd3ce61be855500ea04640de4f2d817a1e9a672c55b0b35247636383ad0abe0e1c0e380f107a91d8e4838f2912220b5c19a86c9123a1d8c6724f2b817a0a9a685cd6d0f3d339648883d7058e23fc0658f2d03f633945cec5f50409247679489110d92241c19a82d7123a1d8e6f683ad0b021ae4316866907ae12ac49184491e52244424980ef058e1e9c47f88cb074207ec2bd8f2b06321d8c247491d895a3ca448886c9120e0cd45ce891c9a0b1c843b34b9d92220f5c16388ff01963cb40fd8d0b173a33942118d831a093cde2bf85048eb71d6c37f4f35811e071a799c269047e188a798c0271a4507be01281ee9e533ca43d24f2f828e19a41954f29874e03bc3d388f70d923ca2796c8ff0c5e24d2794c0f11e4a23141638f231e513cae05888fe9e533cac16382c90956254479488fe9e5712ac1d089d7074e12b41e98383059203bc2248f29123a241c7958845068601545994f2b895a24742bd84930342051c0b281d5125e1c2c1ff86d909193ca607880ef00ea2eda793c5cf03e13c962af8d7c9e4702c44b04f218abe071a78fc04708113c761d383d29bfb01cc05582b303a637f478dc6f50e1536d60c984cf003636d23dec7bd01621eea3c1c5cd0f0534ee01f8d3a9e330404171435385061c741a94f178b021ae278ac0431d2119be020866e8ed316cc3b44f058bb63c12789c5871a71192632482e28cdb007c3364edb8bb600a476d4f11804a176417d81f49e1f125c43e4f0d80460fd2785c5db00520fea784c0631bd53c1e30b82449deb0a3477a4f0580520fe2781c5cd087a3a7a780c0291db918f6013863c9d3f008c74f4eef8b9a3bba77fc04914c93bf60238dba9df710f43054ef98896186277bc2d906553bd607782ce9de717cc3054ef1808a3b72777c43907ed3bb630082069dd70b641d7832a9dd314bc2824ee78712358a772c15902113b8e2e781f29dc314e42cc4edf8cca139276ec5f50b9e3b6e104820703ea35440f94ed98bb607d276bc5db03e53b0e12f81f28ea300ec27886d58daa1d42744c12909030e2c2b283c688f711ec29984808f0b006c761472d81fe3a6471e466f853a1e1201dc03b1d11142632185090cde1cb43a34ed5874e0f42769c2d905f93b462ff82068487090c2db4ecf87060bfa766c4dd07f53b2e2d8862280c3185c03082449d931a442cf4ec787560f52762c66509bd35ee2f78e668a4b14946bd83de9d87133c1ef4ec187660dca291c5e909de148a75fcd6f0d153af61ac81c68c0b16ec30247898f12181275dc3b91d73162469c4eb78aba11da75ac12502113ace2e683f69d630e1c1e34eaf8756076a291c7511b62148a756c2db02113aae2b281c29d5314ec2cc4e478b06077231ec4dd0c79369e2fa860a9ad716240f14aad889a01a2555caab155a152a6b3c3af1acd35966c283de9ab317243054d4780c611a46f546458d3e191434e4d238ba60fda3d6c5ef0c161b0c6b647a980fa003a3d3c5831a711e9636483d68f4717bc6d3479d8abe0e2c0e3479b8d86167a3cac55f03851e4e14787858bf6081a3bfc6010819195621686548efb06ac72347758702348a3b9c5611ad506e60d281b8839b069c0e641d3834e074a3b8c5651ac906ee0d281ba837b06940de41b5834a06d20dbc1a5036d1dbe1998d4683ab069c0ea41d1834e07420e7c1a7039d1cfe1da8d588d631a8435846ad8d421ab2357c6a10d5d0cbe215832e8e1f1cfc38747038e7e1c0a395c77f0e551cc63bf877c8dcb1cc437247538eea1d4a3adc7950eb51c563ca87148deb1e5437a47238f461c8a38bc7a90e2d1b4e3d486d280bb1ea402e47598f521d62296c7ad0a591c963d687248e5b1e4c3ce42398f3608e2375c7a70dd51b363d286cc8b531e142d4452d8ede14b2395c7730a591c5e3b8852c86a71cb41a946d38e560d4a11cc7170471000636980008d9b1b340004ea78b6a189273dc1ab1cf53a962fc84069d47157c7124e69884239a2710c6a51c4137fe0d68dfe9beb15ec6fa4145875605126b4c3a91ad10f6635183d89d4317d46ee4d2583563492084c1af0211194635286508d6b1a8c35a46b98d461ae235dc6a30d7507060d581c0838706ac0e141c98356072230cc6a70c3107760d681dc83c706b40f141db835a076a192c04506493a062fe8e809ceb010473a4df9876637e2053c6a3014d363e0248d8e9d3f11b41fb4e9d897e140274dc155001d3a6605a800e84e70bd41b9426d84da0d641394e978216067274ac5fd08150cbe00d832e9d27003404e4e918bf2102a739c5d31ce535461d78d508e271cc43894e8f8a62140272ec44d08f91d2672e87489d1b16146f04de58bee183c2db4da18ade3792192c3251b4118ae2b2862a865f16fc1974e8b9ab60efa720c0491b21136e26d8e409c6701141928e329d1313c42004e8780c6152a742c043081d39c6308854a89fb13f47384e838be610442054e81808e13fc2064e7f8ac2138a3cfc5ef0c151e463cd87908e531eb439483528edb026c09e46278b92189a3b4c5b50c751d0e0c9874289d31a0419644e589ca) (ReplayFast.packedGroup 6 0x400c1b6835b0b9228c41348a3913da25545238a13143e179c0d881af1b86283c00c836d06b60d8c24489f11ff60a8c10483091512289c19286910d0227dc51583d1141613c41de89ae9513182c20884ef0a12288c7888a0b0e8627ca4aaca1f036206bc6e1836d06c617d42f985f11fea280c151802504f227cc5138a13141e14fc29b85450a02138426784ef12a9291e21d860a94732a0c1168a88945f28e451d8a47145e00c46dec4cf0da928c65418dbd146239ac8018dbd203a404c2e4836d06c6407c6d382a2a03f407c7fd8a8301e6408a809ca8306da0d8c2548d75054e404c80f90238ff2203c810c2b10fd5407e1b1835b079d40763149002a037088c1168aa89b7b39ac50f836d06c6406c1518ffb13e212246de8a12a03739ac80185c90c5218942d8836d06c6081c153860b1aeb12a46ba501986b60da47938ff5004a0c02735d0030c1e39ac80b85c90c49405e8058a929fcb00947f24e6ba01639ac549500f8bde18da735c5ef2006183c29f83631cd6403c2a285ef06b60db413490030baa183c1b486930ca216da735d0030c1e0d6c1b682690baa17bc735501581c6037451e4a3181ba28c2809c0d701ba28b2808ca13143e120c50b500f8d7218da806c0271c91402e8058a82880300c4200500b845e2a22804c1af0356009409e50078c1e3842802c1e904d119562e2865493ab163c4ea50039506400c54b407980b6034c03c5003a00628c2519c1b1035a033414e821714652c2e21084331615400e1ad836d04de094449950018cbe0c027ffc22114153ff6507802913fd3fde4ff8ff70462081c2fa8aae9ff706c40d680cc9ff30e5c1e14ff79fee08341118a029fef2a9410b89fe9feb06bc0d8800e8dab13bc36a85e89db718040248eda80eb01d40dd4ff38262067a7f8c5d30ba2137a7f7c5870d0205c428247378e4e1cda7f6c6a70c2a152a7f5c56300ce017c2a5835d038d3fa62a9875c9dbf04e476f4fe782d205bc00747178ade1a840d285530e2d3f9617d8fc29fc70af402780ea9a7b08dc0578d3c9fc30ec42c3817103bd3f7e22384410be6103a7eec5531f913f6e1d8815d03b53f662c3815f03b93f5e2c3815f03bd34f615983a30c5e34f27eac3b102da076a7e9c49f0ada3f462a98fc91f9f36042c84fcd812e07227e5c5410a7614127e4c38100de06ea7e3c5d10c4a3f162da86669f8717640fb4fc1876e0aa633c85850d710a961548361054939ee0958e7a9f3b0e2c7ce4fbf8d7e167a7d2c6891f493ef609584e09f77058c0d04fb98b021b0c35dc3b70d7535362af8d4c9f6f02440e14fb58bfe08127d9c12903453ec61d482ce9f5f0ea41c38fad8d920f4a7d5c2ad0f493ea629885049f3315f41d2866b1f313e9e02082029f4b05941954fa3874a15f43574fa18b02166a7cfc3a9058e0f3a7cec129038134161418d05091d3e061d48f809f370e0c1e94e2d9c5a1ac27ccc1530d6234c40ea4dab815236aa7cbc71f05053e561d483d29f2719ec35c471f8e1a1c7a7c8c1fb04f93e3e1c38f1c9f1b0e0c78e4f8b8ab63ce27c4c6c507ad3e1e1c383d29f0b1c641414d7f812235fa7c1c39f0d593e061638d2e9eff1604361859a9efb15fc2ce4e3f83fe38fa7bdc3990d593de619f8e0a9eef051c74b4f75808e06827b9c4ab0aba16627b8c08b00fe003a7b7c2d906013db629d847c9ed711e47b4c5d307f13d9e2a0847c9ecb04c42714f638abe34941e3801f0106046c00747098e4e1c227b0c5d707ed3d7e2fd82049ebb157c1e34f57871a3d5a7adc5810b313d6626181089eaf157c79a4f55811e07041378269024e3d4a7a1c57b1e853d4e2ea81f49ea30eb43628d8a87b70e1416183da9e9f12fc281431983f60c627a6c08f038105160a2859e9e9711242474f499d5211f27a3c13106013d1636484b30b3d3d0e05881d49e830eb436283d49e5b011c6cf427784ee0c5a794cd41091d3afe2fb8ebe9e470e9c1e74c0b8b0618fa381c6a10cd60b5c3814c05876a3cb25dcc3a50d5a1d8669881d28e1f17f420344f7816215ec350862f091e1d843b386d90e2e1c3c3d981d509ee1ac259ac57908921d6a48ec62f0d5d1d8e16483d68ebb044c0dc475b8d5e1d942474757897e137a22fc36104d505160a282c90f4905163648144849704dc1e3414584960e0c25581450ab612b42cd853907a60d7c33282ff1b7e137a0a2c24b0706117c3ad855f0eba05141eb83d301de03c41d680cb13d624cc462875711ed05161d5814501de0f523aec3830956117c4a884ad137e3ca44c683d707a603bc1d583ad11de032c4ec81fb016218bc59a8c051b061084605475b895612b479c875b137e273428789d28eb7092c1c1845f12660f5c1e980ef01e20eac1d68f2511ee27ac06588c50eaf3c8c397807517711cbe31789608e571cac3da47038e5e1ac222fc2c707b70ea41ea424b8956275c48e8763089225f44f58579049623142af8387038e03c43d2424b9e52266c1cf86a106fa12b424981a50366156403a875b13be156c381846108be0f6c12586f9037a042c27084bb0a7212fc38b859b13ca1ebc35f82f18cd61ab2125c55b034a3ca44cd839f0d420df416b852d0e5212ec12584e109be042c32981bd1af20bc2381c55b034a0df4794899b05ae12b43ab875d1a6614b43948703097608dc0de89610216))) (q (q (ReplayFast.packedGroup 6 0x35d4518430f80220c3c557860f0b920984312430f8022060c563821b15dd00460c185490a6e01ec00885090dca0c3c21c843b145a2bbc1138ab1004211e455a46e58a1200440c1868f0dca3764130800320310c3e008850903060c3c37245098bea1e4c14780450a120812187c07b08221d142a4853f0a6e15146ec80250e96000c7318a6316222c8c53a8b0515de00b40ca8dbc8023218c2fa807b08221d140c181af0a7e0d8c1b48545035a0c3c6ec8261004a00843a580030022082455a84531c0a406421d868f0a020cac0bb8181145e218452a8a6714ba296452585e509de1d0a430c02d01a2122402b8a6f15f61b842678d64861f01ec3a285490a7e14dc2a2830f149e2184527843b090e3122187c07b0e8a060c113830f087629542438ae6861f060c1138745061d218e0c185f506120814147820900063764372853f0a8a360c3a285490a6e0c3c1138a4f10c3122455546e59562089c577430f948a2b8a0c1c30f00f61d144f8853f0a8a060c4fb8045064a398c50f86e50a0210ec2438a168dcb27c42fa840f1cc6287c2448a1283070c3c2fa874513e2060c184886083070c3c2fa874513e21b940c188619b0608145418a128307376c4ff8147141606bc1ad81ab06c60da4195868f14460bfc17481830286009c5078785899a25e20c1c30f00f614dc2a284df07ca10e421e818320211b96505818d028e0d6c1b1853706d215144f9819f0dca0cac3478a2309c60c0426882eb10b11b960a3853f0a8a360c509850309e2218a187c3630a6e0da42a28a030dca27dc3c289f3030e282c5578327033e083c1878dd90e963ff427084cf10c11b9637287859bb62aba372c6e5155e1d2e0148dd88dcb27cc50786e50e962abc6ec80030d1e282c50181af06c60da40d68329144e05fc18885eb09d61d0a3a5c35b06d22abc18082611e4d1b9620884151476284a338ca970ce21b945238ab88dcb282c5248a188ce329a46ec8261004a0084008802915523bd44fd8a5f005a19c45748a3f15fe29c4216819501a2015c372874b0f0a114c3144671805a10d41198a6b146a2b7c0c8832f01a219c2554ca6900061e4c3a28aa894d329a450c8a03043a282a554caa915822af4573823316292b06577823316312af62438a5f94be08cc52a4ab584c218a2557caa513fe280c1078a0a9553285c4f88487143d29de5578a7714312a4e2fd828f1ccd2a0e1478a8294d329a45494aa59552089c10d8aa495532ad41088aa895732ba41158aa8948f08cc5234aaf95722b041088aae9573087c1158aa495272ba410f8ab49507122450f4a779406084c4ff4a698466086c5604a49845208cc4ff4a479432089c5574a458912295251ec5d504ce07ca51dc5c91de528ce2fb863a8f0717cc3c14a3185560b3a516c1af0362012400749ed852a03224eac04308891d161468744936715f40e94955800603323a2c1b1035a010406646ed9a6a0f0a313c0491dd9168e39a83be8a13183c1b183690b92384433b832a8803187c2db41838c1e1724311407b8bea3562009c9550026285c5798a828027060c0098a83201614244d990030b46189c22c8a3b00f61002313cafb090612145828a590c1e17bc31d829d042e2ae22d1c01303062a0c229900b0a1226cc801854906da06bc1ad853f0a6e15140d88dc304d2189c2d182231555168e2418223156110062008a3a8307004c2298a83201614244d9900306da06bc1ad81b113da284c22c8a0f1b8609a431381828027400c541900b0a1226cc00985a30bde183c509863b090a27c414e8a471405168e50981838906287a009c9550a122c2c2848013030628ea200c4831489060e5418483148a01ee2428a331459004e54182231506402c28489b3200615241b6835b0a7e14dc2a2801304d22aac2e484831461004e5418955201614244d98013036206bc6e1821708022af2009c955036206bc6e189d500262a0c80a803103061d3c3aa8d850dd61b9403c807b00ae085c11681810906168c1ef84cb022a402437645a3960a168c52c46ed95de29a43378a4a830725544ea8a83202a08b40c145a38cde2ae2200c4411d41060e0188013042e2ad452486e100ae060c3a286ed1479060e0c081b1035e370c56f81ad07c20f7c2d184cb080240242758a6b02ee060c53b4a498dd628f603c8a550cde120c5774a319ae22ac2515c22d15c527565418509045a2b8c541822d042e09340d781b1090612144ea8dc3154a2ac47fb829d149d27565418247201625544d990030a9214dc23c862715dd26ce5188a18821f3614367810f07bd14268058a931512255480185090b92183c30085490a6e1e0c23c86228a133a0c54189550a12152429b8a6508f20d6c29f836314560f442cb89b3045a2b9c56f8af908b227524d9c5370a7e165c51e8a3514920ef42c789b2945714245418a2b045a28d2515c50912aa2a0c5158af3845a2b9a515ca8312aa14242a4853714ca11e4515822d15bd28ae22c8a830a6e151434984df045a27342668af28a1315244aa853714ca11e45448a8313da285c50f8a0f08b228ac0d881af001e004434886931b0636445138a23061213ac2f285089457282c1ad836314560f441de89a49cd705940cf4a899472280c5418a47842a282a51cca83042e08b455a4955a01625545494a31845a2ba24aace6b1506) (ReplayFast.packedGroup 6 0xf42840c3ab07a518e62fd8638a0ff01c40db507d8a76020c034507b845a08c410b8ce2a0f308545bf50778c5e2fe2731c4c50cea197c73150758bea1a7280fc3a50afa407c7d1507398ca0c44640507185b20c9a837c1df007e34e2836c389026602540e0506b8a72077a834cacf141a08bc50d4acf94122b3c1198ad6a0cf2b3c559821b141141962f886bc9583158c56042078bfe01041034c438aee0e941788153203d2d5e5ab82270436310a5abcb57041e2d5262fcc5f043a086c5b14c5f98be08cc5ab506385e60dca830c2d90cf60ca282fc0450f2541767af8fb50d6d416e1d583ce9f2f16247cb50599a623e8a6f2c3b71bc9415e33d8a02a0ab1b2c64050538d0205c41955051828e077a57fc56315fd413e1e287330f562472826c57d1bed412e7da8d8f04060114283503d85b23a6c6a886a5207941261c9833b078540fe085903ea08f158469b504584fa0d4418b4da58b120ee46d2504385b603fc17e50418d121af281fc06b036940f616c8d51075e1a9c557503b82be067281cc66502620c0a81bc5f70d15379631a86331bc940d60568d5ca0673d8c43050319cca2182817c5ff160934860388d20a05b0d84138502b86f6218248ec579123940a601f819a95d32ba43db502782c6101428350258e66408e6998b0aa0430e5c585501f9a620742797ca391e5e074280ec5310a8211fa80dc735078936ae7d18dab136540665508aa31aa133fe22e8cfe9edb14bc7b650178d4e08fc1b94e9b871207ac33182fe9bb7056c74d409b8136376a800c2dd200140560f58663060535766ae870aa02705547ac501181922fba805cd3503a10c66392871903f60ce418c5009897e393a801c3a103a53ffe0d782db1a9d3a0e0608e829ffb07a409683029f9b04cc7e64ffb81560e845734ff783f6315a7f5c0a908e10c6618c835104f93f2669c805f16313ef602282069f4b162431f4f9786e634e40328b189ecb0484099800e9ec7356c1e24f359a6a0f1278dcd3503a53bee7f381de9d73113458c4da59b4a010475c4eed8e663b5e6998df49cf316ac73c476d803e1db2766c1fb06723352761c0c505553a361b3835905fd3a0e05f800e9cdb077c6ab817a9cc70b743284dfd8c1237f2721c2ff060238e601281f29bcf0b7432f8de69c5f19e47464e0585b6003a6fec6630d351a5e33186969bcb353c16e85b69bc737d41d08f969bb715940e44dc382622ac26dec121001d0916225844d048936e612082aa9b230f1c6c881c69b5300847714da1808208226c8c01f014135d60e383c7003e38da6b5cd5b068d359606f8bc29a7b0b741b94aab82a60732182caab06092ee61b9823f0b6d2c8e3768df69633077c69c803f018d27564ea8e2e962b34d41df4b11801a05ea585c0ad0af6074a519ca031466029a582c58907721af257fc13703912bee31a85b695f319945584af380e6039a577c23f1df12ba639e83c295cf15dc0e94ae38e7a0f1256fc14703392b6e11f861895a70084761424b8716092a566c1530aee0742563c54108ed2b061c481370136072255ec13109c92ae611d8d2c95630f942724aaf8b6e2a94100832895570d9c1384aa985e609c2553c26d04e208ec1694aa58cee19fc2db4a9787160f1a541c0731fc529d61d08dfc94e31a846d045bf886a16fa284c42d0a1129be0d58fea8c5700143154a3d8cca28f2517c563145d282e1d58a0a8c0b17843024a6b85724082533c3b31f49298e25f8fbc94bf15e469e4a5d8afa2ee23aec37f0eb906a62e68efa80bb06a402e4075870201d251cc57d14710bc61cf82f08dcf10b43734a59871a3cd2125c563049529561d587a68ee306ac3b8473f835a1cfa3a4c38703890bd617a87488f73175c3dc4a5180523b5a3bfc0490efd293e0148e4287b30eb41ec8de50d7129261d28d330f562922525c3ab1fad29262be8a3903a219a40a3850480eb156403a4a478b06166a522c5590786356c03a4a3f826a072251ec2d91c7128e61d286ac85e315d41784a358b020ecc35c4a318aae3f22189c57d1a661eac0e883130d5921862ac8860945f04dc516c66509c528ae1c68f62944f023c7ce4a23812239ea50fc14d1a35286633d832a942f0ce41a34a1383a63c6c0744a0f8aee053c0e84a0b85920f52503cde30d59280e2c483b90d7127fe297853913ef19947b249f382ba0ec419349f18cf21a624bcc02709b63da2431c565038d218603881ba8fe715ec35c86b5072218b479481d288e30ee46b5446788ce11c42a546318c1a18c23efc57b1b52073a3a4c1010c9116fe2df87490dcd1ee60138ecc8c6f17e431b47458006102a3a1c58d0d95033601f80cc8ce31f7c3f94509832236e21b4c3690f7e04543e843698232045c3dc418388d636fa009c5f90c75004654b8011202e17241b485f11cda27ec0098adb045a2bba009c183061e27ec0098a39009219c402084890a1119c65158ad28a1329541168a5086d30da40c1830f13f6004c0228a3886d30da44fd85f514710da62e48183061e004c00181f513f60db41b183690a8a0cac51c8041040a0a9c30785b70cbe1942187c0211479060e0c18a071ffe27fa0c1c18320362a9a0c1c22704462b32008ca970ce2060c0088aa5061e18b400885c904c21424372c5b10c4914261308dd900061d2c010836d06c635643148e050952)) (q (ReplayFast.packedGroup 6 0x17341fc49599a6a428243dc51b12b121e643d88790a2a277243dc51b0a1a21ea182c029060933c65958b8901c22e623f0c7bb0a361f825cdcd6519e12e1683d8b85043208bc5be4b85a0f62e1410a8b9a86030e2c7028f650601457e2b886dd039d4576046800e9d6b0b6c75a4ee585b63b928adc3970789456652884e6a2af196c06b80db16c122ee2a98551117545562a8881c9d032c141dc8e8103bd2ee61c48bb8917f154c2a788be8d7b0d5435e4cff99fe34228a9c6fb00e941c62e983f29d83035c0698b2699c70dec1bc88929987330c6718bcb01a22d82671c0d501b22c9a665c70503a1330e5f98bb701be2cb232dcbef0cb631aa5bbc3971e3508a635182d91d81084e5bb8ccb1986084c115822899972ddc119821d0451330e5b8821f197d2dde5bb8cc3041e089c1144cc399c608445cd4b779996330c10d8b76860b0e240118027060935966b28bcb01ba2d826b2c0e101c62c9a678cc6b1aca2d6266dccf119aa336c1198b7a99e333c45c8821d171133c610f821b19e123c601f804120e11fa62a888f08fcf1f9c3f449a78aa2269a8a8ce0506e523f639885908fd31fa447e82bd0fe11f9e16087e690c70244431514f8ae20e5c8a6c5910e0a074a8a5c6ed03a5273e2a8854f139d1f9e15a82bb0fcd307e5c48191183d205628d88149623002458847e9856e0abc3f44dab8f5634cc11d82c5075e36aa8a4c56314b143568718e6515993c9e00580030285334632e90d4999b33343558cd098f7311c7938c7aa28f0abc11b827ea28b365c0d14fc58ba23f14311514385ae4482196c16103fe0cb28a0ce4b03de070289fc12b0391298e2b18a62a27b158c0e3513b807e05da105c045041507de52781f70baa11da84cc35306e5030e0619098a273025409381c0a26f0ee482b82a902f50d4e19083528e6f0e4c39b513597862d640688beea14b00148525133800a000c06240c3801a002c0615131888612da1a9c1050c990c2e18583528c9b1934171512fa1ee0f5a384c2d7073a1c22861d0c30dfd447e2bc80af223d44962b281272249350e6a182f0a25b19947a34efb8b0e3bea04dc38d013543e687c82e2947f158c1c68095147d44ae1098bb08d630e7c3585129870a3c726a0cd4121fd3fde19a8ff6a24f161c72d4fb19f620f4a4f9c9f3051a3f6a6bcc2d71af10bbe1bb82eea24b025c0e151238cea1314280464b8bfa192a75cc53b1d71448611b837d0da53b1e1c38ec6a23f18bc87f4337866e0bba88ec6810d31446e1c390809ad70d046b5875ca06340c4585511986662c5239bc3330e6d14ae2b0847f0a5611f288bc5d50c4535e61bf8d7921c5445629381b8a227003400580c6a22319e472d471b8cf61af2295c3e5096d0a0e1418d050e3614ac369510f8d12396a886c01f0275193e32784c705c536e61d28db89c5b0b841944ae987322ba218ec39f1c5a0c72885c4b7194d44260b38e82a20f0034003809ea20b003404f51039a661eac6d546b18aea1ac2819c37b206544061a090890eb943fe2248499091d35e608c8d78a1fb0b7c19550fb98f2328c1748c48a1f335bc15550f7814e0a5475d501185a24042820c3b3208143d62f985b6a11b0d5c1954e9387624232336c01f1d2619b2879c6c50d713c1e26184c105c50a6614c8f06840f3f6c0ae820713e543c61d28b0aa1df07fc15050ed804238862e781f4850b0b8432e8e2085030a141a68280a1d71a040b284e90c4e141a874c5cf04d91dbe71f85411bf51cde39b876ea1cf198432e8afa8e6f1cdc1df50e58cc21a7a871c37f0aae04640dc50e187260f0a6d5c3a51b552b361ce8acca1bf12fc72850dd82aa0b8a86dc5f10d15436637d81b8a1af00a476c470982a615dc18d870903a135e66bc82eea1ab19842db4a398a7611e217ec021003e0bf232dc0d916b1195e51c87328b4b196c2d2865695f718cc57d50d3800604f2868ce012175433e180802505fd433600480030141432e2be83a503a10c4e1d2831293670e944d9504d87e204e46ca4db9878634d482645f78bee36e400750c988061112863c241010a2ab2862c393077d430e37a8fe2a18312fc71fc3e51b2905b60b68e3ea17f174431241ed826607b41814ae995d21aba85ec709062d1d867d183a50afa1d8285dc2fd213e07ca85cc5d50c491ac633586b0a16f0b64331865f155d383e3538e0ea16b12fc859c56107ca137a858c16d02ce003a857d0a9008a0a82856c39d161534f63528d3ca157007c0108302a1530a9c15085fb041137062b08dc0a14f0ee47e450a58006031a783c0651e0d3fae0a38fea9f9b15941c58fcca147131c2a550a186f20f126dec24b071606ac2b28e890ee218ac6de8a96a0a70ec482941378cca158c09b4f2f8afa0e9469987ab1e5d3e4e1d98f92a13f0bf42ec830095e712645794137826e34da84ec2ff0baa390a122c24506e5426e1cc83c494731eac51c5099807e05d284bc58703c542561d690938d8a3e6a848c3ab1a71423e35f8a5ea11b161c0b881e28db71b6c3da4207840e0caa114cb7d16de08a45c2508b8a8614d42704c5f98be2d6c62b821f18f541962f79064a10f126484350899ab60f0a843c0af01cd420e2ab90828eb715e43ad478f873a284a3c5c78f0f1542162ab837b210704540dc445f82c238fa17dc38905f6099c0e443d188be) (ReplayFast.packedGroup 6 0x178c54685bf1422087c1188abb15a218e485c8b07160618143c3874d1cd200ec584832514f116fe3a885e304f20ff422185be937b28741188ad88b7f41a450690b90b8626f42df8af4937b2a342a385350bb23c44569908b14da11fc4de8a368ea3178c13c83fd08862a342a38535046608741179069142228144e090b90ea217647888ad3211627d423f89ef137b133c22e89bc8ea3284451284cd0ea227e4192869a94ff29fc10e8a8a8ea306343a84a998bfe293610d8ac28c731a9c351828f0c71270650e90b91411170e5768233143909e64e082790b86173c3cf8a8d06de0d9475082a3129a205c15b90668b87473c259427986de170c07785cf0f3e0d946ee85f50546293413c4a878c5e272a526ca87230e085c53f45c38b9e1e7c54c8489149909e62e190b904f227062e786a70d4a46fa13cca090b9e2a341b783650f3e3a845108a05054609e22e1ca1d1422170c6da85cf0d4e1a944e091b7145127065128a110b9e0ff454686a70d4a14f429a85430cd2137c28084cd09de27048dfc6070b6d36d65088a8d1e2227d43478a0d145213bc6da4a8da37e2a3421089fca39f151c29a90b9199211fa8e6c5470a6a11e41878476a38747246df51bfa37e470a8e5d0f50bb641ec561821715ad47262a385350e96333c23e51bf886a43d48df8b010bb6471e83d91c59586086c57551c3a37e28442ed907b140a43d450d821d1419470610c8a08a37f10ac87a842d143543d62e790f4a0f71a9c352907aa1eb1a9c35290f4a37b008412f80ed1c6d2b1610e8ac484f309e44a651bb88ba0f8285cc6a7217146e635386a30c6d42e613090b8a36f17c42db51b58cfa140201ecae5007a2ada8d9c6a70d4a176c2db51b19e0a129c78551af9bd6152a58ccb11163146b67cd81429ef71b047bd51a9872e15c46f94de58d4637928cec0ad093e453a849c3b9212543ce1d690f29ec7160c1d581de87c700542e183e29d9f0e246a790170c75397e20d8c9a9c2f1a9435385b697670f442f8860a975f2ebc21084331a252ebe5d9841b175d2d160ca8193168936a6225847c999f097c5284521831613c42904cc984be36a263dc5ed1c2d30863488c8085db0bb461041e7988e315c1088b5a803b00740f34b9f999e13346644b959ec6347247ec55d1e711d5e2b788fd1ef513e65ca84cd173d0f46348868f0c1217341e889b709f227242e7875713be146428789e913ca1a044cd83391e7215744eb83dd18e91d5e81c897d1e7a0cfc4f4851313ca320433c851d8d8227aa27cc9c910fe147c28b851d13d227943ab89de87a317342e485cf0c121a3c348860318f620ac4e4805307a221fc72f919d0a3e145c28e89e913ca13e44ef4e5f86860cf44be8ecf13350f4634786910c1227242e785cd07a2397c4f2868113360cd44be838322d240e47d691a913bd0f4634785c90d2218244e486030be2173c2e68c7b1056014c2d78e5f13ca1a041e88b7d1b06467272fc5130a1e27a479e89de87a327244158053133607ec4b083a91f0e23141e8893300de2e5459584250146397c5cc44f989f2156c26f51ab864a06828cecb95082a2e5a63dc9c9233a051449989e92356277c289851f13ca21fc3409039133625f419a81e518f546ae0a291a98a3227a28d3c2c707ad21be029886e9d9f0b6476751a58a8214cc26f43d185860f428d1d08107ae0e1416751a18a72165a250d1a1102e128440d51a1894a128c4df487d90ee21f428c886ea2d715bc8b5519f8ac2137a8cec2c907a1397e72f84b6a1a7002c8694e5f9cbe12ac2ae87a5059e3cf48cd8f390b360ea48ce853b1f0e11fc33681a287a30e141e8519d9efe3c74345519ba2d23e6a3abc55b0ead397e2ae8e5f0b2d46661d58efa9fe3001400191449ce33fc431186a71ce1465e73281d09e8f0b647a35195876a162475d919383be055474146b7876e1ada8c8cfe10fa5463e303843ea31b154c3eb518b81623ca28c4c37f0371461e0208dd4a0ff156483f462b835618aa8bec37b22f92aae1ce8aaaa027047c809491d8746247251ec38b147946162ad8a4694170e145054fe986fe3fa2008c36d0022186c1ad826e8e070e7c38144f7874a13da7aac38d1ea91cb601f872ca2f30dec8bc51838d0214028c0c399072a0e4c4a1517f82ca39f28bec3811231239e46c82f111cd45ee0048003014945e684481ba9dcb047477251638b9a458a83cd07919be085c5ca5079845a41e266bcb8b19ae086c67551778bae0fea8bac397141d45ce0228e3c9c130e5c70450038156400a8b8c7790b211036023840ca26b0024001809c9997332c2c8507b8c0216da4d8c9ad0a1a26c2760c5710df21bec699877903a6036c2c84bb7a26a3b0459680dd176d205683d8814a2af0c94280465b8cb6455c59680e317e533a6115821119d1177633185dc860b0c141fa45dd83d617728b7c56f1be545b61bd8df291fb23f43da516b940e16428b4c35f06aa0bfa050c00d000e02828b3c45d179542ee081813ca1570e645385069a0d22b3a711d0ab1c4538661c18e1880cb01941b942db800e0b6c09290ba95ff0e2c57f4eb589863ad2522c38114894596782825f08f5205640a87c0a0d341a4116823115d5336e7b283c6970b2e1466d516380460fe28b0c37b037541ee28f85190f893b962638ee49acb172c2e782fe93bb)))) (q (q (q (ReplayFast.packedGroup 6 0xe0c76a45a5817a1692536c45908ae2f3a530cd270969296e1ca83c494af32148b38c9e94a735740e94a4d870e0f3a521c0bd1d7529068ba8d351ff128de2a9837b2351192e32580a694530eb43628f8694430ffc2454a1d892e164250dc62d091528661dc82a89413154c3ba49f9815e43fa4facdf5089202c424b8f2893df0ec40ae8ef69383199455e49bd83ca0aec663498985621e5e11b80b11bc51e3673290e28f17159404881c88f130e0c7b7478787723f5a3a9c5651f6d1d4616c83b314311d3620c8b628e8f356c0dc432785b20e9c193474196da084463241e796ae079a373c3b320c11b6e36586988daf128c2c846d5828e346a32cc56f1ef5192e3488b048c7312b43cd461b8afe1402302c6670d3d17a62bf85028bc30eac78943bd877a31a22efc55f0b35170e1da8fd68b8314bc1e345bf882a2d722dec571073a332a2d2c3b51a71132e60a819318f10f561c183d4865f0e641e1423188b63222117d07919ad08765f9858f17f9086610c8c2f09e6326210cc4f109de30ca0c1c1831822133460b418389a2133c646403d807a327420f8c92807b10c420d8c9480770864548803d0076435c0c1846b0cca3c2a01ec231007a00ec86b818314a2091c2ed8a8d0d4e1a943328f0b08a6170c119821d0b762814708822f144108c601d82311e0a10f454a42318076435c3328182807b00ec0c18f1123662a345368a0d0462064457590f50be217d421e832f15ee00f478284cb0da908c601d90d7030608c457284370cca3c12118c1831e2200ec5368a0d0322176c54686a70d4a00c41188af71cd21b543a984cb0f1a3c2c10f846b156e170c708860515e108c601d85bf2365060e01d91b303063c1421e823115d6286c2d28a4c846300ec0c18f05087a46cc1188a0d043a28142d2c5ff0d3508c601d91b303063c1421e82330b7e1a6a0c1c03b2366435c1728a8d0996060c21e84370b4a28345758af515ca16f401882310b7e2bda2d2c03b030610f48d985a50bfe2a5411985de8b4b00ec0c1843d0c71060e01d90d72366060c2d285c11b9e08cc01d91b30bfe177e10e8a048b8316945068dcf0b7f17fc10f8ab6830700ec0c184cb2366177c54690f50bde17c42df8a0d15ca2bb45788af70c1a39a43a78af50b82190c36b45bf86d60d942f885f5065216fc29e85430a0228145148a15062213bc4c445bf8bea17c4197821b00622b2c0ca86d48b4b2bac50d8a991b9d120e3c5860484f3100c28042318c8617a470f8658843308c401d85db090609e450a90f5043109e62418231007609e48e58ad5045a2b9213cc279090708c42f0803b0bb61d2c5878aed21ea41ec5628b1684631784249803b23660ff411891c30e9616fc2f78444846300ec8d982310bea41a2118c03b236609e41188ad70bde1692118c03b236609e430d84830bde08c2241c2170905186e50d85ef0c95120e2418ac88bc300ec2ed85e10c361b6c10c86e7142908665048a1b20f60862373c61b0bc21b6c50d8a090dce086610c8a048dcf178401d85db0d4e1a94708864a8db700ec2f086db2365186e2f0803b2366186c36dd0f50bde2854325c4831441186e30d803b092611148e146399b9e435a30dc03b0926472478590d70bb61a9c2a383710a7a14d43258dce8bc71b6c48e45e1892600ec8d985e10c36472c31c84450bc518e62f785f50c721b9c10b848315a91b9e2418abe8c732b7410b8ac88c3700ec24991c30bc246cc2ed8607238e11122f0c4930c0617842f1c03b238641a22f0c6030076178466790688bc314f401d85db0a6a1a9c2a383710926180c222864b0c36435c23e8dcf1e1516962418adc8463085c561422f8c0a1e2c30e403b807608bc1188a1b21ea2852118c22f007608c4586803b0b9e1a9c35285b7065f2b942fa821b157d08c687a8a95045f08c4197803b0b4a2c4c572822f043a17822d2d1b914410cbe19785a48bc32b5431c8abe8b4b00ec1198ae4865f08c48dc823315e108c630190690bc208c42d285e31b0a1b9c1198ae115ea0cbc7888a6c8dcf08c42f085a50bc6361411986e715c1178e2f085bb151a1e222d2c2310b762a343c48a11046216ec5468d850f2e1d044f7825f15a6392c2ec82e5144a13342d242798c0641a2118c03b04f22c3c50a85e3161a42e41188ad48bc742e456a85d50d4e1a9450a8217157e17d42db4279a1ea09e458b85d5217241ec56b8ac3042e286a13cc2792172170a13cc78720f617544de403b84f200ec54842798d4e1a8c2f1900f0e8e1d3422b845904f22c5c1878a4084f3178c4e087470e9a115c22c803b239a1d4452191bd04f11d3601d91cd07fa2a343a649c193821214529822f14ad270633787878f0e2acc1188a048f0f087c8e045e3890600ec3a391cd151a1a9c35285e31642115c3c38b1b0b9e46fc4df47878e8e120c01d91cd0bc62c8422b83fd151a180c3a6c43f137d1d1e01d8afd0e8e1d3458085cf0d4e1a942f785b68ea31a9c2ea8dc68e9b00ec57e8483090a2c1c52d866f15760874570474789062c1a3a0c0192375178e35391168b7f120c5904279890a298201dc27907fa2a34221803b1602286c01885bf1e22422c53985090322133c0cf86d515d62c7c10d8325158516fe13c803b1602286c5468b1d099a1b9c3a087470e9a36c47348521163e29ec19291c48077) (ReplayFast.packedGroup 6 0x32b40ebc23318fd019606381d700c929965328c711e0232645b58eff221d3c06780911717f529965b58f0121ca2fec2e68a65087a1e7c3c18cb709123262532cbfb194a121453250e59e022fec8728c33008e326488bc7c70b9a10f43cf8489196d439660c81911e02051c0cd804b18a24394888c21118c543965fd85f5009206a464c87c7890a3292025c00317f633245e980d10f82012c28382190bea1f1c0d480f48f8333246ec83fd0be610e477781a91e0a1f046e84f019e0201048884f01953a43946288f012223318c5b5821b18fd443e10b8c62a1cb43946318e7518e2088c5b550e584222daa532ca65193142e60c88c18a07f14ec29c8dfb207e38fa7bec3d121c92c1e0ee81db0a5e2c1a7aac007000605ea336c5851ef9061e1bd87330e6a34cc37d8d1b030e06e20dfc1bf0cd90c661cd8318944f289c7aa50b7893e42e212dc03b04b523c61bb88f0937f125c4df4a0d8076283230ec383210116ee2dd861c9efb05948874a758ae229d2780c03b1e013bc601d8ef09dbb00ec76e4dc98ab63df22e3c3a71b9100762e3801c946b1b0c51a4aef8c3e2bba736d06f1cd917de2ff85f6955f0ebc557410f8036043a740c3af216d0c6615a83188e0715d438144f7834e13da182d0710609336e1c58cda9a0b09848b2473786ee1cda60bc5891d011ae62c286830d711946170865095bb0e5c56e4ae3875a1b14154426384c6305c75d45279f9239ea247c3950a4e14a42478d050ece0d2457151018566422287ad03914a2270276bced70eed43be1db837296fb26cc13d8fa2953318bc65c420d953208341118b7ca1c30e5c88c8acc9e371bec3bc83c881ab0dec1cb8571146e0f1406a8f1a972b0dec5ca50d98572422285cc2b3015e282256cc55306f62b62845c399211542ae1bf8860a1171b048b74d219a4240aa844d00d01563572841c37b0ab206e27d4cfa90b2d41ce2558f489e77042c86c4cbd8b063dca5e1c38904e12f068398cbc84a335242ad8f3a849f1bec7f4424d849a2f3c1288bc1049e2f0a83cc5711bed41de1bd90892109419e2b88553078645e4399873b00d634cc39881d30b2202a424980f6a0c315bc35750358e761cc41e4500f8c5e02c47cc500d8ae2400a7dbc4ad1a91335654c8b89042233520a2c6c902893ec62568e309f430d741e34f7b818a330a7a4c55d1e913cd62ad8f7e9e571b0c50c4f138ab6165a787c4a70b2d3b6e0a390ca8da7059427445a38da6168a76cc37f220131be2c29110989b129c2cf425381a22db2126c251189a0934637425184a60944622470986661c226bcc3331af13b460418095001d3b067418eba9d4317cc74248178936205a74ec4b5096e10f423f4e57893e1f2270fc58d1e1e21ca708c2a7200e0a8204fc0090006027a376c6ed03a1378e4e08dbf2071331e0048003198d371e79f86669b73160c2ce4db5872e0ae479a90029ab70ed43d34d579dae1be269dc399072a2674521893e9a6b2c2c24f90349a630ed405e81da99af1b2c6394ccf876a2c5a0e6c1470399332e1588e0a84cb1b0c1324cc78b06376c05c81dc997f153c646d0f10e0a0f22644ca5f122130be0649076982f02d469d4c11870e157c7908bc9078d1a1e58683c68d071a1c34185b697933d8c5868a5496af1b045654aed84760a846b18aed04d11d1e1bd8747065d137e271900d09bd2c862c1873e963f18bc5384ad595aa1cca58ecd331a352c6e2c286b4962f160c3d38d3b03bd2c4e8c58df484cb157c7d0425b84b609941b94b0f8b02032a586c05f003e34ea584cd39160f0d540e34b038b620b642d985ab155d28d633d8a348c8f010c204460f8c1e17e42db44d38c8e134c33340d9994a2fec06c8b6a952b19ec34e4a7f8afe3a7253ec57f097e46d22cec55d09561672512c15702c22bc2508c5850cf21ad23e0cf0521ae351453e8a1116be29fc6df84691792118c64980df08661f0451280fb01ea39d462d4a7f832a31da53eca7d0a9200ec76d8c5e94fb2d7c64a823318ed28960fc8c5f142228565af821b18ed28466df844b21ae176c2f985b71cc6101a506c0251db916fe50685bf16bd2836216842119050cae768832b04051e164e48785141a10d420f8da31429283653f8784940b1cf4500c33321c1148e581852315151e1654a8aa300760d7429a836b0a8629f45068a010d260bfc51282e9140a17d430585cd09be1e145084a0580762804506820f140929f601d8a7d044e2a2a54dc33b1b71148e1748a9a806300c42108522960700ec53e4b0192b618bc4f34a87950e2532081c1031aae2bf61aa83c68793127c1e44a41872e0dec2a981bb0df63b0480d48f18682290217ec3af04760b646a88fff0362004417e800f11e243ba57bc02914a23b9c76c4af587a2182a578c08122b91ea604487a895db17548034aeb800e395a4dfc49b137d2b9619f82bb068d2b8648e8d311be92b7615f90a095b3127c6f94ac984762b2256bc0bd1fb52b563d5891c95a308ec16282a695970ddc1a083c295930ed47954ac58b0e1692561c5810d690cbe1bd832e957f14d429e859c957b0e9c77b46d78ade1b5a55dc3812105283e1d28a0e9427013c15e8a128e831d046294ab79f620f5a559c3871e451d6e1d1862f015e1d6a54cccbf198e085c5b84a8d817a3a4a53dc6c1215529e658a917494e7)) (q (ReplayFast.packedGroup 6 0x95612a825d06e526ce24c80ad1365374e3528dd296fb157c5be4f5b8712352a52bc38d21c9088e1118a569abb15742538f5a936735744d951199e1a1b443ca511787164392888ce83218d2c8e7ff8d5102f5290688f876512391d6e24f875a81ab0cec59140d39482035406980e1229d0b866b1826915da0b8412d510f85b227ca757c1471d5d080e7d38203008a3aba669c1e5066a334a55ecabd22e6171a882c3b52326356a872c55f1e420f1c00f90e1876220f402f87a6966b18bc24b8b34a17315bc24b84491bea02c43178f28820b04148584d2b87320de448e82b11a5542c6022817aa0ef125c839c62f14f525661cb82b112b237d282fc5511439414e69984878f56121a822c2c31c31408e3648f1c8e331c9438c8393056a07ec822501387d23f7a7a7c5fd1e9d3f563bb8a1c9f6b051c6374fa38d022af27c2c66521693d7e33287889e9f103c6c9804308e119d633e86750b6d3af61bd81530aee1bb26e1c15f18dd2c6e1d585871d7a178235cc4a90edd078e2c38fe703c51a0e3328dc280271a0c35c8b1b076e004a7a6c085012e003a787c3e50952469423c4f01838a0d547eb4c17982e1402715c0231c553a1e7dd800e9b0b071473d835706aa022403e8d84992f1d4c0488565224a046c64b4d3782523b947ce87a912df058c0cd44d38b0e092c25f8563035625bc69b83c709c2070c330835506ba0fb426981df00c63f9a4b7c587097e048c09a8e8714de3f9c007840512dd3a1e2c384bf0ac606ac0ee8d3916123f9c1b28e86890f121c3574eff871a3d3275ecb0d03bd3ab631682b9091d3a660af8129033939d6263816902423ab26d8c56d091936760ab81610f5136168098cbb1bb6076a583ccbb160d325e0e383551976076c584815b192e376a65dc0b91d3132b609581c5224a32b265bd0230eed32ce15f8397204a4282656ce7b06ae02148098ddb001e0d5481481da994b0ed474181da993f0afc1294c9981723f52619cc331d75325e29d8230986702e46194c8f8d820f0a63fc147211931c67d18487890e26ca631c6c90bbd314622585b6982f3aec78a8c16986702d46cc8752983315fc72d4bfb9b2e003c1f884e0899f44942674bd38f0a152a5e3c407081216ac00183f696fb0e346928083078e025466743079ca2140c33e830696df1b0c0534b6b867641da343c55f071a1a1c6924ab585b2414a533c2d914cd2a7e2af8598953b15747874a6d8aba3672532c10b034528361bd903093b7124c2cf496f8b0e3d3a459c3831c29227605780ad119d123e0578395093e15b42478df307920d247c287768b470e64350823706f2168a3e0cd330f562df227bc44909ed1d6e3e085290eb51dfe3bf886d9b0242aa42bc0431b9508c63d48ebd00d1088e1118230909b046c3d4413d803e441409e483d8b0642c40ef483188d641c23e3c15d1fb6066405a80b91b2d040e0d581030a951f061d1849f163d1dfe2a886d68dd7090403446e3801e04ec0a0808322791b8669384b88d9b009471046b5871a071a308c23b055517465cb8215170117162778c968b831b0c5614115822a1704418811910d9170608981171165045644e8857022a25ba290c5d10c2216da267c55d0b3214ec51180911ed641ca214c62f0f2d0f8e10a822116dd0f861bb908a87bf19e4582432386ee2a6a18fc55f1ca50bce1c5886284a70ddc870423194da2f1a111ca5714da08c20ebc49f194d06a61c28fac821f129c718407799a201da07ecbfd04a62f5206cc9db10c22322061c3a5073a267a03bc5631b3234da032cd8322ad015e7af8fb50d69012e0f48e04805b0c8c18f8372802b012c02b8c8516c200540168c5c80af00a43e0404b98d62d841168c78805b086c63c401596c200542168cc9151e01245068e75182a2fcc66184cf032200b402b86e11b0a0f8c1ef8c9f08a62ad2019c0fd00661b32017c5c103bd006e00d8cad03ae2daa00dcb6b003631fa010c03f00ca030a00dc223003631443bf8b6a8037006c5b58a9d005e31c406e80d717a62fec01080411db900be00d8b6b1cea33245fd80d117a5006e03b81a916d6012c647802f1832006c2fa80d91cea2fec016810f0dc636c463f822718a23774208843b1932133c29084891866417c65b410f8096323c216805681b331c45b5822d18fd01de5b58c7f0f8e00bc60c804b191e2dac652842901b231fc1138c510352006c73a8cc917f62f4c016805b08b2015c37086eb021e01da06ccca516d6038c06c8e7518e106a65b590b9005f2dac1798ca50096323c54e8015085206a4619802f0efe31445068f1118fe010465d818901b2171402b86e11b0a0f8422b845919660c3c5e9477f844e31fa0d4cc7f0bea06a47de42f3907a17d45b5877f08760bca3bfcb6b107a13ac3bf85f505e708641798fbc907b2dac63f883d193206a4313483d96d631fc2fa83fd14ca461c6ea8fbd040a2fec6198fd503120684283884d016220f2532cb6b05e731fc0d4ca9d153e089c1168c5118e200947718e2105160bcc6a7404b96d629940eb8cad0352314463f8a9d004e012c6198ef10445012e53281d7195a06a46288c7f032a2a740a381a10436318c506804100961f1e1168c708447086c63141a983ae32b40d48c991dfe44420d4c1d7195a088c1088c7118c639d42fa8bfb03521f1a532cb6b14ca) (ReplayFast.packedGroup 6 0x12dc01c85bd0a0d22c62268fe710fb449c43bc67d23bd217e4c089e321c623223eacf27033d0c1e0af8587060d0c8e24f858d096e161c19185eb194d1e8615c89568647127c2c684b7002a0c8c3658ca686471e1c191813f182a045428c851f10ed1d364d4896d215622c2369c4a30db917ae25f86cb085f19e460b4423884610bc20b874c885f32542178b5e8847320c643842316b9169e0d790a2862b19e43654039986213ac00d85071b1e317401c85eb062a169c3d0871303fa0adc1698c6a894b3d4c043800e86d30da43ea87c502261ff2191c4a51391048e28f887c802b0e341918123002a158c51f812b0392020c8e18c6e89a71a8c11d90ee803b0e340078ed1024e072200ac123064600548bf81650da600740ff8626802b048c4b78123064619e43c385850d460e340d58015204e00740ac8ed11a4e1c1470d91c3237603241db8de10c6616d414a86231ac5005600a84d28d6b199c34d41238646048c35a481d9b7e1734109474f8b560fea388c49710391b8e85289d508811b8622084450c120fea35ac01523cd16d62d585af0b5a0b8c7014509807e367a00ac323071a00542b18a3f18de048c09591c301060722091cc6f0cf2161425f8501008e158c09b8a3f071a12c409186e289630e341e342298ae245320ebc4b503ad00561918679071a163400a84b102c608a2258c3230cf20054283801d008612c46d18ee90b1a1b8435a865b093e097c78a44b1864619e41c6858d204e0074114c1591da207040ac8ed10f0e161409391c31c36349c8dd80c91bc212d414a8b9a803b19e42c28ee90a0a131c7b04015864619e41c6858d0b6a349c00a849f096208a400e81c1182a3c34642850916c1007669385850da2321400e80471d2241046cf401d96c2006c1238501192614c48e78e690d6a0b943a78b0d0e22196c00e8e28845319e400d8d270b0a3ba4282850718621ad48e78da31e1a1d4462e8c85062a2d840c5842d10bd005669383230cf216141c68a611b8a08a40e083c7012a14c428080471da200547158d4a9ef722745f9401582d619e42c28501093e111c00a80651e2b31e4624820f18b908a62c2867914c2349c07f8f150ed6009c11483fb1b3e182420284449e2b161433c8a6101fe110402381751da208a40a080051ef537166938dc494c314148db91ce8b6b0c8c33c8585160a16d453091db02de3a447ea4a619e2a141a2dac323071a39848ed85b5038118ee3b491e10c7516d619186790b0a1634730900914c2476c1c68d270b6a1ee40138d4b9dde1a6a2dac679160a111c3048d4b0b6a398c31186cd154d40268ed8fd5a3ba14026a5c4470c12478c3078afb047e352a78acb051e2a11c2714c25f189137c615c884e991f185403384508d13128c4eb422987661a241c681ab20da08a477b823d02e605ac0074a6389462692503c2e30b660822406d0770ff11fc657087f686470c8c8b78d2709a628fc53188190a3e1f2a3eed17f0b7b368c369431387321ddc3c083130e7a323a269c8230a322062191d16f105e45bc693915509a60c8c4088399103a20041bb85bd067e0f0a2dec56f10190c8e2b7832322de349c8aa85bd0fba409c80485310a5e20743f28a491fa91f762b791550cd219643da8731143a20722dec32322de349c8aa81ab0fba16f481e87f08b7b45bc6938a070cd2409c8048ee9028e16f2269cd77064745bc41791e9026e28fc2b1916f1a4e45541c684d31c520f1c371840523a6141c0a381730b7a1f2c3f288010646202a406cdf1143916f63ee880d1006125c2de51d3826e19a434091d289a7134c8f451d3a2aa281c1cc86590f6e1cf48e94a078ade2034401839f140e28728f4d16f23cd20963e6851b1049479e3e5851b104546de2838ee9080a46dc35a51d38f962b2c4004f619da21ad2531cf6114c540261c681291dca474a774c5311dd13d867b09008a3bb14c435a4aa986ce2aa2200c62108013d4e8ee800e9ccb3d4c73251e587322d5a4bcce2121ae110a23cc4b708f225e423e49d587f63c2c2e685d313a9418e01d9062a3b7020c8ed51e38c0e18242db51e185c6405a7f6cfed15dd477e25f8cd10cea0fbc8cf51dd9c362ab28edc0951fcd47662998068a3af0ce40fd8cde942f0b0450b51d582ca3baa500c3771401470e0b191c2a3a73b440e451d18aa227628e7c38d0a62131c35a83c7012a05028e6c9e10a32272a8e5c4b50cb532de2b88cb70b2145be693858d096a45ba8e4c36120de386a8e3c587076a34e40ef81691d0523b62a7855111d90c5e0fd8316a38b12fc2b089f6a3870564007481f892e207a8e0c3a101622cd24b7d06d12dd46fe70d83729027101428147f18fe20e84058881292df04a47728f9d010625bc00751bd87462cd28ddc08300d214cc35a51b78106336a409c7f110262cd440646dd8ae21b7480651b5894e0f94220423984721ca28d9c1050541464e2a9919ca31712d40568071179644e45f946738ce62bea812c397204928163c083771409461e2ff868aa0fb0ed411d838d0e0a00bc6528e831bb641f469c402f82aa046c017516f8d96075a8b3c1fb050145961bf81baa2bb1b043ad4ea78b5e3a9a8abc55d0b26129c5e9513d8d322ecc34f5139813e387288fc12f03391c161c691388b770f2438290ac8907120c2dd4e65a1ae11fa12ece651fb9))) (q (q (ReplayFast.packedGroup 6 0x3b9481380c90bd500865f980ad015e233200ac021002a00e4731823b01a60c4401a821503fa3e141c4826f085e021c35491e6806b034c010801506220c5401c8e63042a00d40fec61f0c42478c33a869c806b10447318aa3047609d42758cb5085e120c4f68293051e2ff47ff8c65006a12942028c9b0bda31ec3aa871303fa0ce464044838822114c1238cb915de478c2418cae885f0e246aa43158072008406983b51fae1b5a188c315002b1d0c351802100720edc7ff858501a600547318e2f0cf22bec217831105b23a6a188c663003616343388dfd0d36048c18884b70b9a17242988ac68ce307ac00d823b07120c4431082711a5a026414a84a5022a1db480a43118ada07ac8c6858d096a1c442c88c490ef21e0437d873d0622172464e87d90fca089451b431184760e241388d2d00d60ab41479161068e317418887d2885f00e473180211c5e2bec0f5823b07123aec14a829d04d6172410942158b1a205c88540218b1a10bc01086cb19020b4c875904b18e608546324021885e008401c80d30b1a1b2c36b80c917fa1ef428d851f0ce23e1441287f10fc11b5e3d091e6885f008401c842f1dca1e1c0648fbb0bd712942b3c12d034510be01c86790b0a1a8c0108389085e12fc3d0866518de045473f8773024a1f3a217c0d323cd0da672c8e008043034c1b4858d007200842178a670d9510be069858d096a1c4463c82d3209631ac10a8c5c8043034c1b4842f00420054069918d0b1a1b2c63781470e2215b42c887771a66346c3f1442f80420054069918d0b1a032425a87110ada2fcc2c887e10f7a1ddc28d8d331bea1fda010c021062b034c1b44021862a19e4334801501a6463401c858d00421c443ab8824862b034c18a83698b1a12d43888ca6862b00e42c68315004300843654315862a0054069918d00720e242c684b50e222a441b4881b101a20921b4c587035a3aec7308b05191e159c2a584fb0dc50c562c3803901a60c5440a84bf022a19942808dbb0d290c562c3858d0bd62052182c5fd0be211120c7c3f30bae0c1208ac4bf0a02011c72d40d3802a10bc0c783150f7622ec08a836906f6034c47788610df623e43bc86d686d322ec1b441158b1a00e418a8e630cca12fc2c28c6f0cf238bc280849f096a2bec0238115151e07ac1f5903d2072367c27243158072199425f83890b1a471485a8e7f0ee61d343c28125062a1b2c2c28c6f0a02011c3e7ce1b001e367c0d8802d0dcd1eee2c6842f0d131a2406484b51ef51e862c381ad0cca12fc85a8e7f0ac2467c3b9878509b63fb4458442f8072063c2c687a1085e1b2c3a681d6885f0ed42c384bf0d463aec7ff8e83085e0fb476f47a18072063c55a80150b1a00848c086cb0e9a23141bd87bb002a00e40c7858d00421b2c3a688bb07911d3601c86650b1a42d424f910a80432ad42c381ad097e0e243518dc318de19e475d83b9160a14042fc80211f92399c1b38f5a831f063c3a6855301a623da354cee51d0d0c8e1cc839311c1063e3a6849f0aa60f243bd86f50f021cf43bc86fb1a3a45840358323076a08ec2c3837b0aa600e41c48ab50d52471c69c81e9015209a41568295078a0d1c84580e91c5e0e4c0c7886686471d342a983c90f021cf41bd8039156a0c8c8c083c5091f0ae44b043238aa60f243c0873d0ef21bec3bb875f0ada127c1bd867906462c1431687a1210a37c41e2848f0726212a3d0c7a1078a123c1c9893c8f771de43c086fb0e7a40ac1e282b912a11d3600a88c48d530ed4772815f1bfe3a0c096819e8cdb15b42248497091900e601c882a84f302c48a740398072005413c86a90f9e1d34457855307921ddc3bc8d330df642ac8c48fe9021643044718869191a42b44d4866d13051d3601c87cf097e1aa413c8015093e15b43dd855307921ddc3bc87ab0ebe1bec85591891fd2042c86088691ca219a47f7832313063e0c3a647cf84f21aa43dd855307921de437d90e313591eee00a827911591aa613c89688c6b0ae452d4279807200544be8279118a154c06983c90ef21e0437d873d205634748718fe91402042c31a90c1107239ac46d4635907639ac46e4369a33a221a13cc039002a0da42a68587035a22fc45d84bf216a3fb443b827919a10da64be83c90f021cf45008fe113350c8e75d80a902be19e458285070c5a0ff424840398072204401c8817002a00e4191918d0ae216443bb8d331a361e0439e87790df60da41bb85bd867e3fe21b4c1470fa20dec68e8ff9021606140ce87be8647005401c87ff064646342b685910ef21e0437d873d1a3a3fa4500810b06d21eec73587da86d3280437d90e306d212fc262cfef10150da61b4880702be16f473e4323a31a1f443e7856d0b221e0439e8a01232100e624f80390b1a0c8c08a42578aa622ba08ac4bf096e329c36585850cf231bc28080471d2238bc4b64039893e095c2c68015064612dc65386cb0cf2161435481150072378431a812313aa14c42a084c5098e058c200847d1c3a026425240398b1a12dc064803902b2058c25280991985095e2c68015064612dc65386cb0cf216143c2896f076e378408a812304ae275628387d51d21095e0b2864f04ae44e44f68b9a84af196c54782571985048e282850102c63a4208ac58d096e04fc60a8123022925be2c684b712db03247bd40398b1a) (ReplayFast.packedGroup 6 0x127c40f406d893e1f0a009c4970025005624b89a480272584036801300421afc47b86790b0a00544eb406d80da2582059c34106ee2ba2036c0b3002601b48e88ae10fd104361bd8d1d030a3fe2036c06d0166004c13c907311f102ce059810d0ae20e5c088842f0b221ddc3c08d330e7a07440a3884f143e2b2c4a087511275044608680b30b0a19e413c8529139e12fc63781470a020ff405887de821b004c47b40d3847a08fc22840b3928a01b600989a50ada15442c887771a6637d447240378742034a009c01300421f6c009c9d7136e00dc009806d021a21442a8856d143a1e0439e896301660e645ab8ab512750436088839505661eec086411185660e5413b406d802626dc03688510aa215b450e87770f021d7c39e87d1016724044a08379209101b600989b7006e01b42a8856d016628741bc8c0f0eee1e043dd875f0e7a1fb43e882b91a2e244a036c5510ada28743c0873d0f9a211a009c9b7006e154400991490f763f84036918102222144111873b0e6216442b7887a84472b2c49d41118f7609dc086c5510ada41dc50e87810e7a2b2c4c0406d8026296429a838d011e07047f087bb035a0ee47308ebb04c60f7c0b48025004e16d431d86890b6203bc3118222806f00dc0368851113615442b68a1d0f021cf43bc86fb0eba258c49d832f06762ad44a0406d80da0e542a8856d20ee28743c0873d118e2b2c1bd83c30676260455a899e80db154483b8882806f00dc03685510ada28743bc86fb113601d4480406d99c601b4059c3950aa215b450e8df30eee1e04158875f0e7a1f441e1833b122101b61ca8ce30aa215b46f982b1108900de00980cf0aa2072c2b68449143a1ddc3bc87810ebe1bec39e87d107be18b424582ed006e1ef4427889b1a3a4584088810d00da02cc36786ee8f7b21fc462839506f60f0c19d899a85670e542a8856d20ee28743bd87810dea1cf41598acb0f9a1fbc48582b9156a1ef23e6c3950fc10ace3e682b310911f8615890a08fb71afc50c42b380e60acc84347d387462c7a3e8c58720823a4c31687d084ef3f842c387bb10ca216c441833306ee0b5c59a891d01521ec43db81dd0e4e1cf40a382771c151f3e1bc8cca8f77161c73a87bb011201f465d8fe703b91eee2c38e750f9e2c1c7f38cbb0f751f4605482ec8f9f0e2c09981c08f7b212468b89148f7734e41b091d916111e368be81ba8d2b43ac82541f583ea20aa342cc5f1bba079a326c64d237d19d63428e2c85db15b47a542e985d20bb22e4c5c921d1035e6038cef01ae2e622ecc23d00d10876719850283eb004c0fa83db002607d410e83d68a3b20d428d88bc89ff068c3dc8442843b004c57180cb03ea0e142c6851d15de087425b84ff1e3a412c0f344ff84c2097c27f85cf23c610ec21e8675224639dc297847e89ff1a742ec869e843b13fc06481f5113a087228ec4ff0a3913e627c86950f1a083c5bf84cd170d1e365bc84cd16e51a56113821b198a133466044f9973e1a5410884f88d2b339c2668cde8cfb19f457a4191968a06445d044ff80260eac0fa8d8a89433bf428043cb89fe1a520fac1f51ad2004a0fac0130796128457180cb019242947f0904b0f1a2bbc62f81e70c12478c73181f48f1b163425a849f0ea905f60be8b3703262d6a1e5c01315c6032c3dd8aef079612841c28f2320962edc5c2878d03cd1eee1e5858d23951e368768e6323c5129660f819503262cf21e5c78d0d02004c1e584a115c6163406587bb0c4e0c4473e8c4b088611140b581730052129425a47bb9c5a317c0f391e304be2bbc25a8cc28f4314bc29d847e8f1b412c250858d18be079c348826104be330c25a843d0876407473b85010a5e3a723b6c5ab1d9517ae2a285ea8daf16bc354c5b30c1512860098d6900261aa436b84a08eab31e45b0821b18b912862c684b7094112e60c68b4a8943128425c86a900262e6c04c8087233203223a1cef30a0d12e635486bf0f0a1634250849f096e004c63c8a8f16c212e425f8561019242942c38d61233112e668287428943163425c84a116c231e40ca886e8d531634354858d096e330c12f849f0e9b31e45b08743844e3122389cc79032a2d82371c159033d1b5e52580c8835f06bc6db46a9896e196a344cf3304d906460c88c228ce3154443a46058c8a18122ecc5d90ce9193e222844107a20fea1f5c3eb088517b62988ee91e5a14022eac26f0baa09a2274c4bf239d0c5618a88d083ff07fc0b984e88bd7150c32783728a3b16343444483801e3b44034442f8aa2254a19bc55113ad0c563ad88f88623189c2fa8fbd1cf9082e6c786910bea082c28342939aae438a0fec2d702260cda01cc43508562e9201ac39705720a4a009c0131055005622480b10fe5004e00a8013004314744db40138622005435f85851f8219e4154835506c20d8c01084bf0ac23fb428083150025008633c858d002a1afc50c83111a4e3f046fc8a110c5a10bc24f8021096e07f401a803883fb26ac0fe89690f1a22b2217c99b11ee258444e902105721c2c38e9166862b198434a85c90b9e0b4c1354311862226da010c0150d7e28647e080208623005436089eb002a163425a849f0d7e28647e0896c85272c548064215897e3b120fec945201a239200ac015136d034e0588228807326ac28d886a8043032401040358f0e)) (q (ReplayFast.packedGroup 6 0x11ec6e883ef18a104261ab8108800f001c001817e9277377c2df491581de3aea3f9c299213100e648a80390fe52456212843108662e9a489c02707ed24463b48e790ccd243e0028954920303fc70948e19eaa39223fbd0710fed034e069854a91bb01140d048db9fb23b9465d44958c5e1252381c37d046e1c0a16fc2df023e3d6232bc657065d236624980f491a33f7c0238440919b3a341554729897e137a124c2490e5122ce25480f48ecb12a41f28fde8e3f42d409146b18e3e391224ac6b10eca1252183c3071fb122c61b382dd1c2112f6224862f09791c0e3178702914b02d443dc84b0331081e1d8820690df0b1411d8a2690a70b1411d88528907023c65d8b0702b6120a395c127038512f635084bd0e561ac2434c3991a85219e6ed81a090cb032c54c48619b3a068240bc37b102d216e73d812b1b3a0672429cad7076a07fa38dc3b30e35214642581a2909f07bc0d141cd815207340cd484b823a04b4007484989b219ec87386988d772bec35d48458afe318a41ec6bf1e7107a60f4800e9077160c73083b9146a3cac58c44958ae6112424a8a209073160c79f40138afa069c350801314911f4e16087d2904b0ce419f885286330c6440fc73310370e5415a87d386720efa3e0c3990df21bec3e0901a880f1f4c2034817a1c60cfc74548158cd61c222d1c2b106660b5c2d1480d9aae01d2402c3330b691fde78582708fe734442168bb08fa7191c2fc8da305491f4622385f308811ef633c85c08f233b44692477b868225f20bbc0a1219a05da3aec67b160a1b9c2fd82d9035a0ecc3518ece8eb32014037890e8eaf0bdc3a8c241001d0a5e16b82968de70eb433d908d1e391bc60a8814f11b118c63e689328bcf0ae441542ed8ada0bb225dc3b9035a1a8c11d8fff058a02f46a8847121620a82230c51504f10a5e1cd8296806f125c01b43d58ae23b5c82f434d84820b8219dc379126d0c5e335899a85db1cec398905e835f06bc0a04297867a0c5a13bc149047f14544f241ff817a42bc69841ed8fa201d20b5d03d06e208fa0a5c681075e06ac1c5827705b2398c77581ff1c1e16dc0b58e81213e07b400782ff04820bda06ac39706f203520a4c00113ad039635f8a1905f90006000887e802712ec2964001800210bc009407386760a5c19340138002163441584b5009e2d82000c0010b0e1694009405d8ada281482f4015802a2112000c00110fd005603a8834800323dc00086bf00263f04000858d002a0bf2026c9350d82245a00ac04d094600540fa893300ba2a0c2b887bd0de1017600a81f5000224cc25186bf15061bcc37d80751f1e2312000c8f7000215440098571009a128c2c887770ebe38bc31680ad05d9000647b8015085e005402e801303ea20b42a885710002164202ec5710aa216443bb8d3321e2013600a882a800309d425185710ef61bd43bc87590eee1d7c6998551126a112458580ad21fe19b4039834d039e03942f3846100ba052c0a4804d0c621e4400042e1875e385200ac013002a1afc7e0801507aa008200ac01511ed043605b80bb001d00562b8905f002a15c43f940158ae2417c08683970ae2005400987770f0234cc39e8d1b03a62b2c0a380a905c21a0477589070ddf0aec85042e1875e06ac1c6823b011e0b141708ad0821b0f544db401587aa005400986bf1f82008200ac3d50026005408686ef0d9d04362b8875120be15c43bb87790f0234cc37d873d1a36051c086875d0fe61a0477547518ae2417c45687790df601d448b401591ee0f5400985710fa6417c33c80131c5e18b42c285710eee1de43c08d330df61cf46fb8015072e346c5658147021a266c3a888a0802b00542b885510ead1f4e2b887d320bd061e1bd87f7030e3fe437c818d16391f4e2b887771a6637dc4cd86810fa51fde68e837b030e064c7fc47d3875e1ddc3bc87811a6636ac37d873d13760e5c68d8acb028e043477b88a48ebb0e5c56588a087ab004c1d482c7149a004c3ae88f7118a0b1c1d48ae313d615c435f83d512fa3fa437c8d331bee432c3e9899a8ebb004c16388f715c627ac462857107521d7469991031bee0d9c797899a8ebb154437c875d00ea25f482289328fe71ddc3decd330f791fc61cd81fb228d1fb62d3800e850702a48de401392c2004c571828313d51bb62b889f48507275c3768013050607d443f882b126629d447b882b094624cc35f82cf1d8e2a0c46291530de50a0e1d186ed0d421afc00990b911ee3f8450585e10c3a266c49980a912fa112424b862f046e0abc1be82d705051f861d186a122851f7e1c282c91e451bb637689d68fb72d9c0ca8c7c8fa73b543408c7e8ddb125c4b080130dda2b8c4f547d19b02417a3e1c62f11f11ef66fb899a8eaf1d7c69981a70892122c1fe85010a0e12ec0a3852d069e074210ec21d0a011c66440851b13c11bbe3bc86fb119601d444246ed8aa21f4a367c56d20bd0c4625187c884170c4410544839c36120a344c6c10ead18ee35f91568c470ce438c45b5873a3af22d8c5611e1d061e2a9818685db125c1764529893e205a0fec37f03f910be24f871085ef0bdc83143c387122aa219dc3a711650c8e1d8883c85fb00844f442b3872e0c8a13cc1f513c909de1d78b0284c70e5c376423f87120bf2111c395072e233a0c2c3931a75004e00989d68223) (ReplayFast.packedGroup 6 0x3d540f98c4a95b30b9431882d50bc22b461468c5e958f0b94318858d1c321b2a554c49f10551d463a890a8951f0e042a981b8862309dc3388e1f002b164400a877880db0c440364a859c0a4342541c383076a0f3a540c367236529e657d8b0494d70a748178da094c311340f14a5b817a0ed40d682c504760e2456480931a7a2bb252cc2c504760e248024a4184822ab2513c4bf2099288641688c713c73f4c49a4995876a39d47e68e83218e078a0e0cf650381203615b90888b5f16bc2d5868a8c4b456418146138c2618923b1c9e318862652318c00101b3145443f40158df60052000c9e50c620364229800112c2221c51086bf0ec6289c69b88c5101a24ca513c82b14ea24ca3b1c76303e9274644e882a846f051c0d040d993a2221c31889611442036435f83d705920ab411b8429885224ca11bc6bf1f360eb41c183d705923c741d080b11bea1c2c38e8935046e267206cc9d703ea15c4744882b200624cc38386fb01b12886318888712c22b8c57089ea943307446fb81471f46266a4e8c14910fe147c4f78f851391229658681a0910f013447b48738216286240fcfd3110d0abe6c7821c846f08dc1578f908c632584026863113ca1afc40f88f7004221c64eb8a110c5a1bb240fc6bf00421a8c33c85851bf20aa450883630c5a274447b89b7133621c4462837b1bea34cc40f487193de34dc0fa8a6b0f2e24ca318c63113c91fc645e851911691c061bd8b95078a042c3998d330daa067a318c04d12c226dc47b86311dda0ad41ca83c506f62312318c04d12c226dc47b81370c6234dc4f746778a9e277a318c571072a07d405881d31a661ccc318464d95c226e231fcd650d350de61bc8db489db02a407b4351867216d2195c2bf00de34d2193c57120a50c763f382d119ad0a0e1958326809b01344b0428185063f6213fc1ad0e0a0e34017863f20de429c8e4864d03820dcc58287691e3101364be827f009a42544db4015802a21ca13fc04d09da1c0443889eb074615bc1d58d2f0cee0b24156838307a61afc5258d45114a1ab413f87b30e3a14344c989290c5e1fc213fc56f07461ab43d9871d1602265c0fd827f05020d440548eaf0639229633b8317074615bc1d58d2f0cee0b241c183d30d7e292c58086af0f661c744cb87f1125d21c631a8d4513611c0638089eb10560eac7cd86bf0eb51c060268701137120de4d586838d062682380c02111490c16182868a89db01342768837118a21c46bf82770e0121c6435827705e622b241bc4ed009a20dc35f861d009a13b40108837906e21c4452c75b101d21c64dc8837870620dc44088350fe61f2412589e5114a29042868870914b092c6938a5f0a1a210a41bc38304ee20dc452824b0e2e27943ad85111041229641b875b0fad20de13b8383047e1c5c46347f382921c5e2b28eb11636071a276c7f30d7e1874010448b88921c5c276848a8fe701343f9883710fd09162a38244906f26dc2a983ab0706032c1e782c913d618bc48e8c7d0f5e064c37d81b9070224ca3f9c82b10fe42dc23089328ebb0e3c3f944839dfe2964382811b0a66120a026c04d12f906661c48198809b01344b046779fb6057464c88a4809b013433b858907721d7475d906f016a21423aeca1f106e349c46289c70eba162435181ad0cf20f7c4e8887f0b1a0eec072839513362dac4ef4837906e287e13b887e906f0eec2c68837140b03944e3c23f10fd20de17989c7140a20dc28a88c2940b271c0d686a30b120f7c33c89d10f7614724e3ca05072a28745ca810b10f21994558887f0a2a147c4e34a1d856224ca502c1ad0d46162433c83df13a227be4ef851b10fd27466e08f85022a3a4473b416782ce3ad2496cd2b112119de1dd80210ced247e460850d117919de33b89ea91b70ce44ce423d847a2ab2432c6650e77130c0928e7e8e0320dc3dd86c1849621e233bc3bb0b1a1b2c432463591b604b481d433b85a21f9c6394319856a0ce4434404d809a2582142c389035a0ec416c89ef1d36405c552404d809a25f20e2c67705090136026882a833319948968f470d3e1a6416e90da809b28140268199077616340e286bf0d8227ac4f688c51406266c1bd8669015e0c62185c50d13bd071615c8a05009a066413c83950ad62b64462419982523e7404a80831bb60662026c82b12fa0ae41ca8a050776163402682d1038a1afc4f680a71b4a266c499862d06f208dc75d8a851502319c62a80a9061507167d98ce30c6a1cd437d893301b33f74462404d940a457406c804d1d320e2c4f281c50a1a278a026c3bb009a42dc46440d9a2ba0cec15c83950e02036474c838b13ca07144e7856b1be6128c28689d081b3338c31a87350df60362380d15d1d12338c31a87350df61cec4f2850d1192154c3808d1d0a2624b40858af9123d1cee67186350e761cc48e288bf079128663329046940b21fc41583bb0b1a258450280e5047d28163ad89eb0a2a279475683de8f9f2b543e749f5872e29e238fc5851c5e19e4873871e93db1afc82b82fc8fe706b435183b9014e280c75d87f31cc127561d08f4283ff0eac56b81ff20b526b62b08bfa83ff0d640ff499f870e450240bc397102d260e73385ab1ae125be0a990bd15550ece1d9867b12db055c87e495585ae07ec56681532179254e1f28dfb089611ec85f85b0927b))))) (q (q (q (ReplayFast.packedGroup 6 0x44f434c8d930c9d07ae16a90a882f7197c338411d81aa047416c815d08be3f6c05f887a82df0be4139411d81aa0ed40a581a303420474096815b1d060b543a8416d9a72090471a414b876a0354697910f212603547d9814a82cf22a4038875882970ed41c181ad01aa3e045258f9b029634f46a288bf02da059c4cd416d9f0228820b3c9e50cd60e7c8b5801b092614a4348868b0bfe111c528821282970ed469782410512076c0ad885081ab21fc00ac0d505ca18c40a586bf02ce09dc0b68015207a14fc7c9802082db0414010401581aa00540fa817901aa005413c882b11ee053c0278b4682cf052c35f80d505ca0f6c318414b81aa0b94318827702961184082c6a3076e3ffc1c482c50126041400884d2820b0e2411d82c5012602dc52c826f0baa0414007414b81aa0b9431890450b1a1b2c80c858d05ca18c406a90450d9600540bd814b09d6053c0bc8c34829705ec06a827704f2024c0b381870296092c332851f0b6222d20a5c16701aa09dc1728631058a0e2411d809304de09a40bd858d208a1b2c0b6856502960bec89e416d830e14720b3c0d505ca18c413b80930b1a411436581670cca16c489e416781aa0b94318904502d9052e05b848101223d9405d816681ab287c172863102de035435f814b0042092c7e08878829703540b786bf07160b947ca863081ab035443f41378896478a06ac0d50d8205ba06ac16f026e05ec1728631029615c44db899b01aa24ca09bc87f047e05bc6bf817b15c604dc33b851b0e323234410416f85ca18c40b786bf03d600847e089c683d70e0c7ca416f90fe05bc0bd88c5030e26da0bdc01511ed05be43f823f212a27ac00a88f7074a15c4462893314321c1c37d8abb151e21cc4ef416d8a3626aa0b3c4a901ed02de12080b7089a02040344125895237ea082c0bb116101ce2ff850680db383489d404b8aca18ac66d4015809600541728631143e296c1da904500421a8c7ff81ad04760e2469e8671207a07d403681251d8101b61da81ad04760e2469e90450d7e00843518589014e37945018fff0c4207ac1e884c90bba11cc138404b85ca18c402589ef10fe20ac1258933118a3f74037849f2185012e00a8f811486008200ac58d05ca18c4025801500e609dc0b382c500da041414684b50ea9041600a82e50c62012c0398167058a09dc0368149035a40f41da858d03b634e425a853d1a9e04143aa4167829216340b384bb159206b481e83b5071208ec69e9037208a199436d4167835a40f43328167018202fc0b68a3f060105b61c4823b1c4640140b64167835a40f40b3407385ca18c400a81ad207a012c33283b5024a05bc03988651d0501ce52d8665076a163475d8d390f8a14e4859807282df0b94318801500960ed433281ad207a04940b6c38904760ed40d68167017e030474191511d6a00ec82141678476078a092c56107e204e46c484e71eaa41aa00ac0150096092c1884015802a0b943188a4305ca18c40258665002a059c0928f81076a16340b686cb227905b62b083e5233e469429c85431cd9059e2b0816707e204e427385390b49059e05e82d902ce05b4342800e824b289c0b74015824a052413b806d13ca15ac00a824b00950496025824b024a0b5402582e50c620e0c16d87571d063aec1728631009616343ab873b0cca0e0c16d8e830d1a0ed48488ca50a762c440bd809d008a14ac84e836715d10496419804b0cca0b9431883b50b1a1d5c09282d902ce05b46528e831d82003c365824105420c9434c412580961d5c2b0866505ca18c4325835903c63a0c26181250c49192e1728631009616343ab873b0cca0ed416d8ca51d063b04540864b0d96390c0c186968e7719941da81ad0b0e3e1439d87851d0629846e047578cca1dca346c383076a06b416c816d0f120bfc86787568ce3198c346401584ee19c400a43118ada0c42346c68d15f6029a419c2e5150618c2025c04b143d1cfe2988f668097012c55a887880e7163425b8529194d012e39f807319022a8c1728631076a06b44198a5b1a9e07d442180bf01820a340258c65041e314a421c3b503b604145b6821b18c920ce039873f0c3a0b9431882d5158a21e239fc07318e632041168b6c83c70ed485781da82df02f41da909702de05a40f1868595e22902325c5af1c860d9c16e9037054d18ce8c3869c83073594721407385ca18c42c6818305b205b46de80730d96162475d86e7053a1c6a039c2d9076a06b41c18e0f1d021e2486782ff1c0200ec03981da8307060c17286310d46290c73085890e7e20cc75d9095076a29ac16a8b850c96419431981e70d0a3b8c8f18e631ea920ce1da81ad03ea2c8a346c6630cbe1a3453c418385ca18c42c681831f021b2a0c1c2e50c62163456381830f8b0b0c365418395a21a4434982e50c620ed456382d50706060c4f287c503b63a8410c47c59eaa2c447718a850bc301140f3418385ca18c416a82ad132a471c2f080a9051a2b641f481e7004a05f40c18e571066210c50487c495b3163425b85290ea92b461728631076a2b1c56c8ad103b52ba66b982aa95b32b1c16a838305ca18c45748ad91eaa2c4457a8a850182011c5764a859b7a2a1257ac58d096e14a464e8c7904662d82576caed07ce110a576c2e50c620ed41c18e4306ce0b7408282ab206e1a6a574c66315b2) (q (ReplayFast.packedGroup 6 0x242c436859082db0174084858d02da078c3a486cb03ae07620f1c16d00ba10bc2c684b5014615ac46281d91fa22f2c038892483b30174415416d821232b40b680bc837b3c1c17a8d9482db0c2402e8109023a07ac7f8816d037a3f0c167820323461a4c70341bd83c605b4026805d03d60eac0848553037a077c0ce85390216467c1f2852903b106f60b6804d00ba07ac1d58eb902123fc40f1855309d6056c6ed81ff20b60d740de83e51562042c7ef849303b30a048c441bd86fe154c2b081ad023a163425b852903ee312414081bd03b2017c23c82e9194507fe02e816d059d06f669c85391cfe467c08583ef037a01ac0ff42818aa615ac7e7416d821207ac7f883ab061213ac08e811f02b605546ed8e830482290469c806b0a7214f4140865d02da0c743a8810900ba3fc408f815b06120f3434e831b0c0e08245e0431d8bee1a2a140c3ab0212078c2a983090ad601740d6811d1cfe467c08583e50a520a041cd905a850344f41e6828083d701742c686cb067604241da81eb03b6030405f8d97033907ae08e810903d60e3c1848ff102d907ae02e858d03d60c721cdc3751f9e06f218dc4eb0b1a12dc2948f1f1a2613bc68a428186e6281c87c41e380ba078c27341ff8a56184c55641e39126042402e82811fe20ed40ff8309023a06840aa8ddb1d0609045208d390a720c6c7e1816d03c60f34669431b823a467c52783e508da14a487d428182120c2408e81eb071e0a0408f816d876a06b40aa8ddb1d0619240b642819fe204220f5c109049207ac08fcca5023e066a0f5c10904920ed402e830902b605546ed8e83048207aa124c12f07e213920ffc11d114107b675d80b507721624837914480bb017475d80b50772162483791450211017602e80bd8976266a02ec5a500ba27ac05e86ef03fe15bc0f683330bba24ba0ffc1091b0a223c5628281073502f62d2805d13d615bc0f6839f02120c6c0d280bd03fe09243f087af0d5a19a486f89e4849335dc4ae41ff958a07fc4d740bd8aa606941cf856f066617742d19179148a0924035894f0b2202f446c431b80ba04246c286db0b4a01744f5856f03da0424199831b0f9e0e6a18dcd8506350e6e6c28d77112d0c6e56288c083db04246c2811d009a2b1444f81ed12e501762d281091b0a01744f582f10f5e1ecc36c831b1126249431784970ad6122a18dc1091b0a01741cd8275009a0b5c4f582f10f5e1a8489081a51189017602e89610c9a0b5c17887b10e4e19ac1cf8d31028e0cd418d464d85e21ed439887af0df615ac2d2811d009a193432c905f12051966450807512e9017632c805d0d1a12ec4a1468d95ae267202ec9630b4a07fc346891b00ba249a346c64d118e07fc34689b90e6a28020ffc2c703fd1a3637d807513b119c6289894c8b4b04243e381090d1a16940268c970d2e1b04338891d0f5e1b6c0d286ef0fc2266452589868ddf24c452589188db722bc52588c28ce319c44f346c1823a303c8c08a1d209e27aa34bc1090b4a1a340268c9713d6266c17887af118a06943f089328d1b16944b04685897e0c1a269c37709a516962d28d31016e14e40ad8155135904264ef8d77098500be892802f02aa44446ed402f876a32940ef811b005e14e40844671949626ea32cc11d1301193e7dd8f4c8c9b169469880bd0a5e14ec0ad81550f5208c4395800e8c971b148974625823a241a186c3c9101d09261cc86a106f606943bb87790f021eac37d873d0cb206ec19790a1061a0922273c8c909ce224a310d035140117760af85531d2e1d1a2ddce97172914fe1788d291401147652589e483db04740f6890489cf1f6452f889a89a70ccc434428191160a0444744c38a1a279225dc15d03410ac648e8898814b001c8bd8d9b0149047615882e5023a221a158c0d51f660b9408e896107420354000856b0976130c28682b1117a3fcc0a381d11a661ccc3e688ac85630b9408e800112c20e8406a856b09d60ac47f9814703a234cc39987cd136d0ac61d082b11361130e84a84bb0986134c08e8961119224b445744d385ca04740008961074203542b584d305630ac43e68b950e66042c6998adf03a1134e08e864d12c1130e172811d0002130c28680d507060b6489689de89870b9408e80010a1a03546a2876289770b9408e800101aa351425d425d84ba3fea08ec0d51a8a0472239cadd10550e06621899a823b03547d9811c869b153c495432791e6143447a431385e2237a17cc5710aa60c4c2c88397064d047649982f9023a23da17cc8c5117e0be41a689df0a1a03541c08571136e27944f5839706ce266c1898591064e1ccc37742f985f23e04415434d93be143428c89c9069a2792188cf7703710be618888bf08e60be4446850d0a32223c444834d191a225217cd19309020be44f284bb8a1a24aa17cc0d515c6299c17c4481991a24d2239cfd308e6247c1a687f088e70c447e988bf08c3323446343118622047440f42b385660f121b3c68123a90d3673186791c5e37f457d4311823a232a180c2ff007609ca17dcfd3114d0be62dd890c85b7127c65b42a19b0608242fa844485130af43ba40739b0601cc104427385b2117c425814b83620d3208ec0d5023a3514698815b02aa169429e853b15ae290c1da80bd029606b42c681a3025a212c3a88241016e01a40b780f10d96) (ReplayFast.packedGroup 6 0x15b401b85530186164424980f901f602d40458866869b0e5c19f8244867701ac24980fa864f124c24b80fb012623ba18ec62f128903366ed80cc85af233c3c3895a824719e40918a1084b70ddc15a8f7882b30b5c19a831c806f23140618d2710de056401b89d6837b25841ea897482b32314061848311ed04be021844082231a8c2c284bf18de05640b18111135900ae09783f1049200ac0b681bd04b50c761ce896e86373c343fb43118af62c4a118c0090461012e125804a86130e1c3f9425580760952174c39705d10bee0458a5885db0e1c38b401f848e007a00ac18100290aee172863080030b94000423d810e08f213bc18104ed09161bd9066846f14bc2f64231801a08c20ffc4ab099d073e429804c8187007c49940618ae2018441740c187ca09142208ea1088d007e00f8fd3018620ac06081ff003e3e240e782c707422582061c1ff003e073c1d289ea803f030400f8749118900be69f800e803f030c49482bb0a9e030c060801f145200bc24087ea805f030c15d801f018228a41c38d7f1f3e248c49a91c111fd007e15d80c30182007c17d87eb197e24d200fc2bb018200bc08e823715c60eb436283d306ea007a11bc0c30576189444890e30df234cc49b823721950aee15d80c393be03041768a2903fe153c061882b191a27aa176c0c105f60bb47e981ff05da153c23042ed81820bb417dcae309850bb608e80c303fe1ffc2b8854f105e1f5c03090e2855f009c0d141d9914a068a061c0c101860e1c6bf802f14523e7c0ec89e111e627348e0895683b3030c06081a3024e046c1c38f9f1452047428689eb03fe07647438e6f00fa35f4298852f055e267c0f341d9818235fc4e991c112b5073e2b881a30342042c0a39197151d030e4ef81ff039e07640608ae31cde06840a388c5018615c48cb90e2839f0bec0ec837d005e047400fc8bf123e15c417681a30342042c0a381570286007c0dc86f90df634cc3bc81cf0b2202a446c42fb805e0c9a020c04105410be633d84d90de60ca40b0879285eb259c4bd8c4313010bb60d18f27034203fc0bf40c1818226da13dc5512339030606081ff0aa215c424b85910eee34cc36a81a0806f154401b40c193ae26dc060893284530d348ce40c183fe32cc41589b70182218c1ba8091144607fc2b8839704f60d3417a80a903a608a469984930e660f1415680fa84f7218c1ba8753023644940488a23072e15c4176867705ea02a40e98d330e6609ea17ac0f5092637cc15680f285db043407a849301e60ab433b91a885d30e941d0894885c703fc0a142df8aa21b4a168c6fb14ca347215dc02f11950a0637d807513ad09ee3e6896083af055c16f410983ae1642030c6f90df601848b840c18212030414088ad01830424060827b232620aa13dc02f11963f4c3f140c184f60302140c9171fa6203a13dc89119661f5a0f5d14f235209ec53d4109821226da0d8c161033d042649981ff021225644b0415f93962b844a641118362057a084c1ff021204440f58923023a241c19f82ed1c1109061bd828083d70e5c15d87008223042408e8891114222e408886ce821323140ff810903d60b4412089e485a302dc0ec880505a212a44a9899b011a19ec02e42d18a2627220f5c0b705a207ac12289e483d70b440ec89eb03d627943ee899a85a307642a983970a262724254895300d60cfc8bc428184c613cc32b424587ca12a48608441080a365a120c4bf0e3d07fe01788f6821304244db41f78aa60e5c2b881f721c500de01b896083ef1be437d8d330ef2121c2c841eb86f6280417c873283c70cfc4de4109821223140ec81e312520dec87186fb0e6a16f20f1c109118a07640f18d330e662b920f1c2bb072e346c0a385ba83b304744be41d786f6154c3bb87791a661bec1888d1a82231e0439e8ae4821300bc08e88d5018223cc87186fb0e6a2b9446540c1805e2212030cd330f5631c202ec32d075e25b4007402f8222018402e802f0b1a12d421786c5194d018608883b90b12017408480610a4e0174017842f005e017405180610222163425a82d10fce2f844158ebb015223146d98a091245018603080c1021202fc8a240619d760442017c111005e042402e858d035a1a8c2c483b920de39840aa815f0982150436290f30c963df41ec8fc90a5500be084805d022216241dc802f1b860182017ce7b005e3f220b6d01d1b2901860b6811100c204741c7805d1cc20ee435181ad06a63e5a0b6c11100c23d3c08e838f00ba04441dc85890d4604242c68e610ac206b40ad815506a6057c70783730a8209046cb8ddb07e2139434790bf226211da030c05d0222042408e858d02da2c141c783b90d4606b44c1876900c2075c23891131f4a0b8a0ebc15d21b901861b9824500c214aa0b6c111160a042487382492329057e2b0854b089a26b2088c16d0a3a04240b689e50b0e057c72d8f0103c604440eb849f117619a4340868922d60e7c17d890c83af078c02e871103c604240b6805d13ca161c0af8e5b0cd212fc28183fd022215bc7ec80a91fae170c1c886ad0f661b64248862f0cda1fd2088c05d03c605b44f2810902223c040ec856d03ae22520ecc16d13ca042478081d91fa623220f1c10902da27942b081ad0b0e057c25f85031cb621f4353844b09f9076602e882c83af154c08e87ef124e))) (q (q (ReplayFast.packedGroup 6 0x52449988f7118a09744b0414980f220aa088c4a311dd041639b8feb0ad60ccc08287370e6613c436f410586ee4312045ce4b03de070a03cc079020a022c35f83d7058e044203cc2e5020a05246bf88c5030a21fc7f486f91a661c940e7899b020a06f47f088f70d7e0f5c1638078839f06f4082907911ee2b141d5858712c2414414b4185820a06f435f83d71cde0b1c4b08695030905260de81050d7e05241eb82c9058e213c34a81e6837b022c4f2410581161afc2c682fd13ca3f040828111800225f2082c58d0116279407288f70ae20bf435f82a906aa37e44cd86790b0a0414088887f1bee146c38381d313bd044608286bf0b1a0bf404589e5037a0aa41aa8df91336044443189df118a35e432989f0820b1afc2c682fd011627947e0810512c106f62c6808b13ca039447b857105fa1afc15483551bf2266c33c8585037a073c43f8df70a361c1c4d581d38df631bc08a8fe91b3e1e2c46241cf837a1afc2c682fd011627947e0894505520d5407288f7022226ac4318293118906f635f858d05fa022c4f28fc1128a0416072887111ed022e35f8105234e022c01041b3802a25a2045c08b020a1afc0d9830b12fa06ee1db89c12072379c4ff85db0d7506ce06a897c8117041435f91a7020a1afc045899b024b2124185408b820a290c47b812506fe154c86a8acd0e0e1bec0dd806b0366275c289808a83672b3438586d9020a1afc2b58497136e1c2433484ef0892286c35b412581ee2312082c0d90d7e04140d987df07ae3c741568357040e258447b8429024a27aa0d9c10503661afc1eb82c912fa06de87a830a836706cc4b0815f11ed06ce1018961030b3fdc4cd4125820a0eb435f83d707a60d5c17c81050d7e04944b086bf075a3e6c47b897d02bf04244cd4125875a3e6c7d28a0b1b4a28cc2d681f103cd041606c858d05fa1afc082815f13da136447b862d12c21bb44eb80930249057e07b88c502be23dc4cd8acd1a661ccc4db837b10362582084c3350211057e2c682fd0b123aec1dc906f016a14348a289de820b03dc2c682fd0d7e0414499815f09b218b447b89b7131225820afc93301ee1afc2c682fd020a23dc462855313362b3438386fb0f1a01d4035812513ad05563cb8960824b144c286808b93be022c4e4410987422552083c4091e3e010c0ed4105820a0132079c04301e50416172875c81ef036428689df0256068a066cad504b50306015887e817302c48a5405b805620fa01bc27710e900ce50f802b818600441648385079e0e4401b85530ada00ac0d181a10216051c0e887071a661bec3bb81b706761642015c0c300220b247c483851f3e416c1e78391006e154c00b832714e223ea00bc7c3119d00464db802b006e030c008801708a6024c06081050066124c02d87070df634740858493003e1dbc4ef811912f9016e16283970ae213b40e9401f8936272200bc0cd017100460158397006e15c40e580c3003e163402d80c1058a042422980930d96005c249812501ee02a40e987070df63474085819f02aa024c16280f70176004405b823b07120bec7738269001e470c01d81070b16119c7ef41558366217c4ef81f712f904be30286a90ccd049606182c5003e00dc22980170126473424980f7015202ec52e86690d3a36ec5d789c8802f15c42a9801682130424060c02b01730e5c01b8701056a258203ccdf512c1016e01580c3018202e416281250126016c24980b7097e03dc05d89ad1b2e1b8a02dc453006715c401b8553003e005e8a78a370b221ddc3bc8d330df6346c8b08d1d00b6005c03c80330dd1049605c8109819a00aa05cc0c10056030c2c680b901962bbc43b81090d961a7434c865d19a2478c2f98e5f02bd042601b837b0aa625840f589ea817304240158397017200da084c02b018213ac0008124818300ac2c680c302aa024c09782c5016e1b2c0848493030a030407b418581860b140cc84070212124c01b8baf069a25c2097c0c302aa024c0158397006e04bc1568a37172a061408586b8825f030c0aa80930056042424981bd07ca1d9409780f6837b00ac08481858056126c0af415580560554066c0cd021105560158397006e02e401580c30b1a1b2c0cc8125837a0d3401b41098ae200dc2a98108819b00dc1cb80c3058a09141a68339092e26340b5897481730ab4380402b91ee00ac4db408b89520f942d8812508f61f4432e85208057022c0aa80c3039e0b940d68093058a061475d8e610f0e0ee47d28915015202d405c80cd028e00ac809803706fe030c16282ad03da0e545ca83c502321ccc311899283db19c416b4185806e022c06181cf06fe0b1415684bb23022e541e281190e661eac0c2803701160ab406182c5097646045ca810b0b1a055436580931aee1ae41684155936e022c47b80c3058a07b40aa83531d7639843c38915016a02e406682af1fbd0d4e25d80c3039e00dc1bd82c5055a46045ca83c502321ccc3d5818592ae24744f04155855a06142b68154830b12ec0c241559aee00dc2a980c322da2e54249810b0336056c0aa8fdf1ee20fb465d80f483db030c01b82c5055a154c2c684af137e07b41a983950ada45b20f6c0c3058a35dc0f6837c811723dc04589b686a7253428c895685a3032c1a98cb88117022c01b82d10ef10df60658ca106a72a1c2898b008117) (ReplayFast.packedGroup 6 0x403405582df06921c2c699871d0e6609f40fc86e702b2349c46241598042285c4c74149800201dc4b080210ffe464c16f88a31a4e25da08bc57100420474061884106f21efa000c07700f20084000802b057625a2000c07700f206cc08b800109d601dc03c886b12d2144c34189b0822f01dc0268079134e0562000c07700f2008400082790186215203bc149037a06dc01085531db20e547f486fb0e6a28040c3851500ee25844f288f7151a266a03bc021036e09dc0c0807705ca01e40dd834102da0ee47308ebb037a154c28a81131fd23b646b589e504f21bf41a5851b07be3f841c782990e460bbc08b85eb0ca6158426f41bb80f206dc03b802104ae06ec7f486fb0ef20c320dbc87f004201e400881b7029206f42a98fa5004220ac310899a837b01dc46241bb80f201dc4564105815a04120dbc16d03330084060416d80ee052447b80211056057e8c988c480ef008403b8033033205b44f280210292066403b803302be30cc47888f68333008403b8197805627ba0afc021018201de0cb815f0b1206ac351819904ee27bc28a89e50cf237041ef81150896113473b85f900ed06660cb815f10fd065e0cb81990042030c47b8149004215c443f8377068223c41318fb513c90666693814911ee20ac010827b13ad065e0cb81f5029220ac47b80210452409423941978042065c0618878832f349c0a489cf004223dc8ce882a82db19e42c281ab0d4612fc6e085010896113408a80771b3217e435e878a82bf0ee42c482e50d460084061907d04fd0566010880f11ca251453186dc829301e44db41258042349c061411790420afc49440e58042030c7e9884680f301e4571823e80f33d4403c4035804200d203cc021018621fa01acd7f0065008608b802100f2045c01a86bf0b1a25f447b80d5009a03940af40e79ffa465203cc117004205b403c814901ce035435f8125118a05647e0815f83760c2c4f2415992c2000486c850d00d62bfc4ef412582b2275c0af80798292039c06a81170d7e01e4092811712c2000428689ab15fe01ac406407982b2275c0a481cb00f216348c588c482bf0e5c506814882b301e4073882b01aa057c1cb81970716349c2b281291266072415f8158832f039c03c88c5032e24cc13c80d50a1a35144ef419782be0e5c03c832b1055057e03c80e701aa045c41586bf032e0e2c6938565025224cc0e4806b02bd065e03c80e701aa23140cb893304f2045c2868513106d065e03c80e701aa045c41586bf00de057e8808961024b3f040dd89b0822f039c35f81170c3a23da08bc0e7024a045c03c80d50d7e07d40cc830b04f1049603c80e71056035435f8933024a0ea487a8f8713be231451886f91a66057c4f283670379057e07381b701a9049603c80e710560354000896104ba29d44628e8913ad045e84a80e792fa00d601a80e70041042608b88bc81cf04241c380791056039c43f827705ca013c693914102be24ca084c0e710fe231408488f7075604920b6c079155104967f486fd0dee044c2a980791056013c1a181970b1e14540a389e504f2425c49980a905110426073887f118a3fa437f86f50df234cc03c882b0d7e40344b083db126601bc09240e780f21afc07383871f0e0f5c88d8f1d075223dc4cd896102da24cc084827882db091c16740e785ca1afc1eb816d07520f6c1e9893306ae079407389f313360cd44278c4681cf039c462416d8d7e231403c882b12c205b48408385216e24ca0ded0ad1335039e03c882b0d7e05b41ed893311ee3f7437f86f500de127c05682bd01cd05b647b85710aa601e441586bf12c2400c38386fb215646247ee916521c6275c085893300d6277c13c851313920f9471f816d0982187c20091e30d3a17f42214185a15e1f520afc1e516a905660358d3482a7392c0f781c8824b163c7f1410581621fea034cdb3117201bc491403582a616340348a0500d221fc35f80351f8208fa034c6bf00d2415c0a9899b1406029c092862d0cd201e413c882b136e127c160810480d31afc01a88f700f2049413c856b105605641cb8b0b093e02b438586d902be01a44cd87090cd21adc31684ef0921057e03c882b02b223dc1cb8b0b0e0e1bec462855314ca46220acc153136d01a61c681ab04760edc26c8f930cf60ecc6e9832d0a5e14ec57d8ed1003a175414a806882ab158c89f403582a623dc03c882b136e25841bb833f006904960a9858d024a039403c89e50d7e029c3168a030cd2415c499882b133626dc15f849f020904960a988f7126601e441586bf024a266c0aa8fc113ca327c4db415582a624cc03c882b0d7e1f9c0aa89e5142218b40ac896082ab054c12989b6824b054c35f8df909b22794316812511ee24cc03c87e702a9054e35f815300f2192c8d14159a01a02ac1d086b082a728a40c283851e820b0c0a481bd0d7e0eb4161905d00f205240a988cf11be0cd40fd80c9113a300a0a9c2c300f2052457182790192227424f82ad0ad60b940af893f066a05640a9878f0422087c5f58bff1812001c71041bd91ee19ec35f84d905ca06f44888698837b3e4c33d84d9055a2a5434c8d7b0bde334430b81c304e201ac24f81bc838714bc29c90d70d9a13820ded08912c1061657189e502921afc0c2893311ee23147ee86f90a1a34cc4ef8acd1092266a0c2cae313ca)) (q (ReplayFast.packedGroup 6 0x193c6ba4061805600544f2801d0afe157c2cd86bf11ee32cc499405b971233bc06f8bde805f035c06d80e3166500ae00a89e50e0a0074515800900163a1a00acfb312fa007400a8faf003a00bc4db802b002a068c093811b00c2016a03bc583220901867418d5a80b7266c40a88f6809b16fc4e44037973620aa017c01d0abe00bc04582d5136e078c4994035877a31da00ac01d1a9a005449c801d04ca353400a803518220e1c7d683a71302235c8078966806b016c00e82650abe353400a8035148e00dc4c0908f121100d602d801d04ca353400a84eb006a00bc46b896b009a1afc17a403580b600746a6801511ae25ac7268034805f28ac69287050106002c017405b803a353400a8800809b0074692806b05720e542bb80ab13b6294a019c3551ae9005600a8033009a302c608855f148e099401b8941128e1afc4b187e709a50136000895f006700cc00a801d181630442af8a4704ca1afc4db82b9006e27ac2698c88806f28ac0ad81a080671fec01b80330abe00546058a4704ca202c2f386bf09a620ba01bc015006630444084035872e15dc1dd80ab057200d40358d25202100d60558db50572294c35f89da80670004414401592c200541bb801d105600ac2ba88f7015636d435f85df161e30ba015c01d04ca27aa00ac961002a26dc1c380211e3a23dc31781051f32266a010c9b7003f1b2400ec00113d1005600a8a2913d5005600089b504ca26ea008c35503bd0006073801d0732004406a805b004200542a9837b003e0004178866b0f5e1edc8b586fb0e7a458407083c480030044010811d01aa0004142899a803f007400a80e70022008406a805b003e0bc43db873d06720cba00fc01101aa008408e802b00020a14404401d8022008408e804d208a26da000c8f70042004406a8001003a0e0402d4001809a0084008811d047641141c480010b1a1b2c5508aa305c1007600088f9003a008400880d5005604740269045000220bc8c989ba802325f400a80110aa600840cc85151fd21bec3bc803701ce15bc2c8801f1fd21bec39a80e723ca1be40108033009a12a41f289e5216a26dc1d482c7158a00d4330865d0486440c47b40378042065a01ac403231d004603b8011002a154c010803501b209e40728f1b1fd100d62a9800100421f2c28a851b0a3e3fa44f2882310321bf425f90b50e46194c03081fd098a1f92008c07900ee00d400880210efe00da008c077002100d613b803480f301dc00e8001004220bc441851500f101de01080c301660054073882b00b61434010804d136e14fc8c988f713be01dc4cd4015802a2312059cd69009901de0ae911f023d00d600a8834803b056400ac035003a00544be40358042000400e803507760d042c69054806b02e44db803500ee007428a89e504f202cc2b788f712660e9424f80ad142502e64db8035105501de03b814b070e033c000801d04ee159400a80f704f224dc0a98343009e07945b84077800220b400080351375007643f801d00ee030409280b9009a0084061907d00b604a43f483990042044418b916a825305240268021018641f411d838d11ae06ac09441498172013401080c320fa04443f482c107c104a60948ed300760b8205cc125009a0084061907d02aa044405c814882ab1544476874911c5052602d856b009a0084061907d000216443bb87ab1ad2239a05cc04d0042030c83e80b911c903060008077009a0084061907d11f101de092801d066e00846468021233a069c02d80210186013400082db093e02b41e4834f073a457c3bb8077089226a44c880b985862aca03bc75f0ad614b427a8db0803b008406087c9009a0084061907d0fca01dc010805b188602e400e899a8173016c0108077188601340d580c31ad202e40a4903d0a1a201a0a4c50d0ff902e6010805b102201dc05c801d0a7e266a00ec02101860e340aa80830256158c0eb81b1003902e602d850d1045016e01080c3005609e2026c9610042039c3ad80b901ce016c02680210292057c462414980b6052405c827705da35fc28a88268293000406580e7004216343658a988173039c010875b10fe0084015882a8167292c184407984f2278a02dc9610172008403c802b05762354059805b02920e8c05c80010042005c83087af049e22120afc5e31fd102ce03c802100560aec05c88d500b605242b780b9004201e4059803511c902ce31780b280b701e405c802100b5052605c800111f102e64b0802115c2008403c802b057602e40a4815f000225fa0afcd571fd102e605c81598002231a05cc02115c201e401a802100560aec00080b9029700044dc40b9829225fc01083a10ae20ddc1a080b8829300840158001110101e6000802100f20c543f1807992c201e4010875b01cf00044f540798ff200845708077800220b2008c2770f910006010800100ee047406a80e70d46000403b8021023a0edc7ff80d5022e01e400882790ad6266c0a4814b1a4e26dc0ac88f70042057a0acc7d706a21f8a0a5c021085e0cdc2c841498eee34cc56688f681cf05ec07341178712052c13982d91da6117c0f440018042000401582bb00ef01dc4be400180ee013408b801511aa01e403b8117002a258400080210ae205247268db50ffd045e03b804d11ee01dc4b08001072a00842b88117029220ac8c98db50572) (ReplayFast.packedGroup 6 0x152c09d800d08a102d625584ad1b7e03c40a98f57006a056c69183f507ee156c2eb80b50b3614e427184df078603b61c482fe816b0fd42ad8d231b7e1afc2c9878502fa135472480d3178501fe01a81ad0b0601fc07880ef095612b43d381dd03c236fc1b0811907620c6c691855b1eaa12fc738407f997a05642c181531a9205b42e980ed00fe02d408c87a682db056c1fd40ed82a603b40ad832281db054c076815b804e05f2076c5d70b9a174c0ac879b0d3616bc7f38efb1c8e03b408c41598bb600a42d08e2482ab209442e885482a700d443f411986aa40b206acd011a1211645f340cd81aa06340ca8b46806b007406684ad03323d5c1648035198e35dc0ce81a30ace068407f884b19763dc42ec4035803a0334256859f0d7e3d5c01a82c505920ab408c8899119e25144ab837b0446155c0d24119803a06840a380cd095a167c3cd86bf0592046447289b9074215ec05881d50c5e416208cc01d0342051c7ab803513be23dc462857b0aae05b2066c2c5006a00740c389d7059203344d589a107ba3d5c456894502a61a54737898503f604644be818f18b1046608c815518362cec6ef8435183905563688c5882a700d416480cd1356268428789ae819b00d44ef819b003a05546638409181606a41bd82c5006a061c4eb8153031e03340ac8ebb02b625344c589cb063227120adc0cb07ba143c580815a82ab06a401a82c5003a061c06689d7055a05520d4c19b003a3d5c460850f1169061e65e81868337054c066801d1eae00d416282ad0afe3dcc4eb818f13be066c45a889907ba1a5473791d71335066e31a857f1ee6275c0aac22306f60f1439a86fb14ca420a0a9c2c5055a00d400e8f57017205540a986270336068c0d080ff02860094109419b855a00d400e8f57017205540d48153817215fc7b9897d036224ec4be81b108461b440d140cd803a3d5c01a82ad0d7e033405c897d0afe055479c853102a605940b18065033614045d981b108463c1410941b1938623ac40b88b483371afc6dd840b0b6616ac33383ca82a7066c28285031e4e3a52066c2c5006a007435f80cd031e27240a981a90b7d06961e287330e6a34cc37d81a483533bf40d041878956024c7a4818701ea243c7b441a5872e45840dc806b0216073407a415398be312c3138f050845033625580931b7203d448781a4806b068c098801d0342051c09582c50592091c0d48493095612b40a9855b1efe275c4be81b1006a3e2c35f81b311f2033446741b393d61cbc80f41b193722514472862f0af211240d841538ab6054a0d8c0b11e5227520d4c1a30262007409582c91caa06720a9cc0b0d0a389448a89d702a625144d089af137212544c240d386da034a0d2c55d0b3a3db429d8f6a833b02e44db41998a663aa20cbcee91ca5061e2ae8a391ee505ee1c987d282db0dec1cb81d10e0e3cec0d141679a9a21fa084c10912f9057e1c3902282bb12fc263814082b7343c2108baa82b3331c05a80ef1d46214405941559fb20c1c07785311c49054e6c28d771bc602ca0a5ccc70b06157c426812719762c22094c6c90c39049616c83011edd047e46e820881af035c16183a9019e1b247d68f871c62047c147828d14aa0494094855d189a3ce42cd815302aa052c2ff907482ab3a9c0888d590c65054e29c835906ae117c100814b1f8e11bc0eb8aad1359052e1ac8ef919a204bc2eb85cb0f421a740df8325033904a6156812913d5052635585c48253232c4918db31365049636491ab0d31047e161884f03cd035e16183a91bda1b1c78b828f01ae0f444278212805b0a1c016411d802a21144f240d196ca2f3c0688bf6822316ac3724105829e054446f40f798220072018c76d1ab10006000803081cf000429240e585d6064c42c40df8afe29b206dc5830f4e29bc58b40af868a0cf440140a7814e18e441540ab86f63a2c84240a781be033c30480db0d86357407280ab1e56029c4f2862d234625144d280af0ae627e43b38721056e459a055c60901b602ac46780ab01ca037c30480db1aba25146f68ae30c5a27944a880ad0aee350455540ab81ca28d4303860901b6081447b80ab019e032406782b703f6300416982cf075a06a2072ca3513350386067816681bf182406f80db12c1037e30480db0582033c1dd82d3146a181c1028a351d9a266a06dc6c301ae03661db8f1681af19cc7dc40d596b630b40d0818b10fd030e5f8848918ed03062af8a96817300044f480b380ea02e405988f681731b0c2cf84ad1efe156c6028a03146616b45d986048167231403a8f7f0ab628d44f289df12fa43544cd407593d600d446289e500ea02cc60288f6816701d40d288f712fa258438180bc80eb25f405986bf0b3e12ac4eb80750df206846998eda806b2794462803513d612ac2cf86bf197a030201ac8c5006a27ac60284bb034a15d405c86bf148e46144eb89611336153425e89de8173301425d837b12c20c644cd403593d6231405c80c10d7e167c49984ad058a272420383ff006903064be88f701670cfc05940b981721afc2cf88f713ae2584249855909ed02e64eb837b0ab223dc4b087c114ca06e2059c575048101e600a89e51fb23f5c2e1911306aa193c790406180c226da019c01513ca3f640198fd680c300544f2801d0abe00ac0308fd91fae170c88983551e42)))) (q (q (q (ReplayFast.packedGroup 6 0xa162c08f728317062c5ad428380a22d1a0ebc3af03ad09fe0f38b9d189509f61c48aa684f7095c09a8c8484f3056464e42779922095c657426f871209ba0dec533037909ce08686ea84e333dc1148cfa84d3091467a426383fa20aa12ecd030452341a12dc42d1391095e21589c880a7014c4e44255884e2722129c4331391093e28b89c8848f10844e44245883e2722120c41d139108fe20d89c8846f10644e44233882e2722114c4151391088e20989c8843f10d44e4413588622722006c00b0019036e09a80da80333ec400c414b8236052a071c5f301c501860678060842b000c80941ed9c2e2ee20ddcc2703762ef20bac5cd1225057e5758e4882b310944e440a7814e007209dc6630c7d02c60f680b08247396c25f84a0814f161433c86c3146a3cac0fd869d014e04ec2cb81c3024608da09dc6790d861a74053813b11fa12ca0a4c2cd002e0b4a09dc7bd0d8619e479c81010c72354c774411d895a056418f8e4f024e0fec468410f8b9e38e207ec59f0039039e27884ef18790386253801c81af30ec2798cfc81a3157413691b108f901be07f81750d0238f200cc01900de0344221803d094e1ee2068c6c91b261a72037c6c90d3d00662088607014e043c07080fd1c6210f408e868f0d923cf43d283250292006430e91a31792292c36683db0d161904415897d01ae13e40f2806f17ae2ca432a8bda80331a3c192818102760e0c7cd919b156e0ea41308cc9019220ac068815f164e2da45ae8019099a1174073415f913a2fc410d8bec82770c9409d41499f1a04ee36681e681fb182434780a70d92052407e868106422a9409d821f15d504ee1d380ff02760e0c53982ff1c8609841ed82550196152456d40fd82921b2407e812902f20da42ad8dc9087a08520a4c0f7108a057c0bc40fd827e23842ad872881c3043c05386090d921a64788822907520f6c7c380a301fa160c30e8a551072167c1eb8dc71dea0a5409f8e2d105627ac4be80d70e820794666833501c22f743558bd881fb043c364822907523e1c1ed80a30d32029c30380ff1c621e947d6843b06ae040411189e5000644cc00383290f2620ac00d80fd029227aa115cb33165e083c59842298c0e3ef436486991e22079a080c57f0201088e36487a51e220ea46b48f871f5a18a48d6835919ca334429d8619051e079a10fc61d1072061a028c0511391084624e89c8840f00742ed80290092368c21b8601081e168472942058aba0072101c01d0c0201242bf840e805f00bc63340dd961a05f202dc05b01ba33c20fec2c1056e25120fdc1a303ef05f443f41f58a8a150427e84fb066107c60ca84b883db06540f641d983b203ea01cc039088e27220f7c45b19fd07b60c68b5083d700ec6df8f0508c637020f4c3ff1391038e21d8ddc813b34e40ef8e6d013a2c347d0409d96223d5404e40dd81c603745f2405580aa272201ec445007a27220f1c0d517c6115c5f241db884627220ebcfff022d075634082d90d3a171c6b28da683a7441c88641cf9e8a00720b6cbef02da30aa0a2c1450039073679a801c83973efc00e41c985a62df416a41c38a6246820e0c57f1f5101be6d988b700de24820dfc33d12c906f629d859a8377117422d8c24836f3d5c01541b3863e00720d8ce53003906a60ac801c8143166400e404b8afe0072006c00d0716012c05081c0834b301400e419d85b20e9c14140b5895a02d201fce61007e3aea0c5c18b1859066e67684f11871061e0c3887e831f36b42054187827e05f205ac0b503b203e2089cbbf03162caa084c97d022604220b6c55f0d0e36420a9c19318ed0406747859a81db03b461b818b16e103b60c68195169103960728c3f03162e5a072c18d032a2d3a069c9a300e222aa05ac4ad01f502c6620818b173101fe03f80ca80f72de4329810b06062dc426880e480af185423e4035989233a48958b82802f007403d862d002e2dbc03d89eb058a1cba00bc07b02a63d5c16282c9055a015c0ad8017068a00d435f83470e6634cc8ba8b010afe02d42568fb702b2292405888c6816b0b140a9807b00ae0b240ad8345150e01545ad4035858a054c03d8057006a167c25589d70b3e03c42568a8700aa2c9c5ae845d08562d940188b6280af01ec31682c50b021b0c38d85c10c72015c5d98c5e8163088c1bd83bf0e661cd469986fb210a23cc6fa895680ff39e4053879e80f701fc03d84930f3501ee01a82c500f6322c6428e79095a1e7c5ae8c87046631d203dc07f0f3612ac4eb807b095612b403f8915058a39e407880ef01a610ac0588233178a12b422a88eb06222532058c2c51cf21e7c07780f1164e2cb4058845d016a2d92069c79f16c62f345fa842d0f3e02c422e8ca9016b0984549821280f701fc1628ca101e203bc25584ad122a2d9c5e88bf9085a02c422e8cb104c2313c108822b18c201ec65540b1929602c4474407f858a032c3ed8152806b3d5c01a80b501a601fc7b98d490f723c2c709813f020203b20adc31d137101fe1628b0f0afe160406980b500fe054c7ab815b0fb6005c580814f168e0654616415b804e00d40bc89010e5a392426e80f507120b6412f82fe82b314c477040d382fa054a05ac4ab095a36fc07881531eae00d405a8c0d0f72009c3688f3109aa0fdc2ad85ad0b9a1a7c35f85930f0a034c138835b0712) (ReplayFast.packedGroup 6 0x304099838b1e4221fc07b8123024f319c0ca8b58811f21fc04780cf056a0074093812b032a319a095c0f70391049e06780f7056a2d640938a5705a9049e5ad810f868a06fa047c10f105600740478e4b01120694870827e82471f9c71b8d5a823b093c4f2410f823a043c415411d803a3494087887f01ee046e15a82d5009e2d62087c01d1eae157c314808b000e09347ab8932821b157c1b2835d162e0f1a04ec2bd1055025e2af8583012e3d3423290e101fe05a457e809c820f041c12b40db8ed6135406d40f588c6009c26d89dc81e30ad441540ef8aba397202cc5ef0c16342c3d683d100b1036651a801c817712ac00e40b9800e03ea059c06700be11fa055cceb045233b203ac6bf0b2a2f4a02ccac301b239e2003c00700b2279200bcbb30245004e2af883c800f05144db80a7003a15fc00381e3028a005c15680750abe2a7c7b9883d01e2275c3ce8c0f11ee27ac8ad8a9b08921ccc4cd8013051215544ef4075918a078c03a88f70d7e01ac0038397055a277c1a280aa80eb005c67181e3014e00742bf82ad00ea12fc47b915b0e6629244f54075918a005c671800703c60ab447b915b0e6a1bec84289de80d73e2c00e4059800e144403580590496277a02cc07500b2001c00b8279118a45d449982810e0d02360238e3d02f901d6003807500d6199404683e5049d023600e84ab04a101d600e806b05e612ac00384eb016601d404685f3007102ce03a800709d601ac1798e4100b2053c0c0817d120230a45a3821b185902360c0808c814b434c0238c0c811b05f4869840e80eb01ac17984eb000e06040f1807515d638040be408182a6304a03ac01d095600f400e84ab1d920862035c00700b2051400b82ad136e303c3bd89f480b3078c47b400790fe007400384ab0aba394c7b982850b3e15a435f805902ce01ac03a81a1028e289404683a5010102360a289e71372267446388db0b6902060f18145002e0ab44db8ce3021d01d60a2807480d7051403580758292007425580f5016e02ec428406b83c60074255859f0d7e0a142ae8e53028a005c035808d010201d40528ce3029223d40d1810b110a23e40da86f90d221eac02e8312814b078c0a288e480eb020400e84ab007a068c7ba884a80b30074003855d0956394c0a28059042a052403a87530122046c08688b280eb016400e84ab0aba394c03a83e5003a01642ae84ab1ca608540d082e3034501d62208f751fbd016600e855d0956394c0ff80b8800f21fc00380a500b101ce3878ea51e3e359a02cc059003a28d4737807504f1016600e81e3028a005c156855f10b603bc30188611e421e54059835706aa0dd41ac8127029218a422f8275021a003c1328e6f01ea016411884ad1b9a15040de844f22321eb45d980730d7e1a4c155865104f225f447b89eb03f208042db833f034e0e5c350857d0b7209741e087330e721eac38a86af0d5a08d430686430bca0b9c0f282390b5103be00e885b01de12b401c803d10c20c7c07a87951d0a049c3a740ef803a157c0d58145223200e40ed80f101de368c790814906ae0d541ac835d05563a4475280090afe07d48d740a590fe001c00e8167034207ec0a3816102ae04b4425811d003a167c35f810b014904760fd810b028e051400e80f1029209cc0de86bf014901962bf8d8300ca17a2039c6d100e5043e80582b2814b078c00b82ad04f223dc4628ce3072e0f1439987351a661bec88a81d080e701cc5d68229175101ce12d82471a19001e43f8007003a15fc0a28149034207ec0b180a5023e0a2c6c18073050e01942d985ab14fa17d434d85430a8a05bc33340a583f6005c62f810f03cd001e43f801d03c6005c00380f10b3e06840fd80a50abe059c045812b109a011c022803d0d2605fc304811c82ff3c3427c89de8167046c3ca400790fe051400e814903c6005c0d081fb000e03fc0bf810d008e011407a84ad03de1b0c13d82bf05a61eb47718279016645a446642d38d3616bc1fb81da857f07ec34987b903b509ee0b3812b1e420d541ac82ab1a1635b46b790370d6907be00e887f03c606840038145029207ec07f810d01ea12b400b81fb227a3f940d081e301fe17840bf40b9817209e20f1c145034a052206ac0d503de078a13cc145136d09de1228b5e84ab0afc5b1424184ee165413d82788467199488e42238466090464382231929090612a824119050b465bb8e088467324c6428233193909c665e801c835f08ec1d78d51035d09a612382291715095e138825704d10b362778c68859315fc8c14073864a01ca163d10702fd0b1616e865f030506fe0aa885d037d0afe12b8b5c84db0af41368af703f90ad615f82c1136d005600a89e480c7018c15a42c385ee050a15cc2b903fa0afe7d5801c85730ae400e42bb849a24ca15cc3b51fae01dc5908c0b13ca0aec08382b8857b0b0415e89168573014c15c42bb855a0aec15f8d8317090afe15784428577181c10481a3004a079a15cc1e916bd0ade16089aa856b119422842a985522e3c1238cf8855308fc1298b8c85331acc31b40df81be007214bca6d00390a562bf8dc0852712b400e427984f2321a146c64701f10a2605389eb0afa12fc00e857f136e0e5c2ad86810a0230640a3816510fe07446998733051225f451681391d8a3bbc6e74289803a156c4db883d1595)) (q (ReplayFast.packedGroup 6 0x3c0c2fa85ef1062277478280050006046476141b5840a069e02581a5803e030a0ccc01f0d3903be5288f0b010e03ba0cbc67d00ce1d0a0cac04b0a8214cc7e586150a060a64044418f8d22141a0c5cced171a086c66c4165842220aa0acc9d7093220aa092c37b22b501960d881250346062c01c81b1040a18a4032826104ce03ec01b406581fa1a440ac8165035201940f3418b804e1e620c4c00705a9047e04a81fb0342244c31e85ab103a389c08f40678b960f4434c401d80ce0072077c0ef0039016602c801c80eb01d400e406580ca00720c1c241003905fe2f4801c82df0a5400e416d8592007200cc01900390346068801c82d3361c00e41679d6e00720b1ca9d00390406080801c82c3070c00e415d8382007205ac0b5003905660cb801c82af3c4c00e415590720072094c1290039054e0cc801c80ef01dc00e4151907600720a5c5df0039051e6ae801c828b3d2400e414394fe00720a0cc4d003904ee6ad801c82733d8c00e4133a3620072096cf25003904ae672801c824b395400e41239c4a0072090cd4900390446718801c821f363400e410d8ab60072083c581003903de2c1801c81b71b0c00e40c38b360072044c5970039020e2c9801c80f3157c00e406f80f2324c1148c8480af00742fd855d200e015c2db405f8c360072021cf7f003900ae00e853d0a6a166c364801d005614f41b885470a8614d42cd80750d4e1a940a491e320d100ae02f80430056002202fc01d0a6a010c0e3853d06e2151c2a1859b00ea12b431d86a706de1a941b286a306d635d4866805f00de0224526406f85aa42a41538d6d155d017e35386a506ca0b3c1e787e723c62b3a015c01d008635340154043803a00ac29e83710a8e150c29a859b00ea18ec02186a50d4e478c01d806f00be084a037c03b2072148c4be405f89fe18046684043803a00ac29e83710a8e150c29a859b00ea18ec01d86a70d4a0dac8f181a10086011c6c9869b00be04ec83d821280bf1a9435391e30076199c2d5840f1cde01266c182128087068c0d080ff012a13fc01382ff028500ae43f808313f9002e00e87850d7e2afa004c01d0abe0e341e3801d16fa002c7ab802b001238f406d40139da2031a004c01d1eae00ac43f8009008a0332005c01d071a157c1e3801d00123d5c015800b00060124022815d0bd1002e00e87910012002c26380ff002608243408f370039004e00e857f0bfe18042854009803a0e342af83c7003a01bc6b48f57005600240798a8a8013007400980f7020615fc0378d691eae00ac5be855f0356010c72c8d9f1e5a0574004854b1a4e37ac07980c30fb5010e00e80f700de35a47ab802b01e6062a009c01d020601bc7ab802b071a2df40838509002613a400e857f0abe06ac2f480430a95004e00e8b7d1eae0e340818013020e15fc2a1878500be031a083cf5d0039004e00e8013020700745be806f1eae00ac0bc8d6910fe040c00e8f57005621fc5be806f02f235a44f28151029e1bc446983410315040e03f80f3169903de00e8f57005621fa079c10f02a9039e00e838d1eb901be00e838d0abe01bc1e340958886076a037c01d012a01bc0f386cd1e221a7a037c01d1eae00ac06d8e3b00de38840f3406f803a3d5c35f83af00560e3411d8b7d0abe06ac03783290d360dac26e84d70072164c69381c70d0e152c78482aa80df0ebc6e9832100de383c1b98aaf008e0fac3c240db803a3d5c01580d7819a21fa063cd250039025604a8d24818346d400e40bf8816001c07940af815e09a467a40ab817e31140558cd4817f083411683e2816708bc05780b3045a085c11b8ce0816708a42e840af84d2096c5c640ab841e089c5bd409798aa319c10d8b588123435c3668038811f2774011c0070045022e10f8cfa81130b3c1d4801f1f0d02165a3818d0315010e0218dae80bf017c0628b0d1025020e0ca8a8a80ff06540c5407d8712075c09286a71d0101e6129823f02b22e8a033c1c5074e20e436483830cca0b645398f5f046604e455e869f05fe19fc7be8dd91dc6019c55283db0a9201fc56d4023804603ea02ac05516aa2d8c1128b5880cf3a6c0f640338c4e0872008c0e701ad003600e8011006601e400885651c4a0044693803300fa00341258dbd0aca019c1e387711e42021458b810d035637a4253846d06be160c2cd80831c8e010c0ed86930305020e2c1854b1fce011c26482c503b501f60088d2701ee00cc2b28067078e1dc47908085199e1f9c165810d21ca160c0d58ea31bd2129c23681030a963d340a084bf13ca01f472380470156093c0aa407d80860132033c0110066349c2c1856506aa41bc0ef8067012e3892033c58306aa077c1c581e106ba00440198d270aca03dc0d58eab01fe036c75184a7025601f431580bf00ce02cc3f38dc102223564083407d8022349c019835506b207842b2838b01163aac2c181df01fe036c75184a720de031c2c1906f031e076c02c82a30bea356415d4033800e12ac04880fa8023020c00e81b70b06157c019814b0f2a0f1c044807d1bb60042041c01d011e21fc06081210266020c00387bb1976279407c84ad049d020e04780c10242445c1c58f2110fe03dc095812316fa3b44041812d1c8e02a47d380af18ce2d640c4816c825b03dc0228127015f0ad40578c57042e2d6a091c12b011e) (ReplayFast.packedGroup 6 0xc147820115de16dc1f3806e8003000c01b805d01c2000421f804723c5000602e80e1000600f401b85db14a2017400080e10c0e01ca000c05d028e000402e80e1000600dc2ed803d0052032c0054001806e294412c85db15a6010486b820500ba038401d80b50006075c00090af054e00f457d80f100e9000601b85db15a601740708003007a0edc1b180370076435c52881d7008208f4014820500ba038405a8181000603c403a8ef123860a944f28ebf031601540008cf30436337203ac06513ca0c140084065831e0392020c05d07ca00dc52890d70052176c10280e1024600ec05a80031c1a032408b823b007a010403280ef018a357c03a8cc900ee0a7c005c607001501de05a8183033e2a2416140758476081423e826f0a920a4417b902880cb0174070803714a2000c01e86070801017601b800300ba02d404a85cf0c16019407880ae80cb01dc04a405da1ae35147824057988a066c1138b8d09e22d2a02acb8d09de2e4a01bc06501fa0154001806500de1734348807507d2030405a8183028e181c8f181e70132029412180370f46015c14e829b00ba44d404e8dd722fe02e202ec0b503062ae4043805d030a0a8204ec0b50232027205cc9e500aa01d48f181e70132000c0dd40a5816a046410582631f7a00444f240378132000c03785cd04863be423a8036813304640a48189051e2bba03ac0550006019403785cd0c1617d40d98f1480cb015400180e1009a03842e6860b0bea01dc0554055800602d401e80e11056014c08f403980aa09b44154003800600e403a80bf00ca18041094065814a02d408c800301c60f9c03a80bf0072038410285b700e6112c04c847d00ca3902052c00301c60f9c1f28075017e00e4070810f00e6029414b80b904060262052c12d052e012c20780a510fd043e0018075017e180401c821281c7000c03a80e102a6043a05fc439026e043a04cc189013a31b203ac00301c204440018075007206240558203052d01d60018099017e17cc2008074817f02640e38002813300e40018439040a038404c808707ce11a405f8e41042502fe02590c9080a385c3f64073840a16dc2008da88073000c039803880eb03840b34047840a011a039c0e1040a17cc21c85cf0b6e011e2258d19061e05a201cc00301c200e410383e707d22e145698dd9028900d610281a4801716dc57781f28007002c00181bc8017000c07180031476059a001c7830046074401a85f90396000c039800b040a11f47488047032a3a92005c00b1a8e368c53b8ea5009608140d4854a80e7176c7828ad31279000e752804b1b46000c53481ea800746e42318e9100063a946d18a7702de0fe40538d6c806b00d46d18212806b00d423181d1007604cc2ed802921ae07cc57785b70bfa01cc025816f022a3fd2039c9e500e60464127887e80e7279478f86471b46052405f8073076a35140ba403583a2075401a85db15a6051201acda3006a01d410281b083ab368c3a58165006901d63878f1f00ea27920e8cda31709072e2e9860e80df110403741c9870607520e3c0e1007106ee34882cd003500de05a8036824b0dec092909b11f106d60ac82050141046600f81bb038e06d408c41c7838e072400f86990346068400c863d009907260d181a100322eca016c02d1ba9071e0e3843b0221071e2f981b5081a06820dac1b50342068c05a8111003212ca0ddc1a300320682035c1bb00d502d600380b5004500ae1ae802a838b44e46f780a2838706f4071c04d1b46038c0f3416782a6059a0e0c031039504d61c4900082331a7434f870f0232025203ac25300ea04d42798b52837f01bc01c81a1008e372a0d9c23f04a62e5c5c0820f16e9060e0d980148213042443f4175806221fc4158105050505360828997029a23d208fc1bb16c504365a182451681005e025801681eb007c0a040e58096022205fc2d50c22052205dd0f70291024607a8174811f01e4102809e811700c42594075826a094c5da4063897e42ea011c031000e03e403a8031004602e40458063007a3acc04781a901fa001c34981d91cfe21fc58680e5047e02c2045c10d040a3c3203ac031000e01d407e81a900de03e405c809100961a442828b0d03f501d6018822301fa018c35f818280c700c400380a100960a3202ac055048e022a02acb8d048a2e42018c03100ea06fc031811f10fe02ec1498dbf000e015203ac1bf00ea018e0318293017d06fe2d5803101760a4c0df81bc806300c405d85ab052606fc14985f3009900c6149860b000e018c2e485cf052602ec0188063000e0aea0dfc91303f501d6149804c80c701d40318293009a3bf40d080d680eb018c14981bc80c70a4c05d800700c606ec14980bb1e06001c031806b96c6091c64a40639d3e16b403185ab1ce636fc786840b178e012c03584bf00ea06ac1ad836d04d645ea08fc0bb0526047a0dec255043e096c64341bb843e09da0dbc193037504c66ef83f307ea16ac3a2803c8123001c42b80f880ef01dc0db804c80ef001c0de82d5029217c40488077026227940a18005009904c62fa81e9142a316a03bc6930122001c0de8149096601dc12481c10099024600380fd0d2606fc0d4806f0382138c098809102ca1d320e0c2af13b906fe2d5810d040a0fcc03741bd809a007c0dbd13d023318f40d140058476))) (q (q (ReplayFast.packedGroup 6 0x3481988c6802f191c78f81dc801313ac004401581b644da008c02b1521003e08c80608013053461a40038002007c0958001001e007c34f801502c6000c00487b91e22012404a400982fa0022007c00902fa00040038015003e058c004801902b2003c21d80b0801f00040038015003204e400b801f02c6002408c814b21a600343038003041204f400780252266013c0008007003e002409c801502c6052c11589d107b60044089818d1649005e00a8019001204e400189e5020a2d1c00a801900fe002200ac007039e000401a4003823221fc00f80030d0206640338699002a072430585f3028604ba00ac001000e000c00f8681033200540b980670d323f841d380d90296058c00c86071c2e006c0ab808902c214dc0b68159002e1e0c3338fc50cea35bc4eb8033038a06dc06a401b803e000c34081990876040200bc38314e600b42e340158a0e057421d819680070004004801f0006058c08e4003802e000400380150006002400f814b0232028c04f83db033a074c6064017803e44a40008007002a002406c801f0296005c08589e5105627ac46288f7141e1c1c37d907f13ad005e00080150006002400f814b13ca004447b814f1776064c5df4011800e004200ac001003e052c08c81550252061a008c0691055000e004817d00020464575801f0296057c00e8e008003012c4f280010012093c0008009019a0004004801902f9000600080f711ed0006003800d002e041c00882e90096000c00a89e501ee27445738d330e1a1ccc3da800105621d840ad848f024900060068001002f041c4f54011820e27ac003882b136e00440008003015a001c02580150ad214bc29c88c513be27dc168833f12f90046003804b13ca000462183a5000600545858cb30e0e1bec462899b1266438c03e897c800302b41d28b0b0e161b6400886f500020af435f893315e605044eb4001815a0e94585870b0db200440038003009600544628b0b0e0e1bec005903113ae0384000903f13be155c87181b912fa042c09a4011800e1afc02589e50ad207a40b2848d0892275c00086d70c89000e001887f009603dc04680cc8007035c0018011002e020c07b887f00962794297853902fa057c3328ec50d3e10f41274017802203dc001804b15d621fc00d86651c92005a00dc0070096279429c871302b242cc1274017800e03dc025806d0102132c00b8193090a2fc200bc48517d10046001804b01ee2bac70081f68007006c011804b01ee2bac00180110dc2001c02580f700da349c0c4865b0019004604180e1002e45dc34f40038036008c07b804b02f22bac29e852f088203843be80270962000c8b980110292025a013c007009603dc0bb4023809603dc575804d13ba01aa00dc04b005221fc0be8539145e012c07b8aeb22e625e40f34017887a377a008c1fd001b20ac003c00d000e01fc0068085000f0034018800701f2037407d400f80c605fa006c0b510fd002e1bd89b68013046443f40058a222792001c07903560e340d784b080030034001800501c200f403785cd006e08143038001001201cc0a086910362079c00d89e519920ad4166400980de062452880aa8003001400080df13c900060018037000a038401e806f001a181c06783e900020c947de804505423fd476e800903120af402a8c45044e016c01791091c39002600280e1008a0a84001803d0c0e3ef400691e315de002c337865a8003000c0008037000a038401e806f001a478c00480c1040a003c57780cb051e004415b851110fd004601e806f00ae01d40b590d6801f062415e8a5100ad0036002800301c201bc1f4803d1056478c353844b0022003407082050096039403285a70416011405b800e801b005c0088003000a0384037803d0b9a20ac303800d14a2000443f8271000e0304011817d007a30848b9821913c9008e0139173004607c2013c4a5032208b4110869300f62ce2011c22101d9005e0e0882a8023000c00280e100de00f42e6882b0c0e003452880070155003604980728013051c002c00d000221fc08e8005040a06c423581c2800b00445d98003000a00ec0374005800600445d9805f0a86012c01b805313f600140c482bd015e02442524005800600445d9805f0a8639dc283803700a6000401189fb0012070c5d98143009617342368091026603443058aa7029200141c48171021203cc59f40118012008c01b8001000600f404a846b08da118c00b8011001a014c43f89fb049e2794025816f03d60d745534017812a008c0c480388023025401e813300462a9c1c4813f001a014c084810c801b008c4154009804600dc0018027001a0254235846d002204cc00b8149031209f40044017804e000c006809508da11ac0118037007100460138003001a0254236846b004600dc02e8038801b009c0068023006e0004001820517660164020801713ca017402385f500ee098c00880af02f22bac2368463147a39940554077854a01b4078801080bb05240c48ac10011010601b80411a4e0622020c02700060104023c60b0b9a0132020c5f5016617d409980aa804f00dc001806f007a011c4ee8027013606240204047800600f403785cd0c1617d401b8017008205240c48ac102050106001802301e20aa201dc14300be458c39f403781ea08140d380010053047443f400b81c2) (ReplayFast.packedGroup 4 0x46c0064009801a003c06380e701fe004c022887f056a049c12f81e6800b000c004801b000a26e40068003008607340538e61007e005410289e5057221fc008851101a5001600d80090016001446380158006036c05d8c72800b003415c887f118e073405380051179002e006801b0012007415a800a8023001c06d8015220e2f52005c001000e060400882970016005c0a88018802f005c006401d80020034004801b00220a5c005887f0572007463980db002e006200ec003003a052200cc01913ad0076000800d05720a5c00bc13b015234844eb4011803a21fc0008d77002e06b40058011003e068c035804d040a0244050401d801600840458205008627aa00dc01d00350086006805116c1007615a800c80370024462801b0039007e000887f011635dc0908131037d007600189b680370004006800b07320dec819909b0e661ce43d586f5123a275c14b8961027602a402980e88017001c000849303690026462800911ee00340008003074a002c81889d7040a030c010800d21e234cc39982c121350026462800d000e00244f5804301b6029c06c81a1040a275c0388bd5011e0b1a004c87f003600244f5401b918a23dc00189b7001a15f443f80ad068a0b42004c0db014e03644f281790011005e0008016803300641ca89628033)) (q (ReplayFast.packedGroup 2 0x3c00687350012002c00b887f017a23da008c0050d7e0814000400f8022005468f800e800f001c0ac400d9a42003200bc17b00190056815800c80270b04006401180e20032007c0eb00190026027800c80030004061400580120012005c0ad001900260068009001e035a004c00d001e21fc0018009000e) (ReplayFast.packedGroup 0 0x50d7e000400189b70022275c0038079118a00541bd80130df6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26415 : (runProg 6 (evenMask 217) (s26415,get4 s26415 0) p26415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h56 h62 h68 h80 h92 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4713 u56 56) u62 62) u120 120) u126 126)
  have u81 := (R (R (R (R Z4714 u56 56) u62 62) u120 120) u126 126)
  have u33 := (R (R (R (R Z4715 u56 56) u62 62) u120 120) u126 126)
  have u97 := (R (R (R (R Z4716 u56 56) u62 62) u120 120) u126 126)
  have good : Claims4 f s26415 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4836 u62 62) u126 126),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z980,(R Z5976 u68 68),Z980,Z980⟩,⟨(R Z1789 u33 33),Z7095,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2617 113)⟩,⟨⟨Z277,(R (R Z5053 u56 56) u120 120),Z277,Z277⟩,⟨Z1171,(R (R Z6301 u16 16) u80 80),Z1171,Z1171⟩,⟨Z1976,(R (R (R Z7443 u16 16) u80 80) u92 92),Z1976,Z1976⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z5429 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1356 u92 92),Z6548,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2236 u108 108),(R Z7692 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3456⟩,⟨⟨Z565,(R (R Z5652 u62 62) u126 126),Z565,Z565⟩,⟨(R u29 Z1508 29),(R Z6809 u68 68),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 Z2411 109),Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4885 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1000 20),(R Z6016 u68 68),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u44 Z1827 44),(R Z7240 u92 92),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2779⟩,⟨⟨Z296,(R (R Z5123 u56 56) u120 120),Z296,Z296⟩,⟨Z1195,(R (R Z6346 u16 16) u80 80),Z1195,Z1195⟩,⟨Z2041,(R (R Z7464 u16 16) u80 80),Z2041,Z2041⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z491,Z5474,Z491,Z491⟩,⟨Z1402,Z6676,Z1402,Z1402⟩,(R (R u44 Z2266 44) u60 60),Z3543⟩,⟨⟨(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),(R (R Z5713 u56 56) u120 120),(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1567 29),(R (R Z6838 u68 68) u92 92),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2487 u80 80) u108 108),Z3857⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4953,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z6080,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z7345 u92 92),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,Z2893⟩,⟨⟨Z343,(R (R Z5179 u56 56) u120 120),Z343,Z343⟩,⟨(R u20 Z1218 20),Z6426,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2115 109),Z7491,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3274⟩,⟨⟨Z509,(R (R Z5530 u62 62) u126 126),Z509,Z509⟩,⟨Z1425,(R Z6755 u68 68),Z1425,Z1425⟩,(R u109 Z2322 109),Z3632⟩,⟨⟨(R Z718 u80 80),Z5768,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1628,(R (R Z6932 u16 16) u80 80),Z1628,Z1628⟩,(R u49 Z2527 49),Z4741⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4995,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1134,Z6152,Z1134,Z1134⟩,⟨Z1948,(R (R Z7419 u16 16) u80 80),Z1948,Z1948⟩,(R u124 Z2986 124)⟩,⟨⟨Z369,Z5257,Z369,Z369⟩,⟨(R u93 Z1293 93),(R Z6496 u92 92),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),(R Z7579 u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3352⟩,⟨⟨Z546,(R (R (R (R Z5582 u56 56) u62 62) u120 120) u126 126),Z546,Z546⟩,⟨(R u93 Z1490 93),(R (R (R Z6785 u16 16) u68 68) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2360 109),Z3682⟩,⟨⟨(R Z774 u80 80),(R (R Z5849 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1735 u33 33),Z6974,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2576 49),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4845 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z986 u81 81) u84 84),(R Z5984 u68 68),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7122 u92 92),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u124 Z2668 124)⟩,⟨⟨Z284,Z5092,Z284,Z284⟩,⟨Z1177,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1177,Z1177⟩,⟨(R u39 Z1996 39),(R (R Z7448 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3044⟩,⟨⟨Z455,(R (R Z5441 u62 62) u126 126),Z455,Z455⟩,⟨Z1360,Z6564,Z1360,Z1360⟩,⟨(R Z2240 u108 108),(R Z7707 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3463⟩,⟨⟨Z573,Z5666,Z573,Z573⟩,⟨(R u93 Z1531 93),(R (R Z6818 u68 68) u92 92),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u109 Z2424 109),Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4894 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1004 20),(R Z6024 u68 68),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1831,(R (R Z7294 u16 16) u80 80),Z1831,Z1831⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z300,(R (R Z5136 u62 62) u126 126),Z300,Z300⟩,⟨Z1199,(R Z6358 u92 92),Z1199,Z1199⟩,⟨Z2069,(R (R Z7474 u16 16) u80 80),Z2069,Z2069⟩,Z3211⟩,⟨⟨Z497,(R (R Z5490 u56 56) u120 120),Z497,Z497⟩,⟨(R Z1408 u92 92),(R Z6717 u68 68),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u45 Z2299 45),Z3589⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5724,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1581 93),(R Z6843 u68 68),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4965,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1098,Z6098,Z1098,Z1098⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z7403 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z350 u103 103),(R (R Z5192 u62 62) u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1241,Z6436,Z1241,Z1241⟩,⟨(R Z2133 u97 97),(R Z7512 u92 92),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3309 124)⟩,⟨⟨Z513,Z5541,Z513,Z513⟩,⟨(R u29 Z1470 29),(R Z6765 u68 68),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2326 109),Z3639⟩,⟨⟨Z722,(R (R (R (R Z5784 u56 56) u62 62) u120 120) u126 126),Z722,Z722⟩,⟨(R Z1632 u16 16),(R (R Z6937 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u113 Z2549 113),(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨Z244,Z5003,Z244,Z244⟩,⟨Z1142,Z6182,Z1142,Z1142⟩,⟨Z1957,(R (R Z7425 u16 16) u80 80),Z1957,Z1957⟩,Z2999⟩,⟨⟨(R Z378 u16 16),Z5268,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1322,(R Z6510 u92 92),Z1322,Z1322⟩,⟨(R Z2188 u108 108),Z7606,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3372⟩,⟨⟨Z551,(R (R Z5604 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1494 93),(R (R (R Z6790 u16 16) u68 68) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2382,Z3726⟩,⟨⟨Z926,(R (R (R (R Z5864 u56 56) u62 62) u120 120) u126 126),Z926,Z926⟩,⟨Z1751,(R (R Z7038 u16 16) u80 80),Z1751,Z1751⟩,(R u49 Z2589 49),Z4802⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4857 u62 62) u126 126),Z35,Z35⟩,⟨(R u20 Z992 20),(R Z5992 u68 68),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1818,(R (R Z7192 u16 16) u80 80),Z1818,Z1818⟩,(R u113 Z2713 113)⟩,⟨⟨Z288,(R (R Z5098 u56 56) u120 120),Z288,Z288⟩,⟨Z1182,(R (R Z6320 u16 16) u80 80),Z1182,Z1182⟩,⟨(R u39 Z2002 39),(R (R Z7452 u16 16) u80 80),(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z3083 124)⟩,⟨⟨Z470,(R (R Z5450 u56 56) u120 120),Z470,Z470⟩,⟨Z1369,Z6586,Z1369,Z1369⟩,⟨(R u44 Z2246 44),Z7742,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3489⟩,⟨⟨(R u44 Z580 44),Z5679,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1553,(R Z6823 u68 68),Z1553,Z1553⟩,(R Z2459 u16 16),Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4911,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1008 20),(R (R Z6042 u16 16) u80 80),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u44 Z1835 44),(R (R Z7299 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R Z2809 u56 56)⟩,⟨⟨(R u39 Z320 39),Z5147,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1203,Z6386,Z1203,Z1203⟩,⟨(R Z2078 u103 103),(R (R Z7479 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3237⟩,⟨⟨Z501,(R (R Z5497 u62 62) u126 126),Z501,Z501⟩,⟨Z1412,(R Z6735 u68 68),Z1412,Z1412⟩,(R u109 Z2314 109),Z3613⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5741 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),(R Z6857 u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2511 113),Z3883⟩⟩,⟨⟨⟨Z159,(R (R Z4977 u62 62) u126 126),Z159,Z159⟩,⟨Z1111,Z6122,Z1111,Z1111⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7409 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2942⟩,⟨⟨Z354,(R (R Z5233 u62 62) u126 126),Z354,Z354⟩,⟨(R Z1251 u120 120),Z6456,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u44 Z2152 44),(R Z7520 u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3320⟩,⟨⟨Z522,(R (R Z5555 u56 56) u120 120),Z522,Z522⟩,⟨(R u29 Z1477 29),(R Z6771 u68 68),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2331 45),Z3647⟩,⟨⟨(R Z747 u16 16),Z5801,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1654 u92 92),(R (R Z6942 u16 16) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u113 Z2553 113),Z4755⟩⟩,⟨⟨⟨Z262,Z5022,Z262,Z262⟩,⟨Z1146,Z6210,Z1146,Z1146⟩,⟨Z1967,(R (R Z7432 u16 16) u80 80),Z1967,Z1967⟩,(R Z3024 u60 60)⟩,⟨⟨Z395,(R (R Z5283 u62 62) u126 126),Z395,Z395⟩,⟨Z1332,(R Z6520 u92 92),Z1332,Z1332⟩,⟨(R u44 Z2198 44),(R Z7637 u92 92),(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3392⟩,⟨⟨Z557,(R (R Z5613 u56 56) u120 120),Z557,Z557⟩,⟨(R u93 Z1498 93),(R (R Z6795 u68 68) u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2386 45),Z3735⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R Z5958 u68 68),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1756,(R (R (R Z7071 u16 16) u80 80) u92 92),Z1756,Z1756⟩,(R u113 Z2603 113),Z4815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4866 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z996 20),(R Z6006 u68 68),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1822,(R (R Z7200 u16 16) u80 80),Z1822,Z1822⟩,Z2731⟩,⟨⟨Z292,(R (R Z5111 u56 56) u120 120),Z292,Z292⟩,⟨Z1190,(R (R Z6336 u16 16) u80 80),Z1190,Z1190⟩,⟨(R u39 Z2034 39),(R (R Z7459 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z478,(R (R Z5462 u62 62) u126 126),Z478,Z478⟩,⟨Z1382,Z6658,Z1382,Z1382⟩,(R u44 Z2253 44),Z3536⟩,⟨⟨(R (R (R Z612 u68 68) u80 80) u92 92),(R (R Z5696 u62 62) u126 126),(R (R (R Z612 u68 68) u80 80) u92 92),(R (R (R Z612 u68 68) u80 80) u92 92)⟩,⟨(R u29 Z1557 29),(R (R Z6831 u68 68) u92 92),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z2483 u80 80) u108 108),Z3848⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4928,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1065 u17 17),Z6062,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1847,(R Z7332 u92 92),Z1847,Z1847⟩,(R Z2835 u120 120)⟩,⟨⟨Z331,(R (R Z5161 u56 56) u120 120),Z331,Z331⟩,⟨Z1209,Z6410,Z1209,Z1209⟩,⟨(R Z2082 u120 120),(R (R Z7485 u16 16) u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3260⟩,⟨⟨Z505,(R (R Z5517 u56 56) u120 120),Z505,Z505⟩,⟨(R u20 Z1418 20),(R Z6750 u68 68),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 Z2318 109),Z3617⟩,⟨⟨(R Z694 u16 16),(R (R Z5749 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1595 93),Z6897,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2522,Z4733⟩⟩,⟨⟨⟨Z194,Z4984,Z194,Z194⟩,⟨Z1127,Z6130,Z1127,Z1127⟩,⟨Z1937,(R (R Z7413 u16 16) u80 80),Z1937,Z1937⟩,(R Z2970 u60 60)⟩,⟨⟨Z360,Z5247,Z360,Z360⟩,⟨(R u93 Z1281 93),Z6476,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,Z7569,Z2179,Z2179⟩,Z3335⟩,⟨⟨Z542,Z5571,Z542,Z542⟩,⟨(R u93 Z1486 93),(R (R (R Z6781 u16 16) u68 68) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2338 45),Z3672⟩,⟨⟨Z768,(R (R Z5813 u56 56) u120 120),Z768,Z768⟩,⟨(R (R Z1658 u80 80) u92 92),Z6955,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u113 Z2557 113),(R (R Z4766 u62 62) u126 126)⟩⟩,⟨⟨⟨Z270,(R (R Z5040 u62 62) u126 126),Z270,Z270⟩,⟨Z1155,Z6256,Z1155,Z1155⟩,⟨Z1972,(R (R (R Z7436 u16 16) u80 80) u92 92),Z1972,Z1972⟩,(R u124 Z3031 124)⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R (R Z5309 u56 56) u120 120),(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1352,(R Z6530 u92 92),Z1352,Z1352⟩,⟨Z2229,Z7652,Z2229,Z2229⟩,Z3451⟩,⟨⟨Z561,(R (R Z5634 u56 56) u120 120),Z561,Z561⟩,⟨(R u29 Z1502 29),(R Z6803 u68 68),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3759⟩,⟨⟨Z936,(R Z5968 u68 68),Z936,Z936⟩,⟨(R Z1762 u97 97),(R (R Z7078 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2613 113),(R (R Z4822 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4838,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R Z5978 u68 68),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1799,(R Z7096 u92 92),Z1799,Z1799⟩,Z2628⟩,⟨⟨Z281,(R (R Z5056 u62 62) u126 126),Z281,Z281⟩,⟨Z1172,(R (R Z6302 u16 16) u80 80),Z1172,Z1172⟩,⟨(R u39 Z1983 39),(R (R Z7444 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3037⟩,⟨⟨(R u65 Z441 65),Z5434,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1357 u92 92),Z6552,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2237 u108 108),(R Z7694 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3458⟩,⟨⟨Z567,Z5654,Z567,Z567⟩,⟨(R u93 Z1527 93),(R Z6810 u68 68),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2412 109),Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4887 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1001 20),(R Z6018 u68 68),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1828,(R Z7247 u92 92),Z1828,Z1828⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z297,(R (R Z5125 u62 62) u126 126),Z297,Z297⟩,⟨Z1196,(R (R Z6348 u16 16) u80 80),Z1196,Z1196⟩,⟨Z2045,(R (R Z7465 u16 16) u80 80),Z2045,Z2045⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z492,(R (R Z5477 u56 56) u120 120),Z492,Z492⟩,⟨Z1403,Z6694,Z1403,Z1403⟩,(R (R u44 Z2267 44) u60 60),Z3566⟩,⟨⟨(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),Z5718,(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1568 29),(R Z6839 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2490 49),Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4959,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z6084,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z7398 u16 16) u80 80),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R u49 Z2895 49)⟩,⟨⟨Z347,(R (R Z5181 u62 62) u126 126),Z347,Z347⟩,⟨Z1229,Z6428,Z1229,Z1229⟩,⟨(R u109 Z2116 109),Z7495,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3296 124)⟩,⟨⟨Z510,Z5531,Z510,Z510⟩,⟨(R u20 Z1427 20),(R Z6758 u68 68),(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u109 Z2323 109),Z3633⟩,⟨⟨(R Z719 u80 80),(R (R Z5770 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1629 u16 16),(R (R Z6934 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2528 49),Z4742⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4996,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1135,Z6154,Z1135,Z1135⟩,⟨Z1951,(R (R Z7421 u16 16) u80 80),Z1951,Z1951⟩,(R u124 Z2987 124)⟩,⟨⟨Z372,Z5259,Z372,Z372⟩,⟨(R Z1304 u81 81),(R Z6498 u92 92),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2185 u108 108),(R Z7582 u92 92),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3355⟩,⟨⟨Z547,(R (R Z5586 u62 62) u126 126),Z547,Z547⟩,⟨(R u93 Z1491 93),(R (R (R Z6787 u16 16) u68 68) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2362 109),Z3683⟩,⟨⟨Z776,(R (R Z5852 u62 62) u126 126),Z776,Z776⟩,⟨(R Z1736 u33 33),(R Z6982 u92 92),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2578 49),(R (R Z4780 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4847 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z988 u81 81),(R (R Z5986 u68 68) u92 92),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7141,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z285,Z5093,Z285,Z285⟩,⟨Z1179,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1179,Z1179⟩,⟨(R u39 Z1998 39),(R (R Z7449 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3051⟩,⟨⟨Z459,Z5442,Z459,Z459⟩,⟨Z1362,Z6570,Z1362,Z1362⟩,⟨Z2241,(R Z7719 u92 92),Z2241,Z2241⟩,Z3464⟩,⟨⟨(R u44 Z574 44),(R (R Z5668 u56 56) u120 120),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1532 93),(R Z6819 u68 68),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2433 u103 103),Z3795⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R (R Z4899 u56 56) u62 62) u120 120) u126 126),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u20 Z1005 20),(R Z6026 u68 68),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u44 Z1832 44),(R (R Z7295 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z308,Z5141,Z308,Z308⟩,⟨Z1200,Z6366,Z1200,Z1200⟩,⟨Z2071,(R (R Z7475 u16 16) u80 80),Z2071,Z2071⟩,Z3216⟩,⟨⟨Z498,(R (R Z5492 u62 62) u126 126),Z498,Z498⟩,⟨(R Z1409 u92 92),(R (R Z6720 u68 68) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 Z2305 45),Z3591⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5734 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1582 93),(R Z6844 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2506 113),Z3880⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4967,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1102,Z6102,Z1102,Z1102⟩,⟨(R u109 Z1905 109),(R (R Z7405 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z351 u103 103),(R (R Z5218 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1248 u84 84),Z6444,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2136,(R Z7516 u92 92),Z2136,Z2136⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z517,Z5542,Z517,Z517⟩,⟨(R u29 Z1473 29),(R Z6767 u68 68),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2328 109),Z3641⟩,⟨⟨Z724,(R (R Z5785 u56 56) u120 120),Z724,Z724⟩,⟨Z1641,(R (R Z6938 u16 16) u80 80),Z1641,Z1641⟩,(R u113 Z2550 113),(R (R Z4749 u62 62) u126 126)⟩⟩,⟨⟨⟨Z247,(R (R Z5008 u56 56) u120 120),Z247,Z247⟩,⟨Z1143,(R Z6190 u92 92),Z1143,Z1143⟩,⟨Z1962,(R (R Z7426 u16 16) u80 80),Z1962,Z1962⟩,Z3018⟩,⟨⟨(R Z379 u16 16),(R (R Z5273 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1323,(R Z6512 u92 92),Z1323,Z1323⟩,⟨Z2189,(R Z7633 u92 92),Z2189,Z2189⟩,Z3373⟩,⟨⟨Z554,(R (R Z5606 u62 62) u126 126),Z554,Z554⟩,⟨(R u93 Z1495 93),(R (R (R Z6791 u16 16) u68 68) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u45 Z2383 45),Z3729⟩,⟨⟨Z927,(R (R (R (R Z5871 u56 56) u62 62) u120 120) u126 126),Z927,Z927⟩,⟨Z1752,(R Z7057 u92 92),Z1752,Z1752⟩,(R u49 Z2590 49),(R (R Z4809 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4858,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z993 20),(R Z5994 u68 68),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1819,(R (R Z7193 u16 16) u80 80),Z1819,Z1819⟩,(R u113 Z2714 113)⟩,⟨⟨Z289,(R (R Z5100 u62 62) u126 126),Z289,Z289⟩,⟨Z1183,(R (R Z6326 u16 16) u80 80),Z1183,Z1183⟩,⟨Z2030,(R (R Z7453 u16 16) u80 80),Z2030,Z2030⟩,(R u124 Z3089 124)⟩,⟨⟨Z471,(R (R Z5452 u62 62) u126 126),Z471,Z471⟩,⟨Z1370,Z6588,Z1370,Z1370⟩,⟨(R u44 Z2247 44),Z7775,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3506⟩,⟨⟨(R u44 Z581 44),(R (R Z5689 u56 56) u120 120),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1554 29),(R Z6827 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2469,Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4914,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1009 20),Z6050,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u44 Z1836 44),(R (R Z7305 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2828⟩,⟨⟨Z321,Z5150,Z321,Z321⟩,⟨Z1204,Z6404,Z1204,Z1204⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z7481 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3242⟩,⟨⟨Z502,(R (R (R (R Z5504 u56 56) u62 62) u120 120) u126 126),Z502,Z502⟩,⟨Z1414,(R (R Z6737 u68 68) u92 92),Z1414,Z1414⟩,(R u109 Z2315 109),Z3614⟩,⟨⟨Z671,(R (R Z5743 u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1592 93),(R Z6862 u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2512 113),Z3884⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4979,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1114,Z6124,Z1114,Z1114⟩,⟨Z1924,(R (R Z7410 u16 16) u80 80),Z1924,Z1924⟩,Z2946⟩,⟨⟨Z356,Z5235,Z356,Z356⟩,⟨(R (R Z1252 u84 84) u120 120),Z6458,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2170,(R Z7521 u92 92),Z2170,Z2170⟩,Z3321⟩,⟨⟨Z531,(R (R Z5557 u62 62) u126 126),Z531,Z531⟩,⟨(R u29 Z1483 29),(R Z6773 u68 68),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2333 45),Z3649⟩,⟨⟨(R Z748 u16 16),(R (R Z5803 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z6944 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,(R u113 Z2554 113),Z4756⟩⟩,⟨⟨⟨Z263,(R (R Z5025 u56 56) u120 120),Z263,Z263⟩,⟨Z1147,Z6212,Z1147,Z1147⟩,⟨Z1968,(R (R Z7433 u16 16) u80 80),Z1968,Z1968⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R (R Z5294 u56 56) u120 120),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1341,(R Z6522 u92 92),Z1341,Z1341⟩,⟨(R u44 Z2199 44),(R Z7641 u92 92),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3393⟩,⟨⟨Z558,Z5619,Z558,Z558⟩,⟨(R u93 Z1499 93),(R Z6796 u68 68),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3739⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R Z5962 u68 68),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1759 u97 97),(R (R Z7074 u16 16) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2604 113),Z4816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4872 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z997 20),(R Z6008 u68 68),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u44 Z1823 44),Z7217,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2734⟩,⟨⟨Z293,(R (R Z5113 u62 62) u126 126),Z293,Z293⟩,⟨Z1192,(R (R Z6340 u16 16) u80 80),Z1192,Z1192⟩,⟨(R u39 Z2035 39),(R (R Z7460 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨Z486,Z5463,Z486,Z486⟩,⟨Z1383,Z6660,Z1383,Z1383⟩,(R u44 Z2255 44),Z3538⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R (R Z5703 u56 56) u62 62) u120 120) u126 126),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1564 29),(R (R Z6833 u68 68) u92 92),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R (R Z2484 u80 80) u108 108),Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4930,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z6066,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,Z7334,Z1850,Z1850⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z332,(R (R Z5163 u62 62) u126 126),Z332,Z332⟩,⟨(R u20 Z1212 20),Z6412,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2083,(R (R Z7486 u16 16) u80 80),Z2083,Z2083⟩,Z3261⟩,⟨⟨Z506,(R (R Z5519 u62 62) u126 126),Z506,Z506⟩,⟨Z1419,(R Z6751 u68 68),Z1419,Z1419⟩,(R u109 Z2319 109),Z3618⟩,⟨⟨(R Z695 u16 16),(R (R Z5752 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,Z6901,Z1606,Z1606⟩,(R u49 Z2523 49),Z4734⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4989 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,Z6132,Z1128,Z1128⟩,⟨Z1940,(R (R Z7414 u16 16) u80 80),Z1940,Z1940⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z363,Z5249,Z363,Z363⟩,⟨(R u93 Z1286 93),Z6478,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,Z7572,Z2180,Z2180⟩,Z3337⟩,⟨⟨Z543,(R (R Z5573 u56 56) u120 120),Z543,Z543⟩,⟨(R u93 Z1487 93),(R (R (R (R Z6782 u16 16) u68 68) u80 80) u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2356 109),Z3675⟩,⟨⟨(R Z771 u80 80),(R (R Z5816 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z6956,Z1712,Z1712⟩,(R u113 Z2558 113),Z4772⟩⟩,⟨⟨⟨Z273,(R (R Z5045 u62 62) u126 126),Z273,Z273⟩,⟨Z1158,Z6272,Z1158,Z1158⟩,⟨Z1973,(R (R (R Z7438 u16 16) u80 80) u92 92),Z1973,Z1973⟩,(R u124 Z3032 124)⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z5312 u62 62) u126 126),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1353,Z6534,Z1353,Z1353⟩,⟨Z2230,Z7654,Z2230,Z2230⟩,Z3452⟩,⟨⟨Z562,(R (R Z5641 u62 62) u126 126),Z562,Z562⟩,⟨(R u29 Z1503 29),(R Z6806 u68 68),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 (R u39 Z2397 39) 45),Z3761⟩,⟨⟨(R u20 Z941 20),(R (R (R Z5970 u16 16) u68 68) u80 80),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1763 u97 97),(R (R Z7080 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2614 113),(R (R Z4824 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4840,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R Z5980 u68 68),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1800,Z7103,Z1800,Z1800⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z282,(R (R Z5069 u56 56) u120 120),Z282,Z282⟩,⟨Z1173,(R (R Z6303 u16 16) u80 80),Z1173,Z1173⟩,⟨(R u39 Z1984 39),(R (R Z7445 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3041⟩,⟨⟨(R u65 Z446 65),Z5437,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,Z6554,Z1358,Z1358⟩,⟨(R Z2238 u108 108),(R Z7701 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3460⟩,⟨⟨Z568,(R (R Z5659 u56 56) u120 120),Z568,Z568⟩,⟨(R u93 Z1528 93),(R Z6812 u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2420 109),Z3769⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4888,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1002 20),(R Z6020 u68 68),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u44 Z1829 44),Z7249,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z298,Z5126,Z298,Z298⟩,⟨Z1197,Z6350,Z1197,Z1197⟩,⟨Z2048,(R (R Z7466 u16 16) u80 80),Z2048,Z2048⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z495,(R (R Z5479 u62 62) u126 126),Z495,Z495⟩,⟨Z1406,(R Z6715 u68 68),Z1406,Z1406⟩,(R (R u44 Z2268 44) u60 60),Z3572⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5721 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1569 29),(R Z6840 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2492 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4962 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1091 u81 81),Z6086,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z7399 u16 16) u80 80),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z348 u103 103),(R (R (R (R Z5188 u56 56) u62 62) u120 120) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1230,Z6432,Z1230,Z1230⟩,⟨(R u109 Z2121 109),Z7498,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z511,(R (R Z5538 u56 56) u120 120),Z511,Z511⟩,⟨(R u20 Z1430 20),(R Z6763 u68 68),(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u109 Z2324 109),Z3635⟩,⟨⟨(R Z720 u80 80),(R (R Z5775 u56 56) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1630 u16 16),(R (R (R Z6935 u16 16) u80 80) u92 92),(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u49 Z2530 49),Z4744⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5000 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1139,Z6156,Z1139,Z1139⟩,⟨Z1954,(R (R Z7422 u16 16) u80 80),Z1954,Z1954⟩,(R u124 Z2988 124)⟩,⟨⟨(R Z375 u16 16),(R (R Z5264 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1307,(R Z6500 u92 92),Z1307,Z1307⟩,⟨(R Z2186 u108 108),(R Z7584 u92 92),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3359⟩,⟨⟨Z548,Z5587,Z548,Z548⟩,⟨(R u93 Z1492 93),(R (R (R Z6788 u16 16) u68 68) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2364 109),Z3684⟩,⟨⟨(R u20 Z894 20),(R (R (R (R Z5858 u56 56) u62 62) u120 120) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1749,(R Z6984 u92 92),Z1749,Z1749⟩,(R u49 Z2586 49),(R (R Z4782 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4850,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z990 20),(R (R Z5988 u68 68) u92 92),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1815 u97 97),(R (R Z7173 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2682 49)⟩,⟨⟨Z286,Z5095,Z286,Z286⟩,⟨Z1180,(R (R Z6316 u16 16) u80 80),Z1180,Z1180⟩,⟨(R u39 Z1999 39),(R (R Z7450 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 Z3079 124)⟩,⟨⟨Z460,Z5443,Z460,Z460⟩,⟨Z1364,Z6580,Z1364,Z1364⟩,⟨(R u44 Z2243 44),Z7736,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3465⟩,⟨⟨(R u44 Z575 44),(R (R Z5676 u56 56) u120 120),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1534 93),(R Z6820 u68 68),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2435,Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4900 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1006 20),Z6030,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u44 Z1833 44),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2787⟩,⟨⟨(R u39 Z309 39),(R (R Z5144 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1201,Z6368,Z1201,Z1201⟩,⟨Z2074,(R (R Z7477 u16 16) u80 80),Z2074,Z2074⟩,Z3234⟩,⟨⟨Z499,Z5493,Z499,Z499⟩,⟨(R Z1410 u92 92),(R (R (R Z6733 u16 16) u68 68) u80 80),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2312 45),Z3594⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5736 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),(R Z6851 u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2507 113),Z3881⟩⟩,⟨⟨⟨Z152,Z4973,Z152,Z152⟩,⟨Z1107,(R (R Z6112 u16 16) u80 80),Z1107,Z1107⟩,⟨(R u109 Z1906 109),(R (R Z7406 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z352 u103 103),Z5224,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z6450 u92 92),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u44 Z2150 44),(R Z7518 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3317⟩,⟨⟨Z518,(R (R Z5547 u56 56) u120 120),Z518,Z518⟩,⟨(R u29 Z1474 29),(R (R Z6768 u68 68) u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2329,Z3642⟩,⟨⟨(R Z745 u16 16),(R (R Z5798 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1647,(R (R Z6940 u16 16) u80 80),Z1647,Z1647⟩,(R u113 Z2551 113),Z4750⟩⟩,⟨⟨⟨Z256,Z5014,Z256,Z256⟩,⟨Z1144,(R Z6192 u92 92),Z1144,Z1144⟩,⟨Z1963,(R (R Z7428 u16 16) u80 80),Z1963,Z1963⟩,(R Z3022 u60 60)⟩,⟨⟨Z382,Z5278,Z382,Z382⟩,⟨Z1327,(R Z6516 u92 92),Z1327,Z1327⟩,⟨(R u44 Z2191 44),(R Z7634 u92 92),(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3375⟩,⟨⟨Z555,Z5607,Z555,Z555⟩,⟨(R u93 Z1496 93),(R (R (R Z6792 u16 16) u68 68) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 (R u39 Z2384 39) 45),Z3730⟩,⟨⟨Z929,(R Z5954 u68 68),Z929,Z929⟩,⟨Z1753,(R (R Z7069 u16 16) u80 80),Z1753,Z1753⟩,(R u49 Z2591 49),(R (R Z4811 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z994 20),(R Z5996 u68 68),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u44 Z1820 44),(R (R Z7194 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u113 Z2719 113)⟩,⟨⟨Z290,Z5101,Z290,Z290⟩,⟨Z1184,(R (R Z6328 u16 16) u80 80),Z1184,Z1184⟩,⟨(R u39 Z2031 39),(R (R Z7455 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z472,Z5453,Z472,Z472⟩,⟨Z1380,Z6606,Z1380,Z1380⟩,⟨(R u44 Z2249 44),Z7817,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3512⟩,⟨⟨(R u44 Z585 44),(R (R Z5691 u62 62) u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1555 29),(R (R Z6829 u68 68) u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2475,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4917 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1011 20),(R Z6058 u92 92),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u44 Z1838 44),(R (R Z7306 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2831⟩,⟨⟨Z328,(R (R Z5153 u56 56) u120 120),Z328,Z328⟩,⟨(R u20 Z1206 20),(R Z6406 u92 92),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7482 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3258⟩,⟨⟨Z503,(R (R Z5505 u56 56) u120 120),Z503,Z503⟩,⟨(R u20 Z1415 20),(R Z6744 u68 68),(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2316 109),Z3615⟩,⟨⟨(R Z692 u16 16),(R (R Z5745 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1593 93),(R Z6872 u68 68),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2515 113),Z3885⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4980,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1122,(R Z6126 u92 92),Z1122,Z1122⟩,⟨Z1931,(R (R Z7411 u16 16) u80 80),Z1931,Z1931⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z357,(R (R Z5243 u56 56) u120 120),Z357,Z357⟩,⟨(R (R Z1253 u84 84) u120 120),Z6460,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2171,(R Z7567 u92 92),Z2171,Z2171⟩,Z3324⟩,⟨⟨Z539,Z5566,Z539,Z539⟩,⟨(R u93 Z1484 93),(R (R (R Z6779 u16 16) u68 68) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2334 45),Z3651⟩,⟨⟨Z750,(R (R Z5807 u56 56) u120 120),Z750,Z750⟩,⟨(R Z1656 u80 80),(R (R Z6945 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2555 113),Z4761⟩⟩,⟨⟨⟨Z267,(R (R Z5027 u62 62) u126 126),Z267,Z267⟩,⟨Z1148,Z6218,Z1148,Z1148⟩,⟨Z1969,(R (R (R Z7434 u16 16) u80 80) u92 92),Z1969,Z1969⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R (R Z5299 u56 56) u120 120),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1343,(R Z6524 u92 92),Z1343,Z1343⟩,⟨Z2204,Z7643,Z2204,Z2204⟩,Z3395⟩,⟨⟨Z559,(R (R Z5621 u56 56) u120 120),Z559,Z559⟩,⟨Z1500,(R Z6797 u68 68),Z1500,Z1500⟩,(R u45 Z2394 45),Z3756⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R Z5964 u68 68),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1760 u97 97),(R (R Z7076 u16 16) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2605 113),Z4817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4874 u62 62) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z998 20),(R Z6012 u68 68),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1824,Z7221,Z1824,Z1824⟩,(R Z2757 u56 56)⟩,⟨⟨Z294,Z5117,Z294,Z294⟩,⟨Z1193,(R (R Z6342 u16 16) u80 80),Z1193,Z1193⟩,⟨(R u39 Z2037 39),(R (R Z7462 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z488,(R (R Z5469 u56 56) u120 120),Z488,Z488⟩,⟨Z1386,Z6664,Z1386,Z1386⟩,(R u44 Z2257 44),Z3540⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z5704 u56 56) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u29 Z1565 29),(R (R Z6835 u68 68) u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R Z2485 u80 80),Z3855⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4931,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z6070,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1856,Z7341,Z1856,Z1856⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨Z334,(R (R Z5174 u56 56) u120 120),Z334,Z334⟩,⟨(R u20 Z1213 20),Z6414,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z2084 45),(R (R Z7488 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3263⟩,⟨⟨Z507,Z5525,Z507,Z507⟩,⟨(R u20 Z1421 20),(R Z6752 u68 68),(R u20 Z1421 20),(R u20 Z1421 20)⟩,(R u109 Z2320 109),Z3619⟩,⟨⟨Z696,Z5754,Z696,Z696⟩,⟨Z1624,Z6909,Z1624,Z1624⟩,(R u49 Z2524 49),Z4737⟩⟩,⟨⟨⟨Z218,Z4991,Z218,Z218⟩,⟨Z1132,Z6134,Z1132,Z1132⟩,⟨Z1943,(R (R Z7415 u16 16) u80 80),Z1943,Z1943⟩,(R u124 Z2975 124)⟩,⟨⟨Z365,Z5251,Z365,Z365⟩,⟨(R u93 Z1287 93),Z6480,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,Z7576,Z2182,Z2182⟩,Z3339⟩,⟨⟨Z544,(R (R Z5575 u62 62) u126 126),Z544,Z544⟩,⟨(R u93 Z1488 93),(R (R (R Z6783 u16 16) u68 68) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2357 109),Z3679⟩,⟨⟨(R Z772 u80 80),(R (R Z5841 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1723,Z6957,Z1723,Z1723⟩,Z2574,Z4773⟩⟩,⟨⟨⟨Z275,(R (R Z5047 u56 56) u120 120),Z275,Z275⟩,⟨Z1169,(R (R Z6296 u16 16) u80 80),Z1169,Z1169⟩,⟨Z1974,(R (R (R Z7440 u16 16) u80 80) u92 92),Z1974,Z1974⟩,(R u124 Z3033 124)⟩,⟨⟨(R u1 Z408 1),Z5420,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1354 u92 92),Z6540,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2232,Z7658,Z2232,Z2232⟩,Z3454⟩,⟨⟨Z563,(R (R (R (R Z5648 u56 56) u62 62) u120 120) u126 126),Z563,Z563⟩,⟨(R u29 Z1505 29),(R (R Z6807 u68 68) u92 92),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2398 45),Z3762⟩,⟨⟨(R Z962 u17 17),(R (R (R Z5972 u16 16) u68 68) u80 80),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1765,(R (R Z7081 u16 16) u80 80),Z1765,Z1765⟩,(R u113 Z2615 113),Z4831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R Z5982 u68 68),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7120 u92 92),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u124 Z2662 124)⟩,⟨⟨Z283,(R (R Z5071 u62 62) u126 126),Z283,Z283⟩,⟨Z1175,(R (R Z6304 u16 16) u80 80),Z1175,Z1175⟩,⟨(R u39 Z1987 39),(R (R Z7447 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3042⟩,⟨⟨(R u65 Z447 65),(R (R Z5439 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1359 u92 92),Z6556,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2239 u108 108),(R Z7702 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3462⟩,⟨⟨(R u44 Z569 44),(R (R Z5661 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1529 93),(R Z6815 u68 68),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u109 Z2421 109),Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4890 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1003 20),(R Z6022 u68 68),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1830,Z7267,Z1830,Z1830⟩,(R Z2783 u120 120)⟩,⟨⟨Z299,Z5127,Z299,Z299⟩,⟨Z1198,Z6354,Z1198,Z1198⟩,⟨Z2067,(R (R Z7467 u16 16) u80 80),Z2067,Z2067⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z496,Z5480,Z496,Z496⟩,⟨(R Z1407 u92 92),(R (R (R Z6716 u16 16) u68 68) u80 80),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u45 Z2297 45),Z3575⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5723 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1580 93),(R Z6842 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2496 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4964 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z6094,Z1095,Z1095⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R (R Z7400 u16 16) u80 80) u92 92),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z349 u103 103),(R (R Z5189 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1235,Z6434,Z1235,Z1235⟩,⟨(R u109 Z2122 109),(R Z7501 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3300⟩,⟨⟨Z512,(R (R Z5540 u62 62) u126 126),Z512,Z512⟩,⟨(R u29 Z1468 29),(R (R (R Z6764 u16 16) u68 68) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2325 109),Z3637⟩,⟨⟨(R Z721 u80 80),(R (R Z5777 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1631 u16 16),(R (R Z6936 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R u49 Z2532 49),Z4745⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5001,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,Z6162,Z1140,Z1140⟩,⟨Z1956,(R (R (R Z7423 u16 16) u80 80) u92 92),Z1956,Z1956⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z377 u16 16),Z5267,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1316,(R Z6502 u92 92),Z1316,Z1316⟩,⟨Z2187,(R Z7585 u92 92),Z2187,Z2187⟩,Z3363⟩,⟨⟨Z550,(R (R Z5596 u62 62) u126 126),Z550,Z550⟩,⟨(R u93 Z1493 93),(R (R (R Z6789 u16 16) u68 68) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2381 u126 126),Z3688⟩,⟨⟨(R Z908 u17 17),(R (R Z5859 u56 56) u120 120),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1750,(R Z6987 u92 92),Z1750,Z1750⟩,(R u49 Z2587 49),Z4799⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4855 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z991 20),(R Z5990 u68 68),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R (R Z7191 u16 16) u80 80) u92 92),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2708 113)⟩,⟨⟨Z287,Z5096,Z287,Z287⟩,⟨Z1181,(R (R Z6318 u16 16) u80 80),Z1181,Z1181⟩,⟨(R u39 Z2001 39),(R (R Z7451 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3080 124)⟩,⟨⟨Z466,Z5445,Z466,Z466⟩,⟨Z1368,Z6584,Z1368,Z1368⟩,⟨(R u44 Z2244 44),Z7737,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3467⟩,⟨⟨Z579,(R (R Z5678 u62 62) u126 126),Z579,Z579⟩,⟨(R Z1552 u126 126),(R Z6821 u68 68),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u44 Z2452 44),Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4903 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1007 20),Z6034,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1834,(R (R Z7298 u16 16) u80 80),Z1834,Z1834⟩,(R u39 Z2807 39)⟩,⟨⟨(R u39 Z310 39),(R (R Z5146 u62 62) u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u20 Z1202 20),Z6378,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z7478 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3235⟩,⟨⟨Z500,(R (R Z5495 u56 56) u120 120),Z500,Z500⟩,⟨(R Z1411 u92 92),(R Z6734 u68 68),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2313 109),Z3596⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5739 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R Z6855 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2508 113),Z3882⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4975 u56 56) u120 120),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1108,Z6114,Z1108,Z1108⟩,⟨(R u109 Z1917 109),(R (R Z7407 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2939 113)⟩,⟨⟨Z353,(R (R Z5231 u56 56) u120 120),Z353,Z353⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z6452 u92 92),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u44 Z2151 44),(R Z7519 u92 92),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3319⟩,⟨⟨Z519,Z5553,Z519,Z519⟩,⟨(R u29 Z1476 29),(R Z6770 u68 68),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u45 Z2330 45),Z3644⟩,⟨⟨(R Z746 u16 16),(R (R Z5800 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z6941 u16 16) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u113 Z2552 113),Z4751⟩⟩,⟨⟨⟨Z261,(R (R Z5017 u56 56) u120 120),Z261,Z261⟩,⟨Z1145,Z6198,Z1145,Z1145⟩,⟨Z1966,(R (R Z7429 u16 16) u80 80),Z1966,Z1966⟩,(R Z3023 u60 60)⟩,⟨⟨Z389,(R (R Z5281 u56 56) u120 120),Z389,Z389⟩,⟨Z1330,(R Z6518 u92 92),Z1330,Z1330⟩,⟨(R u44 Z2197 44),(R Z7635 u92 92),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3384⟩,⟨⟨Z556,Z5610,Z556,Z556⟩,⟨(R u93 Z1497 93),(R Z6793 u68 68),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2385 45),Z3733⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R Z5956 u68 68),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1755,(R (R Z7070 u16 16) u80 80),Z1755,Z1755⟩,(R u113 Z2602 113),Z4812⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4864 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z995 20),(R Z5998 u68 68),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1821,(R (R Z7199 u16 16) u80 80),Z1821,Z1821⟩,(R u113 Z2720 113)⟩,⟨⟨Z291,Z5109,Z291,Z291⟩,⟨Z1186,(R (R Z6330 u16 16) u80 80),Z1186,Z1186⟩,⟨(R u39 Z2032 39),(R (R Z7457 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z475,(R (R Z5460 u56 56) u120 120),Z475,Z475⟩,⟨Z1381,Z6656,Z1381,Z1381⟩,(R u44 Z2251 44),Z3521⟩,⟨⟨(R Z586 u16 16),(R (R Z5694 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z6830 u68 68) u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2482 u108 108),Z3843⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4919 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),(R Z6060 u92 92),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,(R Z7309 u92 92),Z1845,Z1845⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z329,Z5158,Z329,Z329⟩,⟨(R u20 Z1207 20),(R Z6408 u92 92),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7484 u16 16) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3259⟩,⟨⟨Z504,(R (R Z5508 u62 62) u126 126),Z504,Z504⟩,⟨Z1416,(R (R (R Z6749 u16 16) u68 68) u80 80),Z1416,Z1416⟩,(R u109 Z2317 109),Z3616⟩,⟨⟨(R Z693 u16 16),(R (R (R (R Z5748 u56 56) u62 62) u120 120) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z6886 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3886⟩⟩,⟨⟨⟨Z163,Z4981,Z163,Z163⟩,⟨Z1124,(R Z6128 u92 92),Z1124,Z1124⟩,⟨Z1936,(R (R (R Z7412 u16 16) u80 80) u92 92),Z1936,Z1936⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z359,(R (R Z5245 u62 62) u126 126),Z359,Z359⟩,⟨(R u29 Z1255 29),Z6472,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2172,Z7568,Z2172,Z2172⟩,Z3326⟩,⟨⟨Z541,(R (R Z5568 u56 56) u120 120),Z541,Z541⟩,⟨(R u93 Z1485 93),(R (R (R Z6780 u16 16) u68 68) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2336 45),Z3671⟩,⟨⟨Z767,(R (R (R (R Z5812 u56 56) u62 62) u120 120) u126 126),Z767,Z767⟩,⟨(R (R Z1657 u80 80) u92 92),Z6949,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u113 Z2556 113),(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨Z269,(R (R Z5038 u56 56) u120 120),Z269,Z269⟩,⟨Z1154,(R Z6250 u92 92),Z1154,Z1154⟩,⟨Z1971,(R (R (R Z7435 u16 16) u80 80) u92 92),Z1971,Z1971⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z402 u68 68),(R (R (R (R Z5308 u56 56) u62 62) u120 120) u126 126),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1350,(R Z6528 u92 92),Z1350,Z1350⟩,⟨Z2205,Z7646,Z2205,Z2205⟩,Z3434⟩,⟨⟨Z560,(R (R Z5623 u62 62) u126 126),Z560,Z560⟩,⟨(R u29 Z1501 29),(R Z6800 u68 68),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2395 45),Z3758⟩,⟨⟨(R Z934 u81 81),(R Z5966 u68 68),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1761 u97 97),(R (R Z7077 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2612 113),Z4819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z999 20),(R Z6014 u68 68),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u44 Z1826 44),(R Z7227 u92 92),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2770⟩,⟨⟨Z295,Z5121,Z295,Z295⟩,⟨Z1194,(R (R Z6344 u16 16) u80 80),Z1194,Z1194⟩,⟨(R u39 Z2039 39),(R (R Z7463 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨Z489,Z5472,Z489,Z489⟩,⟨Z1400,Z6668,Z1400,Z1400⟩,(R u44 Z2260 44),Z3542⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R (R Z5707 u62 62) u126 126),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨(R u29 Z1566 29),(R (R Z6836 u68 68) u92 92),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2486 u80 80) u108 108),Z3856⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4933 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z6078,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1865 u108 108),(R Z7344 u92 92),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨Z340,(R (R Z5176 u62 62) u126 126),Z340,Z340⟩,⟨Z1215,Z6416,Z1215,Z1215⟩,⟨(R u109 Z2110 109),(R Z7490 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3264⟩,⟨⟨Z508,(R (R Z5528 u56 56) u120 120),Z508,Z508⟩,⟨(R u20 Z1424 20),(R (R Z6753 u68 68) u92 92),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u109 Z2321 109),Z3620⟩,⟨⟨Z714,(R (R Z5757 u56 56) u120 120),Z714,Z714⟩,⟨(R Z1627 u16 16),(R Z6921 u92 92),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2525 49),Z4738⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4992,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1133,Z6146,Z1133,Z1133⟩,⟨Z1946,(R (R Z7417 u16 16) u80 80),Z1946,Z1946⟩,(R u124 Z2976 124)⟩,⟨⟨Z366,(R (R Z5254 u56 56) u120 120),Z366,Z366⟩,⟨(R u93 Z1292 93),(R Z6494 u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),(R Z7578 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3341⟩,⟨⟨Z545,(R (R Z5577 u56 56) u120 120),Z545,Z545⟩,⟨(R u93 Z1489 93),(R (R (R Z6784 u16 16) u68 68) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2359 109),Z3680⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z5848 u56 56) u62 62) u120 120) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1734 u33 33),(R Z6971 u92 92),(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2575,Z4774⟩⟩,⟨⟨⟨Z276,(R (R (R (R Z5052 u56 56) u62 62) u120 120) u126 126),Z276,Z276⟩,⟨Z1170,(R (R Z6300 u16 16) u80 80),Z1170,Z1170⟩,⟨Z1975,(R (R (R Z7442 u16 16) u80 80) u92 92),Z1975,Z1975⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5427 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1355 u92 92),Z6546,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2235,(R Z7689 u92 92),Z2235,Z2235⟩,Z3455⟩,⟨⟨Z564,(R (R Z5649 u56 56) u120 120),Z564,Z564⟩,⟨(R u29 Z1506 29),(R Z6808 u68 68),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2409 109),Z3763⟩,⟨⟨Z979,(R Z5974 u68 68),Z979,Z979⟩,⟨(R u39 Z1770 39),(R Z7084 u92 92),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u113 Z2616 113),(R (R Z4834 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26415 ok26415)
