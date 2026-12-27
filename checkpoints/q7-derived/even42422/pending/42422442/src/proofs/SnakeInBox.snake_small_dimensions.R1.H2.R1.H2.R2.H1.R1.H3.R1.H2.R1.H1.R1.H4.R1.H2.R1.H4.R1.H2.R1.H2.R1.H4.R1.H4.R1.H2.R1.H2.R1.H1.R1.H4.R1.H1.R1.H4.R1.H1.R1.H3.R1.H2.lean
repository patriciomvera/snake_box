import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s23771 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138548129792016) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 123158993305676) (lf 61026184060967) (lf 61026184060967)) (node (lf 123159329734856) (lf 8781478916191355863048) (lf 123159329734856) (lf 123159329734856)) (lf 2072827)) (node (node (lf 1187857) (lf 94568603549726) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 882790748511567884) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241820749) (lf 8707538824106122330132) (lf 6241820749) (lf 6241820749)) (lf 3195149)) (node (node (lf 3825377289) (lf 1008918477992099916) (lf 3825377289) (lf 3825377289)) (node (lf 4094009373) (lf 936838892849070116) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 9076861023945032040484) (lf 15906676933) (lf 15906676933)) (lf 3162439)) (node (node (lf 100067236446375) (lf 117659421818926) (lf 100067236446375) (lf 100067236446375)) (node (lf 5436416069) (lf 1130531063778312272) (lf 5436416069) (lf 5436416069)) (node (lf 140203773452463) (lf 9445795942803289505896) (lf 140203773452463) (lf 140203773452463)) (lf 3506559))) (node (node (node (lf 73735) (lf 918826693429919772) (lf 73735) (lf 73735)) (node (lf 8781505959783715618958) (lf 90170356359204) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443416787) (lf 8781695088973470040072) (lf 16443416787) (lf 16443416787)) (lf 9335178535360133824700)) (node (node (lf 5436219409) (lf 112160789856286) (lf 5436219409) (lf 5436219409)) (node (lf 135801968320663) (lf 792718756098211854) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 8781532965983954173972) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 990895282651873420) (lf 7822230229749414133804) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 1062940781927301158) (lf 4362592303) (lf 4362592303)) (node (lf 16040927463) (lf 8707746005082144538672) (lf 16040927463) (lf 16040927463)) (lf 3359063)) (node (node (lf 128104984289445) (lf 7896161325630509187124) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035209) (lf 1153059508886437992) (lf 128107132035209) (lf 128107132035209)) (lf 2007157) (lf 6420169578360718196752))) (node (node (node (lf 15944059559947) (lf 7896017197248293535772) (lf 15944059559947) (lf 15944059559947)) (node (lf 106114751766697) (lf 747682759421771784) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101255893) (lf 7674638245168773726220) (lf 15101255893) (lf 15101255893)) (lf 70927023841345)) (node (node (lf 1543675923) (lf 810743601713020974) (lf 1543675923) (lf 1543675923)) (node (lf 12953526455) (lf 1130494775867523092) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695248) (lf 8707691947592964833302) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3506479)) (node (node (lf 6509813777) (lf 112161729380396) (lf 6509813777) (lf 6509813777)) (node (lf 12819226783) (lf 1098975076504469552) (lf 12819226783) (lf 12819226783)) (node (lf 128108608430249) (lf 8781587028970692018232) (lf 128108608430249) (lf 128108608430249)) (lf 3260771)) (node (node (lf 11745468587) (lf 123157516910646) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 6789032397843495747592) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13798732086116386390070) (lf 11275468816))) (node (node (node (lf 13758603405) (lf 112160655638556) (lf 13758603405) (lf 13758603405)) (node (lf 64324987412517) (lf 1098963530357309448) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827037) (lf 8560027918612425900046) (lf 1827037) (lf 1827037)) (lf 3187075)) (node (node (lf 5838921751) (lf 12215189558) (lf 5838921751) (lf 5838921751)) (node (lf 1564851) (lf 1130538756333289492) (lf 1564851) (lf 1564851)) (node (lf 133056612319460) (lf 9445804904922567524374) (lf 133056612319460) (lf 133056612319460)) (lf 3211577)) (node (node (lf 1315106070263537698) (lf 100067235512366) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1613893) (lf 1130538758749208632) (lf 1613893) (lf 1613893)) (node (lf 139104127639757) (lf 9445669822222513602628) (lf 139104127639757) (lf 139104127639757)) (lf 3252619)) (node (node (lf 130304007577771) (lf 9371909865326282195008) (lf 130304007577771) (lf 130304007577771)) (node (lf 663567) (lf 8559964864919107715080) (lf 663567) (lf 663567)) (lf 2023609) (lf 8264961079325340647440)))) (node (node (node (node (lf 1351817) (lf 6420178592157042720796) (lf 1351817) (lf 1351817)) (node (lf 91277957943850287122169894) (lf 117661971955796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1008921229187940496) (lf 8707745983091911983112) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2072701)) (node (node (lf 26939175854089) (lf 98966650126366) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424767508519) (lf 1130531059214909452) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369885) (lf 9445471637450629873684) (lf 8389369885) (lf 8389369885)) (lf 3522841)) (node (node (lf 237595) (lf 14228455508) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 1130533259848810532) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 8707745999584586399782) (lf 15369543845) (lf 15369543845)) (lf 3391821)) (node (node (lf 97318121824421) (lf 138550143057966) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436416009) (lf 1098992668690514000) (lf 5436416009) (lf 5436416009)) (lf 139654017663150) (lf 1376291))) (node (node (node (lf 188423) (lf 6420241642551826022428) (lf 188423) (lf 188423)) (node (lf 35737416622097) (lf 130852286586990) (lf 35737416622097) (lf 35737416622097)) (node (lf 16443416773) (lf 9076861008551869251592) (lf 16443416773) (lf 16443416773)) (lf 115457138711704186634747966)) (node (node (lf 97316511015049) (lf 123155906297886) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076626847213796245654) (lf 1130511268139532302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376054815) (lf 9002947938064399990804) (lf 6376054815) (lf 6376054815)) (lf 3211559)) (node (node (lf 105014031999119) (lf 8264961094718503436332) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 1130538757541249062) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 8707908134668730171440) (lf 16040911015) (lf 16040911015)) (lf 3359067)) (node (node (lf 101716705222793) (lf 123157382692916) (lf 101716705222793) (lf 101716705222793)) (node (lf 15772262603) (lf 1099008061853302892) (lf 15772262603) (lf 15772262603)) (lf 13724904574675183108148) (lf 8264843985735028801552))) (node (node (node (lf 42333143965709) (lf 7822239228152575868956) (lf 42333143965709) (lf 42333143965709)) (node (lf 7084346957107568115856) (lf 828747552714588168) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101239497) (lf 8707745985290935238668) (lf 15101239497) (lf 15101239497)) (lf 17249067261)) (node (node (lf 46731190509587) (lf 11678318638) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416622761) (lf 882790749048438804) (lf 12416622761) (lf 12416622761)) (node (lf 17248821469) (lf 8707745990788493377558) (lf 17248821469) (lf 17248821469)) (lf 3309873)) (node (node (lf 794653) (lf 123156845821996) (lf 794653) (lf 794653)) (node (lf 4362543153) (lf 882806692436803640) (lf 4362543153) (lf 4362543153)) (node (lf 7449976939) (lf 9445777902016500924472) (lf 7449976939) (lf 7449976939)) (lf 3228009)) (node (node (lf 1417261) (lf 9371846814931498893376) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 5534689829625983565832) (lf 130306155323589) (lf 130306155323589)) (lf 17114783975) (lf 7084324422609508073488))) (node (node (node (lf 1171471) (lf 117658213859356) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 1153006725885853704) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 7231916388498450808846) (lf 1827027) (lf 1827027)) (lf 3318163)) (node (node (lf 12215107735) (lf 954868685393788992) (lf 12215107735) (lf 12215107735)) (node (lf 1466539) (lf 1130511268676403222) (lf 1466539) (lf 1466539)) (node (lf 7047258181) (lf 7674674287159932289060) (lf 7047258181) (lf 7047258181)) (lf 3473723)) (node (node (lf 12148088997) (lf 8265006131814288850990) (lf 12148088997) (lf 12148088997)) (node (lf 1459221260487163973) (lf 1130517868833275972) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 1135037413930598604) (lf 8781713136357328388164) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3375485)) (node (node (lf 130304812916909) (lf 138551351017536) (lf 130304812916909) (lf 130304812916909)) (node (lf 12322920488879407054862) (lf 8781388844198808289288) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 16443580601) (lf 7822284257551779889168)))) (node (node (node (node (lf 1613965) (lf 8264852999531353325596) (lf 1613965) (lf 1613965)) (node (lf 131403519221927) (lf 123159664394326) (lf 131403519221927) (lf 131403519221927)) (node (lf 46734814781461) (lf 9445615746041636225032) (lf 46734814781461) (lf 46734814781461)) (lf 114852675792889672658288700)) (node (node (lf 26939175837705) (lf 7527136360068471586846) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957911) (lf 1130534357749841932) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 7231952420594004721684) (lf 15101304989) (lf 15101304989)) (lf 3522845)) (node (node (lf 1286173) (lf 1144037461929738336) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 1153059504323035172) (lf 12685058205) (lf 12685058205)) (node (lf 860263) (lf 9445804913718660546598) (lf 860263) (lf 860263)) (lf 3359055)) (node (node (lf 101716705222823) (lf 7822284277342989189172) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259970569) (lf 1062977065811017832) (lf 57729259970569) (lf 57729259970569)) (lf 7986913395) (lf 918844280247222307))) (node (node (node (lf 1188989885118226438) (lf 7527046286976412385308) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1369129474381430800) (lf 698136016694919176) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7986667603) (lf 6051171644292049518604) (lf 7986667603) (lf 7986667603)) (lf 141304358953199)) (node (node (lf 114908697043081) (lf 810742502201393196) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655861) (lf 1062927584632987662) (lf 3825655861) (lf 3825655861)) (node (lf 15101321431) (lf 9003074038853966594068) (lf 15101321431) (lf 15101321431)) (lf 3326247)) (node (node (lf 999903581552459918) (lf 8265006130714777223212) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341855) (lf 882802294390292528) (lf 8523341855) (lf 8523341855)) (node (lf 1621353597059760200) (lf 9445840948013237714992) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3318163)) (node (node (lf 6789194545579406164104) (lf 105565330604086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928820162629) (lf 1153051255569743899) (lf 59928820162629) (lf 59928820162629)) (lf 16980549845) (lf 6641539514444890226704))) (node (node (node (lf 9887797121270329483274) (lf 7822284264148849655836) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1466419) (lf 936833943771676680) (lf 1466419) (lf 1466419)) (node (lf 123159665344712) (lf 9076861010750892507148) (lf 123159665344712) (lf 123159665344712)) (lf 17249067201)) (node (node (lf 46732801187861) (lf 954862088324022324) (lf 46732801187861) (lf 46732801187861)) (node (lf 516147) (lf 1044920335634071572) (lf 516147) (lf 516147)) (node (lf 827427) (lf 8781587010278994346006) (lf 827427) (lf 827427)) (lf 3473717)) (node (node (lf 794641) (lf 7379508373079091216430) (lf 794641) (lf 794641)) (node (lf 96718788228421268288241712) (lf 1044936279022436408) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906726059) (lf 9445795916415010439224) (lf 15906726059) (lf 15906726059)) (lf 3244397)) (node (node (lf 59926672416781) (lf 112163071557696) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132676) (lf 7231790284410349322248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140204310421687) (lf 9371720687753653223440))) (node (node (node (lf 3154370575) (lf 139648446742556) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025317) (lf 1130484879725854732) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 9445669792535699652622) (lf 2056403) (lf 2056403)) (lf 3514795)) (node (node (lf 188437) (lf 1144019869743693888) (lf 188437) (lf 188437)) (node (lf 2056363) (lf 1062934734277804054) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 8560172045895129923620) (lf 7852564549) (lf 7852564549)) (lf 3375425)) (node (node (lf 1368103) (lf 109962840309806) (lf 1368103) (lf 1368103)) (node (lf 15369576645) (lf 1130533261996294212) (lf 15369576645) (lf 15369576645)) (node (lf 9298226494919463764140) (lf 8707908152260916215888) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473789)) (node (node (lf 6936768500368374268044) (lf 116561655005256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436448785) (lf 8560081958509419560968) (lf 5436448785) (lf 5436448785)) (lf 2105529) (lf 109960827043856)))) (node (node (node (node (lf 882795696851353736) (lf 774711505353801756) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 7010555477762724118670) (lf 139653010145376) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308438262509879364) (lf 9002947931467330224136) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9445872513900345131228)) (node (node (lf 44533509398541) (lf 105563719991326) (lf 44533509398541) (lf 44533509398541)) (node (lf 135802102669479) (lf 1153059502712422412) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832738461) (lf 8781478922788425629716) (lf 14832738461) (lf 14832738461)) (lf 3490079)) (node (node (lf 121508719730837) (lf 6641611587432091074604) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091037) (lf 1130511269750145062) (lf 16980091037) (lf 16980091037)) (node (lf 7449927719) (lf 8707691961886615994416) (lf 7449927719) (lf 7449927719)) (lf 3424597)) (node (node (lf 128105521160359) (lf 109963242962996) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638012101) (lf 1099005862830047336) (lf 15638012101) (lf 15638012101)) (lf 16577880275) (lf 17046683683))) (node (node (node (lf 110512261177481) (lf 7527055294175667142684) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524526737) (lf 698140414741495816) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430134423) (lf 7674512144379207122956) (lf 14430134423) (lf 14430134423)) (lf 9445881521099197104318)) (node (node (lf 936828446616682632) (lf 954857690277511212) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106115288719541) (lf 1153059502846640142) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038111) (lf 7231916392896497319958) (lf 14967038111) (lf 14967038111)) (lf 3506477)) (node (node (lf 6509813789) (lf 7822320301741961707564) (lf 6509813789) (lf 6509813789)) (node (lf 17114341567) (lf 1130531061630828592) (lf 17114341567) (lf 17114341567)) (node (lf 197919140266056) (lf 8781532985775163473976) (lf 197919140266056) (lf 197919140266056)) (lf 3490145)) (node (node (lf 8560118009301034123400) (lf 112162400469046) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114947140) (lf 1130538762775740532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023543) (lf 810740301567524880))) (node (node (node (lf 95118293082253) (lf 7527172387765978988572) (lf 95118293082253) (lf 95118293082253)) (node (lf 133053122248883) (lf 1062934733338279944) (lf 133053122248883) (lf 133053122248883)) (node (lf 778267) (lf 6493992582353198022670) (lf 778267) (lf 778267)) (lf 141304224555201)) (node (node (lf 116560313417877) (lf 1144013272673927220) (lf 116560313417877) (lf 116560313417877)) (node (lf 1548467) (lf 1071941933398343700) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 8707908120375079010326) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 319523) (lf 98967723868206) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 1071957876786708536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 8707800059272789360708) (lf 1941613) (lf 1941613)) (lf 3178869)) (node (node (lf 90673421184014633310388236) (lf 116561118134336) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854107422429315212) (lf 8781316786604770230280) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17249001705) (lf 95667175669776))) (node (node (node (lf 10604380303) (lf 11275583518) (lf 10604380303) (lf 10604380303)) (node (lf 9002857885867424759972) (lf 792718755963994124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224371956932425629850) (lf 9445804900524521013262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227913)) (node (node (lf 466967) (lf 1008916278968844360) (lf 466967) (lf 466967)) (node (lf 8389140541) (lf 1130500274499485732) (lf 8389140541) (lf 8389140541)) (node (lf 16443580645) (lf 9002947946860493013028) (lf 16443580645) (lf 16443580645)) (lf 3195205)) (node (node (lf 100617059377319) (lf 9298077843139431333934) (lf 100617059377319) (lf 100617059377319)) (node (lf 843849) (lf 1130537660042870852) (lf 843849) (lf 843849)) (node (lf 7449960495) (lf 9076861048134287851600) (lf 7449960495) (lf 7449960495)) (lf 3383707)) (node (node (lf 8707709974640019669132) (lf 139651399532616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388905489) (lf 7231952413996934955016) (lf 44535388905489) (lf 44535388905489)) (lf 1024123) (lf 8265096187314162008080))))) (node (node (node (node (node (lf 1161947396767301638) (lf 139647641436176) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 61026184060943) (lf 9298167931624653324364) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912656949392) (lf 9445561702846107680776) (lf 114912656949392) (lf 114912656949392)) (lf 2089211)) (node (node (lf 9346855575561) (lf 7527055295275178770462) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 936833944040112140) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 6789140490831622602772) (lf 8389369941) (lf 8389369941)) (lf 3244301)) (node (node (lf 466953) (lf 13691584588) (lf 466953) (lf 466953)) (node (lf 8389107757) (lf 1044925283906158628) (lf 8389107757) (lf 8389107757)) (node (lf 15906676901) (lf 9445525690541763067942) (lf 15906676901) (lf 15906676901)) (lf 3211591)) (node (node (lf 126455515512999) (lf 9371909855430677545006) (lf 126455515512999) (lf 126455515512999)) (node (lf 7047028805) (lf 1062963871671484496) (lf 7047028805) (lf 7047028805)) (node (lf 139654017663206) (lf 9076870070726705397868) (lf 139654017663206) (lf 139654017663206)) (lf 3539327))) (node (node (node (lf 1543626759) (lf 954855490448949276) (lf 1543626759) (lf 1543626759)) (node (lf 1450033) (lf 96767426125872) (lf 1450033) (lf 1450033)) (node (lf 14295916693) (lf 9445777875628221857800) (lf 14295916693) (lf 14295916693)) (lf 2089087)) (node (node (lf 79724190736521) (lf 9371864810638310735902) (lf 79724190736521) (lf 79724190736521)) (node (lf 7010591510958326464662) (lf 828747553117241358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523620447) (lf 9076680871163843870740) (lf 8523620447) (lf 8523620447)) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 8264952087519248678956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 1071947981182058534) (lf 4362592287) (lf 4362592287)) (node (lf 16577798375) (lf 8781532981377116962864) (lf 16577798375) (lf 16577798375)) (lf 3408215)) (node (node (lf 101716168319113) (lf 116560312827956) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012041) (lf 1071986461069115419) (lf 15638012041) (lf 15638012041)) (lf 68727329415253) (lf 6641530507245635469328))) (node (node (node (lf 24740957888523) (lf 98966515908636) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318390276241) (lf 1130494775062216712) (lf 97318390276241) (lf 97318390276241)) (node (lf 1761493) (lf 7674674273965792755724) (lf 1761493) (lf 1761493)) (lf 70927023611969)) (node (node (lf 1220629) (lf 819750800967778350) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 792718756500865044) (lf 12416639145) (lf 12416639145)) (node (lf 15101321425) (lf 8781478923887937257494) (lf 15101321425) (lf 15101321425)) (lf 3178801)) (node (node (lf 6510092319) (lf 9298077842039919706156) (lf 6510092319) (lf 6510092319)) (node (lf 17114325167) (lf 1130537658700693552) (lf 17114325167) (lf 17114325167)) (node (lf 15638241449) (lf 9002947957855609290808) (lf 15638241449) (lf 15638241449)) (lf 3342691)) (node (node (lf 15772000427) (lf 138550679928886) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 7674476113383164837896) (lf 114912724082885) (lf 114912724082885)) (lf 13798700558169410289718) (lf 1134999474738790416))) (node (node (node (lf 13758734477) (lf 9371864809538799108124) (lf 13758734477) (lf 13758734477)) (node (lf 31339638464533) (lf 1130537656016338952) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 8781388847497343172622) (lf 1810635) (lf 1810635)) (lf 3195139)) (node (node (lf 47830836371463) (lf 1135007172930797622) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564843) (lf 1153059503249293332) (lf 1564843) (lf 1564843)) (node (lf 1876069) (lf 7674593222366639472676) (lf 1876069) (lf 1876069)) (lf 3277113)) (node (node (lf 10773348927599370608674) (lf 7379562416274619760686) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734412161093) (lf 1153022670079524920) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104127639725) (lf 8707908145663846449220) (lf 139104127639725) (lf 139104127639725)) (lf 3449251)) (node (node (lf 130303739125925) (lf 123158187999296) (lf 130303739125925) (lf 130303739125925)) (node (lf 909387) (lf 8707538817509052563464) (lf 909387) (lf 909387)) (lf 17248985321) (lf 100065222246416)))) (node (node (node (node (lf 1613961) (lf 6641539521041959993372) (lf 1613961) (lf 1613961)) (node (lf 91277957943850287122169870) (lf 123159530176596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 8781532959386884407304) (lf 5839167571) (lf 5839167571)) (lf 70926889558125)) (node (node (lf 3288473615) (lf 100066161770526) (lf 3288473615) (lf 3288473615)) (node (lf 65424633258023) (lf 1062934733606715404) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101305045) (lf 9445480644649884631060) (lf 15101305045) (lf 15101305045)) (lf 3391773)) (node (node (lf 253979) (lf 14362673238) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 1071946881670430756) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 8781587019075087368230) (lf 1892455) (lf 1892455)) (lf 3457357)) (node (node (lf 101716168335525) (lf 139649654702126) (lf 101716168335525) (lf 101716168335525)) (node (lf 7047028745) (lf 1130537660848177232) (lf 7047028745) (lf 7047028745)) (lf 139654017630382) (lf 11543085091))) (node (node (node (lf 319495) (lf 6641602571436743295004) (lf 319495) (lf 319495)) (node (lf 35737416605713) (lf 138005084799003) (lf 35737416605713) (lf 35737416605713)) (node (lf 16443416725) (lf 9445795890026731372552) (lf 16443416725) (lf 16443416725)) (lf 115457138711704186634616894)) (node (node (lf 114908697059465) (lf 138549069316126) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651826838) (lf 936833944174329870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1040479) (lf 9076734914359372414996) (lf 1040479) (lf 1040479)) (lf 3227943)) (node (node (lf 855771350710796430) (lf 100067101294636) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341879) (lf 1153059504457252902) (lf 8523341879) (lf 8523341879)) (node (lf 16577781927) (lf 9076861030542101807152) (lf 16577781927) (lf 16577781927)) (lf 3440987)) (node (node (lf 128105521225897) (lf 138550545711156) (lf 128105521225897) (lf 128105521225897)) (node (lf 15705145547) (lf 1130537662727225452) (lf 15705145547) (lf 15705145547)) (lf 16980549875) (lf 85771570872336))) (node (node (node (lf 42334217707533) (lf 100066027552796) (lf 42334217707533) (lf 42334217707533)) (node (lf 864788446912544936) (lf 1130504670667014152) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1843413) (lf 8707800028486463782924) (lf 1843413) (lf 1843413)) (lf 141304359002337)) (node (node (lf 3557007381) (lf 864790095776448564) (lf 3557007381) (lf 3557007381)) (node (lf 12953526441) (lf 1130511268542185492) (lf 12953526441) (lf 12953526441)) (node (lf 17248821457) (lf 9445615753738217619478) (lf 17248821457) (lf 17248821457)) (lf 3375413)) (node (node (lf 6509797393) (lf 138550008840236) (lf 6509797393) (lf 6509797393)) (node (lf 70922862534705) (lf 1130511270958104632) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449960523) (lf 8781713129760258621496) (lf 7449960523) (lf 7449960523)) (lf 3309929)) (node (node (lf 24741897609229) (lf 7822338327135587500096) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 6051198663690790535176) (lf 130306155323533) (lf 130306155323533)) (lf 17114783959) (lf 7379472327789397770256))) (node (node (node (lf 25840603766799) (lf 9298122869240100470812) (lf 25840603766799) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 1153059502443986952) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827019) (lf 8781442890692871716878) (lf 1827019) (lf 1827019)) (lf 3350935)) (node (node (lf 14362591383) (lf 1008911880922333248) (lf 14362591383) (lf 14362591383)) (node (lf 1466523) (lf 936833944711200790) (lf 1466523) (lf 1466523)) (node (lf 7047258149) (lf 8707691955289546227748) (lf 7047258149) (lf 7047258149)) (lf 3506491)) (node (node (lf 15369314469) (lf 105564793733166) (lf 15369314469) (lf 15369314469)) (node (lf 1459221260487196741) (lf 1044942876092203076) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 1135037413930598572) (lf 9076861041537218084932) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3391869)) (node (node (lf 130304007577741) (lf 139650862661696) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 6789194527430081380360) (lf 1712209) (lf 1712209)) (lf 2007225) (lf 105562780467216)))) (node (node (node (node (lf 1351829) (lf 86871887822876) (lf 1351829) (lf 1351829)) (node (lf 131403519221903) (lf 138552827412566) (lf 131403519221903) (lf 131403519221903)) (node (lf 64327135158293) (lf 8560226073697495678984) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672121417788)) (node (node (lf 44531361882121) (lf 7822284265248361283614) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669491) (lf 1098963530625744908) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353237) (lf 7674674278363839266836) (lf 16980353237) (lf 16980353237)) (lf 3359007)) (node (node (lf 1946329101) (lf 16912810108) (lf 1946329101) (lf 1946329101)) (node (lf 16980091061) (lf 792724804284579878) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 7231952435987167510576) (lf 7047274535) (lf 7047274535)) (lf 3457359)) (node (node (lf 97318121824393) (lf 105565196386356) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874249) (lf 1130533264412213352) (lf 57729796874249) (lf 57729796874249)) (lf 16577896691) (lf 13422362659))) (node (node (node (lf 11342585993) (lf 7895981168451274506268) (lf 11342585993) (lf 11342585993)) (node (lf 1369129474381414416) (lf 1130481580922486792) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 7986667543) (lf 8707502790911056789516) (lf 7986667543) (lf 7986667543)) (lf 9445881521099734106334)) (node (node (lf 114910844559501) (lf 864785697729937452) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362543159) (lf 1062934733740933134) (lf 4362543159) (lf 4362543159)) (node (lf 17114603743) (lf 9076861015148939018260) (lf 17114603743) (lf 17114603743)) (lf 3375405)) (node (node (lf 253981) (lf 105564659515436) (lf 253981) (lf 253981)) (node (lf 12953575607) (lf 1130511270421233712) (lf 12953575607) (lf 12953575607)) (node (lf 197919140266084) (lf 7674728341350577111096) (lf 197919140266084) (lf 197919140266084)) (lf 3375457)) (node (node (lf 8560118009301034123428) (lf 9371810780636921724982) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 1153051255569866860) (lf 44535388872717) (lf 44535388872717)) (lf 16980549813) (lf 7084261372214724771856))) (node (node (node (lf 10537279629) (lf 7896071240443822080028) (lf 10537279629) (lf 10537279629)) (node (lf 3691421747) (lf 1130517864806744072) (lf 3691421747) (lf 3691421747)) (node (lf 761931) (lf 6051198666989325418510) (lf 761931) (lf 761931)) (lf 141304358772929)) (node (node (lf 12147990677) (lf 963869287578779700) (lf 12147990677) (lf 12147990677)) (node (lf 417835) (lf 1130531059751780372) (lf 417835) (lf 417835)) (node (lf 13060808272824844976162) (lf 9002947939163911618582) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3506485)) (node (node (lf 794689) (lf 7527082325669036064814) (lf 794689) (lf 794689)) (node (lf 141300197695665) (lf 1130531062167699512) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040943819) (lf 9003083065844430651448) (lf 16040943819) (lf 16040943819)) (lf 3309933)) (node (node (lf 33538124849165) (lf 9298077853035035983936) (lf 33538124849165) (lf 33538124849165)) (node (lf 8117504253868195217548) (lf 7674512142180183867400) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9372058511608756486326) (lf 7527055287578597376016))) (node (node (node (lf 81604190059559036492267526) (lf 774711505488019486) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025301) (lf 738675560435449868) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728667) (lf 8707908115977032499214) (lf 1728667) (lf 1728667)) (lf 3547567)) (node (node (lf 1543675913) (lf 918844286421270600) (lf 1543675913) (lf 1543675913)) (node (lf 9224227824150015983770) (lf 1153059503383511062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852564517) (lf 8707745998485074772004) (lf 7852564517) (lf 7852564517)) (lf 3408193)) (node (node (lf 10847144907794593103878) (lf 7822338317239982850094) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295867589) (lf 1071964473856475204) (lf 14295867589) (lf 14295867589)) (node (lf 1135037413527748780) (lf 8781695128555888640080) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3506557)) (node (node (lf 8707709976289488486564) (lf 117661166649416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 8707655911099364409352) (lf 6510223433) (lf 6510223433)) (lf 1908921) (lf 7822338300747308433424)))) (node (node (node (node (lf 1006706695) (lf 810740302372831260) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 139654889193596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200348022960848916) (lf 9076734907762302648328) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 9445872513900345131196)) (node (node (lf 3288473609) (lf 9298023791147809767454) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 698139315632504846) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353181) (lf 7674728321559367811092) (lf 16980353181) (lf 16980353181)) (lf 3178789)) (node (node (lf 846763051944411276) (lf 7527055302971760164908) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298023808193998979228) (lf 936839992360697894) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 974951) (lf 8781478938181588418608) (lf 974951) (lf 974951)) (lf 3473749)) (node (node (lf 128104447402121) (lf 9371846808334429126708) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490495625) (lf 1130537662458789992) (lf 13490495625) (lf 13490495625)) (lf 16577880243) (lf 5829873768000938803216))) (node (node (node (lf 109962438246537) (lf 95667980976156) (lf 109962438246537) (lf 109962438246537)) (node (lf 106114751783081) (lf 1130485978969063432) (lf 106114751783081) (lf 106114751783081)) (node (lf 16577650839) (lf 6789140486433576091660) (lf 16577650839) (lf 16577650839)) (lf 9408965512754617893054)) (node (node (lf 7674638247921714299016) (lf 963864889532268588) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101717107974313) (lf 738675560972320788) (lf 101717107974313) (lf 101717107974313)) (node (lf 17114587295) (lf 7674638250666331865110) (lf 17114587295) (lf 17114587295)) (lf 3522861)) (node (node (lf 253969) (lf 109962706092076) (lf 253969) (lf 253969)) (node (lf 12819292335) (lf 1062946279485440048) (lf 12819292335) (lf 12819292335)) (node (lf 197919140249672) (lf 9445615772429915291704) (lf 197919140249672) (lf 197919140249672)) (lf 3514795)) (node (node (lf 8560118009301034107016) (lf 7896161326730020814902) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344237589254090412032012) (lf 1153059509691744372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69826975260759) (lf 900812294115098640))) (node (node (node (lf 112710479126669) (lf 109961632350236) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 1130533257969762312) (lf 1482805) (lf 1482805)) (node (lf 680011) (lf 6789140487533087719438) (lf 680011) (lf 680011)) (lf 17248821441)) (node (node (lf 1237015) (lf 864791195288076342) (lf 1237015) (lf 1237015)) (node (lf 1548459) (lf 1130534358286712852) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 8781695096670051434518) (lf 1925351) (lf 1925351)) (lf 3473719)) (node (node (lf 1351717) (lf 7084369475098456277038) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 1130534360702631992) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 68726792478797) (lf 8781587035567761784900) (lf 68726792478797) (lf 68726792478797)) (lf 3277173)) (node (node (lf 90673421238059478307651596) (lf 9371900858127027437632) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 9445399573259522048008) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2105591) (lf 7084360451406527102992))) (node (node (node (lf 11678122127) (lf 6420241643651337650206) (lf 11678122127) (lf 11678122127)) (node (lf 9002857885867424759956) (lf 1130500272888872972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321749) (lf 6789077440436839301140) (lf 6510321749) (lf 6510321749)) (lf 3293449)) (node (node (lf 3825393673) (lf 13423149128) (lf 3825393673) (lf 3825393673)) (node (lf 4094074925) (lf 828752501791981604) (lf 4094074925) (lf 4094074925)) (node (lf 15638241477) (lf 9076734923155465437220) (lf 15638241477) (lf 15638241477)) (lf 3227973)) (node (node (lf 127005338443943) (lf 9371864819434403758126) (lf 127005338443943) (lf 127005338443943)) (node (lf 598023) (lf 1130538759554515012) (lf 598023) (lf 598023)) (node (lf 69826438291503) (lf 9445795929609149972560) (lf 69826438291503) (lf 69826438291503)) (lf 3408255)) (node (node (lf 8707709976289488437388) (lf 9372081006510169096264) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724066449) (lf 7674674271766769500168) (lf 114912724066449) (lf 114912724066449)) (lf 1040507) (lf 116557896908816))))) (node (node (node (node (node (lf 1155209) (lf 9372080975723843518480) (lf 1155209) (lf 1155209)) (node (lf 61026049777679) (lf 138552156323916) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329734800) (lf 7674728314962298044424) (lf 123159329734800) (lf 123159329734800)) (lf 2056435)) (node (node (lf 26939175854093) (lf 95668115193886) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638441930791) (lf 1130517865075179532) (lf 34638441930791) (lf 34638441930791)) (node (lf 8389369933) (lf 7674584206371291693076) (lf 8389369933) (lf 8389369933)) (lf 3293453)) (node (node (lf 1261038683465875464) (lf 1135019267558703180) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389107741) (lf 1130531060825522212) (lf 8389107741) (lf 8389107741)) (node (lf 16443547845) (lf 8707691956389057855526) (lf 16443547845) (lf 16443547845)) (lf 3293511)) (node (node (lf 126456052383911) (lf 123156980039726) (lf 126456052383911) (lf 126456052383911)) (node (lf 4899512329) (lf 1130533262801600592) (lf 4899512329) (lf 4899512329)) (lf 1144045712696983726) (lf 3178881))) (node (node (node (lf 2617368583) (lf 11275567132) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 138004547862555) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443482325) (lf 8781713103371979554824) (lf 16443482325) (lf 16443482325)) (lf 70927023792239)) (node (node (lf 97316511015053) (lf 116558836432926) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651925158) (lf 1130504671069667342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 8560226080294565445652) (lf 778327) (lf 778327)) (lf 3326245)) (node (node (lf 1302559) (lf 98967589650476) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 1130534359494672422) (lf 8523358271) (lf 8523358271)) (node (lf 15638257831) (lf 9445615768031868780592) (lf 15638257831) (lf 15638257831)) (lf 3424599)) (node (node (lf 128105521160357) (lf 9371900851529957670964) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044949476249731208) (lf 1071986464089030764) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 64329148440629) (lf 7084252365015470014480))) (node (node (node (lf 42333143932939) (lf 7084369465202851627036) (lf 42333143932939) (lf 42333143932939)) (node (lf 106114751766673) (lf 792718755695558664) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843415) (lf 8707691942095406694412) (lf 1843415) (lf 1843415)) (lf 70926889394241)) (node (node (lf 1946329107) (lf 864786797241565230) (lf 1946329107) (lf 1946329107)) (node (lf 106115288703145) (lf 1130500273425743892) (lf 106115288703145) (lf 106115288703145)) (node (lf 17248821471) (lf 7674728322658879438870) (lf 17248821471) (lf 17248821471)) (lf 3211569)) (node (node (lf 237585) (lf 8265096202707324796972) (lf 237585) (lf 237585)) (node (lf 17114325151) (lf 1107982275759226928) (lf 17114325151) (lf 17114325151)) (node (lf 1049465172316979368) (lf 9445669815625443835960) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178857)) (node (node (lf 15772016811) (lf 139650191573046) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082829) (lf 8707493781512778776584) (lf 114912724082829) (lf 114912724082829)) (lf 17114783987) (lf 6420241635954756255760))) (node (node (node (lf 112711552966797) (lf 7896161312436369653788) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864357) (lf 1107970729612066824) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 9076536752677232869390) (lf 2056413) (lf 2056413)) (lf 3219847)) (node (node (lf 47832447049751) (lf 900825489865244736) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 738675561106538518) (lf 1564827) (lf 1564827)) (node (lf 7315726437) (lf 6789194542823244169252) (lf 7315726437) (lf 7315726437)) (lf 3359035)) (node (node (lf 99517413531813) (lf 7822284274044454305838) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857270853) (lf 1153059505665212472) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 139104127590573) (lf 8781695121958818873412) (lf 139104127590573) (lf 139104127590573)) (lf 3187075)) (node (node (lf 130303739125901) (lf 9298167925027583557696) (lf 130303739125901) (lf 130303739125901)) (node (lf 909407) (lf 8781325793804024987656) (lf 909407) (lf 909407)) (lf 2105589) (lf 7379562399781945344016)))) (node (node (node (node (lf 1220749) (lf 7084261378811794538524) (lf 1220749) (lf 1220749)) (node (lf 97318524510351) (lf 138552693194836) (lf 97318524510351) (lf 97318524510351)) (node (lf 133055269994707) (lf 9002893888271801679880) (lf 133055269994707) (lf 133055269994707)) (lf 70926889558109)) (node (node (lf 5435957263) (lf 9297978755151535980574) (lf 5435957263) (lf 5435957263)) (node (lf 65424633159703) (lf 1130533258238197772) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305037) (lf 6789194534027151147028) (lf 15101305037) (lf 15101305037)) (lf 3473693)) (node (node (lf 1286299) (lf 15033761888) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 1130534359360454692) (lf 16980123837) (lf 16980123837)) (node (lf 7449944167) (lf 8707908129171172032550) (lf 7449944167) (lf 7449944167)) (lf 3490125)) (node (node (lf 92919941079177) (lf 100067638165556) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 1107999867945271376) (lf 57729796874309) (lf 57729796874309)) (lf 1144045712696983726) (lf 11677319203))) (node (node (node (lf 1122313) (lf 7084324429206577840156) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681342992) (lf 138005219033115) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002017000365523092) (lf 9003083039456151584776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 115457138711704186097745982)) (node (node (lf 114910844559503) (lf 139648580960286) (lf 114910844559503) (lf 114910844559503)) (node (lf 1515577) (lf 1044920335231418382) (lf 1515577) (lf 1515577)) (node (lf 778271) (lf 9445669795834234535956) (lf 778271) (lf 778271)) (lf 3260711)) (node (node (lf 999886538786652302) (lf 7527136367765052981292) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 828759098861748272) (lf 4228243487) (lf 4228243487)) (node (lf 1108016365787996326) (lf 9445795912016963928112) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3473755)) (node (node (lf 128104984289417) (lf 139650057355316) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679437) (lf 1108015258624950299) (lf 1679437) (lf 1679437)) (lf 16443662517) (lf 6346391609265000529936))) (node (node (node (lf 42334217805837) (lf 7379562406379015110684) (lf 42334217805837) (lf 42334217805837)) (node (lf 864788446912512144) (lf 882790748243132424) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1745097) (lf 8707908114877520871436) (lf 1745097) (lf 1745097)) (lf 141304359002305)) (node (node (lf 5704491029) (lf 900818892795478068) (lf 5704491029) (lf 5704491029)) (node (lf 864792845495992488) (lf 936833944576983060) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1153045214564942032) (lf 8560226081394077073430) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3391797)) (node (node (lf 6510092317) (lf 139649520484396) (lf 6510092317) (lf 6510092317)) (node (lf 8657575993) (lf 936849887965347896) (lf 8657575993) (lf 8657575993)) (node (lf 16040960235) (lf 9003074058645175894072) (lf 16040960235) (lf 16040960235)) (lf 3342697)) (node (node (lf 26941055082509) (lf 7896125303430559924288) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 6493920521460625080328) (lf 130306960629957) (lf 130306960629957)) (lf 17114783927) (lf 7527046280379342618640))) (node (node (node (lf 2080514063) (lf 123155772080156) (lf 2080514063) (lf 2080514063)) (node (lf 93091568025198314593337364) (lf 698136016963354636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056415) (lf 9445525677347623534606) (lf 2056415) (lf 2056415)) (lf 3449251)) (node (node (lf 14362787991) (lf 12886278208) (lf 14362787991) (lf 14362787991)) (node (lf 2056371) (lf 1044920335768289302) (lf 2056371) (lf 2056371)) (node (lf 7315693637) (lf 8781478931584518651940) (lf 7315693637) (lf 7315693637)) (lf 3522875)) (node (node (lf 12148121765) (lf 9298023799943902789678) (lf 12148121765) (lf 12148121765)) (node (lf 13758963909) (lf 1130531062973005892) (lf 13758963909) (lf 13758963909)) (node (lf 1067481769849749676) (lf 9445795923012080205892) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3416479)) (node (node (lf 103915460010125) (lf 9372081002112122585152) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448841) (lf 7231916385199915925512) (lf 5436448841) (lf 5436448841)) (lf 2105577) (lf 9298023783451228373008)))) (node (node (node (node (lf 1613973) (lf 9297870667660967264284) (lf 1613973) (lf 1613973)) (node (lf 131403384971407) (lf 139652339056726) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995510293) (lf 8707800026287440527368) (lf 51132995510293) (lf 51132995510293)) (lf 114852565098911132447113276)) (node (node (lf 3288473613) (lf 7896071241543333707806) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 1130537656284774412) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832803997) (lf 8560117993903508357140) (lf 14832803997) (lf 14832803997)) (lf 3408159)) (node (node (lf 85837127663780156267462668) (lf 17047027838) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 1130504672680280102) (lf 12684992669) (lf 12684992669)) (node (lf 7986864231) (lf 7674674293757002055728) (lf 7986864231) (lf 7986864231)) (lf 3375445)) (node (node (lf 128104984289447) (lf 9371810779537410097204) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027399365) (lf 1071984265065775208) (lf 14027399365) (lf 14027399365)) (lf 16443662547) (lf 15033172003))) (node (node (node (lf 13490069641) (lf 94568469331996) (lf 13490069641) (lf 13490069641)) (node (lf 97318524526761) (lf 698139315229851656) (lf 97318524526761) (lf 97318524526761)) (node (lf 12618104422856248672278) (lf 8781289767206029213708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445881521099734106302)) (node (node (lf 114910844559497) (lf 900814494748966956) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362543157) (lf 1071941932995690510) (lf 4362543157) (lf 4362543157)) (node (lf 15101321375) (lf 9445804903823055896596) (lf 15101321375) (lf 15101321375)) (lf 3391789)) (node (node (lf 2080612369) (lf 9371810775139363586092) (lf 2080612369) (lf 2080612369)) (node (lf 12953575599) (lf 936845489918836784) (lf 12953575599) (lf 12953575599)) (node (lf 1621353597059760200) (lf 8560172056890246201400) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3408225)) (node (node (lf 8560081976655523119240) (lf 109963377180726) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162573) (lf 1153059509154873452) (lf 59928820162573) (lf 59928820162573)) (lf 16443547829) (lf 86871082516496))) (node (node (node (lf 11611021453) (lf 8265006121918684200988) (lf 11611021453) (lf 11611021453)) (node (lf 12282405043) (lf 1044920334828765192) (lf 12282405043) (lf 12282405043)) (node (lf 761883) (lf 6051207674188580175886) (lf 761883) (lf 761883)) (lf 17249050849)) (node (node (lf 14295474325) (lf 1008905283852566580) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558540946620442) (lf 1062934734143586324) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892581) (lf 9076734915458884042774) (lf 1892581) (lf 1892581)) (lf 3359031)) (node (node (lf 6510092305) (lf 7822230230848925761582) (lf 6510092305) (lf 6510092305)) (node (lf 869299194305118384) (lf 1062950677531951160) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040943787) (lf 9076870042139403075640) (lf 16040943787) (lf 16040943787)) (lf 3285391)) (node (node (lf 59926403915789) (lf 9371864829330008408128) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707800064226900869260) (lf 8559955857719852957704) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577896681) (lf 7822203192758487072784))) (node (node (node (lf 96217938927759) (lf 864783498035593246) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322458773) (lf 1130493675819008012) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 8781713106670514438158) (lf 2056395) (lf 2056395)) (lf 3178761)) (node (node (lf 3825393685) (lf 954873083440300104) (lf 3825393685) (lf 3825393685)) (node (lf 4362575925) (lf 747687708499165220) (lf 4362575925) (lf 4362575925)) (node (lf 6778560549) (lf 8560226089090658467876) (lf 6778560549) (lf 6778560549)) (lf 3522881)) (node (node (lf 10847144912192639614982) (lf 8265060175009817395246) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026937276964864197) (lf 1130534361507938372) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1957999) (lf 9003056057440805912656) (lf 1957999) (lf 1957999)) (lf 3539325)) (node (node (lf 8707655931444491223180) (lf 123158724870216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416017) (lf 8781442887394336833544) (lf 5436416017) (lf 5436416017)) (lf 1153056760913526968) (lf 112159850332176)))) (node (node (node (node (lf 1543577607) (lf 864783497901375516) (lf 1543577607) (lf 1543577607)) (node (lf 8781442908838841073806) (lf 85221681618958) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308438262509879316) (lf 9445669789237164769288) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9445872513900345000124)) (node (node (lf 5435957257) (lf 9371810767442782191646) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 738675560569667598) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 8560172037099036901396) (lf 1826911) (lf 1826911)) (lf 3195173)) (node (node (lf 990878240020267148) (lf 95669054717996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 1044926383417786406) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 7674728336952530599984) (lf 7986798631) (lf 7986798631)) (lf 3490133)) (node (node (lf 101716705222821) (lf 8265060178308352278580) (lf 101716705222821) (lf 101716705222821)) (node (lf 15638077641) (lf 1108013062084804712) (lf 15638077641) (lf 15638077641)) (lf 16309182643) (lf 756690508969115664))) (node (node (node (lf 1006739467) (lf 7084360458003596869660) (lf 1006739467) (lf 1006739467)) (node (lf 97318524493969) (lf 738675560167014408) (lf 97318524493969) (lf 97318524493969)) (node (lf 135804116164759) (lf 7674584201973245181964) (lf 135804116164759) (lf 135804116164759)) (lf 2105473)) (node (node (lf 936845489248256140) (lf 1008900885806055468) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12416639157) (lf 1130493676355878932) (lf 12416639157) (lf 12416639157)) (node (lf 1843297) (lf 7231952421693516349462) (lf 1843297) (lf 1843297)) (lf 3359023)) (node (node (lf 532511) (lf 7822338316140471222316) (lf 532511) (lf 532511)) (node (lf 12819292319) (lf 1130533260654116912) (lf 12819292319) (lf 12819292319)) (node (lf 15638257865) (lf 8560226100085774745656) (lf 15638257865) (lf 15638257865)) (lf 3162467)) (node (node (lf 1400875) (lf 116560447045686) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 1153059509825962102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 65428660084791) (lf 918826692624613392))) (node (node (node (lf 112711552868493) (lf 7822338307344378200092) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638579237) (lf 1071941932593037320) (lf 31339638579237) (lf 31339638579237)) (node (lf 614427) (lf 7231862345302922264590) (lf 614427) (lf 614427)) (lf 1157564759124213952)) (node (node (lf 3691241495) (lf 900819992307105846) (lf 3691241495) (lf 3691241495)) (node (lf 1548443) (lf 1098963531162615828) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 8781713111068560949270) (lf 1990887) (lf 1990887)) (lf 3506487)) (node (node (lf 1315079681447600162) (lf 7527091332868290822190) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1153027620231119024) (lf 1098979474550980664) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 68726792233005) (lf 9002947964452679057476) (lf 68726792233005) (lf 68726792233005)) (lf 3309941)) (node (node (lf 90673421238057828838834188) (lf 117660629778496) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 663627) (lf 7231799291609604079624) (lf 663627) (lf 663627)) (lf 2023657) (lf 7527082309176361648144))) (node (node (node (lf 95668115996815) (lf 7084324430306089467934) (lf 95668115996815) (lf 95668115996815)) (node (lf 9002839869819446395028) (lf 828747552983023628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510321741) (lf 7231799298206673846292) (lf 6510321741) (lf 6510321741)) (lf 3326217)) (node (node (lf 172041) (lf 1135017068535447624) (lf 172041) (lf 172041)) (node (lf 4094074909) (lf 1130504672546062372) (lf 4094074909) (lf 4094074909)) (node (lf 15638241445) (lf 9445669804630327558180) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 127005875314855) (lf 8265096203806836424750) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468229559387750406) (lf 1153059506470518852) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 8523735087) (lf 8781713156148537688168) (lf 8523735087) (lf 8523735087)) (lf 3441023)) (node (node (lf 1433647) (lf 116561923440716) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 8560117987306438590472) (lf 123709085556881) (lf 123709085556881)) (lf 1007731) (lf 117657408552976))))) (node (node (node (node (node (lf 1220745) (lf 756691609286066204) (lf 1220745) (lf 1220745)) (node (lf 91276186993368266130636814) (lf 139651667968076) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123159329702032) (lf 8560172030501967134728) (lf 123159329702032) (lf 123159329702032)) (lf 2056427)) (node (node (lf 1140973577) (lf 7084360459103108497438) (lf 1140973577) (lf 1140973577)) (node (lf 31339772698647) (lf 1044920335097200652) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241755165) (lf 8707601874500905631764) (lf 6241755165) (lf 6241755165)) (lf 3244303)) (node (node (lf 1269787) (lf 1144026466813460556) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 1062939682415673380) (lf 12953559221) (lf 12953559221)) (node (lf 16443547813) (lf 8781478932684030279718) (lf 16443547813) (lf 16443547813)) (lf 3375437)) (node (node (lf 126456052433063) (lf 9371954891426951331886) (lf 126456052433063) (lf 126456052433063)) (node (lf 7047094345) (lf 1071971070926241872) (lf 7047094345) (lf 7047094345)) (lf 131407344877742) (lf 10469269532))) (node (node (node (lf 122887) (lf 1134999475544096796) (lf 122887) (lf 122887)) (node (lf 26941189365777) (lf 129752774959212) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832803989) (lf 9003074032256896827400) (lf 14832803989) (lf 14832803989)) (lf 69826975227999)) (node (node (lf 114908697059469) (lf 117658348077086) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925142) (lf 882790748645785614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604055) (lf 8781587009179482718228) (lf 8523604055) (lf 8523604055)) (lf 3162407)) (node (node (lf 86441664369572064459407374) (lf 9297969755648862617644) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 1130537658029604902) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 9445669811227397324848) (lf 16577847527) (lf 16577847527)) (lf 3490135)) (node (node (lf 128104447385737) (lf 117659824472116) (lf 128104447385737) (lf 128104447385737)) (node (lf 630859) (lf 1130534364192292972) (lf 630859) (lf 630859)) (lf 68727329169461) (lf 7379400270195359711248))) (node (node (node (lf 24740957921293) (lf 7527091322972686172188) (lf 24740957921293) (lf 24740957921293)) (node (lf 106114751733905) (lf 1130500272620437512) (lf 106114751733905) (lf 106114751733905)) (node (lf 1761481) (lf 8781478918390379118604) (lf 1761481) (lf 1761481)) (lf 1729453183732547648)) (node (node (lf 3556941843) (lf 900815594260594734) (lf 3556941843) (lf 3556941843)) (node (lf 12953526453) (lf 1130504671472320532) (lf 12953526453) (lf 12953526453)) (node (lf 15101305041) (lf 8560172038198548529174) (lf 15101305041) (lf 15101305041)) (lf 3244337)) (node (node (lf 532509) (lf 117659287601196) (lf 532509) (lf 532509)) (node (lf 1581121) (lf 1153018272033013808) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 8707908139066776682552) (lf 1925227) (lf 1925227)) (lf 3211625)) (node (node (lf 128654538801323) (lf 109964048269376) (lf 128654538801323) (lf 128654538801323)) (node (lf 130305886871749) (lf 8781280757807751200776) (lf 130305886871749) (lf 130305886871749)) (lf 16577880247) (lf 6641602564839673528336))) (node (node (node (lf 918828892453732493) (lf 116558702215196) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64325255864341) (lf 1130538755527983112) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 9445480641351349747726) (lf 1810587) (lf 1810587)) (lf 3293443)) (node (node (lf 118209782210711) (lf 918839888374759488) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 882790749182656534) (lf 2056383) (lf 2056383)) (node (lf 7852597349) (lf 7674638258362913259556) (lf 7852597349) (lf 7852597349)) (lf 3391803)) (node (node (lf 11611218085) (lf 7896071250339426730030) (lf 11611218085) (lf 11611218085)) (node (lf 1459221259950293061) (lf 936856485035114564) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 139104127393965) (lf 9445777908613570691140) (lf 139104127393965) (lf 139104127393965)) (lf 3219847)) (node (node (lf 130304007577765) (lf 9371954901322555981888) (lf 130304007577765) (lf 130304007577765)) (node (lf 909327) (lf 7674584199774221926408) (lf 909327) (lf 909327)) (lf 2007273) (lf 7527136352371890192400)))) (node (node (node (node (lf 1351821) (lf 7526983236581629083676) (lf 1351821) (lf 1351821)) (node (lf 97318524477583) (lf 139652204838996) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 9076680864566774104072) (lf 1744981) (lf 1744981)) (lf 114852675792889672658419772)) (node (node (lf 1140957193) (lf 9371765731446508404766) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 1071941932861472780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 8781442893991406600212) (lf 16980386013) (lf 16980386013)) (lf 3490077)) (node (node (lf 1302683) (lf 1135030262674980960) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 1130537657895387172) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 9076861025044543668262) (lf 7986815079) (lf 7986815079)) (lf 3539277)) (node (node (lf 128104447402149) (lf 7527136372163099492404) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 1153059507275825232) (lf 44535120437257) (lf 44535120437257)) (lf 1990771) (lf 1144019866924613667))) (node (node (node (lf 4899086345) (lf 7379472334386467536924) (lf 4899086345) (lf 4899086345)) (node (lf 1369121227842879504) (lf 698134917183275016) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1761367) (lf 9445804897225986129928) (lf 1761367) (lf 1761367)) (lf 115457101795695841518534718)) (node (node (lf 97316510998665) (lf 783720904437121068) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737953558581) (lf 1130531059349127182) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523603999) (lf 8707908119275567382548) (lf 8523603999) (lf 8523603999)) (lf 3309863)) (node (node (lf 999903581552459926) (lf 7896071249239915102252) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341871) (lf 1130504673351368752) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 9445804919216218685488) (lf 1908841) (lf 1908841)) (lf 3490139)) (node (node (lf 128105521160329) (lf 7527136373262611120182) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132727140421) (lf 1108015258960576620) (lf 51132727140421) (lf 51132727140421)) (lf 16980549861) (lf 6420178585559972954128))) (node (node (node (lf 9887652997286160605194) (lf 7527136358968959959068) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 864788446778294416) (lf 1130511267736879112) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1843401) (lf 8781713105571002810380) (lf 1843401) (lf 1843401)) (lf 17249067233)) (node (node (lf 5704687637) (lf 918833291304992820) (lf 5704687637) (lf 5704687637)) (node (lf 499755) (lf 1130517865612050452) (lf 499755) (lf 499755)) (node (lf 843877) (lf 8707800033984021921814) (lf 843877) (lf 843877)) (lf 3424565)) (node (node (lf 532497) (lf 7084360467899201519662) (lf 532497) (lf 532497)) (node (lf 8657575985) (lf 1130517868027969592) (lf 8657575985) (lf 8657575985)) (node (lf 15906726091) (lf 9076861034940148318264) (lf 15906726091) (lf 15906726091)) (lf 3195245)) (node (node (lf 59926672416805) (lf 8265060184905422045248) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886822541) (lf 6789068426640514777096) (lf 130305886822541) (lf 130305886822541)) (lf 16577781943) (lf 94567664025616))) (node (node (node (lf 3154255887) (lf 138548935098396) (lf 3154255887) (lf 3154255887)) (node (lf 134702322573461) (lf 698139315498287116) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826971) (lf 8707745986390446866446) (lf 1826971) (lf 1826971)) (lf 3482023)) (node (node (lf 117659959279767) (lf 1135012670488936512) (lf 117659959279767) (lf 117659959279767)) (node (lf 1400987) (lf 1130531059885998102) (lf 1400987) (lf 1400987)) (node (lf 7315693605) (lf 7674728330355460833316) (lf 7315693605) (lf 7315693605)) (lf 3350935)) (node (node (lf 1026919682631073957) (lf 9371810776238875213870) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14295834821) (lf 1062957274601717828) (lf 14295834821) (lf 14295834821)) (node (lf 1135037413930401964) (lf 9445804930211334963268) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3441021)) (node (node (lf 130304812884133) (lf 112163608428616) (lf 130304812884133) (lf 130304812884133)) (node (lf 6510223437) (lf 7674638242969750470664) (lf 6510223437) (lf 6510223437)) (lf 17248886969) (lf 9371810759746200797200)))) (node (node (node (node (lf 1613989) (lf 9371657643955939688476) (lf 1613989) (lf 1613989)) (node (lf 131403384938639) (lf 138553498501216) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 8781587002582412951560) (lf 64327135043605) (lf 64327135043605)) (lf 141304224719085)) (node (node (lf 5435957261) (lf 8265006123018195828766) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 1153006726154289164) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353229) (lf 8707691946493453205524) (lf 16980353229) (lf 16980353229)) (lf 3473695)) (node (node (lf 103914386137229) (lf 1144052855092527228) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091053) (lf 882796796832153638) (lf 16980091053) (lf 16980091053)) (node (lf 909415) (lf 8560118009296671146032) (lf 909415) (lf 909415)) (lf 3391829)) (node (node (lf 101716168335497) (lf 7527172400960118521908) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 1130534363923857512) (lf 128107132035269) (lf 128107132035269)) (lf 16443662515) (lf 16912449571))) (node (node (node (lf 13490266249) (lf 7084333436405832597532) (lf 13490266249) (lf 13490266249)) (node (lf 106114751783085) (lf 1130484879457419272) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577650899) (lf 5534689831825006821388) (lf 16577650899) (lf 16577650899)) (lf 9445881521099733975230)) (node (node (lf 792713258540826760) (lf 918828893258481708) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1405158271937331252) (lf 1130534357884059662) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 17114587351) (lf 7674584207470803320854) (lf 17114587351) (lf 17114587351)) (lf 3457325)) (node (node (lf 4362330141) (lf 7527172396562072010796) (lf 4362330141) (lf 4362330141)) (node (lf 12953575583) (lf 1044931880975925296) (lf 12953575583) (lf 12953575583)) (node (lf 1621353597059760200) (lf 8707746009480191049784) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3473761)) (node (node (lf 8560118005452542083208) (lf 7896125297933001785398) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 1153059509289091182) (lf 59928551661581) (lf 59928551661581)) (lf 9298262528114529304756) (lf 774711504548495376))) (node (node (node (lf 13758505101) (lf 105563585773596) (lf 13758505101) (lf 13758505101)) (node (lf 16308953267) (lf 1130531058946473992) (lf 16308953267) (lf 16308953267)) (node (lf 778323) (lf 6125057700878335901710) (lf 778323) (lf 778323)) (lf 17249050817)) (node (node (lf 117110136348821) (lf 12080971828) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564861) (lf 1130533258775068692) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 9445669796933746163734) (lf 1925349) (lf 1925349)) (lf 3408183)) (node (node (lf 303139) (lf 8264952088618760306734) (lf 303139) (lf 303139)) (node (lf 9445602264933595545776) (lf 1130533261190987832) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9224444023324234301610) (lf 8560226106682844512324) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3482023)) (node (node (lf 90673421238059478307651620) (lf 7896161332227578953792) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 8707529810309797806088) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023669) (lf 8264925050528321617936))) (node (node (node (lf 95668115996815) (lf 900812295054622750) (lf 95668115996815) (lf 95668115996815)) (node (lf 6936804533563976614036) (lf 747682759690207244) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1663131) (lf 9076861011850404134926) (lf 1663131) (lf 1663131)) (lf 3211529)) (node (node (lf 188425) (lf 963880282695057480) (lf 188425) (lf 188425)) (node (lf 4362575917) (lf 792723704772952100) (lf 4362575917) (lf 4362575917)) (node (lf 15906709733) (lf 8781587017975575740452) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 88859811120685952352403462) (lf 112161863598126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 712777) (lf 1098986071620747332) (lf 712777) (lf 712777)) (node (lf 8523735147) (lf 9076843033735778336848) (lf 8523735147) (lf 8523735147)) (lf 3359103)) (node (node (lf 8707709976289488486540) (lf 138551887888456) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223377) (lf 9445525674049088651272) (lf 6510223377) (lf 6510223377)) (lf 2056315) (lf 9298077826646756917264)))) (node (node (node (node (lf 2617319431) (lf 900812294920405020) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 137998641618964) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916741) (lf 8707908112678497615880) (lf 14295916741) (lf 14295916741)) (lf 9445872513899808129212)) (node (node (lf 44533509398537) (lf 109961766567966) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015642742935) (lf 747682759824424974) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338135) (lf 8707745989688981749780) (lf 6510338135) (lf 6510338135)) (lf 3227941)) (node (node (lf 990895282651873428) (lf 7527082324569524437036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 1130531060959739942) (lf 4362592311) (lf 4362592311)) (node (lf 843815) (lf 8560172052492199690288) (lf 843815) (lf 843815)) (lf 3539285)) (node (node (lf 97318121808009) (lf 112162266251316) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399305) (lf 1130538761970434152) (lf 14027399305) (lf 14027399305)) (lf 9224480056519836713138) (lf 6346382602065745772560))) (node (node (node (lf 1155085) (lf 7527082315773431414812) (lf 1155085) (lf 1155085)) (node (lf 106114751783057) (lf 1130493675550572552) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108007568553951382) (lf 6789194529629104635916) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70927023841377)) (node (node (lf 936845489248239752) (lf 11544100908) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106115288719529) (lf 747682760227078164) (lf 106115288719529) (lf 106115288719529)) (node (lf 8657838161) (lf 7674674279463350894614) (lf 8657838161) (lf 8657838161)) (lf 3457327)) (node (node (lf 794655) (lf 8265060173910305767468) (lf 794655) (lf 794655)) (node (lf 17114325175) (lf 1071953478740197424) (lf 17114325175) (lf 17114325175)) (node (lf 15638257833) (lf 8707800052675719594040) (lf 15638257833) (lf 15638257833)) (lf 3195235)) (node (node (lf 3154485291) (lf 117659958689846) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947084) (lf 6493884492663606050824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69826975031351) (lf 954855489643642896))) (node (node (node (lf 11611119757) (lf 7896125283639350624284) (lf 11611119757) (lf 11611119757)) (node (lf 64325255864371) (lf 1130534357481406472) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608356753915930) (lf 7674584203072756809742) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162371)) (node (node (lf 5838725143) (lf 954863187835650102) (lf 5838725143) (lf 5838725143)) (node (lf 2056381) (lf 1130537656821645332) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 9076870023447705403414) (lf 1990891) (lf 1990891)) (lf 3178809)) (node (node (lf 1315106069726666786) (lf 8264961095818015064110) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 1153027620096901296) (lf 1130537659237564472) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13429720636300764741676) (lf 9076734940747651481668) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3162487)) (node (node (lf 90673421238059478307602444) (lf 9298122889031309770816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 909393) (lf 7674521149379438624776) (lf 909393) (lf 909393)) (lf 16577798329) (lf 8264952072126085890064))) (node (node (node (lf 11678236815) (lf 7527046288075924013086) (lf 11678236815) (lf 11678236815)) (node (lf 9002857884217955877012) (lf 1130504670935449612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389402717) (lf 7674521155976508391444) (lf 8389402717) (lf 8389402717)) (lf 3178765)) (node (node (lf 466965) (lf 954875282463555660) (lf 466965) (lf 466965)) (node (lf 8389107765) (lf 882795697320525860) (lf 8389107765) (lf 8389107765)) (node (lf 16443613413) (lf 8707908128071660404772) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 127005875364007) (lf 116559910174766) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646665) (lf 1044949473161969744) (lf 1646665) (lf 1646665)) (node (lf 140203773485231) (lf 9076861061328427384936) (lf 140203773485231) (lf 140203773485231)) (lf 3473791)) (node (node (lf 26941189316623) (lf 117661435084876) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085524113) (lf 8707691939896383438856) (lf 123709085524113) (lf 123709085524113)) (lf 1007723) (lf 123154966773776))))))
set_option maxRecDepth 524288 in
private def p23771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170e0d685448b831d9c3a7417799ea17cc6748cf50bba179c67d8cf90a3616447418be70b86339c0038c8504ce002c6778e5d0eb21d943af81770a4a14846718cf7051239b20bbc5e719f2099c2ee8cfb0a363964671802b051205642ee8cfb0bce33e42c884f11cba1d6c3ac87550eca1d04356875f09a605dc73685c10a8e07f467b86230b09170e67a85e719f217b467e85dd19f61b7c67185250b851b7e1a5802b0512147435387650dbe0adc1338e85800e32122e1ccf50bba33ec2f38cf90b22066c0c280070506321413385c31cf6397627884170b51170e67a85e719f239742ee8cfb0b22146c3ac87650ebe0ddc2e14e8399d239741c28cef002a04046424e8183a213b41db8e6a9cff01fc0fe822e9ccb00ac7324e7d89661332372c7790dca0b5273dc00b19dd394e0ac8e529cf313dc7304e7789be161a73ac41711a1397672e8be719ea17cc67485dd0bce33ec67c85910016001c6778c850cd313c4133841706d219a42d44e659caa14741418e6519f539ce24a811c9ce3135c2c347a78f4e1f94185811a8547237415188e48d871b0c35342a386660a8c16c83549cbb397467a4e6f850e05d2736c5ed0bba179c67e8cfb19f218942c885c09cbb040c72e451d82b21472735c5490abd39a61078ddc9ccf0a441794e4983fa01ea146c28d0d56395472487049ccb10ec076420d841a07840e3473f8b8a138237ec7670e7e134a334c6690df9398e052807a9c4f056400f851d8a3a389a730c54d0ad90a6614c81849cbf15342c34e5d8be633a272cce591bb9396e0e282f29c33386437c4e599c9e083c72bccf707ce317a72ac1590a3e05d26f1c5251bc5394e0ff81729ca307f403f4e4f84223772726c1a90075392e1a284bb025d392639886ae9c8f11ac1e84e4589ca14da2c6c5270ba6137c2c64e438a6e38343a24dfb840205ca3b0c74904611aae28d843306f90aae398867a85530aa417082aa8d0f055c6fd428183fa1622039c15903fe05cc03986ab0ec21a1a13ec28105b209f2720c2f905ea0bdc4934ddf9bbe191432189169bbf243c32089108ae717346ef456f8ae6135c2b74e3f85be0b5c32586389c7b1dc435bc7570d6d1aee37b86ba9c77144429b4295837e082a098c2dd05ae12d40984293852a0a4c1794e39867a0d040c34e378c0616226c8c20b0bf6364271ac6ef0e99057e0ab81d502bd38ce09d8151115138c6295818687830cd41e04e2d85960d723c1c1511c591bb63c182d50dee1bb2717c28f0efa1b663b186d89c5b04ec0a288109c5704ec0a8814f112d38a60a2814f10ad048608681208ccb054433246318c62160a713c28902e93896015837c8d431a843aa875a9c4714a42704e218b1619d221cc4390819387e0cb8e1d8a52060a70dc1570712007c0af869d80621a7470cc7670ced1d263a486c78ec21b1a70bc58b0e891b0e3b286c29c2b070410c4e1396be098c56f4e118ede1c663b187189c071fac3d581370f6937c670181451be1383e19083508c1f0be43074e0d8eca1c02705c46708ee0f4a704c28911b9381e4e3813d113d38160ab815e8c1f17e43074e038fd638060a387aa9883023c04e809b1881165630285949bff13a41c683669bfb1a0c34f45958b2a11e26fdc26309d605826fcc4bb068a18e26fbc3030aba184a097c10f025d187e30183390966194c31b8527061a123c30f8df58a9a0d7a229c4b31be90f060e08237043d0ef61de8453078137d630186531be70ce431c4df18276204a6f7c9e31432190450b4665828a053c42a4593892e187a1afc6010c3a187c2c984ff09c10d761af82d706b9198e00186650cc537b62a983aa9bd71ddc3994da9846e36a26f4c3430c75379e27d83749bcb13f40c785449bc70a5c0cc81849bc313ac0af4ddf867e18d26eec525032a060a6edc50d0a712ade12a82a48dc31a94370463b8c0618ea371c7550dc51d766ed85368cd319a43ae4ab5956e2ad423c4ddb8d4a1d1a6ecc7310df91a963b3869c8cd719ac3524d959b760da2025c049009620d2389cd950e25375e2a685829bab180c0c385290a5618ea6e9c52b03091a3e248868e9b8b04346e24dd186160d6a6e7c6fb0d071d843414dc3821a370a388c7790e211d463b087509b9b12341e94dcb8c02187a6e4c7670df11c863bc87208cdf19bc38946b58eda1ad2393c73b0e4d19b633687249b8f1c9c39d86dc9b6f04346db4dc58932370e18581209b831bf439886a29b0f12646c34db7893636da31ac6030c6936fe1b38dbd8a6e36ee37c87670e8d36e608780789b6f0c640904db59b5a36ce2a6856a8d9f1b3c3b1876e9b63070410d4daf89ba137c2c14dad89aa135c2c14dab8eee1da26d4c30906a9369e03081209b4b07040fb4d978bf2365a6ccc31f1b311a2e3b6868a9b4736741a8416582ca0c3c0f846cd8eda1b326d0c40b0839367e20584349b3b1dac3794d9b828e053c3d34d9984a60a3a6cbc4890c211cf634d858b8eca1a9a2c4c58909b6162a37ac78306a219ce33986f48cc3198439e84d29b2336443164d958eae1dfa6c9c20b1b231dfc35fc7570d7d1af63bc86bc9b1f043c098476b8eda1daa349c7790d2536363c086998e761a623bbc7790eed362e1628d89860e0d526c3c10d00ca1a3e18a81208ce319c4347411f821a047a6c2c3a907a1155e2ab82ef08f1) (q (ReplayFast.packedGroup 6 0x1db462843db8dae0a3a1eac3d508c60f6a3b0c51f00561d5e2c58e4902e5109e10b8529030d108e10b8e1c87371d1c6e483f11bfd0a1e2138422811b0a1c61881770eae14ec0464287850e30c46f0876118aa00a41bf83a30736318462e851109d2316462d86a71be531666f0876101f231523b0cde118620a1c1bf8e651ba6319428d83a30736318462e84e91cba14a429d8183030a31640fe829718b60d243b085309ccb00dc1434e5d8eae05da0f2c1e50aa315440e341c5838a13826e7c4db0ad136f619b835a99e3148472f4c5789da00f40e880511b9e0d9a618c28707460a1c0bb8de118ae318428f839b18ba0dfc2748dbd1b2e00146184c53891e1862148c29101d923763a3853890ef0d143a1c4bb1b1d170e3a58538850f33c41438de118aa170c01d800511ba02f22e1c19710ed0a1e6298cf10e8637842e18e5d0be60a1a72ec1af10ee31522e1ccf10e86314c0bb81ad00761d5c29085c309ae36b42c38343047e04ac7034d9989e20da23a1cc5319e2378462a87431bc2315c46e81b319e2314c62a828d1b3123766f08cf118aa314c46e87429be714c463287451c1a1aaa6ccc5e118c9237662a81a910ef03e462d474391ba1d0c47b80df10ed237647b80e111b9314e6f081771b3217cc6f0817719e231546f9801518a603d462d42a388d61332143cc5b18b20d2462a8c57050e0a8a72ac30b023d394e19b812a8e870cf4095453b83261d0a29cc53b099e14e271fc4b5025937e61d983669bef13dc2a24cf199e2001c00580eb01da0cf46c7846908c212d422885e7085937ce1c08c5c99e30014005817719e237846308c3118ba3796288876c9bc30f840bb4d959b4e13a46ca4cf7804a33da6d4c51302e5369e27485349b330e1c6304d97876637fa678c387070233c2677c5430bba179c2cf84e099d314842a2864f1b59339e19e8ce3896a363a65bc65b06b9318e248831102411de619e8d8e8edb0ecc2748dbd1bfd1d9e14185d28ecb124408e475787c20f7c63147438422387239dc4e91c75023604680a118b101ce01280728e73144c29c451d8a2614722abc6070aad170e29085c28e63007c729428d80560a32397c1571bc11cb62fc8df68c3f187c229472b8932369a30ac5f90c29058e0ab816282bb055c0ae416182ae058208ac10902291bde1578d98824f042c093417382b205ca314c5fb0c5118be2fd862e8c5717ec31546118bf21842309c5f90c2518b62fd862c8d231bdc34846898dee1a22374c73b0dd11c7639d87388e1b1cec38e46ef8e761c3233ec6ef0cf9199e39886668e0b1cc438246858e621a12385c7570e15197e3b6865e8e131db438446eb8ef21baa36ac7790da91a063b3868080071d9400144d38e86134a22fc72b08bd1ca6396845e8dd71ca422f46e98e5e117a16ac6eb05a91b9e37482d48cbf1b9c16a40038cbe000a333c667000532160868e7298bf00ac72a415f89de057a61ec4b31c7d164e300859296030cd46d447a78c0637ca380c5251bc91a3e086868e8b3f18142cf46338c0618ca31bc6030c6d18e630186388237043408d411d821a0472091c10d02451876300861c8c37180430d46198c021862096c10f025904ae087812a8c43180431046b1860a365a33dc6031bf105de0bb84470e0105de3d386b1004e317c33d8b0102ee00ec051800b000e30f46778c8502260e0c40f8e73023623d418880cf11991e9e65b84470cf600cc33d86b10056338c0cb8ce90326339c0bb800b000e0014677838306921e9a65bc67b00661ac40158ce3196e009c62f807b02f203b2380c6b10056338c33d8cb7000e03b464282970e0133ee0c980a9007507ee0c9820f030507d60fa82db03f532de3588029196d1d7e0548e4c8df315342b446b18cf605dc72e86b1196e1d7c67d817702eb144471d87450eca05d2358c6b10df233ea358c1770d620e0c677800b0cf51ac667d86b119d133ee0bb867b19f639761c18e7a99f733ec742867a9cb314a42c14cfb99c605dc288870119f61c14398874b02ee1d7c2984cfb8cf61a9c67d81770a220df4355842f196e0a5c076470181fe33a2353c197053105d60ac86a70e0205d41be82831bd310bc07646b18ebe05dc28885370e8a1d9435386b11cca32da3afc67b02ee13a473d4725815201e237cc28d0ebd105625b8de888231d1c3a287670eca1be4380836706d20df420a8411094a0e9c22f87250869147628e8e179c2e14da6e9c2a11ba52f9e2ed835c8f4f32145808c3d022602543d3467b97ce05dc1c5867a8e2f1db438b4e578b2a33e620684788ebf178467d474d82b205d2358c1590a2639ba33dcbe702ee1444010867b085e0df438287010e621d943a586751c7613a467780111cb108362a8820c8cf71d7c5f3802102ee395c65b867b19c603b41418e550bd61ac467c86ef0e9a1d6272ccc3d1bf7023c018467b8ebe395c65b867b19ce064414b8dfb0301395e07b8be69c6b020c0184e31854238c26fdc20f0422395a67ec1591bf51d8e22f87258e4a1d8c3954cf78a26394a67ac4e90a1a14d233dcbe70ebe00840bb838b0bd633e433d87588ebf2f9c0818ce88eb70244018475989ce38ea14cc52b053118c62a686308cf71d2c398867b0eab026c018474f8c2e15a23a0c67d1c6a14d2364c67b045e1cc43644423884611e236fc5210a89) (ReplayFast.packedGroup 6 0x30a626f8568975f0ccc15c8d888dcf1b9c1608cb6975b220402688128edb16244d68959124a26ac038857d0aba31d2373c333015a091c67188790166072c123813310490ebe0388988850b13f40b741cb8922370a0d5c04d0aba30ca0cfc4910241064627a8c5c810f0ebc0c880870a3e343c0ca819f1a55021e6b58c771b06021c6bc8191075e01a42ba8bad175e340433b86750d4a162c7028161033e0bec6958e6903561db46878d4f18a2317c0b9825d03960a14373419f9d0632cc6b58e9318ee35e40cf8c291afe00346284d6b9d0632cc63b84f5002a35aa680ce931c9a34046954e4d832239341d74d019af2067c3aa8c2898ef06441d7819f185234040d28c769b7f147c0b94d7f98ba024434e4d79833e00846144191833e30a40108d7f033e30a41c581911a0235e4155874b033e30a41c585389af3067c61480311d1e3a1c1d741d389d619dc33a86a50b161cbc0b08da905f606fc6bc4191833e30a46bf838b0042021c6df8c511c3a064468781d30d361a8c1558e4f806202043b04191833e30a4010838b1c3a34ac1d781911cb93876048869d1d3936fe0cf8c290042056c6bf83af010e360c3b681b5042e01ec0408e9a9b3312e409746af884e085c073807e83a735fc0cf8c290e5e072c0e984eb02c2360c04380690aea2eb45d7801f1af21abc1558dfa9af3144c00f8da90e9a094c19386e784161afc37343dd8a2630c21d7c19f18520ebc7468e4f07ba1d1470e8d83010e108c687851f1b320e7429a8d7e87bb0ebc0408e4f1c3a360c04384231a1e147c6cc819f1852007c2c5817303fa01f41ee8d79073a0e546bf8d6b0b120d1425d8637099610143abc3ad1b7d0f760cf8c29013a0ebe7278e1d1b06021c2118d0f0a3e36640cf8c290eae340400f8bad175e00c433b86751b921a942c58e0d1c0a058462f817306fa0bec1298327037e129416a8e9b1afe0e741cc8d791ad60f741b38369075e102c3744e85806239be155874b1c75393e70e87571a0213ac6bf84f5073235aa724c4b30c6d387647d8d99833e30a41c58d7f1b06148470e4c77802639bc6594c65882e36623abc0131d09068e2898536810f3a9c0cf8c2918ee006c0438d6b18ca00c4155874b03461d5c6d38d7e834739247278d0f0a26068a753c0871ad6067c1c28c289d4b1b9435981da9cef137473b4087802a067c6148cb3010e39ba748c26302b931967528c76810f067c6148c77010e17cc6bf8e4f1a1e144c0cf8c2918ee006c748803105561d2c6d38d6b18ca14da752c19f010e30a2727ce4f0eae35fa751c4b91b1d165e2cb82589d430a5c0c24e4f9d4235ac7278c6589d63192727c19f18520e2c2888c770036393c69580891d293a86288819f18520e2c7278d2b18ee022400d8e9f80620aac3a58da69d3b13ac62e45c380620aac2e14e9b8a220e2c2758e949d1715540e34e4f9b063a2c7278d7e9c3b067c614837f070a38742a24e8b98ee067c6148e9b0716067c614801b1d153a6e6c182110a523a6c680818903053a6e27582ab0e96067c614838b1c753a66275850d0eba317271ac7411bb7006c71a4d839b06067c61480211d26067c61484111bf631426c1ce931b061d5c6ed8d7e9d2f14340498e958e8200c2749c7571afe3a460cf838b185110463ab8d7f033e30a41c584109d1f026c6954e8d813a35e26edc2ab0e96376a745c087006110460cf8c290042360c3ab8d7f0a1a2eb45d78011001a35ac65984e90a6a03cc2084e8989d239ea743c19d1c913a166598e83833e03f46144e7b86d20d9c240840b1ce70efc394c70b0e5139be0808d4e99fb146467e4e6584ca3992736c4f506cd37fe28c80831bfd399627981609cbb040c6a74df989ea37e2710c255054d1d5e71087569c9b06ac724cd4f1c43067c0818c289c3b13ec6b54dff840a37ce0188e2102e5374e059824e8eaf17cc6a7419f800a067a0d7c0a300f5068e2f98d7e833f31440058d6b033e0dfc1cf83a31af237946bf419f98a2068c0058d6b033e34ac003803b196602040048d0103ea073427a8c5d0d3e1a0c0d78d79015631dc01e8113009d06be1f583b307aa22da0d1cdd31a9e067c69581a3035e065c6808d7f1a1e13ac2898c5d0d361a942c5874719ee31dc3ab8d791bc30e1c29a475781561d5a62ec1cd1c09315613181608eaf00ac0cf8d2b001200146808c51039a38143ab869a88bf1c6422f46d789d21b5a3a4c00704f91b5e1c18e3b0dae1d1a060c22f0e9214e2011c03d039a008c0ab80c10226013c001867e8a771bfc335816083f71d74397419f833e343c29d8d8303f60f9c63b419f83f631dc0cf839f18a9067e62e819f016a02bc6bc8c511ba6353c0d4800b1ad60f541d988f29ba7001c07f8cb2833f00ec7268d4f18ba001c65981ad033e35fc68085130d0e13ac3ae4c5d86fe31746bc80b5001635ac01d81ad070635fa632c0171a0131860d6803a98bb0e1c6bf8007196617cc07f8d4e98b71a943a3853298ab0f846bc46d78d4a05820fdcc55035a35fc0058d6b0706316c0058d6b18aa067c68081ad1afe13ac0fd81a91a9e02a436b80071af232cc34386a31bb20d9c1d6840298b700dc62a4c598ec21d1262acc55001635aa62ac0a900760dfc1d1839f1afe35e428886d683f7142c28981fb1a1d30c627585368edb084c73146d7800a))) (q (ReplayFast.packedGroup 6 0x1a8c6ec8ef70016005452e80fd15b13be603f8ab49def2a3c23b810d08ce0f645b983b710620d9c1b5838514ba001c0668ad88d870b7417781f708ee0434233801700260f643618b73151e2b641db81d10ea7044c41846c388ce11dc00b83d905ba0bbc0fb86c31dee074445f46c38026002400b81691dee07443a98a4d1592024477c8b170a33080428c801f045e1b0c0b94ef9802e062c0808b488ea7074408683b709da3a0448d8831123e1d4c1008dd906ce0dac0688abf146a063c1c88ad09def043c03f83e714d93bd6101807f14d93b8e77a8ee315153bd60e681d1160d3bce779820303fe2c8a779c47708de119c2398a9f04022ad2778c10f00fd2a8603f8aa09ddf00ac28f8eeb145e0e146f9c10f00fe36e40fe80811be53bb677683b507622a02776ca83076e2d9a775c0ab1b713ba605580769dcf00840184ee5804235fa771c1cf14e505be286816e9dc302046dc416f802e2a040048013145e29bc1c88d95082e2a4c283810114fa062c138816e9dbf181c2a984789dbb36dc0068eca9d2711f474942cf837e01bc1674edb867a12e4073812e859f089c0efc32f0afa36420ecc1df059e0762609cd57070a304a76cc4830b4e18547088da09dab153c1d54eb78632187221bc43708f1381e75b8e069d57126c7554ecb89363b2a396c2f7044a3b52374c6e90e5908862e584b70c6d087611082e304393b5e23e8ab10e593b560df81da8dd30e9c3744ed38966193c768c3430c713b3e02d8db69d9b123c259864b09993b2e18c811e9d930c646db83cb0b253b1e038857d04153b1602d811c9d8708f4053821e8d2f1c2c34b4ebb891e3aea6c9c57d1b2618ba760c30d1b953ae625783310b7e3ae2741ce830edd3afe19884af0c59097612e86e49d7b0ce432683589b130cd411f83548d230c046c485a70d221dd47564ebb8cb2372a2ccc5990819353e2488d4f1cf9166e2cd82589d7303943178d8d024d39f63298e7c9d6f227c75b865b027e27d275bc89f02761fc46b588fa9d6b0b1c1ac4d6b859635aa759c5cd0c6d3ac634c86c08ce31ae433881149d5f016c6e24ead8aba121430a4eab8632372a754c4850e593a9e2d38d2a9d270e9c1df4e8f89621332746c6550c553a1e27f8e609d071c6420e4e5d8f021c74726c3ef098138f617f85a70c2138b663b84349b87095413d477388d60f5a374c6e90ee5360e1a88d9d0c2535e618b8655091e1872695c2ff0d9e184266fc491023d31ae18a8491186528362568a0c83d736dc24d81eb1b950eee1848237077530d602c8db698530e9c1f44ba389b230a2558c7730e3a1302506c071024d268e19c876d8ca20d6a394c33305820d52389ce3d03ad10862fd85bf04a61082387c33305820d62376c30d08251b9e1a08d788d9712ac1d386ec8357131c32d81aa8d7715f431641ab83560c2461982450d961b9c1ff84130d761c3c4fc8377088a2852387c3090d9616241ae844501de1c4c09985e10e1d1c4e077888b110a229c2be85bf01c2178466f470f90960ebc43480dd0b7e337a367c6cf04d91bb6316871307d11b2e19c865306b506ae32d81aa81af035c08f46bb866e0d6c0568ce28357131c0d543af8afa20ea0eec55d10dd06ae1fe83ff088a360c0ee830708261aec0d5894b058e0d741ac80ad01660cdc19c81cb1156286c2c4886f075e1b2c0268c34835711141fe83ff03ba0c1c20986bb0ade0b1c1ae8359015a02cc19b8339039616240d586ed0aba1c1e49d8377128d1bb6376898106ee25c2376c57d18ea313c0388bac835722b44a6898b10e201c40d546cb8afa262235dc3070c5716cc30e41dd83ba0c3432c848f0c3a17ac1ae83590166091c19b81cb18a116c62d8861c88431bb43174413847e0eee19a835a8773108423c41dd87fa0ffc0ee89ef06ee11144ff431d892239520eec3b91a560ff42b786e7074e07744e189ab1436094c17d831d10de12441858121023e029c05980c307761b2c32d82fb14360d6c1ae8335066e0ab44c48589115609ac2be807118d6073c63a43bb865617ec32d835b066a0cdc4c488ab037e042c372431d87fe0fac08883bb0896283216ac5bf0c5507761d383b91a560fac2fc84850aba0c0c0ee89ad09560b544218109009a0efc383870f0e161bac3488771022a1854209844b13450b5669583b903ba157424283a707fa15bc1f584910616048401f80a701660efc38587710e5a18f41ad8335066e1db444441dd874e0ff42b783ff07d607741dd83a705aa0c0c2ae8485009a0efc38786910196045216ac44b10cd0776181855d090a17e41f584910616048401f80a701660efc387870b0dde1aec3b886150e5a18f41ad835d063a0cd42c482d505a609840ee42d58e5206fc16a81db1746080c5584729859623221dccd4f067212cc32986371a560ff41ff83eb0b96112c6c183b90d1b27c41bb8a0887730e9c24083bb1332210c4d589a706c604242fc855d094a102c39483b88777120417d83bb0aba169c30a87710ee61c2c33883b91b120d8c42d43bb890227dc4378363009a362434683ba9b130bec240804d01a204526c1c9ef06ee27fa6bcc07519c535ae123835c9a9f194c19c849106160484059835a9a5722fc687c2470cb638b2680c075043d32ce6d686de8d1b1c2c3464c778e4e1e02628c825026621e2619c0590241) (q (ReplayFast.packedGroup 6 0x11dc1b083d9003a29e459d83b705ba0bbc0fb804f148a2bdc1db84ed02be1a8c6ec838506cd013e0868831000e044c561401d85ba0bbc0fb847708ce007454580c107b22dbc1bc8a5900123b8c027803502c60e7c5c1416381320ecc3e6404f809e2acc7758b830766031e1c08936809f002458384f502ae001c56a803d010a009c089804f0cfe1a1400186a3018e058a1bdc10f1c0d008e04a802286f300740608b6f151602441bc8b0700260dec5c887530722043c010851100620aac03f8df30e962c8467a821717491d4e00e80c116de2a2c1bc8b0700260dec5c8839109d2252c559437b96de0e145b78ad506f619dc6e48c650bce2ea21bdc0911dcd0de604881910d460aac010838500610306005801514b203f456a4077807a0214028401d85ba0bbc0fb80c100ee074423b84670ea600741eb8a51076a026443d401d81820b7417781f700ee074423b8467003a0d841db83d9021e21fc086883105ba0b9409c8137127e24b40b7c4cb06b5007616e82ef03ee0074060875300ee0744086816f149a00541ca8a35012a044c3cf810f1c0e02dc77881fd042e0dec1bc8a4102e61cf40af475380ee0744086800b000e1d4c564809502261e7c01988188ea7119c23b800b07b2074448d4557821a1d4a03bca2f001600240038a811dc629cc2ab8a870bce29bc5398a8105ba119c1758473152609fc21680768aaf13b439786a50e8e13be1c18e3a8183030400e82dd05de07dc233855714da022453e8a8709de0e1454080171dc6179c2f68621152620a454b44ef811229f45438021006219dc6e486a515f629cc2778ae695f7005c0098a8114de31942f38a928aaf155c541838915c92b9e7718e0514e52b96010810f00fe085c53b8add8a3e37ca2abcef1042e29dc7778a81002a03f453740c1803a024406080210aae29f45568ef103fa085c58e851f02e637cc35483850d4a2dac0af8017160529f601084e507163a122abc0210122074401e8a7d0aae2dac00b801516062b440ab815f0d361a7c0018683018a013a2abc091070a155a53ec4e50716252e2888e3492370edc4a0487b817e1f32060c0c109de3b9416e85e703a20bbc0fb838510f62ddc00a8add0be604045ae487b88ce0b7431088290be60b740ad82eb04f221ec2f68b629053182c4a545c1869624ca060c1d105ba0bbc0fb80c10b8220a400b801302d206942f3891a9243043406588309237119c23b83d905ba04342398621085a246c48f8831128624f42d380d115b9246e1db8b4916ee2b241338924905300b4362c5f303611b0e1b38e19006117060e882dd05de07dc45f4397882e24f2060c1d105ba0bbc0fb88bf003a063c0608135821e085c03f40c1826a02440e8802d153a030401e86c30cee1a0402883b715fe0e5c2e046c38036246c01845c1805a0eb405b8402826b04d40c7819915f504d600e852101220b7417781f70846061409a8017050a1c0415e837f15462d242abc3b718ad04d62f98afa81830b7417781f708ee119c1eb80bb02ee0ed43e64077882e09a4490401d85de0b9400e821f03fa0b740fb810f00ee030409a8557145e002c0048a811dc629cc276822f1c0a163e35286c48aaf074411786c50b821a94740815f02df05bc00b800b147905be526800915fd04d623b8467151e29740e8800b07b22dcc1db88b700661f3203bc2ef05ca007410d81fd00ee3b8c09a84ef1c0a1a7c363822f05de0b94770821e80ef0bbc172801d0436087c16e81f708ee119c087801707b201dc060c08100f101de009801703fa043c01080c102de14640e8822f0d8a17047408ac901e604045738077169114661c28a8082df005c01886770cf23724363822f03a22a045378c65152605bc2f38a86818307f45478b7303a20edc45b818f172a0e4406041359dc629cc5858091045e1b142e08e8115fe005455d810f020203cc57d8ae500ef0a5c074401d85ba0bbc0fb86c31dc63bdc03b81350aae28f4048801d0a322bd200ec6c300ee155c09a8a3d01220b7417781f71dee3b8c2c78829030e00740cc8afb14fa19e43638349046529f60488ee71237040455d80150abf0e1457f401d947a02440dd8b03052e2b9400e855f00620e440798aff002a2aea2afc50d09ca0aac3a5855e9053142c2928b03004213941c58e948b1f043c457820300fe2a722abc13500ee0b7417781f70d863bdc771810f02be1a7c363891b0aae01fc5184557826a0b7417781f70d863bdc771815f0d3e1d44363891b1d0201dc087855700fe2a9a2abc0911dc60054087807f05ba0bbc0fb810d153602dc089879e89f33bc405b413580ee0b7417781f70d863bdc771846708de11dc239855714e628bc2778e050d36162c09a84f914ee007c67e44f98a9229cc2778e050d4a1d1c34d815705ba0bac4148a870a4a066453e85170cc2163c27084f9152609e443dc265124920a6286855f871614d209ac2dd05de07dc0878ef5115d01de16e82ef03ee1b0c77b8ee300ee29cc277800b0a9204340878e050d3e1d44363855f1dda3ba45368203105221ec09a822e9dd3043c774407788ce11dc00583d905ba0bbc0fb86c31dee1524771810f00ee13bc0af869f0ea21b1c740855f1dda246c7748aa69237080c042822e80ef002c0878aff076e246c45b8203006601dc54e4ef79dc62c2c2778a8f02be) (ReplayFast.packedGroup 6 0xf9c51840258032006c00084f7145e01042b7856b0a8e136c0128a4d05de0b94028821f0b4615140cc8a2f0032063c51e81cd0bc607da028c3ad03063bc40c78a31147a00f404281cd09ea31746fe8050804b293452e82ef05ca00941428a31043e080c2874285875a145c14281990a8a168e1fd8db8850b168c0c782848b47292453084f105ba0bac51e827902ae07341328c5d124e1a6c35186611bb2168c1b5450f94c20b741758183031e066451e8a4904f207341328918804b293453084f114ba0bbc16e82e508ce0bac2398a41043608047788a31010a00942ea80130b8628d4216827b0a1e29222eaca41147a317439e8cfc8b872984526846708e6004c0d28a35085a151420b83fb0fa9170652482dd05ca29a41ab834b12d5143e20b826712a90a1616e82eb050a004c13d41f794920b741728a6906ae170209ac5ef0bd2187200dc0010a9a07dc09a801a80830b7423380408a1b160c3248eb2826b13dc2b5852105ba11bc17284670b06192430e85d50c6d006e00081f70a1e009c00c8a8714aa2dac048801b1606064427a86a305560e146bf8ddb003e2ab409a8b1c803729542a685030a1a006c285852900422c7401886751be61cc200dc54d0a0639842e186c3003604d455646c38a0639841d6854d0ad6143c5b5846f05ca00c433b8dc906ce13c45cc86170b061b0c31b45c3821e170c70347318b161cc455641f780021534013801905de0b740f885030a1a07dc3108a87002e2dac281809110522e7428d8021021e00c433a8e0d0d560de43a78aec90530084048854d0d870b7423385db0bae2e6430e84f10ad20eb436146218bba00042a6846f05ca18842f686368c4314842c145c385de0b9408783fb0b0e01e410c41f7804e000416e82ef03e2295429085030a9a0bac239839d03ed143600b82eb08e60dfc2e1850d14a9170e1c2837f05d611cc5b5850d8a4207da013c00105de0b74013850d0c42170c00b81f10a1d18860138621070e2942310c38b004d1436013838b0c4200645178a5d147a14342758c5b1d39188601380170b870e2c118c383149908be086810f045e08c431081c9009a2eb40a1886c804f009c00c8829012200842e148298032246c414450f8a02143a214c42906e9246e0408db90e7523763a98afe905320a42888021002e3a7c540487b813e0244541482994e61d4e0108e9a8e7702240488a6c8cff02fc6dc40278032009c51782dd021a0b9408787030cfe29a41ad8095069e381c701889910ae0ffc09c89e28e0729741ef8a508cff009c52e83e71462043408783df1b7229442658e0707f6188433f8813027e21b233fca2f05de0b740268113146a05244a4801303e11886086810f10c2228409c8a00804f000433f8621149a28bc00c854d021e144439d8a650e0620a403f8a31004e1d4a414c7530056009c520821714611d4e08786ab06fa28e43a7c42f01d51c0e27487030e0a3724352874b06ce3a743ac83ad147a2984281874e8e77149c318467f800215345178621149a13a400c82dd08ce14446d387470e8a3724352858b06ce3a741d68a3d0a0615a430e85d70a2211bc17286370b06162429481fd148200ac0b946678c6e160a310ca2f0032005c51e85159d3a1a9446e450f879239821bcc02106f9013e2a68e228033006459b804f06f20e2c52243b589b615b21bcc00b07062cc2027c019166e134c53c8477021a119c1bc800b0012001c0278b3115ee2b0c59a83d31b2e0ecc37f866b02c2032c410803710b10de600c8b3709a629e452280211bf60de41da8b2c89a713a42758b31002e2bda1dac3b50bc22d121dac2ab0e960e5e287853686f30aac3a586770d4a0de439d8b3086f3005c00a8af70d0e2b0a027c10f073e381a020c5e7009d00660208b3114f20bbc17280190a42149459f8b1304360de45228007072d0de6015810f070a37fc550401980822cc400084f705de0b7417584730032004c0f88af702ae13d41bc8b3f076a179c2a285dd0be633bc5a08b45165a151c2c885151cca19ac26943b5873a0f7c59a437989ee11dc233854d06f215b41ce83d280330104598800109ee29e40868ac3076a15341bc837f073a0e8c59a8e0b148a00640108093076615b4018816d02ce19dc46788211b9203441b243b580820e5e59f8ac316620b7423782e508ce0bac23985e70bda17742f98b41085a2d1c31c8b45165a09ec20b862504ce2692020c001002e00541cc804106f22cfc5618af705ba11bc17282eb0bce2d0413f85ed0bba09a45a38639168a18944d6437989ee0bac239854d03ef33bc2a2415f85ba119c1e485e70ade013e2f6861c80830bbc172810f0a42149459f821b07ce2a8200ec5f31659000616e82ef03ee007459d8a79009e2cc400b8af703aa0054561800b148a057c34f86a30d060aac1bc8b3700822cd41da809307260144000803080832cdc57b815f0d460aac0ea8157148a04341ca8021071600c441780c50082199a1bcc01714f2005416e82ef03ee2bdc59d81d515860b7423382eb0bce17b43108b4104fe2d1c134860b124d013e00e8a791676013c0ea8af700262b0c00480fd1489013e233847706c20f6400e8a7916760edc16e82ef03ee013c0048013148a2b0c1bc810116590de61bc8ac304e2248448f437995860d842338473168210b41cb404f88ce)))) (q (q (ReplayFast.packedGroup 6 0x2c1e980510766085c0e68937006a058a10bc3e1153905761c0800b00a1034616e82ef012207c401280030032000423b846701a204d4310800b07a605741c3838116d5057604c810d021e381c09cc037006a1e743de804d0f6d04d617782e50509034653b8a7301a22a1c02080c881a3147c015810f070e0f743a2858b1ca205ca05dc1cd15fd0246004800280a30f84553404587c229b2012ca8300320254012800300122a0c001801905de0b740f88177039a04340038033159a010e0898818804f0e0c70340259b722c6c541800300320bbc16e82e504322aac0ff800903e205dc0e687c480070bbc172810f0006010c0128b87004e086c03f83e71555009e001804314a2006443d8a83004e04e417782dd012207c40bb80bb03322d34022802100a200541c28b66817705dc0e6846f08e602ec6f18299087e2bac5c68433117502ee0bb81cd05ba0bac5a685e7171209e413288b080a307340188d7f0cee13d43528b671d220142048c0190006009c09c8525004a0bbc172818f030619fc10f4025817600042a68019004e000c09c85210b0e010c528802105de0b94012821915ba2c6a012c0010032009c001813900860bbc16e8025012207c2012c54d09ee00942b540918a4202445288013008902ee001804314a20064013813900020bbc16e838500822d9c00b81f0808703440218019004e000c09c800107da04d40ae83b30175057601083df07c22dcc553854d0a42161c10b8add162d04d602180d107da0064001887b075a009c09c800105de0b7400b81f11cf2032423b846f08ce11cc087802107be0f845858ab5039a01fc01881fd0d91034602183ad0032009c001813900020bbc16e8a2f0766293400b81f11cf204d2021c0010032009c001813908ee119c02180d1147a005c1e981351cf2059c48140d18086034409ac3df14b9034616e82ef02b607c400c8001004e000c09c84f70a9a148473c856b1c1600941b682dd08ce151409a81b0808313dc02040438712010a020c54d008215aa021c043017503261ef8a8e81770f7c54783e115ca29b2021c019004e000c09c800108ee0bbc16e84670192056c00d81f100860f4c73c822e8087000c021801901920b74177815b03e20d9443d810d02ba20c43e68937017600541b780d11279057616e82ef02b607c400c800310f6043400a836d06e61f2c417893901760346087802107be35fc01884cf0cee1a940ae807f1be6034455f8ad902f2109a1b2c8b7116a0db470540c98032000c013813900020bbc16e836503e213dc1ef8b0b0a9a15ac01280c886cb008423b800308ce005c1e98043003221ec0138139000200c41ef86770cf21a0436380770792063c1b281671cf10f2623b800308ce0f4c00c810f0f7a39fc05d436588ee0bbc23782e508ce11cc087821b1df108be1ef8b72819300840644043845e19dc00c81cd0392000c0008027027213dc01083df00862c2c2a6856b004a032657a83e10a3e37cc54e402585ba119c1758473004a388a021c3df1b92072423b810d08de119c239801707a639e45b98367099e13441f08013156a2b646f98b23031e208402180c8845f008400c800310f600c209cc477021a119c5438a5516fe21ec1c48021027208bc0e68b03002e0f4c1d28b6b10b21e44021801315a2032433b80308193372433180c906c908be5438a5516fe21ec09c838908ee0434233822f1606005c1e983a510b224dc009816d15a2032c4cb422f827200841c4810f07be00c46bf8b950cee133c3408077155a37cc03f8217163904e60108389021e0ecc5b580171606073401886790d8e0f8473f8aac818b16ac30e401b871e006a048c4f705d611cc2a684e10bd2177c2cf4051802a2b32022cacd02022d32012c5ab0b3e176430e401b832237046fc4003804e009452a8019150e006c00082ef05ba0b9402881fd043e02442808017079207c400a80450005024652a802101222dac1c2837b0b4636e41ff80310cf21b1c1174051804e009400d8b95021e0f9c03f8aac808b0e54214400395a22c0c0e6815700420b7408682eb173209fc279826918ba247c41580c50d36011400140258036006400082ef05ba0b9427b802503e204e452e850f0a2e063c0284517873a1512287ca5d05de0b942928a41043608042f985ed0b8104e616e82ef004a07c400d801905ca04e410f8517073a143c3808ef3118d14661f38a9e8a2f006c00c813905ba0bbc01281f100020dfc3808ef305ca087c00b84f705d617cc28785450a4617b4152816d06ae145c46288c1055e230a28bc3851691143e16e82ef004a13e60b381f0850b086c778415f89ee0b74233854509b6179c2f6861d0ad104e616e82ef004a07c400d82ef05ca043c03f821b073a1c02012c0010032057c012809b003600040af8025050a145c27b801905de0b9408784f90436087c29287010a8a066428785ed1b720ff4703810d021e14642af81cd0baa24c4416813910f917561a4834f16c5143e16e82e506a913e600d80190baa13e477882dd05ca143a2eacef1003202dc2e1451780320bbc17283fb0b46087c39d85170b871f643f58547844a1f3a28bc0190e760bbc172821f05ba143e3ec8ef30a4a060c0cc8354826f0434087896b110a04dc41d4285800207de020856e804b006c52e82ef05ca0094028c21b1de2) (q (ReplayFast.packedGroup 6 0x41e00086a5020e2b2457f84eb02c215b413484ff16ed041e6e480c789d2041c0108511006219d41558e0d0e960df406385fd0bfe28840ab866081930084064803105561d2c2698e3a819300840408511144600fc083810d0022003c2698b3115ee032403381c90e5e1a6c3518e0d1bb20df41b383a7094a0fc474440c980222cc4288800107962cd41cd8da68183000c060808101922cfc0108511144600fc0008107021a00440078b3115ee0f7c59a83cb00ce0724397869b0d4638346ec837d07ca0f8c74440c9810211dc237846708e6022404f80c91b722ad2064c51100020434064809900ce004400781c915fe13ac0fd40c98a22008401f8107021e33d43a387451b9238341be83e507c63a2403c8a1c8183000c0108511006219dc33a82ab1b9238343a5837d01820322063c4a50a2213a46f080c706cd032651484a50a2200fc0838011001e2dcc58584e91cda3784063c3a71cf5030667a8011001e237204cc3cb079e2d9a048c46f05ca0bac239859f0c2e18da045c4e906cd006e2f5801a81072d641f38aa2803717c430e400180362e0c0008091004200041bf810d021e020c0188783089e0002041c083160e000400d8b83073a2e440608b6f09ea0dfc737408381822dbc000801b17060e745c884e906fe14443a080010106002452c802106fe00c2041c00914b2003c54580810106022a048c39f14b100060608b6f00022e441c1837a811736e455940858f8e01343ee400180362e0c087808b14b202440878e0700362e0c000809914b2021405dc0b5007502661c28b6f002a17cc56a810116a902460088b6f070a381a045c47708ce001400080b500160f642014085835a010e00280028037006c021404189ea1a74702401b810a2cec00d8a8b014a043c020821300f90216042801b15160fac17782dd044607cc04580a314b2020408783891c0e02440108031164219d47068011001a0e9456a810116aa378c0cc8af108460a6435584108123006c54583eb05de021416e822303e6022c0518a59071200ac56e408b88ee0434233806700220f42042c01b001e2a2a021c3e1156501061ef8ba4803700fc1f08ab30116006c0428b208037006c1f5847708ce00fc1eb810d00862e44000801703422dbc1d9882100260102021c04314b2024c00f80310cee372400d8d97002e2dba00dc04314b2024c1f08a27020e2c1c00d8b91072613ac0488b21003e3a5c0188e1d03a502461f08ab3007e0216000820f1de1006e583801b16de0214045c04307122962042c10f0732381a00dc04314b2024c1f08ab3071e006c6fc8b3b0dfe39a433e8b21008b007c018404387c22acc01f810f0e4a0002020c11315a900de14b8180806b2cd45c38cfd1635009e24483050c25009623b846f08ce11cc55583df15690066318835e80070094001839f0006002c01382ef05ba13e40018009006a000400180250016009c00c82dd021a0b9408780371c0e02540218045039a01040038abb02261e6c09f813d0f5205bc3d24041839a02ac54e8383160601041f38b0a808b00cc086810f0f5a04cc3cf4043803202541d68003004a002c0138aff01763bac17782e5154e01dc34286a31d3a2dac0cd8219162e07fc0484037804a000c00c810f1c0e00dc7748a6d008a022c02140458006002c0198026806f000c012800b004e0bbc1728eeb0432066c01b40438006009400c82dd05ca3ba45368043040607fc5478a771c3e0d542e14043821a043c3d081330f5d00de5408383150d00d600180250016009c0198402804f00dc001801905de0b74086810f0012001c0f88045017600d45398abb012a044c013879c806b000c16e82ef001207c40228007003200d40e68a6e806b0b741778003001207c40128019021a010c5408035073e00ea01ac0370006043c013c035004d0116086810f10e604cc40c4043839a010a01bc037150e000c0228113000e2b42022c037150e000c00c82ef05ba043400481f11606073440c4037804a000c00c800105de0b9427b83a10a8a1484292821b1dd23bcc46440258006002401b8a8300320094063804508462aac042800300162d9c000854d08ee119c1e982ef05ba043423981f1050a22dc0038139116a0d8c2b688b909fe10b2022c003004a002c01b8a8308ee119c1e9801905de0b740cb818d03e20a140bb8b4d05ba0434175800700662b3413b855704c620ac02487c6806f000c012800b003200dc022819b031a02645b58b030766073427a8e05070237041b34099870e379428a8afe808b01141c38019008a009423b84670006002c1e980c7084600dc04c82ef05ba00240f880c91b2e1bfc3358e9d042d0326004810d017604e445a40458002009423b84670006002c1e980c70a520614022842307c22ab2022c5290a9a11bc17284f70a1a15a201bc025018e00dc2118044806f000c012800b1502043c0cd8a87071a00dc70340c782ba031c5bf8b870006002c5b3810f07060f9c5558079006a381a063c00300120064001836500160bbc16e81f108ee119c1e980c9045e0ecc0b18035018d0d960048285019207341ef8b0a850b2a0c0e68176817702ec540415d80060e8c01285250006066c6fb800081a3033c76c40918f8a00cc45740518c921872012c02501a2011417780d108ee0b7404881f1004a000c00c846702ba) (ReplayFast.packedGroup 6 0x9f2050c0170531025604a8c41012e02845df44258a5638c403143b9884a0ee235cc13f02a6052440646b58a020dd2332c4bd02a619940a487a485330c3c008801505311aae23f847d13a5024602d80908d4312f4715813f02a61eca24ac49503191a7609c8e871d551a166d586128d03094c331435f86320d7a2d7c0c70616134c1a284bb025e0a6c11080ec812b31045e1809517dd02762d78097013a2f022d7cc43011e2fea2b2c5650b5e186a33fc6f5026918ae315814f13c519e66ce8e0e8bc715f42f1462b921a19e4185862b1c6519e60a2886c80cb0c5403245478656151a169c33305a5124e1868333092519de1868250840b0814681426d85ea09b2335c2f90c25185636786148ccf033c6d04663837e0bec32f4631861636f230ac2ff0c29161634a86cd04d91176158826c84c33aac09c83190c02043419b84d31d960d6c15f815f0476090422e41d78d6a197c13081d68a9b36cc2a685848c5f36b437c462b866e18a616583588acf285c2b3894881130c5c04440c5862e0312310c1f10a9a185e28185688bff173431d45fd875211e2147c2b1051d17be12b82a48bd308d40bc833b1b61178e19585470b7e038471745b18b4e120c0678d2a84d70ac41354547894e151a249c65705a70b041ab4251892616c2104c2d304a208222efca190afa26122c2c4d50b0916d607085b48bab0b0c15243d187a2082a2e0c6510c6d085610a8e8a84130a940b882088b6b0cac2df8e2f026916b600481f08b530c4c31545a3801e003413b4273862609cc1ac43058afe0c122c9c27b002609e22b6c00904ed159e2ae8a008abf113420345579a3233940ea8c3e8aa3140c2b545478b7e18ba167c2550b6a16b4167453b8c0e396a291c21f043214a40c24051892e0c4c2d9805084e709cc09c435f89363aac1af854d0cf514662d986490271145e25385158b7e04d420580e11c59143e13b850704f514362558d92838f071c179445d8aa20bca1dfc1db1d4a1ae422e86ef077d041e19786bd020d116e3288426886b1294388872107d30fa422d843489f30cdc6c7427384e63b2a279c1c1046a07ca1afc0c70cf6149c1af44d3866e0d62268c5290b09133e170835888df0c3c069805f0235119e002800702350ba617481f088b309542e682a48853363475f44278b9a031a20ac6a10b51104625d83451ba90f9617181f887c712ac35d43dd81b60a9a1d1c4610ee5070e30381c305e5041e083820880cb01941d143d1868a01a43a143cf882e36521e6c4d51ce10f2e076812e8793172c20a43c78bb60d921d1c49902450e6e1888162838f0ea40e34399801a04820e2c1c505e50dee190837a872f04841cac00d023d0dee18f895e85330a6413f436f80f6363a1b2c4bb068a18ea182c58109c104de24a813685df01a46c742d58d6e1cb206bc31101ad0b3e270828b02fe0a9214cc2e903f10a2e2e385cf09c10a16188811e84df144c7224231870e3792064c337019108be2738396806b13cc01a42298452151a068c2ff01a1085e1f78e92842712ac16741eb862e07aa09ac32b0269030618980c083f700ac6df41f7890638f20e9c30d1d7906661818eac831b0c5461940d7892a035a014c0290d5505be19b8ce282c70434395415f84de165a0aec30d1d7504e624d8eb6826f035408f4135894e0b52089c4b3067e18da083c7770c5a18a422c828b0dc90326122835a818f12ec1a28636818316cc30d40999b1e381a048c499024102262b385928107172439f4067878e0f3423c40639c7204ba021c01f1b5100d61348160804b385c0b9401d89ea007200cc019021e00d40128043000600441188e06804b009400c804314a900d602180250032000c52a80630a220064001837f072a293401a80190006029c51884e900020f2c522837f05de0b74172800d001e015451a8a3d0ade019c53084ff0c2e39841ad8a5d043e080c09b406798ca09a429d403589d200041e5810d00ce003c0e48a3d0eba00d2031c0110749009601285f300320e8c1cc8a4d00060dfc2f3800f149228f45308e650d463764632800d1469009600084f700320b7417282eb004a149438085450bce066c0cc85ed04f229145308a3d14d229241ab82650696264a012c00108de0b94012854d0a4217742f68666806b13d47024025803200040018005018e1c0a00ec3671b82381200cc003001a006456180990202007200cc09905de0b940128525003200d410f81830332020c0808003001a2b641f38a9a806b02640018db900aa015c0fb80008033026401285250006000427b854d0032388a012c0250006000404c84f7006a2c8c09a8518804b05c40018001013213dc01680c1018e009401ac54d0a42138400cc0630a9a0b74233858300320242012c171026a009400f8171011200c433a858b07c200d2063c003001e0f2c1ce80c68183000c0078011005a0dfc06083cb018f1b140af40c1870a0e245b340638ad2018c2b5409f89ea315204cc099071602640018011070a2daa04cc09900062cdc0088b6b001a2b4404d80210062040433b8b511b9231942f58b988133000c06080c900021534008800f018e041c1d681131b92022c04c8aff013e1d4a063c00f002200fc0e481131b921a943978aff0136031a089c0210cee1d52083c00f001a004401f810d00ce020408386771dcd))) (q (ReplayFast.packedGroup 6 0xb9c22f4275804a15045d0408b811620aa0b5c39f0175022e1ce85070a06138c28d821b01162e4c5b88bab0a621d1c6e4850b00262b5a045c39d0a0e138c28d821b004a15240458b6d16f214c42c887470f121bf2045c21b004a022c22388fa8117141c28184e30b720e7410d8025011609d43128ba10be22d4c009816a8a7b060c152408b8a92146c16f86010c0614c43a28e0d011619842c8853d0b76245229ec9f306f20e7c531408b8a3614c43a38dc90f261e5c3cc808b089e0eb42ae857d0f2a10143c5878d029208e46d280590f0d0e761ce83cf804a086c47d437f8a7a138210dc02506fe00241e784fd0436005c2ee88290dbe17b4416858d14be16dc52d85790bce298a2dbc6070c0215a22bcc6250af11636004837f0436005c1e785ed105a009427e86df0bba20a43038601070a2dd4312858d16f215a42bc8b708b1b179c1e745798c02180c3058a1a8a83189413ac6031229086e00b802506fe0f3c27e86df0a8200242ee882905e20b7c17385ed06b620b438085f31032086c13a8603070a2dd45998b4b0c4a0d2c478454188ea119442c8533801e0f6213aca5f04ea291a284c47508ca003c1e943cf879e0024284451387160e0c527445f90b20d52207c3870716294a1e7c009071620ba150c7d516da0e045c04275840223220c4cdbb18c905ee5a98b4b16be0f3c563416b97362db45cf8ad30b2219a204dc6030b05009613a8025031e002404d8a570a22005c52784e91c861814303816b001200940c4818b0136063c52b8275002e0a8451d81a114ce103c2708a4f09de1d142748511148e292c16f82e70c0605ec0be852914be0d541a4845f0a261e3c4d9896f0b7a15e433045138b7e15f44ad445f93c215f44b3440f948e292c303860505be0b9c30184e102f60d541a48e2314be111c4b1857d1391068621d81a0854305ac13a80250012026c30386050052299c29584e084eb00940c780091062026e012818f0136062c138c10316a5068e30386031cb1026e00b80250316026c0d18b4b16be05a415041a381360e2c28885f704e209d45158101034509d6150827506fb0e2c28885f70202287c0d1c4ef0e8e1d146e48e0d0346022c1bc8481081610741d384a508bd0a8628386050c0216dc20784ef1b76068a138c10104df004c56541a18c0a180c29582a10ba506762eb8b7a813700940c5838b004206243ac874b055600c4081809b165d0096004802504de06745218017163206842f08b28834317ac5938391045e1d1c6e48c6500262b020cec1a1001209c43a2858b004a0674523802b19fa297c1be81fa8a170e0c632427183420024012826f0a2614cc27385eb14c5068613781a10b161d141c5853904dd068e274839106d10686137838b04de00940d082710a821ce20d0c025033a09bc00b850b03461d2c15581a08a83007c012819d04de005c285874b05561d1467b8e4f1551068e3d481a28a17144c59984e904e22d0c29b87471b9231940098ac484e313a4302860104e2141c2db840f06d236ec0d1437d83fa38da137c025034a2c7c004826f15de0df4284c7ad002e2db21bec1a5051a17845cf426f804a0b0c0d28009033a005c0b941a1813601120b9ca57163e2ce43d9809b008a1f1c33a402584de00940048a5709fa14fc4154025804a002429781b9002e09bc5218a4f001213bc27483830056147453385130c061d142c58e0d02e61d341be81fd050610bc2c68a5f07ce0f7c51981a114a509be08180248127040456d4025804a2d2c28480930a7e2d4a049c02516961424285800914962c5400f852f071606e41378b4f0a721d143a5858b055605cc1f081fd154a398c53f8093006109be1c586070c020a04137885516ad0a0600f86030e8a162c0b981fd0b122d6c1f38aa5034302b43b04025962a0024525851f070a06840dc8b53004a2d6c1f383df154a2d3c0568c591b4d0096274800914960e1400f8603050200920d0c00914960e1458a82f105ce068427e8b2f10561504290821b16b608044b84873876e0d9a42cc6070c0221560f385508ec7367c24087629063295c417c383002e293a416cb7d070a29aa415c6070c0a1382414ca67070a2dea40cca43070a2c62408c4cb06aa1972406c38316f51ae635c880d027a04cc42a480d912e051c40847d5870e0e0c5b447cd95de03e45a947c79c1a1f1a3e5c28918bd1f1e6f487728f8b2b4c07f8b528a13181c302850909c11ece5b687ad870a295a3d4c4e909ce2de239dc30d0e751e9601580248467163c11947a1825a381a031c29700c51e7e400855d0fe913be27484ee8f3b0c2c08d40258a260092189c313091e3a322e0c3390b811e4625a8337025d1e0e02d83d48ee7147c712475d84d2324a3aac23f06b91d3e4d685a7141d1d063a088fa8e870c1c17083588e8300bc3e0473f861a186a39ec65502711cee32c861c8b6b094c2da4731861a19641ad472d8cae3b0233bc6570ced1cae1a186348e4b07dc2d38e828e070cc409346cf87161b3a22cc2bd08b1159618b856489a70c2c26943e3865e0f8a064c309019105d6015817488430cac21046f58a7e33ba308c3030c211bbe75487c88d9f0e1468f46c98c261dac19286f306a11b1e5f8838317d90b8617082d704f11b1623e847b13951b0e00b8375002a141413e46bb89463b5a14cc169002a) (q (ReplayFast.packedGroup 6 0x5640458b1908460f84554417182d600ac03b8b6d09ca144410d85350e8a142401286070c0a1804301817116f6022c0ac8e2316310566706858b02b2317c3b985bd0b7e198448b855b120d022e0458b6882e301dc0158b690c0e18142708527011505ae03b802b09fa2da4303860509c21484045c3df16e901de015850904360094303860500ee05ac27e808b07620dfc479408b82d6022c01580250bce030c2328471085a2e2c20b890882d701dc0158509004a05ac0b88b8082d701dc0158509004a05ac0b8c3b1120505ae03b84ed0056086c0078a8503f621ca03bc02b0a12181c30080770c2e2e1203bc08b005614240ce8077031205c40b58b928313030c01282df08ca00fc1d9812311fe03344104077811600ac2848077043608c42778189034501de28385eb0bca179c108823100ee003c54640778436009430382df05ce1804301800f0ae229fc54c81e700ee29ea108c21b004a181c16f82e70c02180c5c98b53174215c40f38077167106760158509043600940ce802504360fbc226844b11f107ee6e4874709dd068e0078a9482d7003c0b5419d889a23ca045c013011505c630386010c2d01de1ab834b00ee113c472416b89fa181c30085691519022e0158509004a2b3c0b58171011623fc0128601120a086c47986030bd62b7c2d388cf0be2113c163807715c505c60158acf08ca11c40ce842c82d70ecc0b8408b80561424567808b02d606762f38ad3046205c60078a7082d700ac567821b004a181c30282df0c020bb456f827b02d6002427083a507be148456d408b804a0b7c232860105da11c428185070a1e2b5c56f842d076223fc48285a7119d00ae1e7844f005605c4045819d09ce144410d802505be0b9c30086030a6e1d2c15581a30042040c5b2807700620d5c42c8b570c16054448741a3879e113c015839f02e2009416f82e70c02180c535835900ef377c03b402b879e0e7c045819d09ce05c4015821b0bee176c5168b7b16c2299c27787470e8a372470681a2833b05c41ce800902e709c452b408b80560e740458b9b0bae2e7a045c02b011613a40ce87a8811705c4015821b0bee022c3a387451b9238340b98b5f14562de40d1800914c5068e288836901f60de41b3840b094a0e9c3b1417382e200ac00985d716c22b84080800914cd022e288808a82e300ac2f581710bc22ee20b8c5eb00560e7410d85e1173e2dec28887a90a621d1c6e4850b00262b820b5c8fd11ea169c466408b843614c203bc8f111d618fc477402b8436181c301808b00ee05ac0158b750bca17c43d48e5902e100ae03b85f102d601dc045851b04360b7c17386010c0600240b984cb0cba0d54108802b162a292c14084ee805713a40158103148505ae0b5807701160e7410d8025172e17c45a985b905ce0bb40d18b1f054a38220b5c077011616e41ce802505ce180430182ed099617941cf865d0be211341a3816b172e2e6c52b8b5303462c7c1528e2705121ab447188df0dc6169c15b416b80ee17c41cf808b02d6181c3018e5902e7297c0818b5a82d701dc2f287a90be20e7c045821b02e205ac71b8b5b00562c920b8cb1900562d2a0b5c1fd02d6290c0818b1482d700ac52580430b161d14277402b8056147203bc08b073a0094300860302d607ec5b68b9700ee2e4c0b88b39042205cc1be85eb1736182c50d844f088e285c50986430b7e27a416089c286fb2c7c2dc82e705da2d4c152828911c105ce5c9821b05be0b9c300860313f227dc320860b138e2e6c2f5835882e30e74303860302e2396458f417184460e7410d802505be18043018171122a244c47d828d0c820e7c57788ed05a605ca03bc21b004a181c300800f0a0621642b4855115122ce41d681c908620d9c37d837d0d062c7c03b8423155d10c62788b9b002617ac5698b530012040452b437d8056216459c800f1512086c37f867d0eb6002452b41fb8116146c10d86070c0207ec5ba84e906fa2e9c28187570ad10df6274851b0436009430086030a621d1c3a28e0d00120df452f42118c0e180c10884d083f7146c10d86070c0616242c181fd0a5207ec3a284311b4e2c62218c21b0e7107ee2c5843109d207ec58c44318b16146c0fd821b004a2c640048a43004214c43a3874b1b920aac01888fb06ce020422783ad08090df66e4851b06f22454489878906ce16ec2ad86fc82d7022c1ce821b0c0e180c5d08bb716fa13a42c4858303fa14a43d28b2a81170e740b584310a3616e410d84650c02180c238808b0f5217d429887471b92004c216837d0c4a27e450d8a0f089e286432289eb058e26b43a780cf15bd0df65dd8b7d0a162b8a045c08b09aa05ac218851b0436181c30085a1002617ac22f8b7d16ca13a429887471b920d9c1d68569176a0edc54c800506fa29aa22fc21b05be0b9c30086030c4a27e450d844f143219141ac89ea886318f40b5851b07d6086c012847508da119430086030996179432e85f10f52117c13a85310e8a383401483e7086227d44fc89f708fe189c26087330d261c0c44f84f9015a14cc20444318a361ea4298874507d6111c28d85f70c02180c48a8913121a1e24485862708fe130421885bb0e6619842a4854b144a1baa13ac2df05ce0d520b5c39d04ea17c430186010996197416f82e706aa17c45a9802502d6040c52b445f85be) (ReplayFast.packedGroup 6 0x2ee2978379081d024e014809f0a5e03a401282df08da0b9c2328099012606dc0d980050152048405d823b00f502ee6cd87e5028a2132049c02101760b7c232817311f205240a8809282e711b4173809905be11940b9865b11c905ce0a3814f103e1eec0528120817703a417382df08ca0d544728147029e024e40f81730f7500a604f852f01d2009416f82e7017600a404981bb06aa23941f0815311f1024e01480bb030a0084074809f050600940498af909d638ec3a386a502c217940ea40938352024c29c8747035e01ec01280ab07be05da0d7c6a5000a3a6453f8687000e29c2049c025161a13ac71d87470d4a3a740d78a90805302ec0148cfb035100a6074802901760614010809f0bca009417682df04ee055c4a88603133605d40128e3b0e8e1a940498a3f14961a1c51b40938afa0a0c0498b5a8053001c01080e9013e061405d80150bca00940148afd020628fa014c46d1c0e10940ba827504ce14441508b5f16c208bc3a38745050600a45ad42a184ca040c531427584ea1b5c5a5427582061b5c52740bb81d2027c297827501760f1c0c9c0150716292c07f8a368177064c00580bb054109d613a8021013e14bc1b484cb06f3002c150436985be03a4173835506f10a0e303860309a109d601080e9013e1804301840f099609d432e41858042027c29782df0c02180c0c2820f080e002c1b48282880f0614010809f041e11b416f82e70c02180c1b4840f01310da6265865d076a101a0c2c02101d20b7c17386010c060da41aa81850cba0f8601282ed05be03a401085e504f2027c30084cb088a112c20788f711ea233427788fc843f120c392418585ce03a416f835506d20bb4010809f0a5e0bc423686010c06061410f86010c061974265803b001601d41508e06830b176c2948423030a363c15380eb088a19721b4c02101d2027c1b4852f004a06ec00380e905be009417680210bca09e404f8157001614bc150899886f3008430086030cb90da616f82e70c02180c40842ab8a6e1da2146c9ab124a15744cf4267969609945bc409f813e17b401041d5804a2cbc57c82651685055e012815715fa2c3c1338abc82af384c1328269158d010e012804315f229ec0ea8b3c813f03a4010809f0f8a001c0ab428388da0b9c141417380a604820abc025160a2d4c16f82ed0376179413c8b9b04ca23341e38b39004a2c140ab88b1039a0a3204fc0e902e603a423682e70556027c0c98cfb0176002c141c2a10131027e0128b0516a62c7c003800b15a62db404f869b0b160a0c076843b0f962e7a141cb1f0506317a155c0e90f990a360088a8883e704cc3d541a988da0b9c04c4175804a13ac2738b0e808700940ba8043161105d60e781cd1519055e01282f105be00440f840298d4a05846e4836902ae180430180290b4a27ec2bb866081d317c4010404383a229d2018c9810afa2852010c021085900a66e486a506d2169c0b0402187c21784288802516222ef40748a6b0716008457980290e0a1d2c618402181d229ac1c58025162213ac0ba8b2b1c760e2c01087450e96162c1558043006201bc0408761157105d61f082970716009458884eb1c760e2c28887451c1a37a41bc40e987c20bc4173828d035205d40cb82970076060421880e883530f843af81a903e505d65958549004a2c442758174851b2ef4236847115e610fc219854b16561524146454b87c2065c2a488f6885b10b45d041a9835202ea216c5f307c30f84535810316c90f865b283e1085a009458882650bce2eea216c3e1004a0b7c23282ed08e2179c5dd82790a96001c0058ae316fa10b473a454b8c0e0bb423886f487c32e845b2800b16fa0f840128b1104c61b5a2a4c00b07062df21f0c00715c507ce5c783e1157105ae0b381f282b305ac0ac45038a06013a2a0c3f313dd14de3bb83e28a6b070411c821e8a670d04680453189720622291c4b30c65143e25d850e8a3b156410b450986661422102cc6d040a34ba28dc05903e1143e32687a68a130ae4710450784760e7a148c29105e513f619c8634845b08b42b444ef8906102c067872489db13b41a683491a4d13b66a2834f1a29117e61b83b318f9062603a818888b31a1475f443180ea148a215c64f09990f3e09c842b1d950f1e28987b2876b104c2f88d88843708dc10d43b18cae1c3a1cfc30b06a90e7603a887686ff0ad413d437d878e19ea1b5cc1307060e2c60243678bda17740634357868a0882170c5b30cae04e2162c179058606ca15bc247058a0d72091c31902450a0624c8ec484f70bfc6d181f684e312841f78ed684df0cdc75a4233867e1162118cdeb098108b66c3856a83470cdc7514191839a068c0c8421b866a3852108c34d069e344a0fdc349039a08cc74e41e79cca1b8415b41a38b1e08b20d0c2e1156d067624b861c83130d046c7417b882e0daa0b8c4d5076905ae06780cb1045056646880cd1035026e36786c681170c2c09b4077891e1cea012c017004901161b38e19008900ae30385210135009603b826f005601dc28486070c02009430b8b70804b086c01288fb00ee05ac5b684e50a22086c01585350e8a162c3028603074a05c426a850701162dec0ac8b1918be111c3b3415981861a9c0d0817b01ea2ba2045c07702d62db42728511043600ac5b485350e8a142401286010c06))))) (q (q (q (ReplayFast.packedGroup 6 0x12f40f5450d897a38ca1a0c4a107de10fa12cc10f1db6184418a8d870c360d040e08edd00be11bc08d850d002611940fc82f31746096230dc6110c363b740a886270c7a16bc319c80308af18fc400421f88ae087a313c6270402200a313c1a300d2361c3ec87f50af30cbc2bc461b82a2054c3f546178aea13d21b4c2b106d118460a8860f82921eaa302c31704a117262b280828b6b16d44ee43058c92159433d85c5018d03163248565013e031418285c90e5517162e283048b6b190c50a43d5864a16d21b6c36d07a917de0308dc488ab11540a787fc8ba3190450a445588aa17422e9c335061207047338b008ba31ff40a288688b97032c06689a0845b13dc1164241848215da2dec011002a1d922ddc31103c5115612b821913b9075e3b585f90cd6183c22a81d68b6f0ad446945b58642260a2d8c327040d169632289dc84af095c50843bb877617c4580459f866e18c42c7c5f1073d16360a4886884af05443fe41a98672194475a417b9b4a07c40d4825702f5162e32885ae8b0301c420342878396124408686030966114c0c98e7d08560a1c2cc847889d715f4275457b86161db22bcc57d07de1b2a2bbc333057e0e7a14ec29d01d915c632d870e81130c5c04483750d6a141430d456b8a0a0dd22b4c30d0c9a18722adc33f0ba218ea275c1bf09d5106675482250cf1066620c8e110331154602980d581aa32122a7c011002a048a143c4c3092239540e5810d0c06114c21582868a970ea427045499d9a192c764454181aa0a0229cc655011114de327867a81270d0c049452f8e2e106a28ec4b509221332037c7210e2901b6037806d1109146e2d086108a27192c24785eb0bc2187416b8e488a23156431e8eaa8a1b0c54090450784a63a9a20acc351d9e05c475542698c9e148a0b0c269082a0582281c4ff0a9e138227ac5cb06c913ae1978d9089cf1bc42be810689a30c4404843c786320f1a257c8770cb911ee1818ea90aba1c4a21fc47f156207da0dcc65518a506ce0dc8009036510b614f829d05e510ae1e28dec884b108c403814710e9108e099813d10390b3e15e82ce82f700940bd41af866a06ba210c3ef0a8109be183826e883f1394735440f856216d2168c06b109500d6327803483af0bec0eb420985a20822083c5fb020d0b3e19d82ce8813129c21040a18d6a0282203c32f0a190f8612b859e878f192412842018672194411040938c96024a0ffc223040231e40ff8d10874f0c5428d439589ea0112136c2af04a609b213fc41f087109de13f85eb04ed0de625a812e86d3094c2d84355894618b2198c5e1018d048e24d8122840715f40388eb8840315d410282030402319a150cceb1a320734622428f992e32c41328c86851304bc1a0807a8507113c20142758c9e0d5a133c5bf040d08c611883850712326a118cbd107022f4a117c10b095a0e9c739420b8bba0a92103c253051d03ee3cf87ce81e703cc5ef8cbf020231fa079c0f317a603ec64940f381ea03cc5fd41ef81be242a0f5c3ef0ffd057619b879102de043c300830d02ba19643988359041a0a420f3c4b50051038e1a08ce280d7038c4e0806b02a626c20eac23107c504ae1a08075025505ce2e485810e55057e259842a823f089470740e3888a113c4df8377136901ae0ea888b01c6196c03581d511160c2c09d813f0fc627046a781ab082612444e284cd12c205cc25889bf01de15f406f8ce081c704fc4e0406b83ce07bc4e083130c7a079c09c849b061607bc4e0811f02be072c7558601021a01ac1ad82f303ca08ec470406b8c7a079c09c806b0bd60d72035c33512c218f40f38eab03de27040e5898d007e156411181eb12560bec0df81db0d661a4c35e896103ce18f40f789c103d624ac0df822303aa222c30f89c5095e0cc43048347088a191c4df87850b1608bc3f1806b0e06082c10380e30af61d320f7c63d03de1f8c6b588e083df07540a0888a83cf075444581e702761f8a0f3c9c30616079c19c89c503de18fc4e0800d033d079e31e830b0826258475789b913860754445835b048a24ac2b7855d03ce27046a7819f138a1624052857d00e231d20f3c1d5027e222a0eac30b066e079c3f181d50c7a0d6c117c24711c107560f387e31d5e26e410c89c1011626f40ea87350e121dac11789c31b6e195c01f851d1d5508be0fb8ea9131a11bc49542198616078a0f7cecb023e270c248863f1381079e18581511382078e2488395033d075618581d5026e26f20eac1d513723abc0a887e283ab128423d8e4c835f0b2c28341a9838208646d2850303e1064e2598653067218da0c2c5590e59024e259848f0c6e024c31c417b83c607bc179417591da2454320891282e712cc2c441578c3a11840418636808b0e3c02241139b1e0b5c09040e9921a23b4322891281770c1c6c4409f862e03142b28dcb0ac61382049c5271bea372a01ac5cd022500a624683fd09990086010809f0126176c2f28173101a05cc049809f01d200a401080bb099600d42898175000e0bb401282df04f2119408f8157030a23540a6881a82eb0e0c5a5403582ea02ec265852f004a180430181b7036602d42ed84090cba0eb41a3880d0326061457e8b5f158e2d2c01a8dc102f5064e2978025000e06da0c2c02502ae03fc55e8ac115be0a240f34173801603a404f81930125) (q (ReplayFast.packedGroup 6 0x1d40bd81570b1618ea0bdc075027e05240ab845b0f35055e0bd807481830c3c32485b3018215942b18156866317c419843b181da392a1b4c30913450b4e19c82450af5086e122839e82f70c24122865105a501d60a9807502f607ae0a887ea82f701d40bd8151100505ee03a817b1dba054410d84a308fa07ac26087350ed61bea10dc151094611f40f584c107761ccc3bb83e30fb1061618683b082f701d4308412b82a21eaa03ac12b00ea27ac06a845702f6124c50a849f08fa25341f782710982286c39a849b1b6e1c2401f8185042d05ee0c5830b129a09c41d88a1a80eb04ac06a84a3043601d403589dd026a16fc20780e10efa264c33680d71b3e276203ac21b02561acc34d84a309e225ac03a817b1266014c76b8db713d1086e09580d504360da2249c337031a0ed623083ca86d3128c23e806b06d20c2c1da8492843704fc095818b09e602dc185821b0e1e195c29a8271131114d625184f08437128c10d44f3861614d425184f11109124e25184f1130102de11f8075016d0f06123857683170c2c37e412b82560524438412b83161c9433081490256127c23e82d106d3397409a412b893e043c278883b047e0624095846d0ba60da4249886e843713c448e418b81aa1632027c075047e0cdc18481c116020f0410d84311b5e36b4027818b09e514d611f8728816f0cf46c78461016d13c623e83ef03a912e61388832816f014c05b800702390f2615a88ce81ab03540a886e10fe903ee32b85a881ab12f429a80fb01aa0efc3708edd0cc90efe31e83570c95035606a8535097206241df8edd0c210efe10080d50a6a12e40c480fb04b3054431940fb81f614d406a86e104b2080427883c90aea054c0a888770b1e01a41df40fb87de05440a486e104b212f420287ab1dba15bc07d8d7b0cba0c2c2338c15020617c469f46e18a6a12e40c480d48a6b14d431d46cb82a21ed2321c7eb0c86200a341c8810aba22aa313c179036d163e37787ec8af304fc2c7453582a604fc2bc417b8676043418a81c100b208e40bd85348b1f226432188ac8af3226406a8335047e1c942c78dd088af04fc45641ff827e204a06ac0d5040207fa223c149027e203a1dfc6e10ed10da6138883483ff03540ff8447077e052409f81511072220c3e98edd0d763b6c4bc89530e06022c4ae836912e5111e0ff8a06877f07fc1df81510fe90efe0ff8149077e18fc5028edd10c10efe0a483bf01aa068c034832f094607fc430857d0c5a1dfc35f84470b3e088c1238295116d111e19b82450b1e03221dfc1ff055704fc45041ff83fe262c0ff82ab02a21f621a0c1510c4d0aae0ff80d5029204fc41d88851dba3b6c04586bb0e0626244b0897f06d225620ffc0d50e2e0c2c0a881ff066e3b740d182ab0c7a12fc319863109a61b2c02980a90f3a005422385f306d61a0a155c0d50e2e07fc1558edd02a20d0412c880504e21f421a0c08b1dba1aec50d8a0f068226b2155cedd02a215e431e863f08ae18c4123891283ff04fc4568151027e03540ff863d0c6a35ac43c41ff82a218d438b82ab1b6e035461a803f09360cbc2fd813f061611f444081bf0cae0b843968d6b0e1e22242c4807f0ab2060403582fb04a60fbc0ff83be8557054431a813f0e720aac3714739827e22ac06a87170616091402c84950e522294035836911120b1c1cf82e302ca21e238bc71701a915e60d180690af11c5e0a481510f561c5c0a487378cae1cc66b588248e2f05440a48725034601a43d5814910e215e431e8d6b0e2d1c9609f87218292204a38bc63f104d1c4e38582168e0b262c381c63f13111c062ae8a1a874f0b8c1d345098a1203621d3c059074e004c3ce4681865e17ec34046ff86121bf612287288df7200475487ce8dd715f445646e391563aa444046e18e221a1a153c2a705b20d6236bc2471b151b3e41d857d10e11b2e1ad80ad034508a617b82f91285089e113808104511a1e1f7868688bb0bf422e45c98c921722133c32b04cd192e32c8dee86470c8c32541a9860e06a2210c197006d055e324815684cf038413340d581aa111c21046ad8c8a2812355c321064a25ea34dc3ef13a112be066899081ab054c06a411f85ee047a20cc2f90831035635986610d5a12f434d863d095e197435d8edb0d5613d443b857500d2014c06a86c7135e274c4c7836913951b1e25086870cde1cdc260469b8d5a19841ab81510d561b2c34d83570d8e110c35d84a30d9e25b44b2843f129d1b3e25181d48d971ab432c46c782a23b6c3f789b313da1aec32c899506d2110c4ed46bb80a61a9a359c13f11311ab676e86608d4f0c44069811a895f01ec257422792d6089c499469b84b2054c3f387ed0fde1aec3e444af8cca1a8476e84ae845308a4115891c8d2735cc1c18d5a8247004c0078122895f12f4257420583fe0812343c4a118510996132875c8d0b1184723468393ee18fc4fc467d922a18fc48946798c7e281233ac4d51b9d117612980cb08b919a63f586451001196632c86430c8a286a330c14910ad19664f5863f13d102861ba85050141192e192831f111d164600b81f489e319241ab44179aee35d46528d5702c3105c278859102c10f4e00a83d28c8f0b0c0d8425984b218d412c850c8c77143431a4639915a18fc4554635827e1ed2313c13f0f5d186e09f87b083d7) (ReplayFast.packedGroup 6 0x264c0b1c30b02c602da1fdc07b1ca50f6e19b839e87a305240a887a284e30f440a9827103521aec330427184e20f421cdc39b0cc90dee1bd865887a3054c0a483d107b60fec19b86d710490fee1ed83ef9d5e02da1edc0b709a2215a1e8c14907a218f4137814907a202dc1ed837b892e0dea1edc1490cb20f46045839b02550e6606a8499073239520e3c475038d0dee31e85a90cb10db6159896086cf00cc05f4321844a20d213dc3fb00ae0db212ec645131108a631e84270c95075e12983270cc60f6a08cc32d141903a672f84d51b65011628789e3135210ac50b84fd01d2088c02282b5073a2864192827b14161544204404581d2011411182b508122614190827b0a82282a074c9a90856192c31e822301d2090c11e84f31c9619ec063842701b615d42dc837b129226144e081bf0dee1b6c35f83d081d310ac07440458a1e26a4022842b0c96088c08c8239047a159c45e890f11d6240448884d305f60d9a08cc0450856192c32e8223121a090c278856717662ec40eb82b51262273c4b489e713ca046417d8ea9037e0cbc12e41d78856159c32583ef127e280c4e7822912ea1aac21b81bf03ae1bca1f7c42b0ace192c50b82ff090a184c3ba8673086e278a1b3c4850d9105f6610838318150466498847b139d011628883670a22146c48682470856090c2b384f1047a14d429383ef1c960114208817d1c620d9420880e70976043c30184350b0e1554216831b0aa2103476f811909d313a407f810317ad13a65ff80fd192d01162158567010206dc00b8045074a27d41b583ed13c60ad44ce404597fe351c6228d3f1a0a34dc27483b3008914d619885108a4f02b443b451b815221da288c4fd0a1f091c48644d389a623aa27ec9e309e704f4454447b92d227940df847a89e3090c2b743bb877631dc2a343ef814a21da0fcc6b503f10eee25383ee86fb0bec0df837c84cf129c13385bf01c20eea269c2b511a911f61978ec6885710ac4f1847d121912e625c810301f22f9225ccc0101ee330a23ec6571ad5111e24b80fa886f0d447078325130d10d673b855a88573b74204c14710d90da6159836886fb15f4204426d84da06fc11286d10d9a1adc37981db0a22047a1b4c3250cfd0cfe19f85fe85ab0d3c16a42b9857234b216ac34d1a310ae61a48d50818b0d0c32480c48557397c2b940c5818a118476886370afe17220efc1bf044a077a134c55d1d520b543b8425d84ba1da212bc03504ad024e18c80930c9e12cc13482d7187a18dc29385d71cbe06e2134c48f0c9e372c30e81710bae397c13441e58c9a0792145c33b02f20b0c14585ee850f11140ae41f9802e07e2139c1930966114c301810d0922072c1438e7d085610da12bc2750761085635689d0831718f4213408b811602dc06a83b1018105ee03a817a811701d40c5815302a2022c18882550d761f9c15c82148117062c76e815102a601d406a84bd04e6095c3ee87e70fee13bc04587f284e702dc060818b1dba054c03a80d50aa2116c4e689d3131e13bc4e542158b461a9a0c5c0b700ea054c0a4844708b6213a05bc075140e02dc03a8edd02f502de03a815313a201d433c84a301aa02dc0bd89ff137204d420780e10b7e1df44cf866d01ae367c4fe40b781aa01d4060817b02a219e44ff8a050fea11fc2a8818b016e27f44a0897709de0f8c4cf877b0572095421a876b0a3505ee0a4886081830aac03ac15300ea18f406a8215018205ec139835f06323aac09c85b504a215642d08ecb1b6e030c01f847d13b20c16205837d083909ce03a8215018218f425e864b01aa070e21383b082f71984060c2731dba035403a827306d208540bd863d0cf6031c293830d066e043c21380c10b920c1472f81c30b2e1cfa1b4c273061a085419b80750c7a03540a4815106b221a415682c705821eac209887110860b441b4883a84e7085403a82730b1618f426982cb0cf909ce03a814902a218f439887aa83cb0ce413981e4842b085439286b3067201d409f863d06160d64165887888df0c2c20944578b4a277a10ac45700ea1c942bc807501aa11bc10a847d0c7a04e42d08319027e0b8433b8889114a199c38a86d50e1e099c445449b860e1c3a237c46f00e9124e438863f10dd11be09f8638886b0c442c943ef81c216fc6cf43bb9b8e367a1bec7130e350da612985e2861f0a2c2fa42d38b4e199a15dc30f057a0a4e12a859280eb054c03a4227844e170a148c2bb1b8509c625d834506dd04de07085b080eb054409b814905220a4c03a8edd10ad01d606a8075026e0a441498271093e21dc034847d0d36130439987110d0e15d41be4271925e09c44ef4293852601d424f8e4b01b621dc03484bb08fa0fbc26087330ca2170433d85b90aea10d2149c07501aa05ec0a4858b097221aa148c1370e4a3b7406a8215027e22041f7849f027e3b5c4554215827e229a0f2c30b06720434301864d1d5636dc37681d3082a397c0f284fd05e60a4c2cd417b868a392c43b810f0c060c3428781d3042a0a420abc5cb1082033c432413782ae04dc2378660826f055c09f80d50cc20c540bd84550fb63b7409b87ed09de1fa20bdc07508fa035424a8c3502f60ec443b80690d3617341b285750d8d05ee4438895112613bc44d415780ea03540ab817b05a60ec431d417b82921eac122836882af))) (q (ReplayFast.packedGroup 6 0x39220aac5c51da5054e11182a1039e074461d415189220a120a5c04910d905261bb893a8287012431541418092252204fc655013d04fe0248a16825701244d4411d825e0b5c1cb40e980922432072c641115902ee02488a8811701243ff407d80922612036c0491415015e0248a18809f278c024c153029203a4036811d009e210c02482ce809f04ac05d81ff0a6221a402484ef00fa103c16880570092022c304804f10cd02ee024813f01ca09c405d40e5907607fc03e80e500920f8c3bd876b03ee21a42218866823b215c036c11d00da1acc0f5853113ba0124167899301d207ac02484ef0aa22762036c06d023b015c0b1406d80da07ac35980e912d60124045828104e20bfc23f832f0afa0d543bd876b0c26156408e83eb002a1e0a08ec049065e15f41aa87810e3a128423f84c081d30544074886f01d2047439b87aa823b215c074cedd01d2047440040e99dba27a2072c04903a901f602b887080db27ac02bc049059e01b403e8057073a09c202bc15300da015c09f888680fb054c036805702a21f6a036c06d00ae0a4a036c15300ae0124036808b01ca12dc221807d1dba0624725887706ae13d46c382810d5e03a40618015000e004c13d878305c217c429381b111de087c47440e5809201b404584bd00fa12ec76e85410312392c6c380ed067e03a413d845080fb015c359406d83d6015e328804900da022c75780e500ad01b6024808b029205442fb87aa80af015c024808b092e15a42f581d280af0124045806d1d5e015c0a4820110d1015e19c842f00fa12ec02b407d80920524045806d1d5e07fa036c15100da162c307406d868201b430d8141111101b6024820108aa050c27786350ca204fc4528049097a01f4036817b0abe31c20a1c8ab0282200208ec0491d5e022a024c15100910356161830e8093047406a80490c8504760a8814b0092047431e814304c218d20a6c0cf10cd052e02487c082870354024825881ab085476e81430296055406a885682870854024863d042e050c0a687b506be1eaa10bc0d500921faa10ac0d50092054433440d581aa162c08ec1510092183a06ac50d009218d205bc00f0026047203ac3371b31012605b863d00ea0c3402480d5092e187475785eb0c7a0d6419b872480eb01d405b82151d5e097210ac0d5009302dc024863d018335ac4854075816e01d475782010092163203ac0b70402012403a89fe816f054c06080b7042a052476788568183085c31e84bd06ae088416b80c101a9085e0a9804913b9085625e8049042e0efc10a421788ae191450940c181221ae2024c63d0092085c06080e5847e0cd43928d6b08260d7416d82c1086101261a080c10092085c136830d0c7a1c3c10b826d0cee0394060814910e20b44133886684db0304072825d8292124a072c0c1042e039422d872481cb03941a080c10091039607280c10e490396060863d018e19ec43b8e4b0b7215d403480db07a203940a482d081cb0c9c24f84bf01c9085e0608292840f0f7408c40e581ca081a0f2c4af0387032c067885081cb1b6c36e866f0e4e0fa2062c6630d2a0462060c0c1018a3abc0f280b6818b03041ec80c11d9e03041e380c5068218f461a84151d96030c31e8eab1b6e00fc2ac81390b420d7c15580e500d6050c442888111120abc0e140e58d8a22644e8825d01ca085a12ec30512c9070e17a8db71d9600fc061826c8183030475784bd0c9610bc31e81c3042b04fc12e41c5827a27a2060c0b7038a18f42d780c0838b01d410a41998b4e06620b9c4610241031620883731d9e18f4755813909fe0c641a18603021a14640b980c50b56071434e872b0ae6166a1b9c63d06e611bc21a814304b910d631e837308de1aca208c63d08de19641eccecf016d0dce25e839d016e0e7431e846f1d9e192a0eac149085e075425d834502a6015c42b41d584e2052441d887106e611fc27781d5089a219a1b9c2710292054c438886f10ae103c0c282d080af116c1e5404f809e08fc0c4846b08c21ca416d805706e614cc6da83d8817712f435c80bb10150cfe25d833e809f0e7437f804e88131bac44243f78afa25aa0fcc01103f10fce24185068517136414542d389060b4a028c05112ad0d0612d834080eb0eb403a421f843e10fa10bc2170d2e04621cdc55d13d107560ea885a873315f43ec4321864220ea167c0bb059e0e6c04542cf811602ec268829382a6198205dc25b068202ec0d4825b06820fcc18386110732128422a80d70526054440187fb0a2a01aa149c2c7021e0cd418382550a760b3c14943f384b60d04183863b058e36220e3c477038d0fbe6c2858281770b1c05d4293860e0a4a1bdc5e704f908ae11588be82d305a43a4434184e204fc3908341035202dc09f8eaf0d950d060a9813f097a1a841f7807511210b861f989c681cb039403541d589460fcc0ea40bd80fe02f212ec8990c8a22aa0bdc3f70f6901464ac825d00a205ec0d4870482f70b84223817a84bb09c4045834109a21022028c41100a20dec05b405192d6097428c805102f510460458271097a0fbc3504409827e052440443ef89a21ae21e8c149107509c61f783d104e210243288d6b11ad0fbe204827107a20fbc024c1491085011e0248047123d1026138815313250f46204827102a60f442c58992881309c41e8815304e2) (q (ReplayFast.packedGroup 6 0x72e1b583810712301a0d8c4630545068e12180e882cb0b5415c40fb827a04ec0ae816501f6013c15b80e881f7068c07d813b02ba04f40d581a9888a27720d1c0fb0266068c0a5844510d1068e0998165027a03ec0d1813b02ba0adc485813302ca04f407d81a30276057415b81a9092203a20d4ce8f01d1068e42b804f13ba1244747416581f604f40b289dd027a1114027416581f604ec0ae81330cb618f4110814b058e068c10d824500b20b8c0b280e88347080402b8307058e3624037813f090a09ec13881410606084a07dc13b02ba04f4099806f01f618f40d181b10296035c03681a900ae145c0fb83c101d106c632d81a38c7a12a40858857009e035c63589d91266102c24082590bf21ba207dc13b02ba04f409981a3027e03ec18989e881f704fc183849b08260b440d88273092203ec50d8203131106c6437848f01f5068e09e81a3009e0ddc22789c68347037c217813b02ba04cc092849b01de0adc304806f058e0d7412281490ade1574660810301d220945f180af039501be0ff81a313a201bc5038251060e06c44ff825d11420b1c32d870f06b226e419a820312ed097612881a313a2085c0ff4251834627440ff865b04a22284095825d04c204ec0ae4261834627440378a0702662184185810b03fe06ac26684b113fe31ac237894112ee0df438789b884bb07fc248813310c109460d189d104a205746b5890284a3068c4e8802d028a2182037c1a313a207fc30f819304e628142dc886104ba1e4406d8251025605140ae81ab1cfa10ec24589ff13fa1294169806f1b3d09760ff81a313a209cc4308133114109460d181a913a1068e0d181f3829e05720d8c44503fd068e0d18a0703fe095c0d841a3834606c609e88a08347068c0a38860834707fc373897718d625040f981a313720cf40d88ce283e7190476e8a0483470acc0ff86e712ee31ac4a081bf044a0bdc19284e706a105360a6812a827f09ec09f415d834620040458edd0f55022e04581f30f6a068c4008251085e05740a387ea84a309743fe420b8caa09420d1c08b03e61ed40d187eb04c219044018275041509860d187eb1c0209743fe808b04da04ac277826084db16ec04541a383e61ed404581a30fc63b6c105c7fd089e0aaa0d1c20b0256022c0f987b508961fec2d3802d0f561174369870d05a6068a105c1f30f6a085c04541f384da022c105880304e607ca105c1f304ba1ff4105808b06160b3c31e870f0fc6099c13042cf8116103c3f182c5861615c2105c20b02550aae1bb87f08417082c136c13d0fd5082e04583070cb60b1c0d4849b06b2200c3f1833502661eac06b844504161fea130c44b0ff50976222808a84b309640278657027d096632d865513d10906055887682fb05f41c583851ac908ee35a8590846f12d411ac48f0caa13320a4c9470282113c0a4421f8282086622784450e0d006e25a848f088a0b0c00d82d70795085e32d826e842b030c1f941db860219c40ed421380921162105c39907761ff20d1c4450ff905ce6eb83ee826b25343808a0681a71a0c450408f81be038444540518562094c2d38614805b086401686bb008a167a016c2c50616119c2fb8edd043200b42cf80d304e215bc274800d010210141558051011e312a069c353028500b604085f70432017c0168405012900b60168219046e01f204bc007000a1e72028cbc5012e3052016c1fd010200b403d81a2805b08ec01680d308aa086411a805104da09842df857d0a8e0eec3be82590db2035c09b821680a308d419b823b01a61154016820b06de127406d8219048218f409a805104b904d6120863d046a05cc01680d308aa08642be8213042a103c1dd821f01ae04d211ac219066e08ec069836f0976015a105c23b01a60fea09ac213041501462df840f026a01443be80d70cda367c11a42418432050a0b9c02d066e0c2c076805f02e604ba11dc219048208ec07442c58432022a120c3db058e18c431e802d01a6115410c81110b16015c095840f05a1027660b80f719a100b62fb82191dba00b43ce805f000a0b04138856f09d100b6160802d04320904074402d858a00340698219059e00b4081809d01150b3e10c80d30bee3b74162856f04e20b3c155808a859f0c2c2338c14858b034c2fb82190809048661381031a99034e18582c500a6034c090846109f202b439442c581da394c16280a50b3d0b1619b830b076a0482069c2190616014c08d80d3000e011405f42ab87e207fa135c253019609aa150c63d0286022a149c6751bed0a1616c82e883bf0be46c141b180d212ac0ef412b8362269c095844f06ee2662024c0490bbd0116024804484f7012421542718092159a136c0490fc1098602487d684bb01244af425980921fe211ac04912f908860248a10843f0124491421780921f7a10ac0491251082e024894483ff012450041f7809227020f5c04913e906c602484451351069609e881682d718f4213817482cf05ac2f4823503620b640bc833b02ce05ec0fa81a50415059e0b381ea83db326c1c18ca483d708d416241d5828e04cc44c41d390ae04f440941c193ee271c32089f882d708d40bc816b03da0014323416b846a17a40bc81c1000a05ac0b386f909ee06d20d8c1c10c4236920c4c24306cd05ee27b86f882ab193c0aa8162813f123c04f41638686) (ReplayFast.packedGroup 6 0x11bc062807c809f17e401b804502820bec00e81f7009202ec194810b0082094c31e80e7026605740a58eaf00de3aa43b486e5037e01f40d780e8808b041c02480bb008a04cc0a54045808a18f400e81f7006e0ac402c4045809202ec020803704b6050c0ae80450266052c1d38dd0809301040248143009e05740648140809301243288040809f0124020802d0296042400e81f7006e0ac40a180c702ba16e409f806d073a17e40eb807c80930104024863d028605746b580e8809300740fb8057065617ec01b8041005a052c17e810904a6096c024807d07c61dec366865f0d0209ac0de814102b60c24073815d00aa01140f8404980ae00dc00e81f7081e08842988106808300dc00e81f7009201f4073815d0082013c02b8075081e14c4110404f809201f4073815d073a0102024c04f009204f405d80cb00ea041c00e81f7006e0ac402e40cb809200740fb804f006e0ac406580e702ba09ec1df805d828e0172083c0e702b9032e00e83b0809300740278141027a02ec02480cb0c7a050c0ae827b077e0ec2065c04f003a07dc01b8141044a04f405d8049068a12ec18f82b1023e1bc435e86d5020e088409b85b906ca15d406541078de21af4027801d03ee0504112813d017601241a284bb063e185c065c2ef05290126027801d03ee00dc11281bf03fa0bd4158805700ea047c3788049020d01d6150827b0c9500de0958037009e051c0a580e70d76057201bc12b01ce057401b80bb066e1b5c074406d803a07dc06d80dd01c202ec03a822080bb052c02cc13f003a07dc02c8495062a046c10a806c804f057412c8142803b039c0ae827b027e0174095801d009e051c09e814b01763b6c2a8822100da08a4277401d81ce057409f805d02560bfc02285f9003a0ccc1ae86ff0ca2068c1cf863d0282015c03e814b065e042406584890b1201241f1877b0d161dac3318115004e1ac40e8825f1a35039e0a2814f1c66052c016804e80bb017402781470d76052a02ec13f0bf20074199817d09362ebc37f865100fa18f4111814100ae0cbc0df8303006e02ec016804902960f8c084877b0efe197c35f85db041100de09980fb1d5e052a00ec03700ba0b04027801d04f604fc32582bd0256051c0a585511db601b4277822080bb0b04020401d803a0b04027401d803a00de0ae85f10285007601b8e4b031604fc13d83470536039c14b80c70442017409584ef00da154400e41b38cb60cd411f835d059637443738c5081ef03dc5eb41a3834603a20bec17d058208fc5f341a383460afc3aa41a3857e05e40be823f0bb206ca0d0c48f04f505f6160823f02fa0d720a9c1530aad05f632d817c830701bc45f855d122505f619d8d8905b20a940bc80e882db07940e1883c829b04ac065814c814338a40ae40999a660e145fd4089993603d4662405d84661972009c013034501060278037827a02ea00ec1470295004e11c824518d6004c2ba81d30a6e027c0a386ce8027113c1228c6b013a090c009803704720f3400e805d0082072c28d81d2808331ac122852703a500de0098c6b048a193c33d81d2803f0f3400ec44f0dbd004e00984b50111004e11c858900ba31ac1228013003e34e400e8d5b016a026200fc0ff020632840038c0a803b004c11c858900ba31ac122844f013a0e1c2f98d64802708e42c48c6b048a004c05a801f003a350407f8007194d007e00980b50472162402e8c6b048a007c227809d0be61a4a00fcc6b048a007622783810139004e11c858918d60914009801d003e113c04e401f871a0e3c2f98c20803b0e041f5805d18d608e4122809d089200746ee83a4803b020400e80fd0206326468380d900aa05b46238ced07660e5200ec1c9180203fc5ec80d900aa05b45e38be907660072009c2390b1201746358243048a00dc00980a1003e0ffc04e401f897205f42ee8385180203fc5ec85e70896111406c80ed02da0682009c239048601742c480370392060c60b8d0b01fa329c1c2801f0102004c0208176830708e42c4805d18d6091404cc3ff0132027642d8147138d02662f9817c806f00dc6ee817c806f026401b809d015a0ffc3d040998972060414f80990143305c0818d40813302b41ff8098813f0fdc4f5405d80ba02266358243048a109202ec4b500ba02b41fe83ff19c604b409882e3067a07e422080ec80bb027c2f8809f0662112c02e801718d6090c11c824503920204227808900160dd400a80a109c613540c1817502b207a4644409f80ba112c04f81e1889e0dd204fc4b50896017400b810f18d6090c11c82450392020427184d909aa135c27d8505013e0eac0f08edb006a0aec0c1801500160dc4206817502b20084128847904c213240f4cc8b17b6386c65641e18a02005c25a8055043604bc033c44501d90176246815f00ba090c25a800b0172079c2f6863d075a005c0878c6b047207240408589088a112c22785f10bca008400a827d04ba13a40f08067081a167413681e902520bca136c0f307be12e212ec15904a2098412e810317a9097612e872e84c3040c5e5425d89ca1a7c35287510e8e107c71d8387194d094664a8bcf0ea6320a10dc2d707c9072e0e5838706d50756099884483a707540e9421381f2040c5f1420190c6217c42e83bb108d049e44c89eb065a12b403881270afa10a20ffc0e51155)))) (q (q (ReplayFast.packedGroup 6 0x18f424883fd02be004c30480911c82006c1118325094e04ac15a83510de21ddc31680a910f1030e00d800f113204dc056801b003a04440708255006a06940728813026e006c009801d0446134406b81510622318c06988a5018600fc20584830cd61dbc3b887190d6e107420d85a104f2056c0ec887f089e01d20d2c01b115503860888137085e006c00980ef034a205444684d105660384069856f19810696217801b01de04dc009801d0446204c24884d101ae318c069856f114a02cc057848302be0c8c072821303bd0446088800f0592046c15e82ad026e006c009801d0446112c2f885e1114a058c241832301ca077c069888b09a2145c0d24111803604dc45540c580ea3322056c147012102a611e801b081102961fe828100b606c2048c01b001e2262035c17d0342304200fc01f1832062c6ae406980d60abc146404d9856062c6b6401f803e0684606401f837a031200dc06900de003c00d801d096a004c00f80b3015a149c0988d8f05ce051c499804d00ba082c048401f8036007425a844b003e08d40a3801b00d201bc0268487006e003c111896b13b207fc0df81d68123004c034856f006e1624007809f03fe313a034c01b0222007425a8037021e003c009848d07fa00a431e815f089e111422582370bda17c42f2811b004201a419e8ce3025e02a40528085002e0a640db831b053a10b40e3820d07ad01a60a380279362027c4ec89dd077627aa00fc01d0026086200dc013043e007400d848d07fa007c140805b1d9e00541e980910f060ea4116401f803a12d400d80290c7a081c01b800f0446111441d885710e221a417b8369003e0b440348778803700742228207022a009c4348871001e215c01b883b02360074009844b042a077409b801b0b1204ac06c814d0d9e0ad464c41dd80de219c03a856f03ba21bc0688641083204ac15681030d86302210ac00f006e00cc08d4027803a12d424880270a3a17b42de8085015202bc089420784ae0072048c01d01220a041038130841712d4087848f0caa082c6e5861d02e216ac2818e568413040c60b4207815200540424203801e074a0ffc00f002607f60fe893281ef03dc07e80f117c503de07b8c8083fb0e6c03741f985ae2ada0fbc011001602fa0f9c18b180507be69e81891a6507b6692818b17ed07ae0c58c1c836306c400a8dcc83d315840dc41e584c632a20c2c115010205be02e809508a9046646d82b1119503a60be8c0e81bb357c0c58c1a818b05f460c4077800a00241424057845623b2027c3c5075501161ff801c804f007424884b5016602b4089401f895613aa007c1e9048e007400982230cb611140a4800f03ce015c0df865b003e0ccc160870f05b221e40138914803f06fc00f8118801f00740d584450cb607a4123800f0a3a09cc162806b003f21e40748914801f00740d5806f088a196c2258247001e02bc0548045001605bc003801f060e0b1c267856c803f053402781ef10f1003e00e81ab0896113c00f8011001e02140f280c4803f00740d58077002615bc32d844b088a113c123823f0172007c00b8375002a141403f879104de03b4095814d0582060c147401f803a08fc123844f0356196c22280b901ba112c0f48085003e09bc06240dd824a01fa00fc01f0be6114c37580eb097101de00e80770b4206142228137050e187c22581e9048e004c1118149025606fc08c80dd1412229450785bf0b0104664df89c51116037c08c40dd85f607ac06e88ac83d7099c48541e9848e08fc46441e58cb60b1c2f38742823f047c4ee41e1837e046608c8eb108f9076e0e08d5883af03340ed40938032152404941d185c616b20e5c1ff113101661c8805883870fe402c41c187da01620dec38f00b106be1c6805883470e2c02c41a1871201620ccc38700b1062e1c2805883130e0c02c417d870201620a5c39300b1051624081988287004411d405580aa06220a0c4df051504fe21e8598826f0c4c00e4127800e1d9208fc5d11425037612982b101ba033c2c281188237092c009824c822b113c00e410b8896131c2618cf8821307cc04f4107805a111416280ee81d3080c485402f805e0162065c3f500b1012e246801c808f011c025404581da339c0754019819609ec02283fd0342004c18b86010996130c6e5861d0ab2158c00c83ab08f2039e1dc85950819032e222827a8117022c02c40c98812037c01840bb92d602ec093404584f60c4c32a86050a7235e42b285e718d6078406c8045089e0162022c14d0089031606c814d013502ee44c80df13b902765fa80fd191d026e11880588133026c02c409586ee0162045c09907020e245fc4085874a072c02c407586c6016602c81eb0cb6381c04281ab050e12d426680c903ce122c10b821913ee01d442d89f102561a444f7408580ea216c0a2808a80fb196c00e405980b2271a03ac0591c0e00b44e3406d8896007202ec4450039016600e83471c0e027476e825713ee0704225844513e227cc27785bb0255015e25986530051012e3d1804b107d011e0238084809f117c63f4045808a07b2024c8d9056a23c2022c38707023272020c09502b900de373801c804f01c423e84070d8216e434c8206803b01041a3801d027e009a00ec045028200740fb804901760374194810b008200dc12985f9009e050c0ae81330296) (q (ReplayFast.packedGroup 6 0x10c05c844b01b20454012802f0141009600e8115099600940ae802105ce1804301800f06b605d2012c01d008602e422580d90996009430382f108da0b9c300860305da11c437a815d001e00a40dd81b5058602b433a856f0c5e07c47618186815b028407e8ad714fa2b4a050c14d146d010e00e80b909960094178846d05ce18041768445089e3ad413b80a1001e00a400a80c3015a00140f8856f00860522056c0ad016d030e01282ed0be6179c13c40ad80421804301810302ea0b2405640bf82ba04ec0e540b988ca0e5a05bca570312293a056ca4b03162d2a049ccdf003901c6141801c80d733140c48ccc80cf171c2f74061801e07da02fc0c302b9016e03580b880b335240c48d3a80af0624692405183e634ea024c00f06b901060e08c9a807b0d241a681ec805701d40a24023803a008c015818502b9008e00e85bb003a008c007803d033e1d9416b8379000e02fc1ff80671db60254009403d80a6008e00e8257004500b602880ac804700b4011803d00ae057201ec115003a01640208491072e045c01e80490be60074011802d00b6374c2f6851c80b300742488131072d0126011801d00be036c01e8491005a3b741cb8041022e0044024805900c20b3476d845500e203f422580d680e3093c5f6406197f203f46484049803a017c248839705b204a4030802d01fe112c02440618046007402f803d005a01c4081844501da16f419e8093016e338a02fc491096a047202cc041003a00f41b0805900c2017a038c0e51db60b340c08071041e038a072c0ed067a0a5c6718071016f083c12440598a3a17c402c405f80be100a020c05f004600b40208069049e02da06bc0d7081603943de814f11cd0396240841b0e3e1a24082802f0f6e1f0c0a287b88093036c15684450092115407684a7054a16e406b840b1b3e03943918075090214ba072c3c911cd035e474814f0f7d02de016801d1b6e113c3b28015007a05d40f6409397da06245f8407197d6068c68b406989960072020c01d00be00f4011802d049e010202fc01d03c6003c00e8491004602dc0168131063201c4166802b00d2017c08c80a70ade054c45940718632003c0168053024e1d9405f801507fe132c0b581ec80d30c6400782cd0056017c055856f00d2060c68c40698ade040c0348bf280bf003c01e80bf022e016e02d810301fe2f3202dcbeb01fa323201ec005024d00ae00783fd00b60a0400380be8047007402f868e8003007401183a10a4211140158001007a160c6d78553021500f601e85210a8600ac0aa8e770b0e154c02e8001021500f62908545196633a42ee8092806b00d400e4023808a008c055807101ae00f40c48c72807b003c01e8073831234a201ec0e5016202040c48c4d007a147c039812501d60384222840081cb062468640e187fa007206bc0b10156003c6908c6f189234246b18cf70d521a9474e800919e501c601180b10156003c04085290012035c03881891a42312467981fb1a6d01c600781f51a52358c6268c73003a33fc2658d81069e01c471c8ce281af065c7504071839a003c040835d10fa01c40c84023808a035c0c48cd9015631cc0588c4d001e34a40048cff0046001c65740d7815602c40078d2118de3124664800919e6008c0038c9e81a3003c05f40c3838601ba060cd6f031630ba05dc18b178102d605a8c16816702cc68e40b983d63582056c0ad1ab102d60c58d5a8167062c5f740af84f6132c62940ad83163052049c52302c60f32028c17d0342302200dc075038235841a78d1c80273b74248818d128e0144453802d13ba00dc4c0822500260f542258a091426047c00d837f0255006e0098051114e00b408f8a1313ba12440c689470036318a028c051027a2772028c65b0181006e01f805b00de09a44c0813d006e229a009c257114e004c09584d101f5004e13989dd092206344a382f70126284c225815f006a28241fe89bf019e120c037855d00a1003e009805d001e277409e805d0026006c453407f83322f5202cc05900fe06f40d78bfc80b334cc5fd80591a7902a60e980919b6e15ba03fcbf9029634d2009c01300fe03ec048407f8026134405740398be60dea009c091027a004c00780ac802702cc048801d001e02a409e80df085e006c2488013016a07fc1fe80a502be18f405d4013803a1244007811b0036004c2b783fd00b6057c2a6809f00fe00e40d680eb19b60664668407f803601fc05c40b5803a003c059811b0122037c217801b018600d422780ef016a16f45f1818b1991030e00780b3012204f406f842f0036027c2c480eb19b902d600d80b5035a03ac667819919b102ce048801d027a112c09580c3001e024405481c50166007427780d10c7a02940ff40c3847a003c2118090815f006c10140ad8266215a054c0ad015202bc04880df001e004c11180c3047a04cc41a81e1106d030e007801b084902ce00789d8815b02a421780af003a024406f801b001e02b4059803500da03bc06c816d0a2631ea059c0a9001e27aa056c091015e02a4056800f13d60ac4007801d006a0752056c00f026620f2054c13d012302b404880a9003622ac057c01d1b6e1cf42a780b3015e179c04240a98036204a048c0ad0036204c009801b0c12030c04880d30256034403688a481230074248801b07fa057c456801d014a) (ReplayFast.packedGroup 6 0x840558125004e03841a781d3012236dc018814f00e5014e09281d280630d3c63483e71a4500861a78098803b008400b801d006604940078053006e02040a3800b0062008c4124053824a009c0e98015022d00c607181b50376018c0c3402b86ea136426b840d014d00860198069024a009c07080450042074c08e80911b6e034c6c081891ad900860228033003a01a404980ab01ca030c0928027001e00dc0408113028e20ec0738204803b00ac007804501c2049402980690066024c055801d0a5617842e78205043a01641b6896a803b011400780e1004e049406180e500a600ac034803300ba024c05580b7004201b400481f5003a00c401b80810252044c0a38321000e0cf400d8d3080630494070806f008a036c0a780751ad90076755801c805703840928069016e00ac75580af03a6175c060402b89aa136c0348083024a038405b806d00ba00cc0228053023e015c29680c1029e02c4018817f00550306019812509aa038429684db00d2020c061800f008a009c0728053006e02040a3834f069a0264055811b0252044c0038421067a1b3c00d8d5480af003c02280e1024a014c03485e101020d3c1a680571a2d02c609280e100de011406d814f01de023c06240838106056a053c0e501860eac001809c80a71354026c06d06e900ce019800f008a029c07080530099029e09288ec80a702ac02980e3025a04a419e808780ba03b2029c125004e049c0e9403380660494040800f01c20114026404f858603b2026c06f00d2017403685f31bce00f4028821100ea1a32017c125005d009e07280c300a6013c26d84d701c237b400780b11daa004402280270132014c02280b1002201a40708ed51bda013c26b84db004e024c0928142806335f40c48d68804f01a400880b1007e038402283eb001e15142f3818300ba01b42f985dd0c32056c013804d010e04840b2811f13d217e430680a7006218944ec803713aa102c11781ca814f352c0818c24804f004405880a7008a003c0a78037025200c419e80f7004d014e063811101aa00440588045001e01a402e85f30bba179c1ae86190216137426f813d0b06014c01880c101ee27a40a58103184a182c616414b9a96182c6a940f7818200f41a78d1a8063011404a803080a700dc02981d281cf38e409440d580ba01a408880c7014e03dc0738619024a03540a5814e82a302040a38045012a21a20a7c0e1026a034a073c47308e2039a06ac0f7014e03540a5c129067a03b20a1c34f01010356058806902220044022804d018e03dc077803508e611c403684391cae136426f80d502e903de03481110162050c00680f68287029c08d80e1024a074c08e8eab01a504f60ad81631ced024e049818903463042088c1250221042e02e847308e2042a088c0e1018e029c0888019174604f4096806d087104f60888135823a074a088c04501c2015406384730ade04441e781390b2a01742064111818e11c4070856f014e038402e801d83a6044400e410585ca0bac087805d0bba175407740c7813a0b7400782e500d20d6c086810f03a5027623c802585be0092049cc230316359a015c09f027a102200dc01b005604940368623006e16240228149001e215c02e80c7012601d41d78105013a002c69141058642050c1a78d6e8057006c03680370292003c08a805d03ee031c0498075022a070401540c790ca16fc42440938c4608042be88388057017464d80f101da331200dc0c7003621c40af81170126029c088401b90e23b2c1408151028a003c02e80ef020a01b408a802b02d62294451801b1139041608b8ecb050204740588105026a03da015c05d002604740368115027a276c205813d13d2275449a802b1329031e2dc814b018e053c16b809303a506de0788cab02fa328a0d9cccb02fa335a0d8c0ff17a506be65280ff1a7906ae68e81991a3d065e0cb8ca483530664663419f9aee06246af4105823a3b2c2b740db914a04f44ec4091823a024202ac10501b615bc02a805f033e002c0e485f10bda176c2f28007001205dc20b872f0d4637640d28c931a86142c69941a581fe065a0cfc06900da17b435a8084820b100c02ac06900c2003c06d856f023a19d403e805d0be217b408285db010a01540028077033e069407580ed006e14f20d2c12f03a5067e16b81d0832f062464d40d381a604f40fe419384ca07920c8c0cb02b90076105801c8027004c00e40a5814a00720c6c1e90039041e083801c824f049c00e410b821600720c2cdcd0039060e687801c830306cc00e4173842e00720b6c2c5003905460a8801c82ab055400e416382c600720b5c5bd0039057e28e801c82b7148c00e4153837200720a7ce490039052e0c9801c8293079c00e4145863a007209dc791003904ce39e801c826335e400e412999c60072092c1ab00390476635801c823738fc00e4119996e007208bc76500390446098801c820b131400e40e589860072071c4b50039036e32a801c81af133400e40c3898e007205cc1c100dd015e02b8189042102de0b880190ce902b600e848d0a4233c46c2858681430074246852102e5020600e81a90087045404a402f803a0ffc00e8445005302544ee4025803a0b9c26580b9004a00a40ae800f01560d6c67181d28053007401280b9022a132c1738081007618a47144025803a))) (q (q (ReplayFast.packedGroup 6 0xbc270818d017d00364158003009601b4071833d00ce10e42fe84e0800b004c0018001022a0174076803b000a03ac19e819b0a8614fc0c280670a95002608a8001002e001c004801d01e2007a004c0010026005c08a802900761774036802b000e069c02e84550bce002402b80f5032210cc65540098002004c00b8115005200ec00185dd0bda150c01680a1000e066c006805d0bce00bc0af813300f2019410e800f044e0022016c155015a056a015c013002e0454014803b0bce05a2007c0f5001e032465a4029802617b4012c115005e006a00bc1150002015407c808a802700040428001022a00fc0038028801f012408f4003822a0254001400d801e3182004ccbb02fa32e2001c1150002000c0388017003a00342f681b300aa1774017805d00da1154009800f000e009400482b306960aa44dd89b700ea32e2012c013139a275c4298075019a31f200eccbf02fa32f2004c115000217b402e8455003a01b4004819b000e00e40ab85b7003d0076045805b0696010200bc00d0bda00bc08a805d002e006c22a4017801a045400080710bba005c00685dd00e2000408a8007086606da00bc4330039004e0098454802301ac0be8062801b04540008071007e000c07c80b900d5000e0388001022a01740068011007603b40038005001203ac19e8117002e00a42f385dd035a000c0cd805f054a05dc01280770326011c61c402981fe009a012c06d0299005e08a803b000201b401f801f00060532008c00d000e00040178115002e004401f401f992605f46484017800200bc08a80ff004e00462f6811500350036000811501160044068800d01fe026a008c011022a000404285e7011600bc02e802d00be03b401a8017003e05ec2b7820902ce042200fc06d026e04cc06c401789ee0a4c2a2813102e1004608a8001010a17b402d85e7003e022c0a9802b0c1600bc1a689e8800717742f380390522063c0fc4001805e005c0008011002a045c6f88017004a030c07280690006045402e806d00620cf40978129006e00a41e18058806f009406180e5000204540368de709f60f0c03d8479087213740a085448063005c00080e500ba00da00bc05d0062005c0718061006f03b4144812c802f00c4071803700c2045400b4037822a01b42f680371bcd005e00580e3067a04bc09480170042189c03d403182d600c2024c0df039500c601781d280070434087802f0022000c0078df0805f01f40248031005e04ec021805d022a01b402680850bba007422a806f00aa023c0b6850880ab0154662818b17bd01560d0805480df022c079843300de040402a404d80fa0124018802f0276010c02e811500da005c02685dd002a00e40a280f308aa0534037808f06660a9a037c1a11791013608a807d009200c40178043002a013202bc05719a631fc662817702c2335202bc14d02fa31f2018c119022a00ec0d68007005e010c08a800b004e00fc07a805702fa01aa017c04300fa017408a806d020e00bc03780d901d6038c1ae80d7001e012c02f803b001606b401f81a5006100be083804300fa045402e806d06ba01bc00780d9005e00b2021c05d0002010c22a4071800201c2037c07d00ba05cc24d80ee80c706a40354057804e022407a81a8809b01340d080f280a32f840cc8bde809b006402880f301ea06645f0402180ba013200cc02100320684652404d80da008c0438015002e015c031856b0bca00be025804c805b017c016802e80af01cc0368023002a015c005806e80e705ac011406f82b21d040104063857a09f202cc4791cae04fc2fa405780c2008e042800700ae009c07f803f004601b40ac82bd010d015e02b800500b20014093842480b3003c0c080bc804f009c0cb40578076021202ac17d17b9014e0d081a3199901465fd819917f90136075804581c6035a01fc03f03dd0106000800f006700cc059403f82fa066469a403d8d0a00de02580d6806705f40d08bec8063001c0d7402f83622fea016c0fd0206324a015c02f005600b40368de7009600441d180d70bda00be015802f182a066460f402f8342068c6b8402b800205ba014c0c301ca0dd426c84d704fe0eac04e4027833205f464e402180fe2f4a00ec0dd034203a200dc001004200a405c80270be61784042819f003a03ec15e82c90036057c43c401b83a6001c0408147003500a60a480a503a5009e000800f00ba02e4276802880430004030401d800201b4007801d03a603640a68149010201bc0fb814710ce01d4020401d82560174000806d001e0474052815f0026087c03781f701b6102c2408075019e106c38d870b003a00fc05180210272048c2f3808d035602e40e783bc804301bc069856f03b500760378db70152034c0ed4019834606645e9400181c20114000801d00320f340264019804e000400a81170061000600e800f008a009c070806f005e00ac0348021000200dc120858880030074015800f008a009c070806f005e01a40108001024a053c0e980190d39008601985f30042024a019c03d00a20b5410883b7017500ae00e80e1016e397c015856f008a015434e8031806e014a015c0e1003a02dc72f8037024a04d200ec05d008a00740708027001e01b4015401d801e0114019801d005e008405580e5018604940138031022601740a84031801e0114019801d005e) (ReplayFast.packedGroup 3 0x9a006c043000217cc0424009808600042f9811500ba013c010400580a60142001c001022a0174027803a8003010c00985ed004a000c02580130bda01740048001008a03ba000c1150002004c2f68009000a016c0458003005e00d4006800f02f2065405080330696027c0ae80cb0169003e009800d0a4a045400085ed000637dc01e400d806a045400080130bda0024002805b0bba179c001802f001a005c15282d9001d005e01a81150002004c2f6800500b6179c001802f05ae003e0ce8174801b00d408a8001002617b4004800500b617742f380030096150c29f8105001a003c1f0846901ad003e00985e70006)) (q (ReplayFast.packedGroup 1 0x2c001c043000217cc08a800d0022001c001800e8023004400081150be2006a008c00d008600042f9811500da0b1c165809700460364007c01101e2) (ReplayFast.packedGroup 0 0xc02180010be604540038015001200640788004800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23771 : (runProg 6 (evenMask 217) (s23771,get4 s23771 0) p23771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h16 h20 h35 h39 h56 h66 h76 h80 h103 h108 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s23771 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4899 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,(R (R Z5807 u56 56) u120 120),Z1155,Z1155⟩,⟨(R (R Z2077 u103 103) u120 120),Z6835,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z353,(R (R Z5218 u56 56) u120 120),Z353,Z353⟩,⟨Z1359,Z6062,Z1359,Z1359⟩,⟨(R u45 Z2334 45),Z7183,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3373⟩,⟨⟨(R u12 Z579 12),(R Z5385 u20 20),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1508 29),Z6370,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2554 113),Z7559,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3642⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z5573 u56 56) u120 120),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u35 Z1819 35),Z6608,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2831,Z7836,Z2831,Z2831⟩,Z3885⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R Z5079 u20 20),(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1199,Z5899,Z1199,Z1199⟩,⟨(R u108 Z2165 108),Z6870,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3209⟩,⟨⟨(R u16 Z373 16),(R (R Z5281 u56 56) u120 120),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1406,Z6122,Z1406,Z1406⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7253,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3493⟩,⟨⟨(R Z721 u80 80),Z5436,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),Z6430,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2602 113),Z7647,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3716⟩,⟨⟨Z1028,Z5632,Z1028,Z1028⟩,⟨Z1863,Z6672,Z1863,Z1863⟩,Z2946,Z4754⟩⟩,⟨⟨⟨Z249,Z5121,Z249,Z249⟩,⟨Z1238,Z5978,Z1238,Z1238⟩,⟨(R u108 Z2269 108),Z6974,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3268⟩,⟨⟨(R u1 Z408 1),(R Z5327 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1446 124),Z6184,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2456 u44 44),Z7348,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3542⟩,⟨⟨(R u16 Z786 16),(R (R Z5477 u56 56) u120 120),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1593 93),Z6482,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2664,Z7708,Z2664,Z2664⟩,Z3771⟩,⟨⟨(R u93 Z1070 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1950,Z6720,Z1950,Z1950⟩,(R Z3021 u60 60),(R (R (R Z4795 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z5161 u56 56) u120 120),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1316,Z6018,Z1316,Z1316⟩,⟨(R u109 Z2313 109),Z7089,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318⟩,⟨⟨(R u12 Z522 12),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1489 93),Z6228,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7394,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3582⟩,⟨⟨(R (R Z907 u2 2) u20 20),(R (R Z5528 u56 56) u120 120),(R (R Z907 u2 2) u20 20),(R (R Z907 u2 2) u20 20)⟩,⟨Z1712,Z6528,Z1712,Z1712⟩,⟨Z2768,Z7747,Z2768,Z2768⟩,Z3854⟩,⟨⟨Z1125,Z5742,Z1125,Z1125⟩,⟨(R u39 (R u35 Z1984 35) 39),Z6773,(R u39 (R u35 Z1984 35) 39),(R u39 (R u35 Z1984 35) 39)⟩,(R u124 (R u108 Z3088 108) 124),Z4844⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5059,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1170,(R (R Z5839 u56 56) u120 120),Z1170,Z1170⟩,⟨(R Z2082 u120 120),Z6843,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3158⟩,⟨⟨Z359,(R (R Z5243 u56 56) u120 120),Z359,Z359⟩,⟨Z1369,Z6080,Z1369,Z1369⟩,⟨(R u45 Z2339 45),Z7214,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3439⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z6384,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2558 113),Z7592,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩,⟨⟨Z1016,(R (R Z5582 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u35 Z1825 35),Z6618,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R (R Z2837 u103 103) u120 120),(R (R (R Z4297 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z5088,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1209,Z5939,Z1209,Z1209⟩,⟨(R u108 Z2176 108),Z6876,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3233⟩,⟨⟨Z385,(R (R Z5303 u56 56) u120 120),Z385,Z385⟩,⟨Z1410,Z6132,Z1410,Z1410⟩,⟨(R u45 Z2395 45),Z7269,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3500⟩,⟨⟨Z767,Z5449,Z767,Z767⟩,⟨(R u29 Z1565 29),Z6444,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2614 113),Z7673,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3733⟩,⟨⟨Z1032,(R (R Z5643 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u109 Z1905 109),Z6678,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2970 u60 60),Z4763⟩⟩,⟨⟨⟨Z262,Z5131,Z262,Z262⟩,⟨Z1248,Z5986,Z1248,Z1248⟩,⟨(R u108 Z2279 108),Z6996,(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R u124 Z3291 124)⟩,⟨⟨Z466,(R (R (R Z5336 u20 20) u56 56) u120 120),Z466,Z466⟩,⟨(R u124 Z1454 124),Z6194,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u108 Z2473 108),Z7357,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3550⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R (R Z5499 u56 56) u120 120),(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u16 Z1623 16),Z6494,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2682 49),Z7722,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3795⟩,⟨⟨Z1095,Z5716,Z1095,Z1095⟩,⟨Z1962,Z6748,Z1962,Z1962⟩,(R u124 Z3030 124),Z4802⟩⟩,⟨⟨⟨Z300,(R (R Z5179 u56 56) u120 120),Z300,Z300⟩,⟨Z1327,Z6026,Z1327,Z1327⟩,⟨(R u109 Z2318 109),Z7108,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3326⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R Z5366 u20 20),(R (R (R Z559 u67 67) u73 73) u76 76),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨(R u93 Z1493 93),Z6256,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2525 49),Z7514,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3594⟩,⟨⟨(R u66 Z923 66),Z5537,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R (R Z1736 u2 2) u33 33),Z6540,(R (R Z1736 u2 2) u33 33),(R (R Z1736 u2 2) u33 33)⟩,⟨(R Z2781 u120 120),Z7759,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3873⟩,⟨⟨Z1136,(R (R Z5748 u56 56) u120 120),Z1136,Z1136⟩,⟨(R u39 Z2001 39),Z6802,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 Z3093 124),Z4852⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5068,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1181,(R (R Z5853 u56 56) u120 120),Z1181,Z1181⟩,⟨Z2145,Z6847,Z2145,Z2145⟩,Z3181⟩,⟨⟨Z365,Z5259,Z365,Z365⟩,⟨Z1389,Z6088,Z1389,Z1389⟩,⟨(R u109 Z2359 109),Z7238,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3458⟩,⟨⟨Z671,(R Z5411 u20 20),Z671,Z671⟩,⟨(R u93 Z1532 93),Z6400,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z7629,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩,Z3680⟩,⟨⟨Z1020,Z5601,Z1020,Z1020⟩,⟨Z1834,Z6654,Z1834,Z1834⟩,(R u49 Z2895 49),Z4553⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z5093,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,⟨(R (R Z1226 u20 20) u56 56),Z5958,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u35 Z2203 35),Z6887,(R u35 Z2203 35),(R u35 Z2203 35)⟩,Z3242⟩,⟨⟨Z392,(R Z5314 u20 20),Z392,Z392⟩,⟨(R u12 Z1416 12),Z6149,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2409 109),Z7284,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3506⟩,⟨⟨(R Z774 u80 80),Z5459,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1569 29),Z6454,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7687,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3756⟩,⟨⟨Z1036,(R (R Z5659 u56 56) u120 120),Z1036,Z1036⟩,⟨Z1936,Z6685,Z1936,Z1936⟩,(R u124 Z2984 124),Z4771⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5141,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1254,Z5998,Z1254,Z1254⟩,⟨(R u108 (R Z2290 u76 76) 108),Z7029,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,(R u124 Z3297 124)⟩,⟨⟨Z478,(R Z5345 u20 20),Z478,Z478⟩,⟨(R u29 Z1473 29),Z6210,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2494 49),Z7373,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3568⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z5511,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1628,Z6510,Z1628,Z1628⟩,⟨(R u113 Z2714 113),Z7726,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3813⟩,⟨⟨Z1111,(R (R Z5721 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1971,Z6754,Z1971,Z1971⟩,Z3038,Z4812⟩⟩,⟨⟨⟨(R u39 Z320 39),(R (R Z5189 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1348,Z6036,Z1348,Z1348⟩,⟨(R u109 Z2323 109),Z7151,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3337⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z5372 u20 20),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1497 93),Z6274,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),Z7525,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩,⟨⟨Z936,(R (R Z5547 u56 56) u120 120),Z936,Z936⟩,⟨(R u66 Z1754 66),Z6552,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨Z2785,Z7803,Z2785,Z2785⟩,Z3877⟩,⟨⟨Z1142,(R (R Z5770 u56 56) u120 120),Z1142,Z1142⟩,⟨(R u39 Z2034 39),Z6823,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 (R u108 Z3097 108) 124),(R (R Z4864 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z5073 u20 20),(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1195,(R (R Z5865 u56 56) u120 120),Z1195,Z1195⟩,⟨(R Z2157 u44 44),Z6860,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3205⟩,⟨⟨Z369,(R (R Z5264 u56 56) u120 120),Z369,Z369⟩,⟨Z1395,Z6100,Z1395,Z1395⟩,⟨(R u109 Z2364 109),Z7244,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3465⟩,⟨⟨Z716,Z5418,Z716,Z716⟩,⟨(R u93 Z1536 93),Z6412,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2588 49),Z7638,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3710⟩,⟨⟨Z1024,(R (R Z5613 u56 56) u120 120),Z1024,Z1024⟩,⟨(R u108 Z1858 108),Z6662,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u113 Z2933 113),(R (R Z4717 u56 56) u120 120)⟩⟩,⟨⟨⟨Z186,Z5106,Z186,Z186⟩,⟨Z1230,Z5966,Z1230,Z1230⟩,⟨(R u108 Z2219 108),Z6909,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3261⟩,⟨⟨(R Z401 u80 80),(R Z5320 u20 20),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1440,Z6168,Z1440,Z1440⟩,⟨(R u109 Z2421 109),Z7333,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3533⟩,⟨⟨(R u16 Z781 16),Z5466,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1583 93),Z6472,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7693,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3762⟩,⟨⟨Z1040,(R (R Z5676 u56 56) u120 120),Z1040,Z1040⟩,⟨Z1945,Z6704,Z1945,Z1945⟩,Z2999,(R Z4786 u20 20)⟩⟩,⟨⟨⟨Z287,Z5148,Z287,Z287⟩,⟨(R (R Z1304 u73 73) u81 81),Z6010,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u45 Z2305 45),Z7083,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3306⟩,⟨⟨(R (R Z508 u73 73) u76 76),(R Z5351 u20 20),(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨(R u93 Z1485 93),Z6218,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),Z7383,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5517 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z6518,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2734,Z7743,Z2734,Z2734⟩,Z3842⟩,⟨⟨Z1118,(R (R Z5734 u56 56) u120 120),Z1118,Z1118⟩,⟨Z1975,Z6760,Z1975,Z1975⟩,(R u124 Z3083 124),(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),(R (R (R Z5204 u20 20) u56 56) u120 120),(R (R (R Z348 u67 67) u69 69) u103 103),(R (R (R Z348 u67 67) u69 69) u103 103)⟩,⟨Z1355,Z6054,Z1355,Z1355⟩,⟨(R u109 Z2328 109),Z7169,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3353⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z5377 u20 20),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1504 29),Z6356,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2550 113),Z7543,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩,⟨⟨Z967,Z5557,Z967,Z967⟩,⟨(R u39 (R u35 Z1771 35) 39),Z6560,(R u39 (R u35 Z1771 35) 39),(R u39 (R u35 Z1771 35) 39)⟩,⟨(R u39 Z2803 39),Z7810,(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3881⟩,⟨⟨Z1146,(R (R Z5785 u56 56) u120 120),Z1146,Z1146⟩,⟨Z2043,Z6829,Z2043,Z2043⟩,(R u45 (R u29 Z3115 29) 45),Z4884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),(R (R Z4900 u56 56) u120 120),(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨Z1158,Z5809,Z1158,Z1158⟩,⟨(R (R Z2079 u103 103) u120 120),Z6838,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z354,Z5226,Z354,Z354⟩,⟨Z1360,Z6070,Z1360,Z1360⟩,⟨(R u45 Z2335 45),Z7204,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3375⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1509 29),Z6378,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2555 113),Z7577,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3644⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5576,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u35 Z1821 35),Z6610,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7844,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5081 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1201,Z5907,Z1201,Z1201⟩,⟨(R u108 Z2166 108),Z6873,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3211⟩,⟨⟨Z380,Z5284,Z380,Z380⟩,⟨Z1407,Z6126,Z1407,Z1407⟩,⟨(R u45 Z2385 45),Z7255,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3495⟩,⟨⟨Z722,Z5438,Z722,Z722⟩,⟨(R u29 Z1556 29),Z6434,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2603 113),Z7648,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3718⟩,⟨⟨Z1029,(R (R Z5634 u56 56) u120 120),Z1029,Z1029⟩,⟨(R u108 Z1864 108),Z6673,(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2952,Z4755⟩⟩,⟨⟨⟨Z255,(R (R Z5123 u56 56) u120 120),Z255,Z255⟩,⟨Z1239,Z5980,Z1239,Z1239⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6984,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3274⟩,⟨⟨Z459,(R Z5328 u20 20),Z459,Z459⟩,⟨(R u124 Z1448 124),Z6186,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2466 108),Z7349,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3545⟩,⟨⟨(R u16 Z787 16),Z5479,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1594 93),Z6484,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2669 124),Z7709,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3774⟩,⟨⟨(R u93 Z1077 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,Z6723,Z1951,Z1951⟩,(R Z3023 u60 60),(R Z4797 u20 20)⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5164,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨Z1321,Z6020,Z1321,Z1321⟩,⟨(R u109 Z2315 109),Z7091,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3319⟩,⟨⟨Z530,(R Z5361 u20 20),Z530,Z530⟩,⟨(R u93 Z1490 93),Z6232,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2522,Z7493,Z2522,Z2522⟩,Z3585⟩,⟨⟨(R Z908 u2 2),Z5532,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1723,Z6530,Z1723,Z1723⟩,⟨Z2769,Z7754,Z2769,Z2769⟩,Z3861⟩,⟨⟨Z1128,(R (R Z5743 u56 56) u120 120),Z1128,Z1128⟩,⟨(R u39 (R u35 Z1989 35) 39),Z6774,(R u39 (R u35 Z1989 35) 39),(R u39 (R u35 Z1989 35) 39)⟩,(R u124 Z3089 124),(R (R Z4845 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5060,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1172,(R (R Z5843 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u45 Z2084 45),Z6844,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3169⟩,⟨⟨(R u16 Z361 16),(R (R Z5254 u56 56) u120 120),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1375,Z6082,Z1375,Z1375⟩,⟨(R u109 Z2356 109),Z7226,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3452⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z6386,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2575,Z7608,Z2575,Z2575⟩,Z3675⟩,⟨⟨Z1017,(R (R Z5583 u56 56) u120 120),Z1017,Z1017⟩,⟨(R u35 Z1828 35),Z6620,(R u35 Z1828 35),(R u35 Z1828 35)⟩,(R (R Z2838 u103 103) u120 120),(R (R Z4353 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z5089,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1215,Z5942,Z1215,Z1215⟩,⟨(R u108 Z2178 108),Z6877,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3234⟩,⟨⟨Z386,(R (R Z5308 u56 56) u120 120),Z386,Z386⟩,⟨Z1411,Z6138,Z1411,Z1411⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7270,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3501⟩,⟨⟨(R Z771 u80 80),(R (R Z5450 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1566 29),Z6448,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2616 113),Z7680,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3737⟩,⟨⟨Z1033,(R (R Z5648 u56 56) u120 120),Z1033,Z1033⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z6680,(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,(R u124 Z2973 124),(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨Z263,(R (R Z5134 u56 56) u120 120),Z263,Z263⟩,⟨(R Z1249 u120 120),Z5988,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z7011,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3293⟩,⟨⟨(R u12 Z471 12),(R Z5341 u20 20),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u124 Z1457 124),Z6196,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u108 Z2478 108),Z7361,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3563⟩,⟨⟨(R u16 Z792 16),(R (R Z5504 u56 56) u120 120),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1624,Z6496,Z1624,Z1624⟩,⟨(R u49 Z2693 49),Z7723,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3799⟩,⟨⟨Z1101,Z5718,Z1101,Z1101⟩,⟨Z1966,Z6750,Z1966,Z1966⟩,(R u124 Z3031 124),Z4803⟩⟩,⟨⟨⟨Z308,Z5181,Z308,Z308⟩,⟨Z1328,Z6028,Z1328,Z1328⟩,⟨(R u109 Z2319 109),Z7114,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3328⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R Z5368 u20 20),(R (R (R Z560 u67 67) u73 73) u76 76),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨(R u93 Z1494 93),Z6262,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2526 49),Z7517,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3595⟩,⟨⟨(R u66 Z925 66),(R (R Z5538 u56 56) u120 120),(R u66 Z925 66),(R u66 Z925 66)⟩,⟨(R (R Z1737 u2 2) u33 33),Z6546,(R (R Z1737 u2 2) u33 33),(R (R Z1737 u2 2) u33 33)⟩,⟨(R Z2782 u120 120),Z7761,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3874⟩,⟨⟨Z1137,(R (R Z5749 u56 56) u120 120),Z1137,Z1137⟩,⟨Z2030,Z6818,Z2030,Z2030⟩,(R u124 (R u108 Z3094 108) 124),(R (R Z4855 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z5069 u56 56) u120 120),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1184,(R (R Z5858 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2146,Z6857,Z2146,Z2146⟩,Z3182⟩,⟨⟨Z366,Z5261,Z366,Z366⟩,⟨Z1390,Z6090,Z1390,Z1390⟩,⟨(R u109 Z2361 109),Z7240,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3460⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1533 93),Z6402,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2579 49),Z7633,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩,⟨⟨Z1021,(R (R Z5604 u56 56) u120 120),Z1021,Z1021⟩,⟨Z1837,Z6656,Z1837,Z1837⟩,(R u113 Z2921 113),(R (R Z4573 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5096,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5960,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u35 Z2209 35),Z6896,(R u35 Z2209 35),(R u35 Z2209 35)⟩,Z3258⟩,⟨⟨Z395,(R Z5316 u20 20),Z395,Z395⟩,⟨(R u12 Z1419 12),Z6150,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2411 109),Z7285,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3527⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R (R Z5460 u56 56) u120 120),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R u93 Z1580 93),Z6456,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7689,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3758⟩,⟨⟨Z1037,Z5662,Z1037,Z1037⟩,⟨Z1937,Z6687,Z1937,Z1937⟩,(R u124 Z2985 124),Z4773⟩⟩,⟨⟨⟨(R u66 Z284 66),Z5142,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u29 Z1255 29),Z6000,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2299 45),Z7039,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3300⟩,⟨⟨(R u66 Z502 66),(R Z5346 u20 20),(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u29 Z1477 29),Z6212,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z7374,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,Z3569⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z5512,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1650,Z6512,Z1650,Z1650⟩,⟨(R u113 Z2719 113),Z7727,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3816⟩,⟨⟨Z1112,Z5723,Z1112,Z1112⟩,⟨Z1972,Z6756,Z1972,Z1972⟩,Z3051,Z4817⟩⟩,⟨⟨⟨Z321,(R Z5193 u20 20),Z321,Z321⟩,⟨Z1349,Z6046,Z1349,Z1349⟩,⟨(R u109 Z2324 109),Z7158,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3339⟩,⟨⟨(R u12 Z567 12),(R Z5373 u20 20),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1499 93),Z6292,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2531 49),Z7526,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩,⟨⟨(R Z959 u20 20),Z5552,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u66 Z1756 66),Z6554,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R Z2786 u120 120),Z7804,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3878⟩,⟨⟨Z1143,(R (R Z5775 u56 56) u120 120),Z1143,Z1143⟩,⟨(R u39 Z2035 39),Z6824,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 (R u108 Z3098 108) 124),Z4869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z5075 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1196,(R (R Z5871 u56 56) u120 120),Z1196,Z1196⟩,⟨(R Z2158 u44 44),Z6861,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3206⟩,⟨⟨(R u16 Z370 16),Z5266,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1396,Z6102,Z1396,Z1396⟩,⟨(R u109 Z2365 109),Z7249,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3488⟩,⟨⟨(R Z718 u80 80),Z5422,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1552,Z6418,Z1552,Z1552⟩,⟨(R u49 (R u35 Z2589 35) 49),Z7639,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩,Z3712⟩,⟨⟨Z1025,Z5616,Z1025,Z1025⟩,⟨(R u108 Z1859 108),Z6664,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u113 Z2934 113),Z4751⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),(R (R Z5111 u56 56) u120 120),(R (R Z192 u67 67) u76 76),(R (R Z192 u67 67) u76 76)⟩,⟨Z1232,Z5968,Z1232,Z1232⟩,⟨(R u108 Z2225 108),Z6948,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3263⟩,⟨⟨Z402,(R Z5321 u20 20),Z402,Z402⟩,⟨Z1441,Z6178,Z1441,Z1441⟩,⟨(R u109 Z2424 109),Z7335,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3534⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R (R Z5469 u56 56) u120 120),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R u93 Z1590 93),Z6474,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7696,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3763⟩,⟨⟨Z1041,Z5687,Z1041,Z1041⟩,⟨Z1946,Z6708,Z1946,Z1946⟩,Z3011,(R Z4789 u20 20)⟩⟩,⟨⟨⟨Z288,(R (R Z5153 u56 56) u120 120),Z288,Z288⟩,⟨Z1307,Z6012,Z1307,Z1307⟩,⟨(R u45 Z2306 45),Z7084,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3309 124)⟩,⟨⟨Z512,(R Z5352 u20 20),Z512,Z512⟩,⟨(R u93 Z1486 93),Z6220,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),Z7384,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3577⟩,⟨⟨Z883,Z5521,Z883,Z883⟩,⟨(R Z1656 u80 80),Z6520,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2742,Z7744,Z2742,Z2742⟩,Z3847⟩,⟨⟨Z1119,Z5737,Z1119,Z1119⟩,⟨Z1976,Z6763,Z1976,Z1976⟩,(R u124 (R u108 Z3084 108) 124),Z4827⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),Z5208,(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨Z1356,Z6056,Z1356,Z1356⟩,⟨(R u45 Z2330 45),Z7177,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3357⟩,⟨⟨(R u12 Z573 12),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1505 29),Z6358,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2551 113),Z7544,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3635⟩,⟨⟨Z969,Z5558,Z969,Z969⟩,⟨(R u39 (R u35 Z1772 35) 39),Z6564,(R u39 (R u35 Z1772 35) 39),(R u39 (R u35 Z1772 35) 39)⟩,⟨Z2805,Z7811,Z2805,Z2805⟩,Z3882⟩,⟨⟨Z1147,Z5788,Z1147,Z1147⟩,⟨Z2069,Z6831,Z2069,Z2069⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4885 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4903,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1167,(R (R Z5812 u56 56) u120 120),Z1167,Z1167⟩,⟨(R (R Z2080 u103 103) u120 120),Z6840,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z356,(R (R Z5231 u56 56) u120 120),Z356,Z356⟩,⟨Z1365,Z6072,Z1365,Z1365⟩,⟨(R u45 Z2337 45),Z7207,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3378⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R Z5388 u20 20),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R u29 Z1510 29),Z6380,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2556 113),Z7583,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3649⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z5577 u56 56) u120 120),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u35 Z1822 35),Z6612,(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R Z2835 u120 120),Z3887⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5084 u20 20) u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,Z5934,Z1203,Z1203⟩,⟨(R u108 Z2174 108),Z6874,(R u108 Z2174 108),(R u108 Z2174 108)⟩,Z3216⟩,⟨⟨Z382,(R (R Z5294 u56 56) u120 120),Z382,Z382⟩,⟨Z1408,Z6128,Z1408,Z1408⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7266,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3496⟩,⟨⟨Z724,(R (R Z5439 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1557 29),Z6436,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2605 113),Z7651,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3719⟩,⟨⟨Z1030,Z5637,Z1030,Z1030⟩,⟨(R Z1867 u99 99),Z6674,(R Z1867 u99 99),(R Z1867 u99 99)⟩,Z2956,Z4757⟩⟩,⟨⟨⟨Z256,Z5127,Z256,Z256⟩,⟨Z1241,Z5982,Z1241,Z1241⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6987,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3280⟩,⟨⟨(R u12 Z460 12),(R Z5329 u20 20),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1450,Z6188,Z1450,Z1450⟩,⟨(R u108 Z2467 108),Z7354,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3546⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z5489,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1595 93),Z6486,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2677 u120 120),Z7711,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3793⟩,⟨⟨(R u93 Z1083 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1954,Z6726,Z1954,Z1954⟩,(R u124 Z3026 124),Z4799⟩⟩,⟨⟨⟨Z293,Z5172,Z293,Z293⟩,⟨Z1322,Z6022,Z1322,Z1322⟩,⟨(R u109 Z2316 109),Z7093,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3320⟩,⟨⟨Z531,(R Z5363 u20 20),Z531,Z531⟩,⟨(R u93 Z1491 93),Z6238,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2523 49),Z7501,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩,⟨⟨Z920,Z5535,Z920,Z920⟩,⟨(R (R Z1734 u2 2) u33 33),Z6532,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2778,Z7755,Z2778,Z2778⟩,Z3866⟩,⟨⟨Z1131,Z5745,Z1131,Z1131⟩,⟨(R u39 (R u35 Z1994 35) 39),Z6775,(R u39 (R u35 Z1994 35) 39),(R u39 (R u35 Z1994 35) 39)⟩,(R u124 (R u108 Z3090 108) 124),Z4849⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5062,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1177,(R (R Z5848 u56 56) u120 120),Z1177,Z1177⟩,⟨(R (R Z2133 u73 73) u97 97),Z6845,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3170⟩,⟨⟨(R u16 Z362 16),Z5256,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1380,Z6084,Z1380,Z1380⟩,⟨(R u109 Z2357 109),Z7227,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),Z6388,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2576 49),Z7618,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3677⟩,⟨⟨Z1018,(R (R Z5594 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1830,Z6622,Z1830,Z1830⟩,(R Z2839 u103 103),(R (R Z4405 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z5091,Z141,Z141⟩,⟨(R Z1222 u20 20),Z5946,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2187,Z6878,Z2187,Z2187⟩,Z3235⟩,⟨⟨Z389,(R (R Z5309 u56 56) u120 120),Z389,Z389⟩,⟨Z1413,Z6146,Z1413,Z1413⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7271,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3503⟩,⟨⟨(R Z772 u80 80),Z5455,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),Z6450,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2626 u99 99),Z7681,(R Z2626 u99 99),(R Z2626 u99 99)⟩,Z3738⟩,⟨⟨Z1034,(R (R Z5649 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1924,Z6681,Z1924,Z1924⟩,(R u124 Z2976 124),Z4769⟩⟩,⟨⟨⟨Z267,Z5138,Z267,Z267⟩,⟨(R Z1252 u120 120),Z5990,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z7022,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3294⟩,⟨⟨(R u12 Z472 12),(R Z5342 u20 20),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R Z1460 u76 76),Z6202,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2485 u80 80),Z7371,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3564⟩,⟨⟨(R u16 Z793 16),(R (R Z5505 u56 56) u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1625 16),Z6502,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2708 113),Z7724,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3800⟩,⟨⟨Z1107,Z5719,Z1107,Z1107⟩,⟨Z1967,Z6752,Z1967,Z1967⟩,(R u124 Z3032 124),Z4804⟩⟩,⟨⟨⟨(R u39 Z309 39),(R (R Z5183 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1330,Z6030,Z1330,Z1330⟩,⟨(R u109 Z2320 109),Z7117,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3333⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z5369 u20 20) u56 56) u120 120),(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R u93 Z1495 93),Z6270,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2528 49),Z7518,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3596⟩,⟨⟨(R u66 Z926 66),Z5540,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u66 Z1751 66),Z6548,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R Z2783 u120 120),Z7762,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3875⟩,⟨⟨Z1138,Z5752,Z1138,Z1138⟩,⟨(R u39 Z2031 39),Z6819,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u124 (R u108 Z3095 108) 124),Z4857⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5071,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1190,(R (R Z5859 u56 56) u120 120),Z1190,Z1190⟩,⟨Z2154,Z6858,Z2154,Z2154⟩,Z3183⟩,⟨⟨(R u16 Z367 16),Z5262,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1393,Z6092,Z1393,Z1393⟩,⟨(R u109 Z2362 109),Z7242,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3462⟩,⟨⟨Z696,(R (R (R Z5414 u20 20) u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1534 93),Z6408,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2586 49),Z7635,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3707⟩,⟨⟨Z1022,Z5607,Z1022,Z1022⟩,⟨(R u108 Z1855 108),Z6658,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u113 Z2927 113),(R (R Z4693 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u66 Z180 66),(R (R Z5098 u56 56) u120 120),(R u66 Z180 66),(R u66 Z180 66)⟩,⟨Z1228,Z5962,Z1228,Z1228⟩,⟨(R Z2212 u44 44),Z6897,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3259⟩,⟨⟨Z398,(R Z5317 u20 20),Z398,Z398⟩,⟨(R u12 Z1425 12),Z6154,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2412 109),Z7289,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3528⟩,⟨⟨(R u16 Z779 16),Z5463,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1581 93),Z6462,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7691,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3759⟩,⟨⟨Z1038,(R (R Z5668 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1940,Z6688,Z1940,Z1940⟩,(R u124 Z2987 124),(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u66 Z285 66),Z5143,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u93 Z1281 93),Z6006,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2301 45),Z7054,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3302 124)⟩,⟨⟨(R u66 Z503 66),(R Z5347 u20 20),(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u29 Z1483 29),Z6214,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2506 113),Z7375,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3572⟩,⟨⟨(R u16 Z797 16),Z5514,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1653 u80 80),Z6514,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2720 113),Z7728,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3823⟩,⟨⟨Z1114,Z5724,Z1114,Z1114⟩,⟨Z1973,Z6758,Z1973,Z1973⟩,(R u124 Z3080 124),Z4819⟩⟩,⟨⟨⟨Z334,(R Z5197 u20 20),Z334,Z334⟩,⟨Z1353,Z6048,Z1353,Z1353⟩,⟨(R u109 Z2325 109),Z7163,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3351⟩,⟨⟨(R u12 Z568 12),(R Z5375 u20 20),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1501 29),Z6350,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2532 49),Z7540,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3619⟩,⟨⟨(R Z960 u20 20),Z5554,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1759 u97 97),Z6556,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2787,Z7805,Z2787,Z2787⟩,Z3879⟩,⟨⟨Z1144,(R (R Z5779 u56 56) u120 120),Z1144,Z1144⟩,⟨(R u39 Z2037 39),Z6825,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 Z3100 124),(R (R Z4872 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z5077 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1197,Z5883,Z1197,Z1197⟩,⟨(R Z2159 u44 44),Z6862,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3207⟩,⟨⟨(R u16 Z371 16),Z5267,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1400,Z6114,Z1400,Z1400⟩,⟨Z2382,Z7251,Z2382,Z2382⟩,Z3489⟩,⟨⟨(R Z719 u80 80),(R (R Z5427 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,Z6426,Z1553,Z1553⟩,⟨(R u49 Z2590 49),Z7644,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3713⟩,⟨⟨Z1026,Z5620,Z1026,Z1026⟩,⟨(R u108 Z1861 108),Z6666,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u113 Z2939 113),(R Z4752 u20 20)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5116,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1233,Z5974,Z1233,Z1233⟩,⟨Z2231,Z6951,Z2231,Z2231⟩,Z3264⟩,⟨⟨(R Z403 u80 80),(R Z5322 u20 20),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u124 Z1443 124),Z6180,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2435,Z7343,Z2435,Z2435⟩,Z3536⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5474,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u93 Z1591 93),Z6476,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u124 Z2662 124),Z7706,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3765⟩,⟨⟨Z1042,(R (R Z5689 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1947,Z6712,Z1947,Z1947⟩,Z3015,(R Z4790 u20 20)⟩⟩,⟨⟨⟨Z289,Z5158,Z289,Z289⟩,⟨Z1309,Z6014,Z1309,Z1309⟩,⟨(R u45 Z2310 45),Z7085,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u12 Z518 12),(R Z5353 u20 20),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1487 93),Z6222,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),Z7388,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3578⟩,⟨⟨(R (R Z904 u2 2) u20 20),Z5523,(R (R Z904 u2 2) u20 20),(R (R Z904 u2 2) u20 20)⟩,⟨(R Z1657 u80 80),Z6522,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2754,Z7745,Z2754,Z2754⟩,Z3848⟩,⟨⟨Z1120,(R (R Z5739 u56 56) u120 120),Z1120,Z1120⟩,⟨(R u39 (R u35 Z1978 35) 39),Z6769,(R u39 (R u35 Z1978 35) 39),(R u39 (R u35 Z1978 35) 39)⟩,(R u124 (R u108 Z3086 108) 124),Z4829⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u103 103),Z5211,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1357,Z6058,Z1357,Z1357⟩,⟨(R u45 Z2331 45),Z7178,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3359⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z5380 u20 20),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1506 29),Z6360,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2552 113),Z7545,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩,⟨⟨Z971,Z5567,Z971,Z971⟩,⟨(R u35 (R Z1789 u33 33) 35),Z6568,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u39 Z2807 39),Z7833,(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3883⟩,⟨⟨Z1148,(R (R Z5798 u56 56) u120 120),Z1148,Z1148⟩,⟨Z2071,Z6833,Z2071,Z2071⟩,(R u45 (R u29 Z3124 29) 45),(R (R Z4890 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R Z5057 u20 20),(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1169,(R (R Z5813 u56 56) u120 120),Z1169,Z1169⟩,⟨(R (R Z2081 u103 103) u120 120),Z6842,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z358 16),Z5236,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1368,Z6078,Z1368,Z1368⟩,⟨(R u45 Z2338 45),Z7210,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3385⟩,⟨⟨Z618,(R Z5389 u20 20),Z618,Z618⟩,⟨(R u93 Z1527 93),Z6382,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2557 113),Z7584,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3671⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5580,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u35 Z1824 35),Z6614,(R u35 Z1824 35),(R u35 Z1824 35)⟩,(R (R Z2836 u103 103) u120 120),(R (R Z4173 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R Z5086 u20 20),(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1204,Z5935,Z1204,Z1204⟩,⟨(R u108 Z2175 108),Z6875,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3228⟩,⟨⟨Z383,(R (R Z5299 u56 56) u120 120),Z383,Z383⟩,⟨Z1409,Z6130,Z1409,Z1409⟩,⟨(R u45 Z2394 45),Z7268,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3498⟩,⟨⟨Z750,Z5441,Z750,Z750⟩,⟨(R u29 Z1564 29),Z6440,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),Z7666,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3722⟩,⟨⟨Z1031,(R (R Z5639 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6676,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2965,Z4758⟩⟩,⟨⟨⟨Z261,Z5129,Z261,Z261⟩,⟨Z1244,Z5984,Z1244,Z1244⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6988,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,(R (R Z3290 u56 56) u60 60)⟩,⟨⟨(R u12 Z462 12),(R Z5330 u20 20),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u124 Z1452 124),Z6192,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2472 108),Z7356,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3547⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R (R Z5495 u56 56) u120 120),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1606,Z6490,Z1606,Z1606⟩,⟨Z2681,Z7718,Z2681,Z2681⟩,Z3794⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z5713 u56 56) u120 120),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1956,Z6727,Z1956,Z1956⟩,(R u124 Z3029 124),Z4800⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5174 u56 56) u120 120),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1323,Z6024,Z1323,Z1323⟩,⟨(R u109 Z2317 109),Z7106,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3325⟩,⟨⟨Z557,(R Z5364 u20 20),Z557,Z557⟩,⟨(R u93 Z1492 93),Z6254,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2524 49),Z7504,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩,⟨⟨(R u66 Z921 66),Z5536,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R (R Z1735 u2 2) u33 33),Z6538,(R (R Z1735 u2 2) u33 33),(R (R Z1735 u2 2) u33 33)⟩,⟨Z2780,Z7758,Z2780,Z2780⟩,Z3868⟩,⟨⟨Z1134,Z5746,Z1134,Z1134⟩,⟨(R u39 (R u35 Z1996 35) 39),Z6798,(R u39 (R u35 Z1996 35) 39),(R u39 (R u35 Z1996 35) 39)⟩,(R u124 (R u108 Z3092 108) 124),Z4850⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5064,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1180,(R (R Z5849 u56 56) u120 120),Z1180,Z1180⟩,⟨Z2136,Z6846,Z2136,Z2136⟩,Z3180⟩,⟨⟨(R u16 Z364 16),Z5257,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1383,Z6086,Z1383,Z1383⟩,⟨(R u109 Z2358 109),Z7234,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5410 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z6392,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),Z7625,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3679⟩,⟨⟨Z1019,Z5599,Z1019,Z1019⟩,⟨Z1831,Z6628,Z1831,Z1831⟩,Z2893,Z4549⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5092,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5954,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2189,Z6880,Z2189,Z2189⟩,Z3237⟩,⟨⟨Z391,(R Z5313 u20 20),Z391,Z391⟩,⟨Z1414,Z6148,Z1414,Z1414⟩,⟨(R u45 Z2398 45),Z7278,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3505⟩,⟨⟨(R Z773 u80 80),Z5458,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1568 29),Z6452,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2628,Z7684,Z2628,Z2628⟩,Z3739⟩,⟨⟨Z1035,Z5654,Z1035,Z1035⟩,⟨Z1935,Z6683,Z1935,Z1935⟩,(R u124 Z2983 124),Z4770⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5139,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1253 u120 120),Z5992,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z7027,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u12 Z475 12),(R Z5343 u20 20),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1470 29),Z6204,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),Z7372,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3566⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z5510,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u16 Z1626 16),Z6504,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2713 113),Z7725,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3811⟩,⟨⟨Z1108,Z5720,Z1108,Z1108⟩,⟨Z1969,Z6753,Z1969,Z1969⟩,(R u124 Z3034 124),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u39 Z310 39),(R (R Z5188 u56 56) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1343,Z6034,Z1343,Z1343⟩,⟨(R u109 Z2321 109),Z7132,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3335⟩,⟨⟨(R (R Z563 u67 67) u76 76),(R Z5371 u20 20),(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u93 Z1496 93),Z6272,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2529 49),Z7523,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩,⟨⟨(R Z931 u81 81),Z5541,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u66 Z1753 66),Z6550,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R Z2784 u120 120),Z7765,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3876⟩,⟨⟨Z1139,(R (R Z5757 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u39 Z2032 39),Z6821,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3096 124),Z4858⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5072,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1193,(R (R Z5864 u56 56) u120 120),Z1193,Z1193⟩,⟨Z2156,Z6859,Z2156,Z2156⟩,Z3195⟩,⟨⟨(R u16 Z368 16),Z5263,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1394,Z6098,Z1394,Z1394⟩,⟨(R u109 Z2363 109),Z7243,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3464⟩,⟨⟨Z714,(R Z5417 u20 20),Z714,Z714⟩,⟨(R u93 Z1535 93),Z6410,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z7637,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩,Z3708⟩,⟨⟨Z1023,Z5608,Z1023,Z1023⟩,⟨Z1856,Z6660,Z1856,Z1856⟩,(R u113 Z2928 113),(R (R Z4713 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5104,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨Z1229,Z5964,Z1229,Z1229⟩,⟨(R u108 Z2218 108),Z6901,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3260⟩,⟨⟨(R Z400 u80 80),(R Z5318 u20 20),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1435 u20 20) u60 60),Z6156,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2420 109),Z7312,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3531⟩,⟨⟨(R u16 Z780 16),Z5464,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1582 93),Z6470,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7692,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3761⟩,⟨⟨Z1039,Z5674,Z1039,Z1039⟩,⟨Z1943,Z6700,Z1943,Z1943⟩,Z2997,(R Z4784 u20 20)⟩⟩,⟨⟨⟨(R u66 Z286 66),(R (R Z5144 u56 56) u120 120),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u93 Z1293 93),Z6008,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2302 45),Z7082,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u124 Z3303 124)⟩,⟨⟨Z504,(R (R (R Z5348 u20 20) u56 56) u120 120),Z504,Z504⟩,⟨(R u93 Z1484 93),Z6216,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),Z7376,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3574⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5516,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1654,Z6516,Z1654,Z1654⟩,⟨Z2731,Z7742,Z2731,Z2731⟩,Z3830⟩,⟨⟨Z1117,Z5732,Z1117,Z1117⟩,⟨Z1974,Z6759,Z1974,Z1974⟩,(R u124 (R u108 Z3081 108) 124),Z4821⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z5198 u20 20),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1354,Z6050,Z1354,Z1354⟩,⟨(R u109 Z2326 109),Z7165,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3352⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z5376 u20 20),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1502 29),Z6354,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2549 113),Z7542,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3620⟩,⟨⟨Z962,(R (R Z5555 u56 56) u120 120),Z962,Z962⟩,⟨(R u39 (R u35 Z1770 35) 39),Z6558,(R u39 (R u35 Z1770 35) 39),(R u39 (R u35 Z1770 35) 39)⟩,⟨(R u39 Z2801 39),Z7806,(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3880⟩,⟨⟨Z1145,(R (R Z5784 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u39 Z2039 39),Z6828,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3105,Z4874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z5078 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,Z5886,Z1198,Z1198⟩,⟨(R u108 Z2164 108),Z6869,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3208⟩,⟨⟨Z372,(R (R Z5273 u56 56) u120 120),Z372,Z372⟩,⟨Z1403,Z6118,Z1403,Z1403⟩,⟨(R u45 Z2383 45),Z7252,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3491⟩,⟨⟨(R Z720 u80 80),Z5434,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),Z6428,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z7646,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩,Z3715⟩,⟨⟨Z1027,(R (R Z5621 u56 56) u120 120),Z1027,Z1027⟩,⟨(R u108 Z1862 108),Z6668,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2942,Z4753⟩⟩,⟨⟨⟨Z247,Z5118,Z247,Z247⟩,⟨Z1235,Z5976,Z1235,Z1235⟩,⟨(R Z2241 u99 99),Z6971,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3267⟩,⟨⟨(R Z405 u80 80),(R (R (R Z5323 u20 20) u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1444,Z6182,Z1444,Z1444⟩,⟨(R u16 Z2455 16),Z7345,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3540⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z5476,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u93 Z1592 93),Z6478,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u124 Z2663 124),Z7707,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3767⟩,⟨⟨(R u29 Z1044 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1948,Z6719,Z1948,Z1948⟩,Z3018,(R Z4792 u20 20)⟩⟩,⟨⟨⟨(R u66 Z290 66),Z5159,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1311,Z6016,Z1311,Z1311⟩,⟨(R u45 Z2312 45),Z7087,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3317⟩,⟨⟨(R u12 Z519 12),(R Z5356 u20 20),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1488 93),Z6224,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),Z7393,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3581⟩,⟨⟨(R (R Z906 u2 2) u20 20),Z5527,(R (R Z906 u2 2) u20 20),(R (R Z906 u2 2) u20 20)⟩,⟨(R Z1658 u80 80),Z6524,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2757 u56 56),Z7746,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3850⟩,⟨⟨Z1121,Z5741,Z1121,Z1121⟩,⟨(R u39 (R u35 Z1983 35) 39),Z6771,(R u39 (R u35 Z1983 35) 39),(R u39 (R u35 Z1983 35) 39)⟩,(R u124 Z3087 124),Z4833⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z5213,(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨Z1358,Z6060,Z1358,Z1358⟩,⟨(R u45 Z2332 45),Z7180,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3372⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z5383 u20 20),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1507 29),Z6362,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2553 113),Z7552,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩,⟨⟨Z980,(R (R Z5568 u56 56) u120 120),Z980,Z980⟩,⟨Z1818,Z6606,Z1818,Z1818⟩,⟨Z2828,Z7835,Z2828,Z2828⟩,Z3884⟩,⟨⟨Z1154,(R (R Z5803 u56 56) u120 120),Z1154,Z1154⟩,⟨Z2074,Z6834,Z2074,Z2074⟩,(R u45 (R u29 Z3125 29) 45),(R (R Z4894 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23771 ok23771)
