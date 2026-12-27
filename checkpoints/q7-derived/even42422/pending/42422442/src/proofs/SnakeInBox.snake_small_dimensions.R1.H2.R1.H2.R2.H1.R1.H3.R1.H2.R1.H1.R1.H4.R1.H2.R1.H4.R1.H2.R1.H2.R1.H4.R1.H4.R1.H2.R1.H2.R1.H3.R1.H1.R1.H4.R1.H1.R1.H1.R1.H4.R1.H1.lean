import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s31294 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 59926403915789) (lf 1080981571400237142) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 1116991671688134708) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 1130538762373087342) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11342520455) (lf 3375485) (lf 11342520455) (lf 11342520455)) (node (lf 134702591025317) (lf 117653516058654) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 138546787237952) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727597867123) (lf 12349194254) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220629) (lf 1080958479508570156) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 1134999473396285480) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 1080981565829988430) (lf 17114587351) (lf 17114587351)) (node (lf 8121131113) (lf 114360350015526) (lf 8121131113) (lf 8121131113))) (node (node (lf 125906229436549) (lf 6442999872) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 7527091332868290822190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 1130511268542185492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227907) (lf 1153055658313941062) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 61026049810471) (lf 139646433230915) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197523471) (lf 100062001102902) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735787) (lf 130851011411976) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1206988890263601156) (lf 95668450738206) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101717107957927) (lf 1144026463994478622) (lf 101717107957927) (lf 101717107957927)) (node (lf 991319) (lf 1135039055815114816) (lf 991319) (lf 991319)) (node (lf 139104933028069) (lf 129752305074196) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118209782145159) (lf 1116988376039227438) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592287) (lf 9150395803058917769260) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 136347495694420) (lf 1892515) (lf 1892515)) (node (lf 1153058410180968632) (lf 2097336) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 100616656707719) (lf 109962102308936) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874311) (lf 9150503890549486485550) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915945) (lf 1130534359494672422) (lf 136904835915945) (lf 136904835915945)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664260774) (lf 1135001672419213342) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716465226540220488) (lf 1116992771199713334) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856913489) (lf 1153030365385375752) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13758472325) (lf 117658683621406) (lf 13758472325) (lf 13758472325)) (node (lf 9076626847213796245654) (lf 1144031961552699422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 9150548940839411433544) (lf 1827037) (lf 1827037)) (node (lf 69826975260727) (lf 130851950936086) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1810573) (lf 100060054945846) (lf 1810573) (lf 1810573)) (node (lf 21475369022) (lf 1144008871808335916) (lf 21475369022) (lf 21475369022)) (node (lf 6778560549) (lf 1135039055815114848) (lf 6778560549) (lf 6778560549)) (node (lf 141304224653501) (lf 134155988795496) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1333088032240467976) (lf 5637783619) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 128106595147973) (lf 1116988373153349678) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052578913616040) (lf 138001998348358) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 1482805) (lf 98962489376798) (lf 1482805) (lf 1482805)) (node (lf 7852433491) (lf 9372062982216054931510) (lf 7852433491) (lf 7852433491)) (node (lf 1153054011731837160) (lf 12349177868) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171593) (lf 918841537642201128) (lf 1171593) (lf 1171593)) (node (lf 516147) (lf 92365419708456) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 1080976068271931468) (lf 8389369941) (lf 8389369941)) (node (lf 140204310421719) (lf 114360215797796) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1400995) (lf 1135007172595253302) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1135001672419541036) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986864231) (lf 1130538755527983112) (lf 7986864231) (lf 7986864231)) (node (lf 9445881521099733975230) (lf 140751448506448) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1400875) (lf 6443139139) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 1135006070465888308) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091627) (lf 1130531063107223622) (lf 139104396091627) (lf 139104396091627)) (lf 3424567)))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856010252) (lf 1135024766928781398) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886822541) (lf 8855401024664405458996) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 76974940848136) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13490004101) (lf 3473789) (lf 13490004101) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 138546787123230) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917328870719638) (lf 131948912214080) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727597867093) (lf 1153055654555844622) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12147925139) (lf 1144008874291871788) (lf 12147925139) (lf 12147925139)) (node (lf 4094074925) (lf 1134999473396383784) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 136347495694414) (lf 942181) (lf 942181)) (node (lf 141303956300009) (lf 134151559610406) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8412526037914533249156) (lf 131954482479168) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044231) (lf 819750796135940142) (lf 127008023044231) (lf 127008023044231)) (node (lf 66528037642313) (lf 1130533258775068692) (lf 66528037642313) (lf 66528037642313)) (node (lf 3482023) (lf 1153051262549065832) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 11142328842320922066958) (lf 1135043456478969976) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535523156041) (lf 1144014369366474806) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735727) (lf 882806691161735176) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1207006484530044932) (lf 10939269150) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105015777091735) (lf 131948912164894) (lf 105015777091735) (lf 105015777091735)) (node (lf 696393) (lf 918844280381472840) (lf 696393) (lf 696393)) (node (lf 1135043461982863588) (lf 1153051256911921172) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 963870385950048390) (lf 107214463942708) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 7527091331768779194412) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 1135039055815114836) (lf 1990851) (lf 1990851)) (node (lf 2072827) (lf 17181474884) (lf 2072827) (lf 2072827))) (node (node (lf 127005875364007) (lf 112155823800387) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 963865983540903982) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 1507451) (lf 136904835899593) (lf 136904835899593)) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3260771) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 95662746484766) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178579145) (lf 1080963973643927606) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662138960) (lf 1153049057083326472) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 25840603750411) (lf 13087014942) (lf 25840603750411) (lf 25840603750411)) (node (lf 136901614297269) (lf 139646433230878) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827027) (lf 112155823816780) (lf 1827027) (lf 1827027)) (node (lf 113039213253971786519461942) (lf 891813891356016662) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10551816850382935736334) (lf 100066497560630) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 614467) (lf 9150503889449974857772) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 1144052852273938528) (lf 15638241445) (lf 15638241445)) (node (lf 9445872513899808129212) (lf 135255903092846) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101716168335497) (lf 6443089987) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147913) (lf 7379517383576880857140) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 138004682702958) (lf 15906726059) (lf 15906726059)) (lf 3391789))) (node (node (node (lf 13355786375) (lf 3195253) (lf 13355786375) (lf 13355786375)) (node (lf 11363716799950764785700) (lf 100059853537310) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 7852433477) (lf 112155421147200) (lf 7852433477) (lf 7852433477)) (node (lf 1153054011597586640) (lf 1107986672799105036) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14026907785) (lf 783720904101576748) (lf 14026907785) (lf 14026907785)) (node (lf 94905178124558540946620442) (lf 7896107275837910876200) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2072797) (lf 9150666036628746534988) (lf 2072797) (lf 2072797)) (node (lf 140204310323383) (lf 134151425392676) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29140078338053) (lf 5235015715) (lf 29140078338053) (lf 29140078338053)) (node (lf 112713432342661) (lf 9298122878036193493036) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986798631) (lf 16845471756) (lf 7986798631) (lf 7986798631)) (node (lf 141304359002353) (lf 7674737355146901635140) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 3154468875) (lf 136350381572180) (lf 3154468875) (lf 3154468875)) (node (lf 42336231399437) (lf 9150485879449511854132) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639725) (lf 140754334302278) (lf 139104127639725) (lf 139104127639725)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 131954482479200) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898132620) (lf 1116991671688233012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574799) (lf 90169080578056) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 963880277192015902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 117654187327552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329300565) (lf 7231862348601457147924) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 2080563219) (lf 95668451049518) (lf 2080563219) (lf 2080563219)) (node (lf 1548469) (lf 783720899605282860) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 1135043453861691470) (lf 1892581) (lf 1892581)) (node (lf 141303956283577) (lf 13154844740) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 25841275035655) (lf 139648916504640) (lf 25841275035655) (lf 25841275035655)) (node (lf 8486466154191170060422) (lf 1080959575597252654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820840) (lf 140754333892628) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 92365419511838) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434569) (lf 918834385179476022) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762366017710) (lf 7305793433487435923464) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13758472331) (lf 112161125400606) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669463) (lf 117653516222494) (lf 135802102669463) (lf 135802102669463)) (node (lf 991305) (lf 963880277192065096) (lf 991305) (lf 991305)) (node (lf 1135041812513980596) (lf 7305649325995941199894) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 188425) (lf 98966986031156) (lf 188425) (lf 188425)) (node (lf 12819292335) (lf 9150404810258172526636) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 1080981565830070358) (lf 1876069) (lf 1876069)) (node (lf 2072701) (lf 135253218738246) (lf 2072701) (lf 2072701))) (node (node (lf 8486285992611741450374) (lf 112161125564492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 1080959575597416494) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803241) (lf 16846028880) (lf 136905372803241) (lf 136905372803241)) (lf 3490079))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1543577607) (lf 1543577607)) (node (lf 92487031301390908245950482) (lf 1116988373152940062) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131955422757064) (lf 963870382258569270) (lf 131955422757064) (lf 131955422757064)) (node (lf 132507192107217) (lf 6051207673089068548108) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 43433863667727) (lf 136350381572126) (lf 43433863667727) (lf 43433863667727)) (node (lf 136351858475188) (lf 774711501327269928) (lf 136351858475188) (lf 136351858475188)) (node (lf 2056403) (lf 1144026463994495052) (lf 2056403) (lf 2056403)) (node (lf 136905775538391) (lf 140749837615126) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 86441664369572064459407374) (lf 100066497658934) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 963864884029276204) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 1130494775062216712) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902529086) (lf 891820490707484740) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 128105521160357) (lf 136350381572174) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044949476249747652) (lf 9150404814656219037748) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 1130517868833275972) (lf 1941613) (lf 1941613)) (lf 3506479))) (node (node (node (lf 11208417415) (lf 3162487) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740197) (lf 963870381587218462) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 1117004865827602496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986896979) (lf 82472901722126) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 900814494413422636) (lf 1204243) (lf 1204243)) (node (lf 2056381) (lf 8855355982071061905448) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 9372062994310682837068) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363702) (lf 140749837729828) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88255274414894044026257412) (lf 10939433024) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 1144008871808598060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 1130537656284774412) (lf 15638257863) (lf 15638257863)) (node (lf 141304291885304) (lf 1153035866970128452) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 11611234443) (lf 138546787287107) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 963869282075787316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 1130534363923857512) (lf 132507057823917) (lf 132507057823917)) (lf 3473729)))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 138549404860512) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806791) (lf 9372062981116543303732) (lf 61028331806791) (lf 61028331806791)) (node (lf 61030076637231) (lf 108860778528776) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 11476787339) (lf 3539327) (lf 11476787339) (lf 11476787339)) (node (lf 65424633159703) (lf 112156629106718) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272585) (lf 131948912312384) (lf 6510272585) (lf 6510272585)) (node (lf 112434528969722038816768052) (lf 91269397528596) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838921751) (lf 95668451147822) (lf 5838921751) (lf 5838921751)) (node (lf 2072765) (lf 810742496564248620) (lf 2072765) (lf 2072765)) (node (lf 1876131) (lf 1117010363385823316) (lf 1876131) (lf 1876131)) (node (lf 9445854497302812360888) (lf 15839199340) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88859811120685952352403462) (lf 109956800512035) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899528773) (lf 900815589428756526) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205353373736) (lf 16845684774) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 131404458746023) (lf 94563234840606) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192781) (lf 9371864823832450269238) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144045712696983726) (lf 1153029265873731592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1417357) (lf 5637431326) (lf 1417357) (lf 1417357)) (node (lf 135801968320663) (lf 138546787287070) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 1080973869248577608) (lf 761883) (lf 761883)) (node (lf 69827109511271) (lf 107762206408726) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1220749) (lf 1116991674574110772) (lf 1220749) (lf 1220749)) (node (lf 175926223028284) (lf 94563235004460) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 9150666042126304673878) (lf 7852630117) (lf 7852630117)) (node (lf 14020088513050138345532) (lf 130855843250256) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 22542605918217) (lf 1117004870861127756) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436416009) (lf 963865984212058158) (lf 5436416009) (lf 5436416009)) (node (lf 9150666052579048063144) (lf 16846323828) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309861))) (node (node (node (lf 2617368583) (lf 3260783) (lf 2617368583) (lf 2617368583)) (node (lf 12282388627) (lf 918833285130780702) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 1135007169977778230) (lf 16309215443) (lf 16309215443)) (node (lf 141303419347177) (lf 7231862344203410636812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 138551552344094) (lf 11745222791) (lf 11745222791)) (node (lf 499763) (lf 810740298346299432) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 1117004865827668044) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672183) (lf 91270471270436) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 352291) (lf 1080971125167358006) (lf 352291) (lf 352291)) (node (lf 55531042086981) (lf 963864884029325356) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449944167) (lf 1130512367248523272) (lf 7449944167) (lf 7449944167)) (node (lf 141304358887647) (lf 936857586492899398) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1044936279962468516) (lf 117653516222531) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044949476249747592) (lf 98961684168756) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930605) (lf 1130537660042870852) (lf 68727060930605) (lf 68727060930605)) (lf 3391797))) (node (node (node (lf 1122313) (lf 3342711) (lf 1122313) (lf 1122313)) (node (lf 134702322573461) (lf 1144014369366392862) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986667543) (lf 117653516173376) (lf 7986667543) (lf 7986667543)) (node (lf 16577880275) (lf 7231862345302922264590) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 963864889196724268) (lf 14161191059) (lf 14161191059)) (node (lf 1466539) (lf 92365419823144) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 136347495596110) (lf 6376054815) (lf 6376054815)) (node (lf 2039929) (lf 9002902910864219226148) (lf 2039929) (lf 2039929))) (node (node (lf 99517145063557) (lf 117653516083264) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834058006599) (lf 810743596075876398) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 9932333076) (lf 16040911015) (lf 16040911015)) (node (lf 3162371) (lf 8560226107782356140102) (lf 3162371) (lf 3162371))) (node (node (lf 15771984011) (lf 139651063988308) (lf 15771984011) (lf 15771984011)) (node (lf 114912724082829) (lf 1135006070466002996) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590605) (lf 1130534364192292972) (lf 139104127590605) (lf 139104127590605)) (lf 3178821))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 90119) (lf 90119)) (node (lf 11068532865973856059428) (lf 1117010363385823299) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912724033677) (lf 1135006070466052148) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 1130538762775740532) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13490004103) (lf 3391869) (lf 13490004103) (lf 13490004103)) (node (lf 134702591025301) (lf 6442975262) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 139646433083456) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528306159669) (lf 135249460641806) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3556941843) (lf 1116987276527599660) (lf 3556941843) (lf 3556941843)) (node (lf 4362575925) (lf 1144006672785244200) (lf 4362575925) (lf 4362575925)) (node (lf 17047478486) (lf 1117010363385823310) (lf 17047478486) (lf 17047478486)) (node (lf 141303956300021) (lf 127554489745446) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 6641602578041397330052) (lf 13087014976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 819750794927980590) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 1130512368053829652) (lf 1908841) (lf 1908841)) (node (lf 3293443) (lf 1153049061915164752) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 139651063988320) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 1080963973643763766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192090799) (lf 134149546344456) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1207006482449645572) (lf 98966985670686) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107957911) (lf 5637783582) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510256201) (lf 1135043453861691456) (lf 6510256201) (lf 6510256201)) (node (lf 139104933028021) (lf 134150351650836) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100065692762246) (lf 1116999921649516590) (lf 100065692762246) (lf 100065692762246)) (node (lf 8523358271) (lf 9297969755648862617644) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 138546787385428) (lf 1990891) (lf 1990891)) (node (lf 1024123) (lf 108864805060676) (lf 1024123) (lf 1024123))) (node (node (lf 127005875314855) (lf 109957605818435) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453641) (lf 9298077843139431333934) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803301) (lf 1130537658029604902) (lf 136905372803301) (lf 136905372803301)) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 1071952929991475342) (lf 1144008871808172062) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473473078771788) (lf 1135007169977630774) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129722695761) (lf 8560226073697495678984) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552835717) (lf 117660831105054) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651826838) (lf 131948912312350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 1117002666804510792) (lf 1810643) (lf 1810643)) (node (lf 69826975162423) (lf 134150485868566) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1810621) (lf 107214598045750) (lf 1810621) (lf 1810621)) (node (lf 21475369020) (lf 900814489917128748) (lf 21475369020) (lf 21475369020)) (node (lf 15906709733) (lf 1144046255204073568) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345131228) (lf 17181769832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1333122667058085896) (lf 13086916686) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 110514274869385) (lf 1135002771931267118) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 138002669437008) (lf 7449976939) (lf 7449976939)) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 64324987412517) (lf 1080962874132037662) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704933397) (lf 9372080996614564446262) (lf 5704933397) (lf 5704933397)) (node (lf 1085498367919587536) (lf 108861046964236) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026924169) (lf 92369916166184) (lf 14026924169) (lf 14026924169)) (node (lf 516139) (lf 1144006672785080360) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 1117004865827766348) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421687) (lf 127554355527716) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1466531) (lf 1135014320695902262) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 1144008871808499756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 140754333794312) (lf 7449927751) (lf 7449927751)) (node (lf 9445881521099197104318) (lf 140753059119208) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3154485291) (lf 13087014996) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1144013269854847028) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 1130534361642156102) (lf 132507057873101) (lf 132507057873101)) (lf 3506487)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 1144031966183538774) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 9150548929844295155764) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007367613317292) (lf 78074452492296) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13490266249) (lf 3506557) (lf 13490266249) (lf 13490266249)) (node (lf 9002857885867424759972) (lf 139646432968734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 136347495596096) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727597867061) (lf 82473304375316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12147925125) (lf 819750800632234030) (lf 12147925125) (lf 12147925125)) (node (lf 8389107765) (lf 1144006672785342504) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 138546787385422) (lf 942183) (lf 942183)) (node (lf 141303956299961) (lf 135251071254566) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8412526040113556504708) (lf 136350381572160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 918829986595995694) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66528037642281) (lf 1130534358286712852) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 1153052362060709992) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 1135043458626453624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750412365) (lf 900819986669961270) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485231) (lf 891813890416492552) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155211) (lf 4496818206) (lf 1155211) (lf 1155211)) (node (lf 135802505339063) (lf 136347495546910) (lf 135802505339063) (lf 135802505339063)) (node (lf 991317) (lf 918844280784126024) (lf 991317) (lf 991317)) (node (lf 9298276040563618513076) (lf 90170020102166) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 117659959222406) (lf 98966985932852) (lf 117659959222406) (lf 117659959222406)) (node (lf 4228243487) (lf 819749695819005996) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 1135043453861691476) (lf 1990819) (lf 1990819)) (node (lf 2089211) (lf 114362497499206) (lf 2089211) (lf 2089211))) (node (node (lf 127005875298439) (lf 112163272949836) (lf 127005875298439) (lf 127005875298439)) (node (lf 5436416069) (lf 95663954706478) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899561) (lf 2056376) (lf 136904835899561) (lf 136904835899561)) (lf 3408159))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466419) (lf 95663149137950) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 1116992771199762486) (lf 14027432137) (lf 14027432137)) (node (lf 1657386792527921232) (lf 1153051256106614792) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 43432789794827) (lf 131952334995486) (lf 43432789794827) (lf 43432789794827)) (node (lf 136901614297257) (lf 1135039055815114782) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827019) (lf 112156629123148) (lf 1827019) (lf 1827019)) (node (lf 113038991888536552793096246) (lf 936849887629803542) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10551960965571011592206) (lf 107214598209590) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 680003) (lf 9298077842039919706156) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 9298276037806919712880) (lf 16443613413) (lf 16443613413)) (node (lf 9335178535360133824700) (lf 17181818990) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 128105521160359) (lf 13087014990) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035269) (lf 819754093462863924) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 138005085356148) (lf 16040943819) (lf 16040943819)) (lf 3457325))) (node (node (node (lf 10134610055) (lf 3228021) (lf 10134610055) (lf 10134610055)) (node (lf 11363716799950764785684) (lf 918834384642424862) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5704818709) (lf 112155823800384) (lf 5704818709) (lf 5704818709)) (node (lf 1990771) (lf 140749837533196) (lf 1990771) (lf 1990771))) (node (node (lf 1712269) (lf 810742501865848876) (lf 1712269) (lf 1712269)) (node (lf 1564861) (lf 900812290893873192) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 9298239989218691383372) (lf 1826911) (lf 1826911)) (node (lf 140204310192311) (lf 135250937036836) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 55528894341157) (lf 10939383872) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571875973) (lf 1080958476085887020) (lf 125907571875973) (lf 125907571875973)) (node (lf 6912794663) (lf 138001058463756) (lf 6912794663) (lf 6912794663)) (node (lf 141304358969585) (lf 8560181070686570725444) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 7181033515) (lf 136347495596099) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162629) (lf 918833285667848244) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 1130531063778312272) (lf 130307900154029) (lf 130307900154029)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 1062952877763674276) (lf 136350381572192) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854107422429315212) (lf 1135006070466150452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574767) (lf 91268592222216) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 109957605818398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272597) (lf 1080981565829988416) (lf 6510272597) (lf 6510272597)) (node (lf 68727329169461) (lf 7305649324896429572116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080563207) (lf 107214061338670) (lf 2080563207) (lf 2080563207)) (node (lf 16980091061) (lf 810742495222071340) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 1144050653250650190) (lf 1925349) (lf 1925349)) (node (lf 136905641238713) (lf 13289062470) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 56628003282983) (lf 139646432993344) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035945575395639430) (lf 1116988373153087534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 16845553686) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3490139) (lf 4630683653) (lf 4630683653)) (node (lf 131403384971431) (lf 810742494416699422) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192783) (lf 918834385984782390) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796782) (lf 7674728314962298044424) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1155205) (lf 10939383838) (lf 1155205) (lf 1155205)) (node (lf 135801968418983) (lf 6443139102) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449786155080) (lf 109957605867592) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1135043461982748852) (lf 8560027923010472411158) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 172041) (lf 98962489499700) (lf 172041) (lf 172041)) (node (lf 17114325175) (lf 9297978762848117375020) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 1117010363385905238) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050675347548) (lf 17181491270) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8486322021408760414342) (lf 112156629106755) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4899512329) (lf 1116988373153251374) (lf 4899512329) (lf 4899512329)) (node (lf 132506789159081) (lf 16846225512) (lf 132506789159081) (lf 132506789159081)) (lf 3522847))) (node (node (node (lf 2617319431) (lf 3228009) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 1135002771930857502) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 9298122883533751631926) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 82472767504396) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9961593097067773902854) (lf 136347495456798) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 136351858475176) (lf 9371720700947792756776) (lf 136351858475176) (lf 136351858475176)) (node (lf 2056395) (lf 963882476215369804) (lf 2056395) (lf 2056395)) (node (lf 136905775538359) (lf 1153035863883120662) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1335331) (lf 100062001127478) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 94564443078700) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 16845438984) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544902398014) (lf 936856486981271620) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128104447385737) (lf 136352529055822) (lf 128104447385737) (lf 128104447385737)) (node (lf 936859236700815496) (lf 9297978767246163886132) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727060930667) (lf 1130531062973005892) (lf 68727060930667) (lf 68727060930667)) (lf 3522863))) (node (node (node (lf 13355901063) (lf 3211639) (lf 13355901063) (lf 13355901063)) (node (lf 101716973740181) (lf 100062001020958) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1135019264605519936) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 6125057700878335901710) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570224147) (lf 94568939372588) (lf 5570224147) (lf 5570224147)) (node (lf 1564851) (lf 9150503887250951602216) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 117653516222542) (lf 6510338079) (lf 6510338079)) (node (lf 9372063017957968232630) (lf 7305793448880598712356) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 99517413531813) (lf 5637693504) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 9298239971626505338924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 140754333827084) (lf 15638257831) (lf 15638257831)) (node (lf 141304291885296) (lf 1153049061109858372) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 15772000427) (lf 138551552344148) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 98962489589812) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 1130537662458789992) (lf 139104396091597) (lf 139104396091597)) (lf 3506497)))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 1335435) (lf 1335435)) (node (lf 1062952877763625100) (lf 138546787385411) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523106831) (lf 918834384642506806) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438291535) (lf 114358336749576) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 909820592747806859) (lf 13086867491) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11437260579116744491030) (lf 1080976068271767582) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120967255) (lf 136347495694400) (lf 8120967255) (lf 8120967255)) (node (lf 139104933028083) (lf 12349243412) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 47830836371475) (lf 95663954616366) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 7896017206044386557996) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1135024762163740756) (lf 1925351) (lf 1925351)) (node (lf 1153058410315284664) (lf 15973417070) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 100617059377319) (lf 109956800512067) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 918829987132964910) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 1130512369261789222) (lf 136905372803303) (lf 136905372803303)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 131403384938639) (lf 94563637493790) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 100061195911222) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 7674737322161552801800) (lf 1974385) (lf 1974385))) (node (node (lf 1679501) (lf 10939432990) (lf 1679501) (lf 1679501)) (node (lf 7010591510958326464662) (lf 139646433132574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007711) (lf 1117002666804412488) (lf 1007711) (lf 1007711)) (node (lf 69827109511255) (lf 108861718052886) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1548437) (lf 1135006073083625524) (lf 1548437) (lf 1548437)) (node (lf 175926223028284) (lf 94563637657644) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693637) (lf 9298276023513268551766) (lf 7315693637) (lf 7315693637)) (node (lf 114852565098911132447113276) (lf 17181573200) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57727112241189) (lf 1135019269370642508) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 8855401021365870575662) (lf 57729796874249) (lf 57729796874249)) (node (lf 8855486620552901755048) (lf 16846340214) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162407))) (node (node (node (lf 4764852231) (lf 3285391) (lf 4764852231) (lf 4764852231)) (node (lf 16308953267) (lf 98961281417246) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1144014369366736950) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 7305649320498383061004) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 95667109314694) (lf 139648916504606) (lf 95667109314694) (lf 95667109314694)) (node (lf 499755) (lf 819747497601056808) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1135019264605585484) (lf 6510321741) (lf 6510321741)) (node (lf 136905775440087) (lf 12349374500) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 417827) (lf 1116992771199516707) (lf 417827) (lf 417827)) (node (lf 46734412128261) (lf 94564443127852) (lf 46734412128261) (lf 46734412128261)) (node (lf 7986815079) (lf 1130531058946473992) (lf 7986815079) (lf 7986815079)) (node (lf 141304358887615) (lf 1044943977549987910) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1044928033423917192) (lf 117660831105108) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249731208) (lf 98962489475124) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129722466349) (lf 1130538759554515012) (lf 62129722466349) (lf 62129722466349)) (lf 3424565))) (node (node (node (lf 2751537157) (lf 3449251) (lf 2751537157) (lf 2751537157)) (node (lf 103916265447589) (lf 112155286831134) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 6443089984) (lf 65426780905495) (lf 65426780905495)) (node (lf 16309182643) (lf 7305649321597894688782) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 94568939520044) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 963862685006069800) (lf 2056371) (lf 2056371)) (node (lf 8523604047) (lf 138546787287118) (lf 8523604047) (lf 8523604047)) (node (lf 66528440393833) (lf 8781695104366632828964) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125906229469349) (lf 117660831105088) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768226848834) (lf 7896017207143898185774) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 9933119508) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 1153035867104346182) (lf 3187075) (lf 3187075))) (node (node (lf 8633859947400709554314) (lf 117658683703382) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 963869282075836468) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1130537662727225452) (lf 139104127590573) (lf 139104127590573)) (lf 3195205))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 1117010368419266646) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306960629957) (lf 1144013269855010868) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 140754334679156) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 110512261111943) (lf 3416479) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915996881045) (lf 131948912050206) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116066455) (lf 117653516222528) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329415253) (lf 17181032462) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3556941829) (lf 1116999921515298860) (lf 3556941829) (lf 3556941829)) (node (lf 4362575917) (lf 963862685677174824) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348688) (lf 1135024762163740750) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554793) (lf 129753513033766) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412526040113757855906) (lf 131948912050211) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118210990497927) (lf 819750795330633774) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129454243881) (lf 1130517865612050452) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326211) (lf 1153051260938453072) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 11142112669538808283150) (lf 1135039060579942512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100949364644900102929465358) (lf 1116992771199598646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735783) (lf 135249057988616) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9887797121270128132100) (lf 100066497314846) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135802102669491) (lf 117653516173342) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120967253) (lf 1144050653250650176) (lf 8120967253) (lf 8120967253)) (node (lf 136905641205941) (lf 17181081620) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117657878806662) (lf 98966985769012) (lf 117657878806662) (lf 117657878806662)) (node (lf 4228309039) (lf 9371756731943835041836) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 139646433230932) (lf 1925315) (lf 1925315)) (node (lf 1040507) (lf 114362363281476) (lf 1040507) (lf 1040507))) (node (node (lf 127004935774343) (lf 109964249792584) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047028807) (lf 9371864819434403758126) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 1130538757541249062) (lf 132506789388489) (lf 132506789388489)) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260750) (lf 95661806960670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078771784) (lf 963870381587464246) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1657386792662171752) (lf 1153035862943596552) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758734477) (lf 10939531294) (lf 13758734477) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 136347495694366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1135017065582428232) (lf 1810635) (lf 1810635)) (node (lf 69826975031351) (lf 135249997512726) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14832279693) (lf 900819991971561526) (lf 14832279693) (lf 14832279693)) (node (lf 565315) (lf 918828887621337132) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1135043453861691488) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513900345131196) (lf 130857722298476) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101716168335525) (lf 117660831105102) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 1144009971320225838) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 138004280049768) (lf 16040960235) (lf 16040960235)) (lf 3457321))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 64324987297813) (lf 1116991671687872542) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 109956800512064) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837136) (lf 127552744914956) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1712271) (lf 107213658685480) (lf 1712271) (lf 1712271)) (node (lf 1007679) (lf 7527172394363048755240) (lf 1007679) (lf 1007679)) (node (lf 16980353229) (lf 1135019264605683788) (lf 16980353229) (lf 16980353229)) (node (lf 135805995245751) (lf 129753378816036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 109962102112320) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 963864884700430380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 1130484879725854732) (lf 7449927719) (lf 7449927719)) (node (lf 9408965512754617893054) (lf 140753864425588) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3020251147) (lf 131948912214083) (lf 3020251147) (lf 3020251147)) (node (lf 1053954476615417994) (lf 900818887158333492) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873069) (lf 1130537660177088582) (lf 132507057873069) (lf 132507057873069)) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 131952334995552) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 9298122882434240004148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 81372987424776) (lf 1957999) (lf 1957999))) (node (node (lf 900812293645844612) (lf 3539325) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424759956) (lf 918844280247222302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 138546787287104) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 66528306044981) (lf 90169885884436) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 98966046916740) (lf 95668450885678) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389107757) (lf 9372026945722454507560) (lf 8389107757) (lf 8389107757)) (node (lf 843811) (lf 139646433230926) (lf 843811) (lf 843811)) (node (lf 136905775456441) (lf 17181229094) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1368103) (lf 136347495456832) (lf 1368103) (lf 1368103)) (node (lf 963880284776317062) (lf 95663149285422) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129453998121) (lf 1130537656821645332) (lf 62129453998121) (lf 62129453998121)) (node (lf 3383707) (lf 1153052362329145452) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 1144050655733727352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843434573) (lf 900819987475267638) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452463) (lf 1044936277747367944) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11610988683) (lf 13086752798) (lf 11610988683) (lf 11610988683)) (node (lf 101717107859607) (lf 138546787237918) (lf 101717107859607) (lf 101717107859607)) (node (lf 794697) (lf 8855355999663247949896) (lf 794697) (lf 794697)) (node (lf 1135043461982863540) (lf 828752501456273430) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1543675913) (lf 107214463991860) (lf 1543675913) (lf 1543675913)) (node (lf 8523341871) (lf 7896026213243641315372) (lf 8523341871) (lf 8523341871)) (node (lf 1597603) (lf 1144050653250650196) (lf 1597603) (lf 1597603)) (node (lf 2056435) (lf 127556637229126) (lf 2056435) (lf 2056435))) (node (node (lf 6715398561535624495238) (lf 963882481382768716) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874309) (lf 963865983540953134) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474212521) (lf 16845930564) (lf 128108474212521) (lf 128108474212521)) (lf 3440927))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 963865983540641822) (lf 3691421747) (lf 3691421747)) (node (lf 16174948557) (lf 1135007169977679926) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107241) (lf 6051171644292049518604) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 25840603750407) (lf 131948912074782) (lf 25840603750407) (lf 25840603750407)) (node (lf 136901614280873) (lf 1135043453861691422) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056415) (lf 1080976068271784012) (lf 2056415) (lf 2056415)) (node (lf 113039213253971785714155574) (lf 1044936278686892054) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 10551960982613777399830) (lf 963877534855512118) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 9371864818334892130348) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 9372081032898448162936) (lf 15906676933) (lf 15906676933)) (node (lf 2089087) (lf 17181868148) (lf 2089087) (lf 2089087))) (node (node (lf 128104447402121) (lf 131952334995534) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 819754093865517108) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 891820486613844036) (lf 16040943787) (lf 16040943787)) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 11363716796102272647188) (lf 100060793061406) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7852433429) (lf 112156629106752) (lf 7852433429) (lf 7852433429)) (node (lf 7986913395) (lf 1153055654421626892) (lf 7986913395) (lf 7986913395))) (node (node (lf 1712265) (lf 819749701120606252) (lf 1712265) (lf 1712265)) (node (lf 1548467) (lf 918826688598081576) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 9372026965513663807564) (lf 6510338135) (lf 6510338135)) (node (lf 135805189939383) (lf 17181212708) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274378863047984037892) (lf 5235040320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878649893058) (lf 1116987273641721900) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040927463) (lf 1130531059214909452) (lf 16040927463) (lf 16040927463)) (node (lf 141304224751857) (lf 1153030369411907652) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 90068884478223274941366282) (lf 136352529055828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 918833286473154612) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 1130537660848177232) (lf 139104396091621) (lf 139104396091621)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 1062944631225090188) (lf 136347495694403) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898083468) (lf 1144013269855109172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856700463) (lf 12349145096) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 112155421147166) (lf 1499191) (lf 1499191)) (node (lf 8120885333) (lf 1135024762163740736) (lf 8120885333) (lf 8120885333)) (node (lf 112434676557187077582389332) (lf 9002749779680795328532) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691241495) (lf 963877534318641198) (lf 3691241495) (lf 3691241495)) (node (lf 1548461) (lf 7527082324569524437036) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 117654187327572) (lf 1990885) (lf 1990885)) (node (lf 141303956185273) (lf 13960151120) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88859811084653856798556166) (lf 139651063988288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1135002771931004974) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 1130512368188047382) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3539291) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 94562295316510) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 8855355989767643299894) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374702) (lf 8560172030501967134728) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 11610988677) (lf 5235040286) (lf 11610988677) (lf 11610988677)) (node (lf 135801968418967) (lf 131948912214046) (lf 135801968418967) (lf 135801968418967)) (node (lf 778333) (lf 963880277192114248) (lf 778333) (lf 778333)) (node (lf 2023543) (lf 91269531746326) (lf 2023543) (lf 2023543))) (node (node (lf 153933104447496) (lf 107214464090164) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114325167) (lf 9371765739143089799212) (lf 17114325167) (lf 17114325167)) (node (lf 7852597349) (lf 1135024762163822678) (lf 7852597349) (lf 7852597349)) (node (lf 14020088513050675347516) (lf 127557308317776) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8486322024707295297670) (lf 112163273048140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259970569) (lf 1135002771931168814) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 16846258284) (lf 136904835670185) (lf 136904835670185)) (lf 3195173))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 1144009971319816222) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1080963973644025910) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 90169349013516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9961593105863866925062) (lf 136352529055774) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 136351858458792) (lf 783718700582027304) (lf 136351858458792) (lf 136351858458792)) (node (lf 1126021967398977738) (lf 112156629172300) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140204444672231) (lf 1153051257046138902) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 303139) (lf 107214598307894) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1080958476085739564) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 138001058430984) (lf 15369543845) (lf 15369543845)) (node (lf 14093884496544365527102) (lf 1044942878038360132) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 128105521160329) (lf 138549404860494) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560226109437932765320) (lf 918833285130879028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478797) (lf 1130533261996294212) (lf 68726792478797) (lf 68726792478797)) (lf 3195187))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 99517816152213) (lf 1116992771199516702) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667591) (lf 1144026463994478656) (lf 7986667591) (lf 7986667591)) (node (lf 16443662547) (lf 90169483231246) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 94568939421740) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 9298077839840896450600) (lf 1564843) (lf 1564843)) (node (lf 6376054863) (lf 6443139150) (lf 6376054863) (lf 6376054863)) (node (lf 9150697582724241866934) (lf 9076680879959936892964) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 95119098552453) (lf 13086916672) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878448541828) (lf 9372062976718496792620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577847527) (lf 16845488142) (lf 16577847527) (lf 16577847527)) (node (lf 141304291852528) (lf 1153051260133146692) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 11745452171) (lf 139648916504660) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1080962874132250676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 1130538761970434152) (lf 139104396091565) (lf 139104396091565)) (lf 3522881)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 138551552344160) (lf 1433647) (lf 1433647)) (node (lf 61028331806735) (lf 100060793143350) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438094895) (lf 127552476479496) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1155085) (lf 136350381572163) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 1117004865827602462) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794711) (lf 138546787385408) (lf 794711) (lf 794711)) (node (lf 136905641320629) (lf 114359142055956) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47832447049751) (lf 107214061436974) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 810742497369554988) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 1144031961552699476) (lf 1990887) (lf 1990887)) (node (lf 1121531563521933496) (lf 16376070260) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 96218610196615) (lf 109964249694280) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 918829987938271278) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 1130531060959739942) (lf 132506789404873) (lf 132506789404873)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 131404458745999) (lf 963864884028997662) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461298487368) (lf 963870381587415094) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 62129856946281) (lf 8560181037701221892104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758734477) (lf 5637693470) (lf 13758734477) (lf 13758734477)) (node (lf 9076653869361651925158) (lf 117654187327518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778267) (lf 1135017065582329928) (lf 778267) (lf 778267)) (node (lf 69827109511223) (lf 114359276273686) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1810581) (lf 100059853537315) (lf 1810581) (lf 1810581)) (node (lf 175926223028284) (lf 94564442964012) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564549) (lf 9372081014206750490710) (lf 7852564549) (lf 7852564549)) (node (lf 141304224719085) (lf 129757942218856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 57727112241161) (lf 1144026466477916236) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028745) (lf 9298122879135705120814) (lf 7047028745) (lf 7047028745)) (node (lf 9150634525732254580904) (lf 2097179) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211559))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (node (lf 16308920467) (lf 98961684070430) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 9298239977124063477814) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347153) (lf 9002749775282748817420) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9597722761) (lf 139651063988254) (lf 9597722761) (lf 9597722761)) (node (lf 499739) (lf 92364211748904) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 1144026463994544204) (lf 8389402717) (lf 8389402717)) (node (lf 136905775440055) (lf 107763145932836) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1351843) (lf 1116992774085738550) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 1080958476085788716) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274567) (lf 1130534357481406472) (lf 7047274567) (lf 7047274567)) (node (lf 9445881521099734106334) (lf 140750777417798) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1044936279962468488) (lf 6443139107) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663051) (lf 1080962874132135988) (lf 1663051) (lf 1663051)) (node (lf 59930162339885) (lf 140754334285892) (lf 59930162339885) (lf 59930162339885)) (lf 3359031))) (node (node (node (lf 4899282953) (lf 3187075) (lf 4899282953) (lf 4899282953)) (node (lf 103916265447573) (lf 5235015710) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 131948912164928) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 8560027918612425900046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 94564442988588) (lf 14161207443) (lf 14161207443)) (node (lf 2056363) (lf 92365419872296) (lf 2056363) (lf 2056363)) (node (lf 6375989279) (lf 139646433132622) (lf 6375989279) (lf 6375989279)) (node (lf 8121147509) (lf 9076870031144286797860) (lf 8121147509) (lf 8121147509))) (node (node (lf 99517413499013) (lf 6442975267) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 810743596881182766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 16845537300) (lf 16577781927) (lf 16577781927)) (node (lf 3195139) (lf 8707908146763358076998) (lf 3195139) (lf 3195139))) (node (node (lf 1417261) (lf 117654187327555) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 98962489638964) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 140754334613612) (lf 130307497500845) (lf 130307497500845)) (lf 3227973))))) (node (node (node (node (node (lf 1106053) (lf 3227975) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059404) (lf 1135024764781297750) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793800333) (lf 963869282746941492) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368015970476) (lf 140754334695542) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11342520453) (lf 3441021) (lf 11342520453) (lf 11342520453)) (node (lf 134702322458773) (lf 136347495432222) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 6443139136) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329415221) (lf 140749837549582) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5704687637) (lf 1135001675037114412) (lf 5704687637) (lf 5704687637)) (node (lf 8389140541) (lf 1080956277062631464) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 131948912312398) (lf 843877) (lf 843877)) (node (lf 136905775554745) (lf 130853024677926) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8412490009117514285188) (lf 131948912074816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007083520135) (lf 7896026214343152943150) (lf 127007083520135) (lf 127007083520135)) (node (lf 62129454227497) (lf 1130531059751780372) (lf 62129454227497) (lf 62129454227497)) (node (lf 3416479) (lf 1153052360450097232) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3195219) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594852390) (lf 1144046257687216240) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1712209) (lf 1135007169977516086) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 17180983304) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1207006484530044938) (lf 107214597963806) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 105015777091751) (lf 6443089950) (lf 105015777091751) (lf 105015777091751)) (node (lf 794709) (lf 1144052852273938496) (lf 794709) (lf 794709)) (node (lf 139104664461493) (lf 9003074038853966594068) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117659959222418) (lf 107214463828020) (lf 117659959222418) (lf 117659959222418)) (node (lf 4228309023) (lf 819749694476828716) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 1117024657037197396) (lf 1925283) (lf 1925283)) (node (lf 1007723) (lf 127556503011396) (lf 1007723) (lf 1007723))) (node (node (lf 100617059360903) (lf 112163272900684) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528713) (lf 95663149400110) (lf 4899528713) (lf 4899528713)) (node (lf 132506789388457) (lf 1507355) (lf 132506789388457) (lf 132506789388457)) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664227982) (lf 918829986595848222) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716473473078755400) (lf 100062001266742) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1657386792662171728) (lf 8707908112678497615880) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1171471) (lf 6442999838) (lf 1171471) (lf 1171471)) (node (lf 101717107974313) (lf 138546787385374) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056413) (lf 1144024264971386952) (lf 2056413) (lf 2056413)) (node (lf 113039213253971786519593046) (lf 17181098006) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 120958896734348) (lf 107214598160438) (lf 120958896734348) (lf 120958896734348)) (node (lf 581699) (lf 918828888426643500) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1144050653250650208) (lf 15638241477) (lf 15638241477)) (node (lf 9445872513900345000124) (lf 17181802604) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128104447402149) (lf 10939531342) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614601) (lf 9298276001523035996206) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 138004548485228) (lf 15906726091) (lf 15906726091)) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3178869) (lf 11208302727) (lf 11208302727)) (node (lf 11363464594523139899412) (lf 1135006070465789982) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 64327135158293) (lf 109957605818432) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731804368) (lf 17181016076) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1155209) (lf 92369916264488) (lf 1155209) (lf 1155209)) (node (lf 417835) (lf 900812290088566824) (lf 417835) (lf 417835)) (node (lf 1810637) (lf 1144026463994642508) (lf 1810637) (lf 1810637)) (node (lf 140204310323415) (lf 130852890460196) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29140078370853) (lf 109964249595968) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 8855401020266358947884) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798663) (lf 1130494775330652172) (lf 7986798663) (lf 7986798663)) (node (lf 141304359002361) (lf 140753998643318) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 7181017131) (lf 131954482479188) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 900818887963639860) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 1130538759688732742) (lf 139104127639757) (lf 139104127639757)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 131948912312387) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 1080962874132398132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574827) (lf 82472499068936) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 9002839869819446395028) (lf 109956800512030) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553853078) (lf 139646433132608) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528305913909) (lf 828752501322055700) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237015) (lf 107214061289518) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 783720898799976492) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 1117024657037197390) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303956283625) (lf 140749837746214) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 30239724216359) (lf 136352529055808) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035937878814244998) (lf 95663954591790) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751488355205487820872) (lf 1130538756333289492) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943849737030778894) (lf 1144052856904466556) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412361) (lf 918834384776822838) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374758) (lf 140749837500424) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13758472331) (lf 109955995164702) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669479) (lf 139646433083422) (lf 135802102669479) (lf 135802102669479)) (node (lf 991329) (lf 109956800561224) (lf 991329) (lf 991329)) (node (lf 1117027414004498612) (lf 7231862349700968775702) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 188437) (lf 963877534721294388) (lf 188437) (lf 188437)) (node (lf 8523341855) (lf 819749696624312364) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 1144052852273938516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056427) (lf 129755660517446) (lf 2056427) (lf 2056427))) (node (node (lf 8486322024707362447522) (lf 963882483530252364) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120437257) (lf 95663954755630) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 16845946950) (lf 136905372803273) (lf 136905372803273)) (lf 3473695))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1006706695) (lf 1006706695)) (node (lf 7717953587) (lf 95663954444318) (lf 7717953587) (lf 7717953587)) (node (lf 16174948553) (lf 1144014369366638646) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363565) (lf 6051198665889813790732) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 43432789794823) (lf 131954482479134) (lf 43432789794823) (lf 43432789794823)) (node (lf 101717040857256) (lf 1144052852273938462) (lf 101717040857256) (lf 101717040857256)) (node (lf 1728715) (lf 1117004865827618892) (lf 1728715) (lf 1728715)) (node (lf 140204444672243) (lf 1071957876451164182) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10551960982613777399822) (lf 100062001020963) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 94563637772332) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1130484879457419272) (lf 15906676901) (lf 15906676901)) (node (lf 69826975227999) (lf 17181884534) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 101716168319113) (lf 131954482479182) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 819754094670823476) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 1130512371275055172) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764670996) (lf 100061195714590) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 64327135043605) (lf 1080976068271767616) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 6051207674188580175886) (lf 7852679251) (lf 7852679251))) (node (node (lf 114358739894408) (lf 94568939257900) (lf 114358739894408) (lf 114358739894408)) (node (lf 1548459) (lf 918826689403387944) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 9298276018015710412876) (lf 6510338127) (lf 6510338127)) (node (lf 9372063017957968363734) (lf 891813892295540772) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88255274414891845003001860) (lf 13086867520) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 1135001672419639340) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577798375) (lf 1130533258238197772) (lf 16577798375) (lf 16577798375)) (node (lf 1157564759124410608) (lf 8560226106682844512324) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 11745468587) (lf 138549404860500) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 98961684283444) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 1130533264412213352) (lf 132507057823949) (lf 132507057823949)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674252) (lf 136352529055840) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 52232238784583) (lf 9298276004821570879540) (lf 52232238784583) (lf 52232238784583)) (node (lf 69826438324303) (lf 107761266884616) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 30239992635415) (lf 112155823800350) (lf 30239992635415) (lf 30239992635415)) (node (lf 712789) (lf 1144031961552699456) (lf 712789) (lf 712789)) (node (lf 112434676557187077582389300) (lf 9076536755975767752724) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5838725143) (lf 95663954444323) (lf 5838725143) (lf 5838725143)) (node (lf 16980091053) (lf 810742496161595436) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 1080981565829988436) (lf 1876163) (lf 1876163)) (node (lf 1153058410315284712) (lf 15570763880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88859811120682653817520134) (lf 109962102161480) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 900815588623450158) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487591464) (lf 16845668388) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 105015105872015) (lf 918828887084204062) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418185) (lf 9150503894947532996662) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788341934) (lf 8707745983091911983112) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 13758472325) (lf 13086867486) (lf 13758472325) (lf 13758472325)) (node (lf 135802505322663) (lf 136347495596062) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 109957605916744) (lf 761931) (lf 761931)) (node (lf 69827109511283) (lf 12349259798) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 253979) (lf 1080971125033140276) (lf 253979) (lf 253979)) (node (lf 139650796011694) (lf 918828887084367916) (lf 139650796011694) (lf 139650796011694)) (node (lf 7047258181) (lf 1144031961552781398) (lf 7047258181) (lf 7047258181)) (node (lf 14020088513050675216444) (lf 129756331606096) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1384489) (lf 1080976073842098252) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1144009971320127534) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063176) (lf 16846274670) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227941))) (node (node (node (lf 1543626759) (lf 3342697) (lf 1543626759) (lf 1543626759)) (node (lf 16308936883) (lf 98960341893150) (lf 16308936883) (lf 16308936883)) (node (lf 102158438002440724053245970) (lf 1116992771199860790) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419363537) (lf 828752500785184780) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11745222795) (lf 138549404860446) (lf 11745222795) (lf 11745222795)) (node (lf 516157) (lf 7527082322370501181480) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 1080976068271833164) (lf 1810525) (lf 1810525)) (node (lf 140204444672215) (lf 1153056754604359702) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 319523) (lf 1080963977066709046) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 1116987273641574444) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1130511267736879112) (lf 1892455) (lf 1892455)) (node (lf 141304358953199) (lf 140750643200068) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 828755251310133384) (lf 138551552344142) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044945627757707400) (lf 98961281515572) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930637) (lf 1130534361507938372) (lf 68727060930637) (lf 68727060930637)) (lf 3375413))) (node (node (node (lf 7305658333200028598407) (lf 3277175) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702322573477) (lf 1135007169977434142) (lf 134702322573477) (lf 134702322573477)) (node (lf 5839052823) (lf 5637783616) (lf 5839052823) (lf 5839052823)) (node (lf 16443662515) (lf 828752500919402510) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 107213927120940) (lf 12013707411) (lf 12013707411)) (node (lf 2056383) (lf 9371864816135868874792) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 131948912214094) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957162926262) (lf 8560181053094384680996) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 125905692598437) (lf 117658683621440) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 810743594733699118) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1130512367651176462) (lf 16040911047) (lf 16040911047)) (node (lf 141304157634800) (lf 1153055658179723332) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 15772016811) (lf 139646433132611) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939107644646129676) (lf 1116991671688085556) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057627309) (lf 140754334580840) (lf 132507057627309) (lf 132507057627309)) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 25841409253391) (lf 139648916504672) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 100061195796534) (lf 61028197556239) (lf 61028197556239)) (node (lf 110620845065368920025317422) (lf 129751499767816) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42334217674757) (lf 94568939094046) (lf 42334217674757) (lf 42334217674757)) (node (lf 11437512784544503578646) (lf 1135019264605519902) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 712777) (lf 139646433230912) (lf 712777) (lf 712777)) (node (lf 139104664576181) (lf 127553281785876) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782145171) (lf 1080959579020197934) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 8855247897879028072492) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 131948912312404) (lf 1892547) (lf 1892547)) (node (lf 1153058410315186360) (lf 16510287990) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 127005338443943) (lf 963880284506996808) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 8855355985369596788782) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 1130533259983028262) (lf 136904835915977) (lf 136904835915977)) (lf 3293453))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 855780147877691534) (lf 94564442800158) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396644407632502292552) (lf 100062001217590) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 62129856946257) (lf 8707754990291166740488) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11610988677) (lf 13086916638) (lf 11610988677) (lf 11610988677)) (node (lf 9076653869361651925142) (lf 1135024762163740702) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 963880277863219272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528440148023) (lf 127553416003606) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1548429) (lf 100066497396790) (lf 1548429) (lf 1548429)) (node (lf 175926223028284) (lf 1080958476085624876) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564517) (lf 1117024657037197408) (lf 7852564517) (lf 7852564517)) (node (lf 141304224653533) (lf 130857453863016) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 57727112224777) (lf 1144026468625399884) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 1080959575597514798) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579047833768) (lf 2097403) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227943))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 963869282075574302) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089988771729391762) (lf 9298276005921082507318) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303419314385) (lf 91268860657676) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1171597) (lf 918826688060915747) (lf 1171597) (lf 1171597)) (node (lf 1007677) (lf 92364614402088) (lf 1007677) (lf 1007677)) (node (lf 6241820749) (lf 963882476886474828) (lf 6241820749) (lf 6241820749)) (node (lf 136905775308983) (lf 108862657576996) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1368227) (lf 1135007169977434147) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 1116987273641623596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 1130537656016338952) (lf 7047274535) (lf 7047274535)) (node (lf 9445881521099734106302) (lf 1062963873617641552) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1044936279962452104) (lf 10939531348) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302231115) (lf 1116991671687970868) (lf 5302231115) (lf 5302231115)) (node (lf 68726792233005) (lf 1130517868967493702) (lf 68726792233005) (lf 68726792233005)) (lf 3408183))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716973625493) (lf 5637668894) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 136347495546944) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 9076536752677232869390) (lf 2007157) (lf 2007157))) (node (node (lf 945853788350218387) (lf 107213927219244) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1126004373065187498) (lf 1080956277062533160) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8523603999) (lf 117654187327566) (lf 8523603999) (lf 8523603999)) (node (lf 8121147497) (lf 12349390886) (lf 8121147497) (lf 8121147497))) (node (node (lf 125906229502117) (lf 10939531328) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 819750793988456494) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 138001058529300) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 1153049061244076102) (lf 3219847) (lf 3219847))) (node (node (lf 24741897609229) (lf 117660831187030) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 1080962874132299828) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 1130537662861443182) (lf 139104127393965) (lf 139104127393965)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p31294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40a627890288f4321f43d050d98072023242ec61f0f861fa442e50d783ea08fa3f2c8910fca0ba286ac56308420dfa1c7c34f0ae20f241c750d382be3f72868c6df0581433e28486caa19b1b7c24650cb85060b521b9c34d06e543261bf90c781aa43163d28806a187144c31950c1899e132c24350bf85f208fa857c3cd215d42f61588128a16f0d3402190b6a1770ac416950b984fa09cc17f508b868e0a6484590a5212b425440550b788120dc2203c40707fa135223ec47d09a942d6367852e856f015484e42b385660adc17f50b3878216ea423c87f108e143a858c15f036521c643e8870a15f151c2de50ad85061aba855c5c50c0942a615781b2a0bb171431947fb8c9a15b431946cd83ee0bfa364d05d0ff5142e366850b0d91429e01590548def151437b50a582ae15ac0cb501f8ae6407a851c473024d428640590950329427e0788128a13b0d1c2b384750701426e33686caa1333f7c4025097800e004c141810ca12b20dc3e0506d8aea1d5c83685230c61424e2918638a123180c29186a8a0ab0d1429e846906c5123e1a783c320a9123624684c9091d3ff603a8ffca11f19cc2a8852ea11b11ac1b14845869a211202ec29900b9422e2b3847b0701422641b87948587019404642c185820bcc16150878a8a1c4c2de405d82ae0172842c6330c721dac3b047bf8f7e1e9643a87a4a107002c0038122a103001c092405d8abe01740cb507f8ce61c1c37a438b869e0e2a149c06f071d0a3e14982ed051d41f609b872509e20cbc3a98fa502993f7603a8fdca0f70f2c2a385b6a0f32c8c5f0830d16252c8e1838303060a2c8a095c4c709820ccc3b041278256004c09346b38db24072356c15d0082060a305c6b30a2a1ab2303c60b0a26181a83bc8890f9721943e550758aba1652839c1e304550aae2aa818a854b0aac15282fea0e30cc415d506f81ea049242bc7e910ad3ce607a810c8def19cc35746f38de6147437b4f379e6e3ce431e8f34836b15f40da47e190f61f82836c5750eae1bc2835c6f10dde0ae42445069900a21a643f8868a0b305840f880228a1b015482c416d8a0e14340b650678ad60dfe1a3837ea0cb0d1c030838090db216c436506384a60bfa830c15f0af214ba82fc1c90af2019c0d847b58f6a417643f8790a0b741344105059868e0dfc401c07f100621f43c750579b721bec6dd4faf8e463eba82ac03d06e519e6297872d0cf21352829c56d0b713f660aa8fd902e1414618f833ca09f0c1c39a473389ba1cca1b0c34506c10dee1a3837aa09b21f440147358e461cd2825c72306161cd2823c72d208d41261a28537075a0d82823c67509a9411629b83b10b29410e1ef84db07e5410639585010dd61d8281fc137064e04540a6503d826e0cac068814ea07716bc2248668a02f0c7c80b5039861a177c39c50378a0a40d619f9033907e21043f9503189c6175c7d7474989ca1d22817c7290e8e1d24339854b0a5d1dfe0ae803b0aa60a040e781888efb00143bf877ca05b172c1f2439380e60e4a815c72b0d9e1d84264867ca05314143aa90279f4620e23d3c87b0f4d0e4e1a784850af60e4a812c3350ec9408e2a3836ca04315240e385baa03f057c15681cb03654076199875ea037096c17f501984a60af280bc307067d4056023810ca0270064092501181ea04a23b2c72b0ec9403e2a6840506e940360f78210a01715540248370900320dc40050098ae24012803c0f705fd20b642d882c871b0d3c1c65005869e0e3a801c73d0eed3ff61a78ffc84ef09dc2a986770d613fce27984fd16a51ea67f987a8a00318341224fb38f121eba399c7230e6520767d9881c9fff17143174ffd8afe0e3a7fdc57d03653fe60af81b49fef03ec0914ff581ea048a7f9c89110713fc60f782449fdf0d3c1c94fed9fb614127f5c34f0afe0e4a7f4c15f0afe06d27f3c1ef0bea085a7f2c60d0c8d3f8e3b38c9c8f3b21d43ce4819912220627f0c7290e913f7e43f87fa9fbb15fc0d947898f1220723e4c8850f913f6e7d6883a9fb3200441b87b89faf13942094fd58b6a0f6a415c7fb10fe20aa3afc72b0ebd3f4e3fd887f10a13f46345830b0e6d3f3e2e2860290bf217c3234fcd8fb621ec4434fcb83de09022e0c56f0b6d16fe2df85110b813f2628885130c5d3f1e04e888f8ba23f0242fc88f1122217a431c78910c53f167d1888084930b1417c82489f8705840b182fe9f8307bc10b4f9b8e4a18447cd4fbf8e520c5c2ff874a9f7b1e3419d4fbb82e63ee618782109f6f09ac7dac7ed0fb322143ec4f9f86a20d4c26a488384a621860f7830f05fd1e367d687ec8f0f1c8c18685d90c8e217c430878d0f0e20644418739096a3e7a422c55106e51eee43e87ba8c6f3e5c1a046358c6a146c31b47f586761e2e3c587f48fa71e2c3e9477b8ef621142874fb390ca22523e7c8650f9d1f3644887cc9f6303d40114faf8c8e1ce44308fad910a220a7d3c7251f4d3eae3f58fa991221ea27d3c4fd026e18441978755029e3e9644b87b190821ec27d1c891111d3e8644788950f1a1e24440881d0e723e7e25b84249f3b0c3c1094f9b864613ec3aa8f99867e3e5e44788910fd53e5627784f315550d0e21984ef0a090d061a182d706813e4e09b84f306420532324c6150c913e3e7c78ce90856343a7c8c31d06813e3e2198439199d) (ReplayFast.packedGroup 6 0x440c23d8e7f215239da3d1c1c91ced009608d80670722442c0168ee1198207342b9808d0362009401e80370072087475887a3083604bc74947a39dc200b4885811b00ce0e4466081cd011a009401e80370ae606c410e8eb10072396c3d147a181aa1e841af4e5b8ae607347488e5b210e11dc0978cb508d23a5272dc12f1d1d1e8e02b8ef31cb63a4c77780912222421c06a8ef90f4611bc29e8fdf06c93ac67588eaf1ca2106c02d809107da423c06a4cc18236019c1c8910b005a3b8466080571d66023401e80371dbe106c77b4fd1a0b61102748c12f1d213bde7718edd216e3952759d08b02353ab60178fd09983019c1c88cc1011a00f401b8eb299830724756411b9cea046c76c48778f4a201c23b837c82373bdc770841b005a442c6608877220a201440687c31d56039c0698edb196215ac0ab805b068e11ec08d811d0332032472a8eeb0efa443c01785471db9426e29e83629def330443a8ede998339d4885802d1dc2428407391151d563b7c76d8ed9068e015c0ab8ef7220a034c4028809101a04540888117105e1f0c0cc80c91dc639543be9103004a3b744228ee90e023304776870b21363baa88ac41b1dbd444e0978e8c800b001406a511187ce0fb4779803d0a8e0dc277bc55f0ad63bda885cee12142442a887c56f0e1a16f2886c6530b6d442e1cf8ede97072ea408e8b82a213057c2bc90b10046096407f40058f4a0012881c02f0aba3f4484cd099070142de0178fd10aba42da759ce511d663ac4757855d0836016c01790b71fa1166641287fc8b2f16642838596a1d311dc72850a180d20e3243ac06910e9427e1f1809a84930cc4124509585f20b12847c7a30f4a3f7c403908d86c2141c1bf402d80ca00b4005812481a7016c88288070f4a034c0488e54805b0194016808d10ef075476d402d80ca0234032838d1dc221dc073802d2117072476d402d805a3b7c20d8e74a05b1fac19e43fd812e0ff48164e73a07214dc01988511fbe0d8a43bc065071a21dc770402d836e3b7c76c802d20623a3414a9010805b39cc1a38e751db239540ab906720620244016880d052a427c3c2506b9f520532821c55d06fd40e629b8592888b416c2225031a0ce42548524fd187da41227d0c54d06e12246016877c910b02ac011487f8ada3ffa3dfc0d50f7e065243ec4751dd521ee2bc81b090bb170c42e4877876e0e7c77b43918afe0e4243ac571072121963918fa088bf3e7c22f485b8afa41aa426c7232061212e2b190a090930d348814841874a43a241fc34d211d20de030908a906b1c8c81c48338856410a0a4c1370291053e09b814e8e771c8c39d417182aa05c20b7c15502dd0d761a2835c86bf0d141af4365868a0d920a8c13702a1053609b814c829704dc0a5419982ae06621c0c347070106560ab81948ea31c943a847538e4a1d4a418c7231fa11cde391873686fb0d1c1be47398e461ce23aac7250ea91fde1d8908c8f671fdc3d947c790821f1a40ac841107d1fa6420881483db1fa40f647858fd21e123cbc7e90f2d1e0e41b8782901720dc405479f906e1e7a409c86510251f1643287c48fb721ec3ed4781910a1e02174c88505d1204644288108fab22443ea47dd91221f72417c85b10ed209643a882488af21fc22b425190fe09423cdc87f0f351de643e87788a1f213428748279096143a3f3c8490a1d12fe41a84be8fab20bc25f47c7906612fa3c0c831097d115e413845685d31f9c17442518faa09420f6c7c703d900163c080048ef31de400247838f0600123c2c7850009424639e854b2121441e2918602a20b15ac030841b06fd429603090a4856f0e9c15b4293869e0a4a155c15d0555417e0af905ea0cf0184833502d86a240b23a4c7290e9140f627e903ca01f0d348075023869a408a810c573204119f6396867c83f705840fd475d8e561d723b0c72b0ec11d8e39587628363057c0d841af82be06ba1f2c35107c9062e0ae818a831305740c4418582ba06120c3c15d030d06b60af81ac86df0d341b74375869a0dd22e7c72f0b9d1d1e39487468e8b1ca43a247438e521d0a1c8c34f0721097e0b1825e830705740c1474b8e521d2a1b8c34d06e10db61a6836c857301c415c501f80e2407a820c33320813fa603a8fe8a0170d348054fbf89ca3efa739c05b00c239ca881c40306e1440617c82f5057943fe31d862e8f431e843fc4ffb87623fea87ec1c91fb9086e242857b056241fa10ac21505de086a87dc6df0e3943e604880d4a11b00cc84650f78aee401287ac5c50c0142de84c837e9107153485b42398662220a0d9c1c900ce057c82f8579046608e40d950f380ce072485447c38fd21f0a878c7570de543be07a80230176139c1f18410836706cc150c2a105fd43ae2ba90eaa1db14048124ffb806641147e9908c8573057c15c8ffaa1cf0f6c80250e382be0abc2be81aea153057c85447078e0e438a846c3450a6e4232823c34721cd117e82384d501fa117a86ac157044606521b1c34506c5065e0ab8196a143055c86a8223214143ae3ab86ee836b01c40af82b9036943a629a870120e93f760af8fdca1cf11dc1c04fdd855a3f72872c06f1fdd438e3398551215942a62be90a8a1c30ab409350df90aa1e5641b879500fd437603a8fea90af215c3cb447d890211f286dc5d50d29216643b885b10b1)) (q (ReplayFast.packedGroup 6 0xcbc27f8754a35f162c7a151ad9e321cf478e51ab8612059c13748658c2221948ab51a981a244c611591310849445e2a591170c09469e2718738a34b0ab40388ff4a3473e940a85001818e40028d0c7d1045506162a78184a33f1b643b047d18f621f428cec18f044909a60b3820305ce09a28cdc5530a9e1d2a8ccc5df09c61cea8cbc3191fc120d62718834840f1f243ec8206a32b1dac31486b287eb0f7c1fa4207840e0b9c13551938d461d1a8c8c54b2155463e191861109f6217a8c6c60d0ea9462e0d39070a31317c42f2852ea2ab13dc8aa518786461d4a8abc4fb22ad461618586930e6d45f605a917ca30707bc19a8244a30313f41979156a2ff184c3aa517d815a008a8bdc17303ad45e6129828ca2ef1e242125175899610428b9c54d06e51f1e3e3888aa2e33ef439b516f8d6a45b608782c0a2d713fc89a51698bae459e19d91658f1a1ce28b1c61110bd458626784108fd31fa41f8515f87be0fc27e6c30b1f9a1cda8aec7e10f59456e2bc81aea2b318a419a824100da0912324c42d0c913c0e0dc8f02a2af18443aa51558d761d4a8a9c4fd01a205428a8c3df0849453e0368022a29b184c42f514b8bee452605e8216a28f01cc7fa485f90be1d528a2cfb3084941de83b8202a2873e940a751418af60e2a40ec81d084544fe30e87549f9b3f34135513d8eaa2074212513b89c21a2439b51398f8e225a89bc6c50ea544d619486bd0ea544ce2b981aea2631f4c40f47e98fd2222a897c3e509a944b6108912b83e61802894c0450305449e08786b5057d44960cd823ea24715240c2512180e60e3288fc549223b00ec0c34875879221d2859c54721653ec60358fb0a23715ac0ca50e9a1d20bfa3d2c06d0f4944660358124a13719542dd47c188de426a3cac7950f81161e0368586a22f148c357485790ae165288ac0730915428602081868f6b1554850416f8f6a05ba846c0452119444e02080eea22319dc12f510f80e20ab4858510d808a154c143818886df010c1b7510b8aa20dd2882c4831fdd440e2aa804906e943e63f6833ca1e307ec17f50e98b9a07ea863c5230a261aba862c027009e01fa85bc1c51fb942860248372882b088c20a48498a8e0f2c424508f808e2112424c043109142360e88549211709fc0c4508780e64022824c54106c13bf62b88efc8a1b158c013850ca08f0f842e7503184a60afa7f5c54706e5143620c850c9dfb0f141494efb8afe06c277cc55303113bde1298331057d3bd6260848a9de700ec0464eb3861e3f02758c0bd081d3a3e0e9803b00ce3a3a757c549030d3a5e23583629d2b11dc1cf83809d2715b48864e9180760852747c5730a9242c40d881890472061a72ec5550311396e17a82169caf15540c3438f80d20e3a728c03b0305393e034900890fb006408644158abe06f40ca440f881e131420a48778bee198a3d2c23b0f4315e47fc4587847621ea08dc05f208d035634d852e805b19b482a86cb105e1ffa012ce75005a046c01283cd07920e54770887d0f42019c0e6857303620874073841b0b0e016c43b90e91ca20df440288071fbe1e9406a812f0002393c82a8e5d1cae396638990ca90ef016c20d8091005e035443b8eb08b0f016c2c38e5b218a0df23d0c87d1dc200b408d81cd00ce039c2b981b1043a00941e68395203e0ae420d8e5920de395c02d841b012200bc06a87a10f4a11ac403909d1d2d396602d8e591dea0244863909c90fb046c01283c91dbd161e23b8eae82373b8c2c380251db600b4770841b00b60e542ae837f100e1e940e480e721e63a3c02d855d06fe41344278809105e201c3d28067023621f47758e550b1e024428480d50d96087414a81ac9d1f39f472a905f0122087406a47a181220fb43d04821805e0fb4220882310423f7c826908c9cff03d480a4e7d8c823b9a73dc2530511161e2c38ede9cb73abc72c805721f122460fb852e8fef11e436547a3a0b60dfa34ac51b0c01161e01680671fd502562e6809503f5046e37f8edb21e63baa078c7f701a73f4c2c7402d9cea3b640168ee1004a0e540788eab02360f3476e80e7220a20140ab805b08360d1c0698e55012200bc088877c823700941ca802d1dc23b8c1bb80f11d563b6c1e8811b0dfe1c047758ee90e0e444a08dc03d08ee0e54882805b1db64134427856b08360ddc66087a31dca153434a8edb1dda0e54826884f19823b9440387a501ce395404880d504463b9c2e2864f023634e42c787110a6a3ba208dceed0b0e046a34ace5b07ce0dd208dc63b0a9a2014434879b0872029c0fe8603094e1cc439e8d191dd21c2c34a866d1dd503c6882880502ae016c1a3806501ce3954048906f024a3a340788890805b3b640128ee11dbe0e541e483c301ce01a47718edd1caa157c75683ed0ffa209473d86ff0e0200b408d84409cf73b8c7568fdf10a214dc2c78641106e3b9a73cc5430b7100b6034802c9cef0fac8244e6f8b321102016c41d005a3fbc37f857b0aee3bf272dd06720b610fa726c33305fd330629986430b1d212e032906e906f15dc7f747a39db2015c76f841b106e212c8188eeb1dce0a54776870b21e1046e3208ee71dd63ba477686730e0643aa016c41d1fde15dc77d40259dc200b4885811b00ce0e440128e6f1cf61e8c046803d006e00e473c8e4d1982396c73e4cc180be) (ReplayFast.packedGroup 6 0x3e940a65127a4fa449c0a6531b8986133c20953198b62198298bc16325b14c560f783350c52497c965857d1f954c4e0d48fcaa00346c4800923ca2eb13048ba53118e5e07cc17f530f861e05fc352828a852f04dc7d487cd052e1f92986c60d0cc54c2e17982eb05194b4e06292d2a6131dac359429d84961f92110c2e704420a72983cfad0e71095612a8860a60b16a4352871ca3cb042c8f25303849605941444877889221da980c367081d4bfe03881b0a5fb125c69052fb8212042c01152f989fa40fa97bc321246a49aa97acfab029d4bce18f8321149d4bc62e28212a5df0c3c17c827504214bb67d4903d1a0d430e28890c291230be41778890a5d70be4177828aa5d30f6420083d6a5cf314408b8a72a5cb138439c52e384ae19f2970c28b051a01140c352df91f623fc29752dd941a284429752db8bb22d1a815c2570d3a40aa876c6d721d94b6612a8022a5af1a9438c52d5861e21847e182570a5d468681e832b23410a5e112829702914b4e2738146a54f1ba495352d1a56a001c01e8fef07b14b2e12092cb04894b3e1f083e303f522467e1889105fd4b36190831d14e54b1618f92c4a59701b485852c985a64b1e0b981daa58b0c745c452c384ae0bfa960c34d069e0f4295fc11d02914af617f8fc303e614ba95dc17f04294ae691a903ea56f153495ac3db07a201a47f752b380ce06b2958c2e7044d4abe0be821484e309c417f52ad89c2176439c52ab861e139c062814704fe0852954c62d0a5d4a9e371852ea54b07cc82352a3863a3ef2950c6290b66198a94fc321029d3f967f28764a53b0c548a4529b8c52198294cc1a303b14a5e0f985cea4d31ecc9345295823a13e40a651a78bae469a949c60d044d4a46297928d03520af210cc27504314a3e3428846a51b1b4c36e852ea51705cc0ef52898c46189c29751ed89ce47b28a6c32d229920861cb8820a0531c94814509987364262069c3bd01a51efe02c87bea477157c91d5201860e4802401c3a71005479e2a891e6a2ff0cb48bf524f8a6a493a90fc573243d47de21591f6a41313e49044e9580be3a5220ac05308293a5e0198e9688af0d2c22b425182b609420f6c15903d949f627f927ca26f0ca489b52678626499a824c0352091491e2ba9246a237018488d519789d2465a8c2c4e1230942ce2b890b2a14f0ecc85347c180661f02882c577220946661869198a0973ef4825511184f24442943c55124ad395e0248e56a3bb13a48ee511f83a6447a1c8c07507210aae02482aaa50b1ca418c874b0bf2179c26a84590a5d409e8c0902706854a0e19a862d033e3f2a940c4db087214128b1c4f10866458a93fc88d0f16405a93ec32f0ea549ee0cd9070a26f13dc89b52798da61b7490151e786da139c8f3527782623af293ac19f0c4e3f2a939c30f017208e4938c4c7028d49762d8925ca4df04547c9526d85ea0bac109526b89f2045c0a6512586624492934c3df09be12fa933c6a30e89453e12082450126453a932c3072275498e0239172a4c317fc3a4525f866a18a43af50b58daa42d292ec0b9062a05cc1668fbb03be0be404080870512042482c525b87f6101426a52598a96486284cc55d005614dc92c90750956128484c8362a4b300ac428884f1fbe41341b1921b892e486a888c0f72221034e29b90a70e02034a92bc04706e9393e1e68e4ea4ab00d42a08362a4a712c425784a1197d49462e285770c5d493e2ad86fb0b2949363808594a49701ac06d44098a9a010c2048374a49314dc1b052478b8a1d5c3278630a48b1bac24852438b8a15dc32886329fdb3fb439c52418592049a5c1c0410a9e083c0c34a49844610845c18a48a1931084864523f81461e743c947bf8446159420e87bea47b13fc0a7523b8a6606f42c952398b1e3f4c7565237a07a48d67d5833c9df701d477d47cb8f961fc2919d0a9091548c603380eea2d713fc8b58fa5207d14361d1850ca45f100410b522d8a8616ea915c6d7090d48961f692248ff717143fd52298ece1d1a913c0e1047d48961cb802f0882208441180030f360292911c69b0cf948860e385b8a43f1c4c0e585b89007015440182b6a42f153490b521d8a461822864c05b2191486e02a8380a4331714830521788020db290ac17d0421484e1e68372a423146c304520f8ae606c2906c3210679482e04581daa413045c0a5520783420772902c6272009480e2f185ef0a5d480626e9166a32f1db48cb51ff8eda0c6427491dd1fc21a6c8fa51fd863a0a6c19e87e10fdd172e39785cb09a947ee0b0815f047d47e60fa8244a3ef136c1fa51f58bda178429751f38d3e1a9c29751f18a3a144435751ef87b60f4c2b88feea3db051c847840ea3d716748f4c38307a1479e2a8908f06e6479606081468413133c265848a840b082416d8204a3c713c42798a8aa3c33dbc721839d1ef142ae32890aaa3bf066c12151dd86321d1a8edc4e9232d47662a5860323af148c35851d580de12428e9c5530315474619a82478dae14043b04243848e0bd412151cf88aa1f528e6c19b0581472e31491bea393182c7a651c78662066c8e2d1010481470e2a4818aa31f10b48c751c18f1612fa8dfc3350ec508ae068861d045546f6345868f197946ee14d87dd0fad46e62be81ae9063137441851b788b603fa8dac1e301a208aa8d9c6132363))) (q (q (ReplayFast.packedGroup 6 0xa6a7e2cfc50e714b9e9e392e6a65713a49955423864e508aa2bc5431f9d50d62a986aaa81350d4a048c12a86b1a2ca1a54558596066c8809124a8a7154c3585451803209648745333859a4ccaa27c5010ec551360b1801f002a0494162544b8bf61a843a254498a0246faa23cbfd092e301a08ec327023951160b38ae0a887152c35854418f1a4142969c31525a54f9608a93e4a87f06f4786543d85aa3c82a1dc147221a0842a1cc0e71e0508b6198822ca86f2c1c0b38b6aa86b1a245fe5433865213fc08a938da71a0532a0ec5d9283950c61118f0ca85f0b44790542d860609aaa15c55f0aca1912a14c045042144d68c28cf4897b0c1c39c42219f46088425e9134a84f1b4422c84868cf315ec33c5425a3721af4a11c7ad0fc24d32a10c327065e316aa0fc1e306120ba2a0ec68b0e69506e2fb929ca69b09349a6473b86161cea9c2c5110a9e4e2a849c51d21254556197938522a921f6004887ca83302fc0a3531f8662066c19784ff24f64c7c15e53cd982a30448b58bce84c71f24174826304054b6e96d8ce516de176c6a052dba79a175c96d53cda79a2daa930c31724c1505e18b869b0e8d505618b82fea8270b2c15e541182ee0852a07c17703b1503610885c52817153c30054098d1e348aa03c5d1042919de33b86aa8cf705dc2fe821484bf19ec22d825ea80b040413353cf865e4f3aa01c25b057950063288214a7ff066c1988fcaa7830c8c9e053fd88ba19f28fec24d23f94fee29085270c5d4fe67d48fa320013f3634984e1020e3f329fbc4f709f633fa9fac303270508861268220a6b30c2c8d34d7b82ba057c0ec4175a6b235ec5e240c382ea030c10a5359a6b22efc9f9c61117554d663099358a7e3144431853ef84b20afa110c7250d7a08829edd3db0fd54fb63f58fa322a94d1618e832318b51d262728748a3a707648e981dc8e9317e4346c6a10e851a0e199934481ab13943a487470bce17e406a450f8d061a3428753578ae214ba6bdd3571a8535e66bc8d7b05d14fae0cd8248a7570be49d553e98b6a07729f1d3e322494f9e8c28d24a7cb0c9c3ee8fa9053605240c680c7047d4f8e17c927aa3a700ec8e953e184220b8e2a782e2a7bf084c02093dd8a9206229edcfa924790b8e01d8188845b3ea47d1912705f24002114c22d05c608a294ac549042945763f69348a0030cbc8004ef9864e4a5272ec32922ad01260248e5c823b047427c829f22ba0532362c2170426010477c46bb8d8a1aec62d46c58d8a351c35f8d368d8b1af43628d32a7b30c8c8ab53d7860a080a954c62b25514e3e189938f0e954f56146804505154f4e7d291b8a73304e49cc53d189fe0cbc0a6523d865e48f29dad3b500760a229a5d34b196e12ac66153cf867a3eac8dc53cd8bbe33829e5c38307b14f260fa80b18162427a9e3c119022a2af2147c60d018e090a0c0c10b03020a3a9e2d1bf0ebe14042be86f4a78715f40ee53c19f321d529d5c75727554efe0b0815f04814ef60d3918b00d6090a9ddc8630c894ee678c8edb040239829dbd15d0535450e8d8832f09fe450a9dac289272e061a9d9cb2f16e245ac5b653b19f92061a9d7c19f04854eb612986a50d3a4a42366c72f0d994eae11982bca0e308c483853a98a8616e49d3c51b0c054e963088b52a5871cb4961522986261a8c91453a3895634529d0c6a30ece4772340c6810ef54796273831123c94e7e22d84d4a73b0c1419f5293831a4a4a9cdc9b1136a008a9ccd39721420a22893c4ff065e3ea47d19126a33f0ccc8cf53978512154c146412980e604a29cac1e326f54e4e14582ff02ca0784101539189c6175c39d538f8516153c970538d8f5a1e9c09a538b83b2077c0338ff8a7134b3c17f538789ca17cc3a55385912e1ec4935538386460cfa110c3251f461f7411087e4a703455c5a9537f8db20afa824c3eb20914df62c4864aa6f718548d053798b6219a29b7c6250ebd178e31085e2a6bb15b49ae4f03a6de3b8c7818e1ca6df4dbc0de81bf1db14dde2ce8662a27b13ec89e5375895633d29b9c06300ce08fa107c30f050e083c0a353719c4e3c340dc8eeca6df38440dd8e12a6db0dd48818043042100de187817d006d4dae2b985b8a63f1ad4087931ea6d32e24527916b17814d9e22c86d10d3a4b8a98ec32f09fe4c748d846bb98ae1aec6285365873638ea9a8c32f26a10aee12982baa6c7389c752812d1d8d4d867d491b8a6bf0194091535d8ade1d929adc2f9042144de27c832f226e047498e53598c3a341a9abc6151a1909d613a82fea6ab094c36c82bc806f00dc108535183de08fc7e580c70c1a4d4491e5353872a16523d0c0670f414d467d291b0a5ab0cd496a534f89ee45fa8c6d18d04854d3608a829ea69712c42548d20a37313fc81f41ada3723fa40d6807109194cee129930f04721cb499d5349863a0cf2992d32518b14d1e1838736a68b1bac3b253438d464d063b691dca67f1d4c99ec4fb154d499e2fa876d24cd08861108750a677094c11c83310e5e4a422f1c5e3208d4ce60b98214a66f18b481252d58c5a18ac96a53358ece1b640958746a6671a940bd828ea66317dc10a532f85ea1d92996c7eb1f5240f4686532b9f3e40ba994c72b0e523522993c5f30e914c96584818f178544fe27d913ea647066c15e53219ffa123298fd27d263b) (ReplayFast.packedGroup 6 0x276e2a4837700ba13342688d572a1235546af89db0b7215bc2438d6108d21bf423a8d1893b7276c6b18d6093b7357c6ab854906ee073c397872d099a13440ae86b5090e11a423a8cb513b637462cf852e9aab152439687290d521c4c6aa4d598e5e1ca432d8600949315b484d41cf9492073c1ca87b51ab1102e02e84d3098e10345c1840a9b2703a410b4a49839e03b46e880ed1bbe073c1ca805d1cae53ec80582fd00c6019c03282f1229636bc9ab8d93099a0bdc17e823f0e5618d417d84d11b6635d46cc8db70ade0b142488a48a6af0e846d84ef38cb616ea6efc3951de537466e883ab0732377a6e8cdcf073e37420e7c3952a024d5c0e7550b80ba0bf417881830312153c10b535780ba4d5aa80c3bd29df49346d954bba21a542aa1ac7bd1b31073ea1a8395039d3bce02e8ef2a86b0ec4a1a545380ba0232a1ac05d249a0ecc6ad839526af01a4779524d82ba15249ab50e7884e15fc03a90e6a0eb00ac73b47bd8e5e1cb41a794ba882b19046db405d80ba07146d5405d80ba36620e7c7b51aad017602e81cf1aa50176a86805d0f76213c20a81b71b560ea42af924f20ea36e220ac05d0f76213c3de8fdf2a1a157c6d581b70e5a1ca492694350aaa10542c9d4fb0b2614d46dc524da49a50d692794f7286a376401583b509560d8a6ecc7011bb150d61de94eea49b1ed41df8dae8b2736c41dd95010b250176a8683bd036e36aca86805d21bf157c0298dad0a6e493c6dc924d0056437a927c72d0e5219e6140945280bb54346d581b70e5e134c39684cd098e1ca40ae834d0aaa017485186791b76493c6dc8281286a1c446df50a380ba157c6d79075214636e283ac7290e5614d42c990750c761be4a88c76f1b7d428e2aa872d0e52105614086b080bb53ec2af8053032e0a5442784151b6e15dc2ba8daf1b7601748518d92882b10546ba88552112014c03f802701be35a2a87c78f2112413442a90650b2e11cc37c86f2aa1b36ac0e88db29bef1c2c6fb50a3a09a428c832550b8266361a6eec7091bb9358e3848d62aa13197c6b153578e5e1cb41a79356aa0f009c0148d64aa0b1ca439586f90edd540e1f783609ab335646ab83a71b9d35661cc83b31ab135de0708d76839f073c6d555018c8236bca7fc5771b6d53f62ba8638a9f71cbc396815d069a1554297435d8a7211a41f5835ca9f318ec31a54f78a6e14d46ec54f58872175c7f654f38ada15e40ed54f188ea159c36554ef8abe1652a76c3210606093419c821f0fd553ae3099028a9d311342fb8664a9cf0c842799036a72b03449ca54e5861a17647f652d58e564b52a71c4f309ba51c2a70c4f31fd93f662a08fd8a9bf0c3c43093110c65537603290d8890312048a054db8176103a909c03d2425536614a87bb214941962b59064a237087488d4171806a05c2a6bcf1d08d23c42a6ac7090e1a3c82a69cf99230d50dea1b8c0ea9a3385c1cc8e18a99f059c76d4fd99fb20d92a66c0670361532e05e8214a0970c0c2ec904aa7b74f6c1a05165860e17648b2939ca96f1a8ca5b54c9866a1d7aa63c571071553162cf83d0a987179c823544b86060cf29fec0d122894dee068937a80db01b49075271865e0542796cf2d076a0ea47914271862209fc9388270a6ab0b249aa509980aa42629fbc31728954afe19392bea77f13c49fb513f865a44fa90fc545243d097612e93fca20b01cc882528589d24a128a7d3bf229d081e184820684d30c24134402d8dfa00b27f6c4dd1fd9230624e88c092ef12744bb4c65895a129c63254c18dbe121a983c28b211e0a224cfc2eb057d126624c899f09262672251c307260d126624c84a313b552fe27884f309da2b02a5ec32124d51ea63d48504a97715fc2974f5ba24e2202714ce29073638aa796cf27073a3cb27aacf55073a3d6aa5cce1d1c2e0e6c70c54b786261d2aa5ac4f1230d52ce2788323206d40ce8198340a96313a43a554af9e0609c46d98d53037a3662a56c323205152ae09184889737136c26c8b9aa953137426c89f2a94f153c30453178f6a103a655c4a7195503fe18892fb262e03faa52c13d1f3e4beaa51c5450a920a2aa50c2cd0ee1527e26e84d9191952767d5939c990b129c24e8c84a937129c24e8d1aa933136c26c89aaa92f0c4c8f9874a91c7129c471521d8a2a4872146c311262e0a34145815d25f55256273840aa927480446b548f82ba523a05bc0b7004552462a7911ca423144490852bd861e4af2a47c15f03ad0db62a6836ca91b0ccc37194028f531ea40a6427b86424bd2138c27b04e1393639582531c99522e77f8e15037a3c5aa44c4af094e12b465d548789ba136c54f5485860a0c1c483548389ba136c63954819f5240faa3fc31125b33f0c96c82fea8fb2054282547b8f1a0d02a3cc4af28f145c61839170a8f3129c55b5477a4ca0c1c7de54759f5a20d2a39c4f3064251c628287a9029d51be25784a7191551b691a814ea8d7137426d84d919b503fe0a38023098603faa34c49d095e129c68c5277a4ee386aa33ce1502663a6aa32c31d28c7177c90050019f463ea40f783312001087e1958137043d4df621b937ca8c30c8c1908ac8a8bf3be460353bba77622528c8d1dd2322476aa2ec54b0c09516e3e48202a8b3078c11346ad9cae0614356840ea78f059c776421f9f521f743f28149043e)) (q (ReplayFast.packedGroup 6 0x4272019c72f0e5600cc04d856d0c5e194c6df409b806636b444d83eb07da026c02e80d31706193c6b940d39b5a226c1f58db48137034c205885b1bde026c470489b9b66034c205889b10b600cc1bb81cf00ba0bf4178872b11c2026c04e821711ca00ec9d848e59b6a0f543218cac91c31cbc17e82f70e5618bc31a8579047d226e6d98033113618ec0e7809b11c235d204dc05d0b0e35a46cc809b037a03746a948e188363f44378489b806636b404d80d311c219a431d8821039e01743968db51b6635d429d89991136161c3fc86f91b3241340de90651aa636ac239877f21d6415a470c0330c9e36fa44dc55d0a6e48e2410c05b08362082019cdb701a6102c6d684190066226c6da885b8e5e1ca4a05403381a6102c6d6885b0c7623846d6805d170600cc220c3ed1ad100ce6d6841900ba2e0c069840b0e5e1ca42a7860903fa239429b81cf00660d847ef844091cb48946b640338a9e01745c18033005e3594411c7051ad5110620c81cf10461102470c0d3081636b442d866291bf2094220485b8a921064397872910b618046da889b87d618fc666485b8a92073c397872d02ba18ec42d83eb07da36d402e8b8313b5216e6668ca9134e167429746f180b6106c821409b9b5a034c2058347039e0174397872d0e521cac0ae809b00661bc429d89f30a92216c1f58ae515ea238446f8af706c214bc3fc85570b3e15b42b7859d15e62bc431f85d31c021adc3bd485b93e61524378809b01a6102c0e7805d02ba216c39687290d521c4c6e1485b8e5e1cb43948ded10b611bc44d8b0111ca175c297859d15fd27ce378809b0066034c20581cf00ba1ca44f9855315ae15745058ded08de2c0457685d71ce5282e73b8fd314152b5e6f58df307d611bc57649f38de214ec04d803301a6102c1a381cf00ba1cbc39687290e5605744f98ad71bd60fac57a88e111be2bdc1b08af10ba614bc3fc863f0aae1eec6f8877b20c215d46ce8df50d82429256bc9f30de2034c205805d14920fac3218af09493034c6d849f38136073c31d8db30aba11ac73946f18136034c1bb81cf00ba1cbc396815d13e6154c33c846b15ce239437849f38136034c1bb81cf00ba27cc2c183d108d62b9a4f9c09b01a6102c0e7805d149227cc2378ae711ca36d402e872f0e5a1ca40ae8b830a9e35b4297859d0c01292608082f1098e02740a34a0b8aba190c81c49f380ba37ec5c18d7091372bd44708aed0a5e1a242cf8af290b711a4573409b8136216c022805d1136034c6e14999805e540a04dc85b1332026a4edc6591ae526661f683eb133235ac02e8b831b8d26fe0738d6e93330174382827f0a9e44a405c8d6e8137216c02280d308160174576809b113709fc89480b92a15026e42d80d308160174470872915ea073c572910d008a0ddc397872d02ba226c344869315e62b5c04d83d50a92374204dc8e105fa134c041828d0156038404d489b90b601748868dca90b7034c2058377039e01746c2885b15ca35fc57683d308d21dfc6c6485b80ba0fac1f68d8917063592378d4c50a5d158e2d792c081a7073c02e872d05e21ca417d80d310b615742b18553221a19e437c86b105021bc484c8ffb1a9e4ed444d8d8f0e06364244dc377099a134435a8475090e226c57446f18ac601748868d8101da1bc244dc72f0e52113c22586011aa91bc60998d568ac7216c2ae80d30ac60ddc0e794f7113637642ca884f209a1bc4076921b1aad226e42d80d32132226c23480ed1abd226e069856306ee1bc60e7805d0de1216e069856306ee073c02e8dd310b637cc23486f090b7158c6e980d306ee073c02e910d1b0e11ac378cae70c3303b41eb40d38ac6017407680d31ab652ec30c856301a6374c0768d5b06ee0f5c0e78df308d2429c65d87f9209a0adc6fa8df71b8918662b180d31ba60ddc07683d7039e1ca437c86791be646f423486fd17ca37146fa827f0c32361a069c0ed06ee1cb4266872b09a2034c37c87010dfe19e46af8e03037a216c6d146798aa6364a069cdad0e5a1ca46d5867901da36ac02e80d30a9e1c146a98681826635f2069c56301da0ddc1eb855d1b560d1c0e78db91b6a1ca42348cbb133232f46a9853701a6429c6df85d30ff21c2c3bd866d1b7518666e9853d0de23674030856b02ae0d1c394872b08de1f043fc87bb209a226c83290670aea11cc6f886f3052a066430e86191a5a1a0469746f18e5a1cac2be82af0de1226e396872b0dde1bc423982af20ca3672382c0452115183e05c8fc08ac715244ed8a49089e112c6ac8ddf0b3e0574396872f0a9214bc395862f00aa282c38289f30ac6279c2348ddd1bb5158e2b18347039e1ca44df86110c1e0dfc4eb89c311362014348928e93e71ca46eb8df908d226ac4f385d713e51c166b187090e0a38126b1ce030e1e381a505c377099a1cac26886b508ea121c6b18a01141618444e24ddf9492113c39587292a21364e39687290d51358e0e7805d1bae37e4700802b0a760adc4028fdf20aa3a5c6ff910d1b1526fe02e87290e5626fc51789f90bae375423584691b1244346fd4a4981ca03ac6b4805d0a92292417b82fd048a073c397872d05e205746c982171d5e003c003852f241e358a6c9c05d0a9229240e7865b1de640846b1c5571b6e36646ba8091044643224edc0ed13b5355617e82f11b25) (q (ReplayFast.packedGroup 6 0x4cc56b85250a2e0d3430087c108d638da573c4e901d62b9618c814695af13a4075814694930cd47e54a0b860e4bda502c4e5245127ce129833326fd27b671483a9076a3d4235fc30327da4e0a08ec24d0d7e04724edc351069a17fc05e8fd6939f0c2c7de9184937f247411c8954936f1ca42748f9e925b1a24345892c934f0c1c9a449998b5e19a24c7c5df1ee925ee0e490b092cf043c35a848c92970ccc9aa4913898e40fc81e894b0472244a472c49d12f523863d48967089e25d44c187a912ce0d3c1a683d10b5e12944c7489b83a6062242dcf2f1dbe08047314119822a046446148238a021352401c0351fb11f06292851f0a2e14a496e89b50bae28723d4c4a9095a278a2acc5010ab11e5614382148eff13cc19387a88ef716bc1e84681869e0d4ca604679a276278a2cac3b526c9164e0ac815b05d115661a783532455155e225840e8aa712bc266c49d1409123e25384af13d9110622089a70872273a220c42b086626da153c4a7133903c62ad83b10a6e1bfc07842a1854e0a8220ac5c50b920912205c5110a361812201cf2d29710d8e2049287028d0d7618685d909ba1ce20e7c9c7118a034448c40d38b8a4fc4300405d806a0d8a019c0d3039e370c02e80330aaa395c38292d32205073e02e80331cae440c20182fd05e248ba069c4cd00661554069848f09a253ec0e7857d090e017472b87b506ba160c881872f069a1cb48308877082a102c2208d170aa637243bf87051bfe11b46c5455380661554069848f0816106420e8d76888313342688487088210646e08de708f243846ca44419bc611d4700440b86ba00cc2aa80d3091e440ca7d81cf0afa1cbc1a6872d20c213342688487082a017472b87b50b0621dc6808daf08ea36ea0e7c0332206155406987b5091e0d742c1805d1cae073c20a88771b5e36dc20c8dab19ee1dfc3828db908da35f20e7c0330aaa01740e785531afa1c146d541cf80661554069848f29f615d41ae805d009209840e784410815154e069846d1b7211063bf8daa881736e429a87011b5e36646dd83c780c219b484e90690d310d760698033078e0f346d940d38816034ca778dae81a7102c6d7815d006615543de8d99006653ec02e80491aa605742aa87bd0b060d746d582810816034c2138557039e014c220807f211221542c9440b86ee109c01994fb081615cc1ec87b48817354c02a840b0c76034c019805d0092073c3958db51b322e0c6b480270aa636cc20a835d00fe1e3c3dd911b0c69154e31d87290e5636ac6df87150edd102e2058d531b6636ac84686808817102c6a9858306ee00cca7d858101a6017402481cf0e5601541ae85530ab201fc0138d69170636d22acc78f29b2543a2a9c0d300ba367c6d08b830a1a359a205c58301a600cca7d805d009215d46a9835d0aa6367c6d28b830816200a2a9c05d006601242c1835d00aa0ddc06981cf088236ac3ca90a2888300cc2aa805d0052102c5c18d890e0a371a205c0330aaa017401388232a0d0f1e3da803286bb01e417e82f7295e36aa069c0330ba2017472b82fd05e2085c02e80331cae02f4881403391c2034c926803300f2439c1e340d39b5a0f1c06981cf006623849268db30c8641d47ef885124763662069cdb501a60f1c02e8b83088236b2069c03300f2238492683c7084e0f6c1e384270816073c02e8ae511c24934019815d1b6636d40de854f286900ce01980d3249a36ba069c8e106ba36cc6a985590cf226fc2ac85950cf20574396872f069e37e42bb852f0aa637ec23480d30a6e0f1c213840b0e560fb47568fdf10a243fc0ae872d0e5e0d3c2bb852f0aa637ec03481cf0b1e157c3e08d9e8cf30d3c397872d02ba153ca7f852e8b2b0d3c397872d02ba37546eb854f0aee14ba2accdad039e15641e386410a6e034c2c788511fbe3ab402e89bf170635a2069c34f078e109c205872d02ba1be433c87010dfe37ec701885b01a615ec8c4435d8b2a1dec6d98dad02ba0d743de85531b720d741e383eb084e102c03484690f8305743de855300ba434c2bf8fef0f821c0487d8cd88f83017426684d1216e48ca1aec3c7069e073c397872d02ba36dc2bb852f0aa636642af8db906ba1c047ef885119811dee2ca834f078e073c02e872f0e5a05746ad8d5d1aae15dc29785531abe1c043bd8cc110a23f7c1ae477b9ab6157c2ad8d511ac201d48548daa8b2b354c1e3842708161dec2a9863f0c1a17442138dad0cc636e41f585948ef700ec1e3863f0c1a1744213840b00ba0bdc395815d0f7a061c6d686631f960fac6768b9f0c3a33322cac46919ad0f1e1e38db10b2a00cc0e7805d11ca373c6f083450a76152444d908d249e360c6f287c10ff21dec6f4865f0e2a16e23bdc5570ada15bc2b98de31bce366c2e1866d02ae1dea472c3c729dd226e0198dc0878f36c46d588e1078e073c6a9889b1b3206f486f48e1806636ba1e3c0331b5e00ec03483c728a5226e02e84cd09a215fc8698075216e0abc2458fee8b2b00cc6d7924d1b660d3c397872d0e5605742ca85770a5e18bc2a786571bf916560ae859511361ef42a78db4913736640de80ed1aa516566d6889b0a6e073c6db85590b2a40e431d95051b7d226e0e7805d10a23f7c6da8b831ad200bc92483e710b619746df40d38e5e1ca4a5340338066292204dc7f9209a) (ReplayFast.packedGroup 6 0x129c01089aa888352a451788d9204e275a1a8c4a713f10d3e25389e6869b0d341a783d312260d44282844101ce103245bc323069e461c35a848d021e3e4c45b9157119d244ea4c802188960082487c32d29d5241674294311e9523de7418f0b04463d22472c0b90421232622788c8854f1ea415348dd865e49aa45fc8bf1db523262d78666918708c4150449985fa12621ddc3a1077638c245fceff03763c5a2b1c7a90ac60a9a453c4e90f811bee73281bb1cbd0ca619490288a2f38e428b8e408ab3031c8a145539f8a46c2010c351069a0082294c321273914967b28f630df63d9a28bc39b1c91133605c8146893300cc10943538626464a00bc4f109e62372007c51f001e0d3c1a985530a02005c243402189ce149200bc51f001e0d3c010801706a6154c24486eb0245046618391a6801f005c01084cd0246229c47b800f11921d9c28b88c311ca255445f81191f5224a44a387eb06064d2208cc433002e00840918119117e3b4c7d480ed10724a0424e8499135d133647b800f06661b642ac82470ebe183428b8529099a262449b8aed14011336266849d125d1336472832106060cec3f587f11f52218c7c984cd0866191c2e891da91c30b2c8e6455991ee003c3b385590a53238429483070616249a294c955120a230ca7a8528920b0d441a680bb09ce104c20685d1084e3fb247bc00f0042005c47b8767120a008400b82c913e6156409249058246229c46448f7920a0b2400b802111ed24160108017120a0ccc47bc12311ee229e1a783530a021b5c24841198232253408b88a6920b008400b8247024a27cc47bc00f274223264aa88c9120a23dc7d588be920b233c21988b691ef23dc4c48959134e289247bc43312de251c4d389d69193255446488e1893a2822464c4dd0a0a20e44218fa90f1622fc45389a7115922fe81f88bf0642250a461c49d140112661a7834d0932112c1e948bfa07e49ac4a646a989ba0c1ca73460f862a183a296c3a91c6500763b39260801f14b400e88c9001e0c64354400f8a5a003c4db86a98a2e13cc35488be801f003c45fc49d13891d660b38024801f13ac296801d0ed62384007867f23ba145c354c9830a5210ac470801d0ed6127450494730a0a031c0688839107624547d48fad0c52460c93788350d662cb2294c49d135d003e2968517001e26bc24b89aa801f13ac26084db0856141426d8021001e20e441d8fa910223eb49a385292686476c08685d1028e02748fb4529a97a282228bc49d1185007600e89b70a02154a266c11713890076296801d137212944d5401d93061cac00e8f9f0a0213344e9849b13891336395801d1f3e140445f84cc803b1d642608955002e00748e580db0a2e14a435488e10c760d3c1a6814111ee275c4e989c3121e1a2418f8f771f0239b44828e89104214123acc759095e274a482c3072069235619a8ae88eb3238439588f71f3e1d6446a88bf8e563e7c28088e1117e126c50448bf89de10ac282883b1f5a0c1c93288bf09de26d428248d5885613bc51588d528e6141406380d11076248c7d6890491ef10ac27788e111ee28ac46a94730a0a031c068883b12463eb43148905906a460c48248f7898210ac27788e10a0a20e441d8fa91f5a258c932934711ee22fc489892c92c70d3c1a988d9064252f4937814d1412258c087924491ef499441a88f6936b0c8481a49a5885614124c1c4dd09b626ea4aac4ef09e622da49ac5f5232d24762f991968ef70c5c2fa87448a3f1dec18c84e90a3e2b5c0a380e7069e0d343d483d31349147e28f800f004204323c6c2d5299d147e28f877b26862bd44f1477b8f1a285c4f1851f069e0d3425489a5089e1dea3c6c9e30f1a287247fc9ed1eaa38b2464c34f0042005c1a9876b2082140436b812309211f0608681468d63078c340c0d1234114b61a8834d09ce1134292c0bb0819147e296851f143a0c1c4c1451f930626dc394852d05be2844292851f0a2e008400b800f0a5200741818305126a4b7c4ed939b13c623243408a230d6227fc5c1889713961ec481e91b9137d1ac629682d7142244dc93589550f6208e444b934f12391a0628089cb15e627fa33cc09d07eb10b41fa452d930619e42968681126a4e845118af714211a062968261063213a450886810a4a145c0108017001e00740868af1028e4e6c05c88ff0c0a176c750452d8a5a098450e86810a4a145c010800f0a52278c3588693136a18043e0810d1d4d26d629285170042003c1a8834d09ce02ec2098603021a4b4a296ca1d0cf228441a8834d0a5a469c4da84e70176104c2e892e513c514b64f18935111a1e2c4c18a1d134e25544408fa314222c0457f82c9002e27cc837872b0a5a005c00e850129492c0618886810a4a145c57886010f823aa424b87730ab227fa33cc983142e2f9450e8679111a1e2c5804be5942226dc58087eb1f462e0c4ff92f711912e0e2808aff95fe288a580d20d11912bfe9ec89ca95ef3e6c4e54ae98c5209123c6c98311920c1c932878d24191a06574810113c6041c49a831115e226d407381471306232426084e9139628743918af313fe1a0457ac4ab142d1a061a78021002e0d4c34094aa95e713f409b845524d252f2578c4e70176051a576c30325ed1afe19186be95d304041a7834d0f5226941e9844b089e278c08389350622))))) (q (q (q (ReplayFast.packedGroup 6 0x234631b91b291970934a16477d82be05843be48b3938e44fc48c48a785060b42452c3310589228e49f8325121922863288242913b4eec8d8477d866a228a222c41b08891aae1638ae88d173e949e8443b8fd63ea47d1828e85c30c1c906424f925623b20e7c9cf05c23f320a9c15f02ba10ec345867f02a60b34165871303b6022c07381cf049e1aac4528951067a1fb47d6894911422582355c4ad12c9093e498897e839f0c6445341538d1610ec28c852b11661aac1688cad06660cc44ab8153118a287c0e793da82a7232c459868b0a3214ac355843b05a232b418d83330662255c4a8833d0fd63e8c7d487ed052a057c0a9815d026e13cc7c9814f00ae12bc481889d127228b449092f702221c948c38755283e03242b08223049e1b2c76c887302d21df2459c8d111652576279903e929313749a348d188760b1c468830511e92346452833d0fd63ea446b88d1142649bc4ae428fa47a0a3c8d848db91da227c8b58908916322c48d889bc914b0c8418e88a4914718a4120468b91461a2c46288cb895e2342345c8cb114610ec46b8903060a0c8450984f311b628a426e920d14561fb408a8fad12ba4d1c163868a91b70c14190813702be32b418c84e90e9617449068a2b0fd61fb408a8fa91f4625740a782c706660cc449c8a2d12421c948d881e30446098c78448d7895612bc4ef48cb914622ce4bf84af1315228e451897f094e25c2451c43b059a0b2c49888a1094e2522450c43b059a25441658931003e003418e93490fd61fb47d48fa31f5a49bc451889f049a22cc45081e3021a22ec0838d789167057c46b88db116613c48c648b382be057407081db116616c48ab88ca91af057c0b08335048232b431488d706ba232a4a8c303060a23aa498c93112a24b344628303022a28ac27e89c6932f281c4d6883511f123d648184ab11e925ae26e917092af22a44c8890d11e30d3c4b547bf827e0bfa21dc43b12ae23c4a478d7b036e148428c808b01ce03b407085b702be057477f8f151cc24ee474080910c9a1efc78d48f1a91e022c47849578876255c258890292af523c0738d7b0a4214641ca85b702ba4ee432c8f20928b1fac9ce491f89d22b9221dcd7b0b6a3c8438485b1291e005400f80ed128a048c6bd8f210e1216c42da948f01da03840af816102c6449415e83330876289c48f88cb069e273221dcf15087626842198996887710ec21889c6928b057c1608d5912ae25144a8843b1e29255e0af82c11ab2255a453c00d003e229a6accf1f1d6e0a6477f4d5782be05746d98d97037636624f7c00d002a113c046493b8eaa18fc282492b92c217644ab468b8d1628a449d868f13dd1a2e345892b0d1224e26aac15d1dd906e676d8e1503723bfa345c68b0d2627a26a8ca190bb223ea6a7d13f1f2e4142485c31d063e242a666c3210646236a660c24d1f9932f619189ce997722343c5944a995b1ca418c8fc29893236c7c98a1e97cb1fac25a906a97071dd47f045cf89e613fc27e8d0c84f709ec1a044c58bc213143b184c109963f8417785ce898b0bac17a8fe1098a173a580c99d20392bfe3738a00891f0cc40f78245062a0bfc12c825b1252123a57bc42d22a12bd6314876495d3066c80c4ad7848a25d411f4a2f8a5e275c2b683d0945748d40a64a258e4613843c04a2383ee530a50ecc49094e315250bcfab2079284637386e10a5d28261839166891f07bc11f8fc1091e0842500c5010eb927fe27491db23ba15d4a2e49f99f5240f24f6d3fd207910f680f90fd07a1083615692b28417082c10682fe874310b44264093874210f482d9042807f024c01f800e93cf024491f90c492b3146c16482530a3a14444ac49e39cae52442074575862e505c9fb8fe10bd214ba235c5751fc2171446c405d8a8211ac02e49db80de0e324ebc5c50aee14ba4e9c40f05563b8237ac5b10ccd03061b480c108191bbe37a8e4d0ddd010e021840906ea15443a540978b8e025c1f2400f801e3ec2146c00f0519272e00792bc938b003ca4b40ff801e03fa4e1c00f25b126fe007947e9377003c97d40d5801e03524dcc00f275926de00792a8935f003c96a4891801e22424d5c00f2675267600792a6932b003c8a74989801e42d24c1c00f24f125d6007921892df003c92c4967801e49724b1c00f23112566007929092ab003c942494d801e4a224a3c00f2519250e00791fe926f003c8fa492f801e480a496c00f23e524a6007917c924f003c8844923801e43ba48ac00f20b1244e007906091b3003c817452f801e14ba011c00f00451bc628086d70eb911161d084450de1233e1649018913700ec44d48b7860e4a8c9a348ad8066365a442d41f0fd91ea6a3a87ec8ac7019c28881b0847708ec31c428981ce0842016c0350059081617c82ef051102de0b38204815f003c05780b68167003c05988848a3f32141a8448f801e153c90c4441801642021a8cc87092e32421a7d13f1f4a40f2153c7eb2419005e7d48fa31f26259c8c3400f801e147c00b844f054d0d367e0802185d63fc200bc00f0a3e158c247400f801e147c00b84a712e9005e28f8021002e0d42010c4d912261ea44ce4017804213a44db851f002e0d3441c8fa91f4622dc281434d8a0a0a9c213834c8043147c01094a9132a2624456902712dd008628f834f002e110418394f5054e) (ReplayFast.packedGroup 6 0xc416a80e101ce0c441528e4d0ee2247c27482830e960f1c327811b143e27d42528a2c8237046c1a087eb1f4604f44598921094a244209ec15f227e23dc37e89d0823723c4486403183fa006c04d802d0ed6239c0a9815d02be3c0c01882eb01ce1db400a82c90e16003400f810d15e2051c26184c1118100c604d815d02a6057c78181b7005a1dac3b6801505921c2c4f78d570a4e14840b182c51f86043c09d811b0c72198c2e8803106821fac7d48fa3189222cc9e894928063249408389708037054c0ae815f1e0600540b08331244d005604d8153036e0b3c188801502a60574016809b036e0b4c38a815f1e06039c6ab8fc302c61c44167829101c2006c4f7827d001a0234018876b0e16007c09e812307d60cdc1a082430efa1fac3f6860d0c9e3e8c7d686ef049e10446c590c1004a080437d424f8062054c0db809b05a600b400d876b0eda22c447d883508562752018c153036e026c169802d0e2a0b3c0af816102ba0c3ca1c82108037054c016809b036e0b4c38a82cf02be05840ae8f0300360c3c144401b803600b404d8153036e0b4c38a80310cb2057c474890111da063c783861511e5006e016809b02a606dc16981fd00361c5401886591146149c28c83eb066e0c1419d87670fd6180c7d486ef118a093c93784a711751bbe0a9815f02ba3cf477281bb1e09006e0a9802d013606dc16987151aae0b3c0068161002a006c4df465982be090c0a9815f02ba038478140319b1e4fec04d8153036e00c416743eb813624fc0168153036e0b4c38a815f002a007c0ae8123115204547558eb503763afa04dc15f02a6057445f802d07d61c3c32c81b7001a00546c38edb1dfe3c7c04683cd0792535c1ca8f111e264954030809a8cb3057c0a9815d117e00b438483eb82a606dc6c3815f02ba22fc29085190b7a0f241e68395005a16e4329865f0cb23b6c78c8f151e363c44789841907d50f1e0a9815f02ba3ba478481bb1e810aa630e86b084fb054c0af815d04cb3cd477081bb1e01046e0a9815f02ba3a3474c81bb1d3d00c60068161002a006c3958335137d00b60a981b70a4214640af816102ba00c40168f2102360b54169827d1b7e24649b882a5217216f41e482a90919046e7908031001a007c08d810c805b00c40a981b70a4214640af8161002a007c295815d1fde3c8413282d505a60494141827d052a3bb4786891926e23ccc7a68ec70dde15ac2de90af1e9e0e54794847b005909967908521002a3fbc0a989190062054c0db85210a32057c0ae87130e1a0f1c2dd8eed1e1a4dc41328f331e9a3d3c1ca856b079a0a5423a802d1e510f1e0188153036e057c00a815d0b5e43649b8426582a606dc167811b8506098437c8153036e057c00a815d1dda3c3448c937129aa3d3429f90d9079a0f247a783951e523ccc23483c680bb04bc0998e0e8063054c0db815f001a00540ae8ea51dda246479093710062017437c87130e1a3d347a7826508da14fc336869910de20040468395079a4154794405d82a6057c0ae93711e4224647868eed036e148428c8015003e16f4857839507923ca4799805d00c215ac3fc904d02360e0484e8ec708e642f47a7415391c623940a9490b8b66482a451c90b1145239e6668991065e22a2471c8e311cd23ee50c88fb0bbe26c24fdc305279d265e50b9016884b10cc30a80d1084a51ca4bfd03f1f563e424bbc31d22c923166a88a0c91830aa424588c5118225dca4283410fda3eb497b8996918b25fc46289fb290a4bda6c9c30d106a177c83b4d918bb23eba6c7c5270a4218ca6c6c72b06663f0a478c8f11151362e29080151fde0f0c10494949b133e8c7d484ff029a45bc93e4d8782be05740dc4d85860e4f3a6c1c4e50e95360633385c50cd135fe2d88d7d83ba00ec0ec400580ae02440024d7b84b246da1f5c3eb209218fc7374d798da6096c15f4d7789c60f7c25f4d758e3653543904d73863252c26b8c5450a861d0a6b7c30d28f61ce25f2c321273a2f948b24d6d89e24f026b5c049081d123e19891fb03de08fc0d3848f06621cb43958ff10e5e07bc11f8913093217c47e44d698a021b5c3b383350ec1359e18392349acb03149698d638bfe3efc6b0d10d0429357e2f98d5d889a536a6adc333275526e616489b8841700cc10540c189ce03022cac3ad0b2913163b484c49aab1934a2b4af5866a2bd24f9c2c913e505c62a08170995b13fc938489185ea22421ffc0331d1d025e1ff80969137152444d449985e212623dec15f0f792ba62f592a484c70c241314297864a0a5a572c7292655219627d886494530c54a1d4a2786224e62503c335278926e619889b893bf0c24a0e49cd860647f24e3c327284926f62a1938493570b244d549ad864e4d32448c2fd112126862809025144628424c5c50114221d824b2c25b0cf9258611687ea92af1da499347f583de506a212c31f096a12dc2129131103e0b6c3fa495182be513249cc9f9107124c618b85ff2291240e05e933091f31ca4a0a48e582c2057444f48db866a0bfa44fc31511c910ee21d920c8efb23bc3be8ccd1212227c0af816111f2240c46d8331048208fc306855891f324c447c84ff02be058c49c93cf145623b408786df114924e6a42934312a124c697b9155290a25449a18902925718547a5491982be355478681bb1e85)) (q (ReplayFast.packedGroup 6 0x10cc06894e291a70c84a4e903c918f094c163931e915f07bc198823926a24b0c24c81a9049d22ae0b2826e90530bd4893481d87ee007a407c5a50cd1132636c919f0992203c09586b30c4a18840ae868d003d203e12d9222897f0a243b044718db61b4400f43f788b24b8a1a5c62109890d1e3758af4868b185419591b4854f0a9c1a2834714290d2646b82d4868f12ac4f04345854e27841a28a1b118e04dc1a5834913020c8418389c909fa289487c4345854e27842748319068a12a424b89a313fa2bc4225834706a603542cf86db07060f4473f848c868f0a9c1a289c91302247450788c70ece288427f834f0c22246c9e0931d06060c1408a893311fa0f1c4a94345854e231c09b89e1068a0d2c1a3834913662434021847113fa13e425f8a210ece47748ed83f70d361a847d487d51b9a1df43598ef912a512fe153847113fa231c27c890d0e4a12fa238c2a71366231c238876d0ece283c51088eb139111c648682a71366231c4f091db07ee20642388a21048e1964378833513922464306891b09fa283c0688af688e304dc1a583490e4a23d21fbd1db0ba2477433f834506960d24407882907ee11c404e8101123d133618a84cc8ddf4fe43f54493997612f2153c2a7115e22ac24986ef095a129c24e899b13b2234c4f2881d1381234e1a28347123a1db40af804307063db2377c4a712e5124e24984a713ed124e15388af0dde124a45ec7670de2476c2bb86588ddf1bbc253849d13b11bbe37788bd070622ac32cc3190ece1bc406a815f0b8a196245ec6ef11a622ac3b386f1048e171445e48d38a021da42f085ed23ba1bec50085770efa401433a9114919b1bec0068a01117b0cd42bb86328ddf476c3b388aa89270c6427486ef092648a43b391dd23b622f4021840123ce102406a859f123e1b5438f83d91096405407b808b059e0ccc3598579058922f61a283471ed91bbe37788bd11830c6449791e7124a247a45ec345068e22ac3b38f6c8ddf230428088bd008622ac3b3942723ba476c12386f10d420cd42e286ef0ff61862460c50108b6121c36b88aa917b13a42808319115648a43b386d701aa467c246859f0246420c032810d15ce0f6245ac75708d522be25389f09157129c25789ea893717646b742a7854e126c25388bc89371374391834b069204dc27987d50fd60b84279872309ba04dc460881b0f5613cc4c984af093a40fc4c689791282140482086830ed618344b68911130d124e2498a03094a2762249c49b092627aa25fc34b069204dc89c832f097d0a9e25684a7095e0a9c26e834906961c8c278850510721f5409b88bc854f109c27884dd11560a9c457881d116922ae27884dd0e460d2c1a488ab026e0cbc3c0896d11261eac4808754915f13c426e8323060e0a9c46988af119a16bc49fd3c1027a480249dc5d10cc524de22688b0925f011c84791731ae5216642c86ca925b1744307492981d6198c39e8666924b10246b9420b8a021a0c19986eb063239341299031058a0a0c2bc82331f7e4b3c10549238c4a2bfa490d4411069246631286f092230d1c1a484330845243648689e109be26ca486c4d909b626a240ec4331039242631493fe80870c642748043123e011c94383750a9a35ca483d1b11203107491e47e98fd220d247dd35d0b6d23de2708a08897f12fc23c927c903b13ec1a3834910390a9e183834906961c9409b82a691eb13fc3ea48f38ba219fc6b948ef860e10b447748f18c224f02477c615109923b63c5852891d713fc1a3834911d5207640e93d891d710b48c0881d8c22207225fc13706960d2425f87b302990a9e3ea82a691d30c4c351933491cf04e4a14810c91cb12bc63f48e384a645e414882c7214123660f782ed04b2084c7e080410035235e0cd843a87530ea47b9839d1efd0ea61da83a91ed91b160f7818726321b12462c5f50ed2476a460c34906961e0245dd409182234843498d44916701a40ea83c921b11bde38986f6916302ec27485f304121042454c04527b9228e3f988150fd63e8c19184f109ba24ec900486f9f464f623fbc66d0dfa1fda41fc67d0986133c2089102801b00344c54801801a268201fc00d007d1fe60068b008efb00344eb46fb801a2842377c00d145d11ae006846a8aeb00342ba4659801a27fa297c00d12b102ce00680b2815f0034057400f801a003a295c00d138903fe00680fe8a4f00344dd4521801a2b9206ac00d01a9146600689b887d700344db43c7801a26aa152c00d13390a26006898884fb00344c1424f801a258a105c00d12a9061e006894c82c700344a3415f801a250a0aec00d126d054e006892e82370034496409b801a24a2018c00d124500b6006883e8047003446c401f801a14ba00dc00d004500561058186801b0034016809b0e2a235c50984a713d100360a9815d02be3c0c073803100360054016800d0eee1dd418c8d8c801b003400a809b005a007c164811b0ee60586086891e823700b404d870b02a6355c00a85270a420ccc4a88501210a1d92018c09b005a00c408d876b11ce1db400a82c902ba058444f8153036e05740af8f0313de149c29085190a5623ac96f88ef120e242418192011ada04f62e8930c8237026c0a981b705aa05740af8f0301ce23d40b0815d1f7100c60a981b702ba057c781801b1aae005404d802d02c2) (ReplayFast.packedGroup 6 0x12bc5c9452195fe0bac290483d8a0231c46f590410d061da43068b371bce136c2828839107a3ea44318a35207a31f46ed8b389bd737ac1a5876923b617b437d8a0121563cea6f5cdeb166f31a453d8b37272a31ba6f5cde709b6141441c883d1f52218c6f4903f146b29f45428de1146931c64628deb199a37b42578c709bdb23146f58ccd1bce136c28288391f522a1c81e88e4950f12bc5434dc986661bac28086830e56094c726810b0212537c48a8579024228520d1c2c702e640640d18dc89b2b1a6c6ca4deb9bce37ac6348a7b183631bc08a903d01a218543bf87af096e45da6f5cde709b6141441c8fa91bd240fc53e881907be2a1430a842306ee0c5c28084e9017212bc54386d72452371a6f4ca69207a30726f3c4ef09e629f26c7c32b1b1d37964d38a1c9bc70c149c14de18c2a376a6efc3130d4e1d126eec17b0521376e2ed86469333113c4cc4dd9860a4142490c3071241375e2538c7699d312bc674413d827a4f026ead3670d4a007a0c5c527123d01060c580450082247a46cc70b0919208e0f788d884bf097c4114037807600e410280369ba73bec87182ad091937460df8eec8e0b00f41ba459f8706167c3824dc99b9218ca382c6db0b01031696980c50e09373e0d7915b0ae61982318c5c50ada19343184dcd8a960a426e5c4af143d37260f992f09b8f1234243908308b523660d388d905fd36ee0d48dba99df12bc67748d984b606a446c48238e56208a66cc4db09b233626e2c4a71895370e2a19294960341745804dc18a021a0a6dfc2170cc607cca7e4dbb8dda0b026dcc7a503b931ce0b982051f752c0658086328913116463941b5836a1222042c4a719b901de0d08121010a0e1403b4d7b823e35ea639c6e512c9075e0ee8c7303ad36de0ed94f31ff136d60bb81da9b674f7c10b41bb9e1a3d0c0dd8eec9b630f441ec8daf807a442a6d6cf631c5e06f4787436b86d6007a6d5c4c10996104a34ac5110d29369698d84869973129c65c4da3a25a08526d0c17325d63eea6cfc6671b0218e26cec38900ca12326cdc4c31432451c243470584221c146ccc2170a9e0842268c1a70242434212fc4d104be0bfa6cbc5a7281d20ce1a586fb003e189450043f187be136c4198fc707e10ec61de83b11c65365648c834b003d32962578ca49b1f03445174d8d8cba47ac127493992720d0a6c5c5012395361e33386650b36093a6b7c3830b0126be28085e90bf626bc37d902492470d2c491811a9aaf244c88045e383e6178a2bdc57b0ade0f62678c6fb1401333e2578cf094f30c8c18e8a78894b333c2528cc8933733f45d3899b19ed3546272852a9a430fac4004d0386ce007a666c5010ece467a1a3c501068d32ee3da821498e715242db4c49894e29fa60cc4a715752a3e2538a8e8c7b3e0c31e8f8497ab129c55a474b862e167c387899d0e952c060f9821691b71cac0f788da95cb085c10a8045122929360358ff4945f13cca384995935e2652516c65720812886090811f0035287e2538cd891e310742824575860623c228bc4e90db6145c2ba4a1b862a0bfc98881ef0c7128662618ef484330be410c4a1584a60b122fec5fd0bd6007a509c3e1082528463518fbe941f10349318410941b4c3c4e54275806609d2296d1e10b2a14b47b447c197c632944188ca688b7130c22d87c08da3167c2d4801e8a2f1b443818a0c87530ea428b45cb8b962ba2506c99d1ae5280e16581d693ff116433e49fd8032116c8974161801205824fbc4af094e34b24fad44b183127ae26c89ea93e312bc2538cf88d0b31cc635918517a9187e8ee8d730bea1dd22eac561097a25244d385d50d0a187a4f7c4d909b62a5a4f5c4db19b927a60c7829a93cb01a424649e18c5243b21e9c38507a5276610882150a8644aa4ebc1731f76085439e92ea93ab0a844bc818704812746152925e9393004c003810c938b129c5ac48f983de239c07b88f89383129c68e49bb894e345a4dcc01901ee43c2452d469274634ca3bdc67f11951b160d488a48d1b1db418b85f50ef64fdc34d86c4898b18a426291cb0982497c36a86cf1366057434649b7a7ee0a224d9c289299105ae0b4816b0f0526c612c801a93530c643b391dd0e92035434d89a893571d9c9fb8575282e26a61f586d52991268e3b3857493431854839499d8bf617a400f499b89e2246a347c68f020e50b24c9c61515ed26469418629066a16c43b5929b0ebe1b3c127498d8a2a441a42cc4e109c6334a30fc8590c3d262e2138410930f13cc4c347838f06209a4c4c4dd0a0a3f6c41a498789de2a92025c3690095260e27084bc930313ec9e0486d8d3221b43f349798e5a406a4aac4fd25710a9e1908954800b0a9c002450f854e143a3c2c2a70f091de61538778904f0a9c4134847854e211a3f3c2a70fcd1e0e153878292e70c8418f8a4c8e771384349873a87bb0f74208459d861a4ab20d5c59d035616024b8c3d10af64ad24b6c4af1a05258e18594f492b318a49848c3c92ab0c745384953a4de314a4a8c7c50385253627e8cfe928f162c32549438cfe4d1a46cc24f11b1250627e89338c2a034481e8fb315ed24be1ef903d01a218748a24925a84640fa48dc3231f3245fa488c61d2781243619183051f3244fa451c8a3202d240618f903691fb10cc30894ac91eb10cca7248eb8656))) (q (q (ReplayFast.packedGroup 6 0x28d44d284af1a2226bc6204a358c520c84279883910763ea47d6903f029e031c8c184af173e20d462f48af91ca13cc09e88af146a29ec41c8fa9207e2cc62578c60946b04f447284f3183622bc27984db08e620e441d88431f523e8c3c5903f1f2648f48d8927d022604445ab8a35085612bc4adcc4b12b620f45984b5790723ea4279903f10763eb430785d1097a12bc62f48af864213cc4578a7b107220ec7d48fad029e031c24784af1a9a20d45ba48af864213cc66e87eb1072512c4d284a7095e2d5c18a88af18012d5e190939d16ad2396279813d194a14046c58af5068e1da437086e711ca20e441d8fa91f5a40fc4188ce9849e183a652cce919491f061988ca70f8220d45a08ceb83de49cc13a889e99d304f427988e510723ea481f8cdd184b12bc612493f817224fa66ecfa324fa1ad48d8860d1f524f44087923d018e0a3c198822d034e066c9fc91f905aa0bbc2938d7b016628640a348e589e62694472437786ee433265cc2c91ded26be18392b8932b0cd412a833503de26bc7598f9d016a05fe0bf8994995f1da46c54cab8fb209ba654c4a7095e3002641d28117a9305e2578c1698df13cc94089a5186b12bc6874a7b934a29ea60dc9a513e12e96192818f28b12e8e0f1832b07be18548d448279016209a5cfc4af094e2d7a243c50508a713bc2788aae85cb20647d4813707be108c1bb8487091a114c08787d505ca05325cbc5f125752e062bc92fe951f12b45474b55895a129c5cb4b4b895a32e20dac1b5090d2a2e27789a494f30c141838b4a94ab12b465546db885a3782062c31501890e1e36d8d9c83570e1c0d54a518e4635da00ac54f0029269626d89a493cf009c4f348339ba606b2142c769106509d61428274936f1d9c4db4219861e086247ac4ef11e9291e1828f9a94570c8453c493f862e3f9a346d2670d1913163b384c492331dac48c44c98ed21322488c1ef224908360e4820c8d570cc4355452f866214ba3a5c3211455005e27880168a430c7c1908a50886b0c7c191832114a90b7606f818a827b10d409e82dd095a32a216ec43505ba04f42178caa886b0b7421a813d0856129c657413d827a31a4290813d18360b74213843309de372c3a58321122216bc5238ba317020c1c49f8ba4948f306c16e84331222109c1a784a717023372488cb9f132e33aa3a5c2dd183604f42908dcb09de10cc5238a9b153e1d2c18389108e9704f416e842717022a82290c13d18d204f416e84270a4230d42198745894e335a290c2dd027a1d2c6358521199e0d3c54545218ed214848208625285e1da41a587448e9704f42578a9c827b31bc60d82dd08561d2c213899b16aa16bc5c0813c98ff0c1c19084f3084e24fa09ec4f309b631d418384a719fa2e9c93f813d0979250e4a1871c98eb129c67d4b818b5e140436b876b0eba1c5c38f9041123218846ea82cf1b62022c1c28fd5220636da5aac439085631c24cdc42b14891d2e63782dd087210ac60d8427170230d43a58b55060a266a3a5c4e913360c0c5fa9367296e0d4c021899d0e9647a24cdc4a713352e0621c842b0dae1d9c5c08c71894e33da637c2dd085627c2635c4af1f1d1d1618987470236130c3a285ed02ba1bec9714c69894e332261ac5af02be010c8f447478626046c3a34c1b85ba375c2158ba1894e31aa491c92323b92e6e5cd8c6f085631f25cdc433087231a25cac4db09b2335a5c0c5af0e2e1a846ca483d8ac21c94408813707be032c30b87810ce21b2c1ac887322be177442344a58bae12f216ec4a505ba20f45cd8b8095ff0c0c9e04a8b895e2e824f7c4af094e2eca3cac0b90c3e17d43ca483d85ba2e2a252c2dd06b7129c5c642dd85ba0d6c26c84db13d627bc1a78cc886b70d6c41e835b05ba2e0460c435b85ba12941ad82dd23c6141441c8fa3227e375a41ec4f1107929ee2578d12894b136c53d8c75069e31a21adc2dd094a478c28288391f5240f4641435986b60d643c147958f2a247a252c2dd23c6141441c8fa3151644fc53e42dd894a51ac16e8aff170313cc41e4a3585c2310a252caff146a12942578ba1199a2e0408a8b9b0efd129651a8aff05ba12943b488c520822e4c61788d316512e4e279897e894b28d457f82dd094a33345c98c3519ae045426c877e972713cc212897f185d129616e8aff146a33a421284a4946b0b7457f84f314692e462578bf695ff2bfc2538a969717129c5254b7f950e14125bbc4a715712cde18f9462964f40cc1a18aac9403175c900452186961da42808a010a42513a57fc2dd146a2a1e2778a45894e2a8a51ac4db107b40cc28242dd907a520c16e8b8b148a13cc28288391f5240fc5bf9041150e1dac51a4a8789e62e545c8877729ea258c16b8b77029a043c4f9468389e6520c28288391f521a0c41d8fad207e20c66138835164d1a0e81f8c1a85bb20f4a4185011bce141441c883b1f523eb457f90410d061bac19982dd065640f4517814d190231a4063810f106a2ce4543876b0cae31fc4188bd72062285482f8a89817203ba543cc8118fa1ddc4b189f317ad0b76a418de714f629f454482dd150a1dac5434aff907a520c6f3850510723ea46f4903f18910b7639183df0a0a20ec7d688110bae469c8af873305ba1e042328a7e907b20f45c58a4509e6136c28288391f5240fc5bf8ccd146b) (ReplayFast.packedGroup 6 0x35a44f0883d21d909de09e80b9056627d4002868d04ee0b5c00289f50cee04f40f78a150e8a2a846768cd1022a10cc4f5877e8e8b00144fa8677027a07bc18a82170ba231a48b18744943f184498e4a15862a085c2e88c39143a458c61749b598624f3c54b471b94d628748c08c2e84ef1a340f780b9062a085c2e88773136a07bc05c8315042e18042e2887900660cc436f82ff1f9609dc150871a8d1b07bc05c8315042e1744341868d136b19dc90084a719b5266e82083470eed258e182830316290ace4fa8005056612bc54e8b93186d19de18e832114d5149619092b8856727d4002813d05660b5c4da899b095e0c1454e8f8f1f2a0c8466c9036856727d400289b5056629e4635800513ea1ddc8208963199d0ace3bb813d066200140f78315017221e44578601042e00cc98885c5047219dc7e593ff05660a849b58525143d26d6002813d0d060d1c667899b095e27d41918005027a2a7466e894492c713c44b184af136a2a724fac005174126c61a18cc8933712bc5a4499586420c1495c4985946e40fc594496982ce080a4b1c50509ba33ba4afd033068514ae327852a82f305e40ef495b811603ba49ec6470c1a37023e0c4e91ad20cd42809025048a1f0437382f903ee0b4c08d938e8f830c6419a8501204a091412191f90dc21b9c17c81f7033a1f0400f492d89d20c6419a85010e561bac6e08e4d0c5607d411989fd142a0484472c0b3031520f631586009063116491144878c4e4eba21cc33120c50ba633286670a861822002c4db027a001441e82e91062121c21c850109b6278457a8d8b0dc21b9c3b48ce911ca10ac5368aad28ca28e2472c505095e13bc555448789b6121a300c31501723f0430088af862a07bc05c8d9890f307bc44f483d800a136c09e8831107a10e664184ef155210e45bf483d89b60d1c243c99b090d20c681982e890471aac9c747e782be1db4313859b03521cce12180e50ccd1a0e198831503de02e47e08d9912f2093c0c3931288af501448f42e9800a312203ac0d701b2006a002c4f300ea0ba4421878b06821ccc03a800509e620e47d4903f143a10e47d1813d08ae1a0c6b487e688af1ccc03a800509e620e47d4903f143a04f418a81ef01723f046cc845709e620e47d4903f143a3e8c30085c521da1f9e614918118391cce81987328f83149c08d8ddc8e67001427988391f5240fc61245d5821e082222bc13d03de227c05c891f062a00cc26d8c1d204e30a419a899511f1001603a84f3000a0ba64d284a7250233da002d033000907b60cd90952249001603a84f305d204f40f682d700ea51bc66686df08e62e6c00283f1894e323a1e3c2cb0336022c9f4400590761f2441c8fa31f521be414a84f309b608749e8923d236249f408781130222238465c8005204e2614644883d167d001659c8c7d12d22f5c56e85db016e027c00242e589d2476c205874685af0c643948331017208e447c891e851f066c905425181ae03644d841ed80ea13cc09e825103da0ba441c883b1f5a1b7c27984db1736375c1478ca70a0243b430682e4851f13cc26d898905ae0a3c5a08311059239348e88d5b21d90b5e198831503de02e44bc8fc11b32174456b8739018e0b5c51741ed80ea13cc09e81ed05d326949408c7c83db20e441d90011f5a07b2147c989167e258c589425180ea04f43bb904118de20e441d8fad0f8204f480081ed89e6136c5cd81ed204e32844c48b3e83db31f4640835d167101d627984db027a22bc1e3832100ea4d0c0af91970eda189c2cd85d11192199c213850528e620e441d8843018e3ea4408878b048640fca2581a917962f245e6835722bd01d603a84f303da129c4d28321187626bc67d41ed93c213cc26d883910763ea47d6903f03da318c41a84bd125a2cd20f6c8391f523e4c08881130642210c3c5944b09e6053c81f883b1f5a20447d186f90c7604dc26d821d08e61c948d8927d0ac20a3c1ef842b0196185c3ea86710d9621cc43c845704a207b44af8bd3107a0d6418883f1166507b67d68307106a07b4174428f89b630ec2ea8c4280eb278427984db0dbe1ccc4d284a70a0a33f43f38075110233ec41a8b4e80eb3ea47d18017051e01d40d4900519f616bc63f47e786620c540f7848f26a2227c06b803310451cce19084f31072210c7d4878b1f26053ca25810f018e32e4247907924190f1e1e3815f0eda189c4648c64878f13cc1e389a51bad1a464408834878f278437c84f308e620e441d8fa91f463eb481f83c7185220c449e8c27236249f430785610ba21ccc33686cb105e307c3488c1d0c2e1f9a1e3c83b1f5a20e44f088e5078e0b241168ca7106a2d02472c83b1f5a278426d88e5194e2f8c41a830b168224b439c48e58df211cc41c8fa3236249f42b08fa927a2044439284f3207e04dc26d8dd707be1f5433886cb10e6129c22b48af827a23944578caf127e13cc4fa8c1b09e620e441d8fa9207e2cc47d48f930222044c2798321029e40fc7d18473236249f425784f309b63104215895a93eb13cc60d8331127e0c64274832109e620e44218fa919ba1e2c7c9814f021e031c4fa82530d9a238c12182c50c4e1b96372815d0a55238e39483190662094c17f81f50d9a13a40d481a70a56046c0c585270bda238a4fac321095e27d2457c8e5064213cc09e88af068e)) (q (ReplayFast.packedGroup 6 0x246c683483b9a6e20ec698493d864229dc5388bbf16222eac2ed842d273a2bb43f88bb910c624f253bca351a7d29c6190944b0fd63ea481e937494d730541a78bf294bf0c0c50bca17140129669968a00936f0bcc4d5c2f904ae2b5a4b0c5af1e05248e99e918690531da492f80230ade4f0a011c34b24be472c26080228dd3258419e409f813e1e0a360c769124513b61a587690d8204ac37484ec903f291c665481ba72a332a3e9c775136d19be8c08c7a87eb2e3c0f5c94118f507a67cd8aa683272b0c5df834f1a0d064617c882882a3185421683df0bae138c391813709fa0cac57b91311036207c16d81e903d620447d687810f661f4c1fa915f27220544114802f0a7a19bc079819103261e0a109c767135505fe18b81ef04263f0419a872b04aa05fa52ac8bb2391270e58e8b7d13862fca324caa71462162c324499381a2264a51bc333203240c45c08764936f476c88b91dc93570cd44d584c1237e1d8431589b6946b34244a08bc0942b2d4c4a08b108f0b12eca76450f8f0a143a500d20d067a0c7c527415982b2056c3f2455389c6154a4fac4f5239d274630983df085a27424f5c62924be1b5496549e98ed6467a4edc1271d8d2746068913c938710b427e8ba2938300240fd49b58662066c1658163280526962d185f10cd126263d98a50907320e41c549859b52221618f824d110a376216ec76905b923c67da826e90630bcc418486d9ede0ecc721483b89fe246a41cc9db0fbf15dc7fe82428f2b001c06d471b9eae39ac1f68f608dc7368c17c8dcc8bdb0c5446d4095a3b617b446284e906960c6439583330d82270404a46c38b46007a360c76906961d1c26dc51109b51a86199876525260b12276c6e3054a05746ef44db8c4a1fe2042c76b01091346219914c894b226c10a42a7854e001424e84a4898b1b04361886c894b129c669442b8d66252c5c089f282c3149c0a340958ff21894a28815d12f202540b081fa85cf15bc399408584a60ccc36c82c924be021216ec34b0c52472c4e884c10bda35c433042b383c60934184816712c6516c3ef42a7800a0b9c15989850e360b74276800505ce0acc4c2871b093a0b7426d8795107220ec7d48fad094a13144c4876723ba1a6c35083eb0d660a9c9ce842a898b2da42948abe894b1294268442b947a49bc59642dd88561fac3f687f31f523eb440a8a8b093a2a9416e926f09921314478442b893a10ac4c484c50c522da498483052692314a4c4c973289625649d08b1b1bb22dea4accb691bb22ef2215c987134e26944ac862908564c244c48b2c934b0c1c4b9833c92a73e4453b471b930a0acc1738005138613b438d84e9274226ac24e84ed0f2a25cc41c944b1f522dec5f8903d14bd13b63f587f31f5220543ca84ed297a320a38dc49d01720c5426d89870e3620e441d8fa91f5a26944f486011f8218ac2e884bd12a61cac19986d9091e03644da49e9977612945de49a5930e1c6c41c8fa9043a269480b903d157d270e4c282b305ce00143b588c509b60d043f687f31f5a2054545849d1a0a12f425685d1133232c24a9c953157d0aee16382ba93830d2c3b489d10bda3f824c2c49d130926d681284c103de0c5405c887901ae051c022900700352616159800506821fcc40a89849363189400f49a59a0a2ea4680831f140126463b5862913224c2498a40bf8012001c05f818a930b2a2c4b64963864a27a246ac72b066a09540f7830f11aa456406b809b242a270a478c4db170e30f4538842b1b1d1e564c3871a8e8b07cc152468d860a0c0c59242e7800a0b9c24e89c0840b02e416381731f7608140f88527010206848bd42e7893a1a3417382b3000a1e543a282b306460014253939d16b11e563ca87ed1f5a129c5ac883529364d0c4524795894e378c5ac468d8d1a0b9c1598005093a1e5481984f10e351e56933879484731ca411c474589e21fcc40a871ba50226ea346c2b3000a1274278868d0fe620544d286768d1b0c8c19e8307293519de2538cf288af23f458b42e78566001424e82e7094e2fea173d3f509e21fcc40a89a5094e127467942038606059c9eb82e704cd02de79c93ef021902761848167016e080c04e82e708ad134641a8b6685bb2d4441a8d048567001428f427790960b0213ac08301dd04f612180d905b9021638f82bf057a16c42cd92fe800b0acc4fa8005027a09dc0428d6913c229e413a867728d61a3213ac9e11ad2060413a8321153e2a5c0e78a5884eb51ac53c868c810b09dc09e82b313ea0014268808504ea2d34182874484eb00144fa827704ea0c142538b4484eb13c400289f5027a09dc26882b3010a09d419e87eb1f523e8c4c2871b279e2a545238a9a810b09d40c0808512c61a3426c8b95168a291c664468d867a1fcc25388151362335a268c005027a0acc268815f0eda189c4648a5489a3134400289f504ee29e4346874584ea2a8461c84f325711a36002827713ea29e425389b489a304f400289f504ea0acc3f381810d1909d619183211541060636f833106220b24297825326ce32e426886cd003e047c28c93970302006c14581f504e91a36159800504ee27d453c808509e21a349fa93c10fd61fcc3068fa9102a129c3a2923d28d623c46644745953e521c24985050ba212b421386630b5e2a32346c4a717d509de09e82b304ee) (q (ReplayFast.packedGroup 6 0x4dd468440cd8cb23704280831907a202ec578833309d20704394815705fe04d4066814997824e54684413596fa4e545f940cd849614a43f787a70fda1f643f58fa90dd60c840808305019a1d4c133810f0546059c0a4813509621bf44f38e6882af4b3c2e684d503f6002422d40cd9b820ccc39494510a521fb43ec8101019a2ebc086868f0012092c87440cd8a521fc443187ed0fb21fac3e68fa91b8218343758501064204dc18281e320e61a8411380cd0192092c0ab875304ce507c33f816909761c9c6c1814d0ba20444a15850e8cb30c8429487eb1f5249ac45243d1860a070454c832110362e741e885290fd64bdc7d48cdf0dd624b46658bed008213f40a7814d018e043c0f6878d15dd18b6316862b1aa2046c2fc83f71a410aee18c84e90dc21b9c45a8d211446076e2fc8d5083830aec56182bb16d60c140ed86591a8607049e78c548383076c15d8659025b350c18c84e916d604b435194b704a60b243e985d105162efc0b281e31bb21f2c9eb412d9a8613fc1908b6b060a303c576944b27821d2c69887eb0fda1fc4306810f0dbe3ea43e487d90f8a48f4063867927d609245839437031a0704096820311e723cc1374679860a29c45df465987ce1d9c8ed8d1f0816196424b8d3085770aec33c8b71128e2cbc51f8115274a4c724a3c2bb0cf22dc40ed8a3f09d213fc4688b110fa62c7418193a527811f4e12986a30592231c9c7467983b60f9c3b3919116b61bc424b8b64857719e415d93450bb60c149ce87eb1f5224f48c787d2927b4d14437cac918b6173c95c47d38fa6098a41dc70b29ad1f4e8dc8c3e8f831fac25d94808ea73edca2542bb857619e4a3083190bb6076c9ce87ed0f921f0412986a305920604145816527ae078c3a947c18cf2098c33c9461273a1fb43ec87c90fd63ea40ed82bb0dbe176c18285cf029a043c3e088e10fa6027460a918f17e51f4e585918f15f11f065388753978a463c5d542bb8cf2518418c85db060a076c394939d0fd61fb47d487c90576094c35182c927260a2c198816527ae078c5e28a4f11ba2ee215dc67928c24e743f687d90f921fac7d18fa9060a098c93582bb1a6e301c91e80c70ea519e618281db0cf2076c3b383e723224b3437887410f0b2af424b8ab28e8348d436dd26b0fa519e63b383e704bd0f463b3825fa3221aca0edc1db04be2b0a0edc74103b60f42325d18f154d076e12f8ac50bb60c140ed92cd06761fc4431937d15261fb44088aa7085a1b6c32389470c96293c3068a310b06022c3c2883b0f822acc06b80d909be19e40c5483b89422af23c2c2d10082077a3a0c25f147d1cfe527843914c10f4612f8263954e291c56441db84be2b0c12f8a3f04be2b141a087f110c6176c9be8aa7152610b436d864b128e293c2c18a310336022c0ed81dd058e010212fc26304be0f4469f8d4322d631521e8c26304be4ecc190939d0fd6173c7d4903f187e291c62d425f84c60c8412f8b6b18aa0c144aa8d0684bf098c12f83d10c0b162c5b643d187a20c8418286050e7e34244aa8c568e7f4dd418292f706424e743f58fa90fa61fc443185db09fa10b413d8647018e18343e0460586422fcc4aa8bce87a30c8450a8a35060a0a3c95c82df89fa4dd2147cb89142e30fa131c25f07ce098c3ba82df16d6341c6a18c0f121a0c4c1298bbf06620a3a16fc26305be2d4c5b8863727b10b7e1f3826305be173c3ba8321273a1fac7d4814f018e0cc48ed91dd0a96105430242df86422854182939d14e21fac5e2886f17550aee41d8bb8851f1b34172426384be0c841f3826316d6341c6078305067a4bdc3f58d311f5224b481e8bbe84c70ccc12f832107ce098c14782bb125a2c7215dcdc10c1a0f9c2ed939d0fe2218c323842d125a2fca147c28f16a62d9497b82df15e62d6a147c321060a176c9ce87eb0fe23ea4431926b180e34cc67f84fd085a1d2c4a3810f160a066c15d426386420f9c50a8a3513860c142ed939d25ee1fc4431937d04c6370430686450c8e160c213842d196637041898e4d00861734319857707a1098e5dc8a1719fd097e1908303051e097c19e87eb1f52173c81f8c3f18b63e6c62a425f851e0c0c190833d0fd63ea43c2826304be287497c8d0684c73fcc81f8b2e84bf2bb41908303067a1fac7d487d3066a1fb409b85db04c20b4478c942f1b5246b439f874104c601040f08edb04be07fc04b8e608fa7314497c8cfe8f0b0c84181833d0fd63ea414787850fa62e2497c8baa8fa70c84181833d0fd63ea409b8a170fa630fa3c2cb11165e40fc08a87848fa740fc25d8884851f0f9c130828f0fa51d4e69b8d3116ca13fc3a993d12362176c35a810f0c1a02749f58b04851f24f41818321067a1fc44318a791b821bac3068a8d051e2db468485db15152a361908303067a1fac7d4826116d6341c02084fd0e96053c08780c703da0b54a678b0683db0cc40f6428f927a29e46e0860d051d2a2e216864694f742fc162428f84c201041908303067a1fc4431893d051e176c2c5c4ab16b50a3e9be86470c8a10b42c1858b19660a3c57c4041863213a48cd804094f30c84181833d0fe2218c3f687d90f921fac7d48aed19fe34c45b284fd085a176c0a78647013a031c30691df160924f61818321127a0cf43f58fa314e22efc5d593d9178929c62e78a171a1a) (ReplayFast.packedGroup 6 0xc2416e8095044230848b58a828443025450087eb0bb629cc1108a4e85bb2b242878bc481e33ea481e8bf2812b03c406680950fce0702078c0cd012a0b740788b710b161f9c1918b1d06060b543748a3e81e30c14066809505ba162c3f3804105aa518434780f1299e1ba460a40f18dd22c2a04ac0f1167a2e3c0668095193e2a0c1548c7a81e318b42c580cd099251849a0867f02be1b7448e8043008203c458e8b11147e2d4c181923681e3518434680f116fa29841548bf281e30c142cd863b0e42059c19c8edd1dd63b8c3f680f119551c8656a8a3105522be2350cb7d299e2b52346c68d16162dc460a8d250672059c08388f08d1f28c4a678a608cf329ac5be458b819a162c347867903811a3e0cd876d059616c48e987208cf3162c06687e7033619e43478b1d147e0c0c21d468f860a066c347843b15891a3e182843b09a919e606682dd0fce19be6a384ab1a49196627f892e8b170334020858b059616c494c815e8b17162c3168b8f150618de1a78c7a8c5b162c3168a4f147e2434553462d8b16176e2ed8baf09562f022edc5db16da0aa468445db869e4dd22c5c0cd012a2b240668095178a2dc4287cc9f0457234c68640958ed2025208ec32d0455033608e80cd193111ae225841087eb2eac0c78af885cb26d400f411d823a033459e41ed8c264fca08ec11d019a2a0c64f81ed07e90aee15d8c9e840f327c8b58c9a83db07b4066811d1506094c18980cd193e13a410383310d9a11ac64881810eea4774172874715e21bb40d48283203111ae8aa87d31935081e06682068817045c98e41ed819a047464f8a8303da0fd661082bb87ea46e20f6c0cd023a327c54181ed0815081e15d8b8e83db03345ed8c9f03da1b7c63d9395171e184418c830923024c74449810f0f921f644708ae1013a081c2ed810115e231b20f6c31909d203345ed8c9f0eea476c2e88c7b272a46043088fa7171e224c98e80c70f921f64087809d15c2066c0f6846b0485102e5418c9111ba0fd63d888970cdd047608e80cd2742070215dd39518f504760668b3d019a2a0c08e8c7b272a2e3c4d481c18382326a12fc4a1192104760668b3d019a2a0c12f8c21022a31b45ed87310576047464d8fe31ad246448ed91dd024e5324205907f1da1047661085db023a3244280833518f610b427e903f124a1ebc35a88631fc90aee066812c84bf033439881c119363f8c12f41c18956321a096c3f518d903360668ac3019a04b462a82bb16d627ec6a1412d819a2b0c06682bb1a86143c0e08ce109ca04b43e98d1f095634fa096c0cd0576350c1918c0f2896033415d8d430a1e162c0968d3e8b171fac7d488dd1a621be466e42bb819a2dac18282bb18aa2b0c683852989fa149215dc0cd15860c8406681c119c2143c4d48b6b060a0ce43f58fa924d634c415d86eb151a303a287c0cd158603345b58bbf063e251406692ed177d0f46225895a85bf127c2508cc2844f0b24113426f82ce28c2131c313296e2e0a113c6a304a6058c411420ba57e1f448394169a93a05320a4c4f91299032606580c9175504d6a2f8bce819b033451f813516e22d4c31b9180826b033418c81c1168e28fc05d813516ca14040a4858b16da4e8436b815b917a371a0a4c0cd063207045a38a3f0e522bc4080813516ca3fcc5a9832106663704375814916220aec58e83030e96043c10581fa8293034413d4135864249ac7d487eb09422db49d0944b163903360e080cd026a098ca30939d0fd63ea418281490b9e40fc62d8f9b187d052618c9461273a1fb43ec87c90fd63ea4578810101760c140a485cf029e0534063810f0226044416f82272792056c3ba81810dbe05a4470820715f2291c5854207813a059c479415b8202476c8ee85d10cfe056c0b4825303160a0c8c54169860a30547cd8bf282b71f64182875304de081c0ad816901221de43cc80a285bf173c182939512363432113c305178a3e6c5d54149a8c24e743f58fa924d60c1469b8f9b19fd04d606681c1103e339a066c30506320334966822715e2040409a8a7306721fb43ec850f0ece4e848ee877b14c104d618c822715e2040406692cd060a05244d487672742477409a867f0ea609345c49395187d05261138305019a0f4496683390fd63ea40a482df05770cd428082bb0c5a1d9216fc0cd044e0c6418283d109d22bc496683390fd63ea40a482d100820b7c4008d21116a116428089c91fea122a16fc0bb0bf24ee20a4c149060a0a3c16f903e87a34b343a04227819a4b3418281c1153230cc19c87eb1f5240fc27e8cca819b0f440668227199a143e56284d589562aca113c31915e20404199830508b626a43b393a10db24cd452791db0d661d2453089c90cfe1a6c18f8975044d116e55e84a11589033618c83d115e204041998305064203344d4876727421b64666933523b61acc09a89c90cfe1a6c4b78227a0de1d4c12582c4819b0c8418c83d101762bc418287290cb214a43f58fa9019a089c129845a844f1bac6e0833303f6043c0a6822709fa342222dc6eb1b821404190810104b6096410583eb17e617e427e89c9202a0534207931b021e0a8e22590f70921089e0fd810f05be0532105c24b04b61d4c1f5867f0bf2360a0fdc2ff04660b12066c31907a2196429487eb1f520c8457880cd0416043c0a684fd02af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17d405c891f118a187c5308215020251840c841938196064c5c78023118a027a0c9c0cb03261d3419080230bea02e448f861f042a040433f8165025619e20c9c0cb0642008c2fa80b9123e231430f8215020230540c8c67f02ca04ae18188f10679032e0958a830256032c0b5cac314c20c0c0f4412b819604ac6368b8f19320cbc4e88c7a825713fc0c981ed11a24f041818b7c8197032c0958ac9199a1e12095c0cb0256327c66683508257064436c87670256008c05c816b123d06465e28d431a1a2504673416b82020c5c3b383330db2333499a89a313921acc02b867f20de15e4a5e82c50f56092c3ec942d288d032e0658a830196055e01180b9123e2b0c54c8a61149e2a9c08083030c2a0c7c216944b0fda1fc43ec88630c8e17446b982150cfe22aa065c0cb025b04b464c40cb8196053e53b8ce28197032c078cccb17da297c5ce40cb819612ac5d740cb8196303c066c94117e5032e18184ab142e33d202bccff02922ee4698893319bd008e066802300ae13942f994b70c0a0334011805709ca17cca5b81c1029e0c14066802300ae13942f994b701960a5c078936904561352078c14f01e2032e0658157029e008c02b84e5019a17cca5b8313270e11340b58ac515e202ec684828308220aa41f18bc1022206420b5c157060a053c26a8323019a015c19e87eb1f46113427f874b24fa043c35a88b082af0c140a7802300ae139406685f3062611346af8af101764794460810908224efc9e083e307c2183400d8d51010615ec0d5414f819a008c189805709ca17cca5b8957193e053c1108156829f033402b80230626255c64f8305264e05ac0a7422b804603341898057270e1a7c35385f3089a061c51186631aa215cc21d419186264e1c34f86a70be6061c6dd8a231aa104f67d481911b1248f40d080c7015e427c00d4057804603349a1805716b6015c2558b6c80af033402b9343004504d625092fc80af015c09a8c2119362a0c09e815da2d6327a09ec023019a1b0412f413580ae032e5418023190e13a4066825306261ca424b8c9101962e3c19888e308721b340fa8111058a1bb437241118242047c47240cb819a008c276809f8c6e327a02bc13d0442055c9668305067a0a5c3f587ed1f4604d47d188111f521c94182813722d648f49e8927d2362164c619805702221ae435b8c47187e137c1ef841d0196027a0abc30500460334115815723ba476c353869f02ba061c337925f140e0b9a0abc0cd259a055a115cbc1178a1b045dc8495175d088611080f1843a243418280f1279e2a9a110c023019a08848ee86a70d3e05ac14292cd1bb21fac7d486db0f0908869668305019a055e3b4886e827b055c011822123ba1a9c34f813d019a008c2769461060a2b245e288e3030e090c19c85cf018e4bd2110c157060a053c09ec0cd004613b4a3083050626098439482210e7e2a9c52781f509f6238c9e0860d02790886182833d0fda20443f58fa31f521c9401180cd026e13fc3a5923d236249f42c9811302220884471843a844315845e08b9d175e2eac06486b709be0f7c20e809f8c2e0d648af83f30bba027a0a7c4e9019a008c276946104a60c4c5648bc525ee0cc447186cd067a34dc3f58fa90b9e05340a7810f018e0b1412186ed0a5505ae1158ac882af033401184ed28c24e740b587eb1f4644fc0ab416b843a033401184ed060a2964564415f89ca1db42f987430d364c9c175874906960a249b7801e826b29cc35e8922812b035c8fc4041881203ba011c095019a008c0af93410cfe010459e8b1d165e2d6c181824d020e09ac3eb8fa9092e2d9448c8a3f23722dc2020c0cd026a008c0af876d0c4e23240208bfd09522f9a020c0cd026a008c0af859b0eda189c33388c926820c6448e84e9232e0d8c020809501da039424387df059e23fca678aea826b0334011815f012a05ac5ed8bcf16fa29846ec81150fd63ea409a93d1123230520b5c023019a057c2cd91970bc24d04020831909d20254394816b066e0acc0a380e71252057c2cd91970ba21db411094f3059d0ace88889b905fe2704086422184420acc347422183be0b740ec416ba68219fc0af859b232e17842a5876d0512246431292e70ebe0c6c464866715ce04044e4838d0b02063428f830902d609348dd88ca82d71d04539402380461812078cb891a9e30fa011c09505a2010418c80cd044203c4347802302d64f32264cc1122d630520b5c31905a205ac011c7690c52008c92f856f0afa1cca078c221012a0b4402080f10d1e04dc26494cf15c10ace09b84c918422e3c570811505651326a6786a1130a2b6a078c09517b62df453092c5060a0cec07887ea8843049c7684221812a0c6406682210a1e108460a8bdb179e27ec5304421819a025418c804105a20884287816b8612162c26483090b1605ac5398a83063a4d2435e87eb1f464cfa0b5c309138e508427f8c21129e4f043a5833d0876044c08887eb187e3ea47d186170c3648f493e80cb0842107435b816b1dc23bbc2278ffc8b1724f464f450f85a21da4011882901c2121a264cc9b052f2b149e78c5684430254168822117b62f3c5be8a61060a078c6ec87eb1b520a5c0688bf285bb1e84076866684430334020809505a208848ee91f1271616cc9a54221819a1da41108d470bb62b12110c0cd0ed2) (ReplayFast.packedGroup 6 0x19fc4a48af1110204246c48017027a3bea16bc2a7171613cc109808506b6129c142c321170a26bc5da426f854e27bc13782d70576129c1428b8c85af28442538b8d17622edc5878a47174d04f6197813c84df0a9c18889ef140a2bc45c584f304da129c5c68bb504de0c841838dc925722e1215dc4dd09b22ed205fc0bd0bfe02fa159c449101d0a7616486d9146d0a5e63c84d119250a3e2699388851302f42fb9317120509be1378ba6850b2ec45db88fd174d09be5d88bb511ea2c3a136c49d04d7129c5d6426784fa4c040b142638bee1134a74914b0cd207cc2b6863884bf20541a18cfa847333dc8b28b4e845f13bc2198900840f2cdc103422b89ba459458b4221860a246a109c76d09ca0d4a103c31f040d083e2538b5c840f37643f587f312d648047d188150a721374278913f296a1414253866d095a1a6446f886a83db129c5f741eb889a17dc9bc41e9889a02f42fb8d6b120503ee0cd833105961b64a469455239a471ca0983eb01ae036407d85ab1afa006a0c2c1fd1e8e06149e341c1853a449a0b5c32b01a244fc30e8895112e1f3c3d8822f02d606ae1959152834b1dac3148666833f22441204193889a1ab20c8c6170c36211a0bbcee1030a274a0b8d05d0a223f3a0b5c18d22d905960b283b110d905961d583b7077238d20aec06b2026492a0abce43074a38ea0a7c04706e104b6968910a823728fc1378a60801300243ca40f18112020c00d40b78a96475c304405d91763d92021c2df24a634ca011c023062e010c05e85ff1f8213949308fbf018601743ba82630c6a05d4388870301e22724572929d1aca006400580f505ea036c05b83d1108a3f5c10492e71d9d03c6011804309ca133202ec023008649843b3805c8187359427284cd120605cc2ff844d1d620c5c8a581f1017a3f047df89c9211e036c1e8405d8046010c05e85ff00ba02fe99c8d6480bb008c0218d650046010c9308769062e17fc27280bd1f7e030c498821505ea05dc05e8fc123e21abc58086730eca132c8ba841308960dca02bc05d1d1604c47064045816a4aba021c023008a02fc02181ef017213a48ee8fbb1451010e01180bf00ae011418b80b909d2247c49f804310f23f04977820f04fe17442f6877502362a0c54c8ac915662b0c39283411b4e3c44730883b0fe20fb40788f1f10c61d3c323411b804624fc02280b9123e4bbc2f6887904fe0c5c7e0811b025a308208dc91f25de17b42e880430236247c97785ed029d046e09b8c33188e316c39284ff01e2398205fc045017e046c35191dc823702fc3b38023008a499c35180571ae617440ab8023008a1d9c933811b025a053e2e7897e825b0aec64c411b98422e2462a88d118b5032e17a81f3001902fe06580bf00ae03361698f20819702fc01180b9123e032c3ba861f0bea3582065c0bf0ed2032c5418a4f15322b1456183410fe2218c32440cb8ed2015c0e092cd06821fac7d480cb0ed2053427e9375029d02fe0228023017e1a8c16680b91b4102fe011804500ae03340b980b9123e02fc8ed91dd0212227c2f488a70236245404081a522f5033602b8023008a05cc05c891f017e042444f933913ae229c17a81f3122a17ec30f8081019a1e1428086fb07ee1d94a79899c819b011401180b9267205cc44f85f503c20334255814e8197045406540578046011411c804500ae1a8c8ee8023008a015c3518d730ba223a4933812d02af2a0c5618a990c962b22096c023008a094c164930f0d4635cc2f481630ba202e402192670df20a5413081fd025a1cc478f91ad1cc23c441a0866d0a7a00bc3f586971f52219c43594bd10e21e74050850b01224f6a078c4df235a3c441a083e908ca470202bc05701e20114130802303fa02e448f82050c3e010c141910d1eae39ac778802f02e21edc3ce80a901421c6c04880e51d0d03c6011804500ae1dd42fa80b9123e08146b0861e819b2ebc68f937b19e9015e02284ed00460c5c05c891f1b92116c0a784a100ad032e5c4819114e50116065804517b6008c49f82d71506326461080cd04260aea066c02305ae30841268a8303de227c0b280b9123e040464d8207066a4f9463d87d709fa09b437e8924808b008c065893f0196033401182130172247c0f7889f008a22bc0c482d7062e3f040788157181e298460a8115263a18445f94157804602e40f7889f02ca247c0808303049a099c3ec915c81e3084c96681ef179e29cc62d830308760cf4576819f0fd631444ce93f90a2e20c2066c023019607bc44f816505ae4b3405c891f02020334078861f0cfe04ac2648a6081e3008c05c891f062e0cd447c40cd862e2f3c181833d02561fb433f87d90c3e099c12588da8197032c0668c2101e2008c49a88c51936057454140f1819a2e3c6368c9903d62a0a066c0cb01e22fb45e780cd004624d446284c9035503365be8c0f019a2982078c0cb258a008c0ab80f1019605aa0c8cc551866250461f416b804602e448f810106064b14a2587ed0fb2064c465867f23ba1d9c0b58a710321064e1478a7283232f149e78b8882d705ac56440f181e2032c01192c502af17d405c891f1ae608540808190826b04d445240f182ae008c06580b9123e040418192c528961fac3f687dd0fb20a3c07888cb135a1bf453b40cb8196008c49a81931506032c0c981ab8046)) (q (ReplayFast.packedGroup 6 0x48049e087eb0a72170c7d184c5230d09e625381db04c2001453f946f1676147c6328279042608342d78449022a2574a4f8c8d191e4c743d5830d0c1a3eb449d873884f3147c6328c1f044f16bc164841321f5086626c83211a562d7c9c3830504f20a0c9e78c4b0662449c4a2420f81de036429341f581e20f4a0edc2a7052e042410791e50622076c2438261000a086416b8227143a0cc412982c90d9a146421c828b03ea006c0d3918b1296233c087884b0ee61ad40b194d51b5a41f40bd8b0c844f083c14b8219044e0b5c08491e50622076c2438261000a0c4c198825305921b3428c8439051607d400d81a72316252c467810f10961dcc35a816329aa36b483e817b15a62f945714313893a129c62242d785ae147a113c21903b6526a10cc20f03b6121c1308005030208641138a1d12ba3ea425387eb134e3222113c261000a121c0ed820f030208641138313094e2caa189c35d11ea22344768c1c844f1374193811512ba1dfc6b384331bad08662798219194231744ca8b728433089c10c84a71899089e27984d9293e2d844ca8c4c843304543bf843318e9083e5ea8487041e12fc1308005030208641ae88f5111a1e2c53e89a714d9083e5bb81db854e139424381db04c2001418986a31b06179c1138a05041e130a16bc32109e64ae4182849d1389083e27982d70642132450e92b9060a083a264cb93094e313c5958a4718750b5e16b84c9183e30a426c84cba04e3072264c115094e323c1b1931c898731245ea84c3148628ec26c88fd1471130e60c8a47148912fe253849d1561121e24382a689230364077448784c20014058831115e2149c06c80bb291209d62258274809702c4078844b01de0364025801a816307d406b80b088cb03644d54461a6e6023222dc4af1b89114e11889be87e70cd43ab86e107e5076e288851303b510e6129843900660a2a209c52f0d4a1a7428c889102a6061c823428da7aa0a321fbc4c322c10fce44892ca87d307bc06243dd9e86374471343b19c4e50fc7a14179810e05e21c1c243047e15b44484371a9464b821b1cc770c22323a01dc03b22250cde0f7830f24290b764c481aa852f0c445784005893a0012110c6650cce06d62cd8152800b001415340bf9fd206d2002c005027a088405f8297190a0b744cb867685bb084c6828213089a0d3c81e8d3d1f521dac3f589590bee02f411c8b970bc645d425f4297817e2292131c4dd09b2346a103cdb90ccd062e0f1919c817f001405f818b04c6084c37c82210c7604f410684a7051e265c5a7820719f90a3e67d834f1a5d098e00280bf044204f410680c3894e0a1a05fd46f0442001409e80bf01861dc41888263051d030e09e8005044251bc061828f973e234c4f8428798ee0d3c647423985ea0bac8a54221800a04f4a3c82211502084c55f90170fd63e8c18f84dd141217441838aa5130e44fc81b8ac1085e1dac81d8a9084430014a3c813d1892062c10682191bb21fac7d18c19227e291210cc4a7147508369b3876b0dae246437886211baa007c2d18716831702ec1888af1089a17dc8a58b97051208540f992ab0b5e0a1c238871c8223188400f85a30cd1030e280872b06222bc405d844d0bc617dc8a589031d622e5c10c86fb05ea0a1c41f89cb0c4a1d9205fc313270e1b0427285f3089a357c06180bb15e2423c8ba841104f2133c1f183e1051e062c6a88337070a1bb40888490800b00144dd82a7000a02fc09e820d0442109433b422185ba13cc18986a3140a360c64b85d1052d08361068abf09ba2a0480b87f3102a0d0c552420d950228445028a3d297e08845604005800a04f405f823905ae2f54106836286a313741a8436385ce265c638435189b234a2173c4a71a51083618893670d4628146c185f90bce007c23886351696112c1c186d10b3e12341ec820d0e390b5e2538c88847302fc09e82d7000a0b9c21283510472129c67e88a319f508e621284f3063e140411c80bd06c625fc61d820505390d8e18f842504720c3c21284f3026e0c7c27392d31b920d8c80b86a912d648043f6842708c217441ee8a2486c725fc62142398696129c11c8cfa86a310942798a11140a129c67e8221169d0b9e173835108a60d4c1b18433155a228c5574363921e24041838ace86a30b9c1a98351061e2bc46e48363086629121b1c353063e2a1c282903710860c1c3c5895286a30c7c1a887f3102a0d0c556916514710d4e26e84d915710d466ec901714810b9e18986a3142228146c185d108a6306418f891b22c60c1451c42d785ae001216fd4a30e390b5e09e80bf18920b7c31a82e705ad0c6e309889c85cf0c4c3518d830bf24d9c2f3801f08e23194368859f0e3a0b3441942df940a0b5ea4f89391bad05460688150817f04f4a3c82df05ae0a9c05f835105ce0c6a1a8cc9305bb32544758c7885af0c440028af105ae51bc16e8311186a0d3c81e8fa90fd627dc6e48a1d095e269c6a5434b89ba136467d42d78622001457880b905ad0b7e16f9478863712bc69c42e7884a25b216fd46f06560b7416f8fa9207a30d216fc7eb273a2e7a16ec42513e10b5e2ff93391ac50a16542843314f909be3108dd484db14044f4413d827a129c5bc413d93de09bc1538213062247945c584f305ae0d6c19084a704da2d545db8285176a1b7c2d782c90e3a) (ReplayFast.packedGroup 6 0x370482086eb1722193c2178d5d08222fa41b484cf07c62884245422b81ee035460b415f81aa044e2538bd881ef15bc00ec1db01aa08bc07b801d01aa0a9c0a584d101aa03dc00e82a70296044c190822b08661aa406a907929ce136460140f7854e007406a815f17ea13bc0898317163e0c1453192f70e961494604810f01ee28720afc01d054e26a406a815f03f712bc532415f803a0a9c18b89a9022603542578b2117ee0c1421994e709b23002089c0d517ba00740898be1054e2f5c47a8b1302970cd439584e70995044e0af801c819f044c067814a82bf035415389a902b5007606a813d02be00140fd8a63003a299c26e84bf202d007606a813d02be00140fd82a7063e12bc532801d1466176c52d830509de40dc26c8a5c83f7001406a81fb045f129c5ff41fb83f6057a115c22b17f107ee00280d5027a10940f6415f81aa04f40af82a7000a2f7452b81fb17c2137425641fb803a170a0afc0d5000a056e2578bde81ab056c253872305ae0a9c15180d50ed609842bd8221093a139c05d84c50dae09b412f8a6f1476292c6de888482b70a8c15380d502be088424e82d706060a8c2628c7504da13bc2ff40d581aa129c15384e704c21cac24e815b066a132c0fd835d147507ee06a84a705ae137415384e701760c0c15184f3241a1fcc40a850503f61b5c12f415b85ae035424e84a709ba0a9c27380bb06060a8c0ad86d704be2ad4551822f1495097e26e830309e60c84906874b09261fcc08785d1102a08244c5850481ab0b5c18182a3093a03541a1825f096e12d426c826306a60d441a590ed0a4a48343a584330c1a31343f5810f10320ddc211425f84be2c9c565425fa41a1fcc17384a704bd132e18a84cd03de401c473434389ca512c3f9881518ea129c6948ab909960d0a0adcab1175a33cc2128d1681ab098415380bb05461d9c18c80d50daa26a416b84c50a0233340ad44c592e6512c3f584a71f522ac45d6903d19e50d6e1998d7885af147c15382a304c20b5c4f0876b0de215ec306835a85af135416b84d5293e0a9c05d83150a420c2c2538a7f18ee322429e8433098a2e32290c5e109ab0a8c28f86d70a020a9c1308319199a22f42ee44c5911e538216bc4a705ad0a8e15384c509aa12bc15184a71a4d0a8ea378303095e131413082a71f2a14841518aed0a4a1d2c08784a71a3203dc62542a3956e0a8c5554521894e2adc67c842517650a8e26c895e83f733cc2198d1681ef3704375850106322bc44e480bb03f603dc12d90151a4217e4a6d931b054507ee19a872b0dd607ec6e044c5895e1314253946919161814190831d0a42266c53a4605854e02ec253830b09ba139c19e84930fe6174440a8f950a0a109c20884cf156e1404292874b021e122c3758c4a898b12bc56684af19460c0c2798aed0a4a483469d8c5f0fd6266c26245ff894e2ae42928c4c8bf701a407744e5864213922fac777208113462688a3285bb04dc16e45ef86664c24215894b205618842d892d7122517a62b982c08bcf019409245e38cfe46aa012c0e10049177605d8dc686b731246eb85dd0d620d6a2f0c4a7191917762538b3a8bb7298c2198a5a8b872f5c9ca8b128b4b0bb44cf420b8656082a088c153022219922c9c6210d85162e36a936e862f02f42ff83171f8115f657686bf156d15ee22685f726f207a22b7c4d5054d130e2618c22801b5124315800c8a7b31dc49c8c888a730c1c8b4417f8e560cd405a825502fe01d42fd89b710c1071e2a481c68a5f0cc48e2432589fa27b20c5c32503150a262268288856717bc1594135a8d204d20c9c1e9032514ae28a89b4866f52249a540b5816a0cda0a4c4f30291136e28d84da8a2f04f45be400584c20012287c31525a6440c10841a38d56068a276cfc11b7d02a619889d4814f13046cd40018152000405344e9871e1232272c31f14a5135618c895689a70c84182939d29ce13243f544d194c6296c47a8a6689970d441a5842505750b5e64682d71675116e22d8b5c84431dac226862924be1b3c11044c99f523e8c48344c59f522f1c81e8d108987132c61444bf8fe620541a18a5a885f0cac068842f145d12b609e893917ad121e31481a50ed60f4c2a189b288cb0ccc162417796762b7c0b3817688b710cc5a744399fba407c1eb4413861a36421f9c76b23950f4e314876b0cc90d7655a88f515450c4e2808af51b1618a495086630b4a0fca16bcc8911ea31da13cca2b067d099e9b386d721da4c141f541c7838e0e0a113c3631911086676384791e9d084e1988cea841f1cac19a82550425076e0ed820f0e560984002833504aa0a9c109c5ed061e07bc05e80b1066e085c6cc84650035083e15381db061e098400281ef2296076c1538261000a07bc05e8fbb090e28443b984e7018a28a46ba41db854e076c1308005093a129c2568279052e0864109822709e60c8416b83072572083c1888c45196a0cc412982c9082602ec22685af0d9a099c38e420f821206046158449016202ec078820e85af0c845b08d1b060a060495c8c4c844f084c25384af093a09840028353157222e41138313060e0b5a10cc297062209e425781db04c20014a3c9469173e13cc19083052572116c1a389f713e235b413d841d29661aa410c4313957627845584227951e29bc1138ab085af0c8c27889a7116e))) (q (q (ReplayFast.packedGroup 6 0x31b2339c00518cd19be0028c988c97001464d4649800a2c72323c00517d918de0028bfc8c5b0014603461f800a2f6a302c005182517fe0028c148bf3001459745f3800a2dba2f8c005147d17be0028b528bc700145a345e1800a2cf22eec00516b5176e0028b6c8bab001458245c3800a2b622bec00515a915ee0028ad08aeb0014518456f800a2b6a29ec00515c114860028b088a0b001458544f3800a2bf2278c00515dd110e002844289df001468544dd800a341a26cc00519e913560028c3e89a7001463d44d1800a2be2265c005173913160028bb8898700145df44bf800a2eaa25bc005171d12be0028bc0895b001468f44a7800a34fa24ec005154d124e0028bf288e30014684445b800a2b1a22bc005198911260028c9e88670014564442f800a350a212c00519cd108e0028d48882300146a343f1800a2f121bbc00516e10d760028cc686a700146594351800a330a1a5c00517cd0d0e0028b98865300145a14319800a303a18bc4ff064204549e7903f05b24eda173c2cd25150b5e039806507a90a9e15393ff05ae0c5415142d7854e0cc49ff82bb030e49d4135890904b6286a15dc5f128210a9e06f8910854707bca068fc0851f1b9c99b4287800a3272142c18711220912135c72d0e5e007a131c5492441097e1758e5a849310dc426422f800a4e045b8422b800a2e2461f88d3165d089e77f90d31e2507fe2b6852e83db00140f641fb800a30549f38d4883db2c745b7918516b5076e0028d0b226a2fca0bbc5cf253d057e0028b1d16de273c5ad405d800a182c02e415b800a2cf4a228bda8237001408d413d862a245404d821082274a5c00f40f7800a295204fc005171e027c54140c38d26412a04ec685230a4d6464440478da62592019c0050d7500c60028d0c805b1b7c991401d82a6007c2d18662802f1c54a674005805a005c0ed801d054e00142538c0514ba2fbc0188033204e2ffc3fa84d3163100c600b81db094e00741538bef180a32a4016891d0062291c5ff403389b213746014031854e001418b802d002e076c58c8b1f09b2115a016c01703b6044a00bc02d0062005c0198303054e011c27883232782129c3069479151e2ae422485af12764802016c09d0066129c01882a7123a005c0ed857d005a2ac204ec1db054e00c4016801d002e12745604031813a00cc9fa84a70fd63e8c00b8030813b005c0234031956a4f645514017800a0a9c01887f509e600cc18184a7064251b4063852515da076c05d844d01de027421d8017089a0c0c6228b5911ae064c3ac8afa813b007415380bb006213cc0198303094e149457684e703b6313c68e802d1a5e097c36f80f6806313cc0198303241a129c3f58fa30a4a00c409e8033060648343f58fa309e600c48c386b5278218342538005064251b4063874b021e2bb4124809d002f00cc2798303054e0c84a3680c7017648343f58fa3230e1ad43a5810f09ce005c1048ffd089603bc1e1840c813b345c9ec8cf2806300c427980330606483425387ed0fb21f24190946d018e1d2c087852515da007415384e7000a313c68e86df11c22c0c05d848f04be2d8c697809d123e174408085e31ae500c627980330606483425387eb1f4614940618031027b28749ec8c3a806300cc279830301864f04306800503b61d2c087832128da031c90684a7003a1dd43f58fa3230e1ad4153803101761c9409b8331091e4fac16a86ad1ec23bc40e08e6b03fe116a061c01d13ed00ce019813d0616056c25784a7054e13742788c8b0a3e319453f8c7702be1744061873882bf16bc22680bb09ce3574208866306ce0f8430684710baa4c7209ec5e100660a9c48e946e806700cc0ad813d14d22a1453f828514fa184426c8328827b00740af84a7022a04f20afc01d183e13642614033a8de00140ed82a709ce0cc401980bb094e3194644844b078e31dc2198176827b089c98e40f7803a12bc69640c3910203dc445403390f200cc2654031854e112ca44400580622e2c0618031000a08ac27884a7154629fc30e8afe818700c4023c01d183100c601880c3008d03de264947c8187127409e84a7095e0c2c27982a7175a2ecc05d84e7171a097c29286df1709011e0238031027a13cc00282a7093a030c26c82bb175a2e9c0168b8d0aea2ec2061c49d000a0a9c13584a7176a2e9c01690271761011e018801d094e2eda018c0f70062001424e834f054e02ec27381ed09e60074257830b094e33e467982870a4a097c36f8c3a806303dc1a78005054e00740af80c303f600b4253828e805b113405d85f31abe0c6448e891f270e272402391f1218e00c4016893683f7127400284c517e1057e1a780c302be00140f6415f869e13cc181891b18e1030e00e80c281ef001400e815b01ee129c602415b803a0fc207bc32b09e60074181946d01a2129c67e401d83b6007206ac76b0db217ba00ec01d01aa0a9c0af822103f6007424e80f702be0a9c110815b01aa13cc1178307095e1494605834717a108be279801d01aa30343fa834720f214945e9415b81aa056a0afc0d5027a057c115c4a714b9057e0af80f7003a127415380d509e608ac3b5857b20f208bc292826304da265c5e54263932e2fc2117cc0d0a4a09b45e9422b89e6057c00e849d054e113406a822b09ba0c1c257852518162f4405d84e70a02) (ReplayFast.packedGroup 6 0x7bc07280eb1142097c11f411d80460472088d02b0221087e30686f4823b116c14d828b00460a1c3738115043e0934217811d059a0b643ab8967053d0b66011862913c20fcc92f84ef11921a8c093848108ae0de4764411d863a008c290811d0d4649ac3d68fa90fc21fac08a831d00460e1419c875705b2258a08ec0231b160474277442f80461b9c2538286849b008c3738749049a45ac211424d80460e140118749050e1d5c12687eb1bb217cc05c8b970d7a125435180cb09de3eec08e424d80461f5a10fc023050e181418186e7049a045418e828b095a512c3a5842f0fd612ec10f8756895b008c143860506061b9c9e7842285370a2c01182870dce0a6c3a4876b094f108c27f897e8537008c373828705161be43b8842f0eae0a6c14fc7190be50a6e01182870dce1be43b8842f0eae0c7414d923709dd0a6e01186e7085e1d5c08a831d05b20c0c30280b90d7a1254351850105361f8c3d887ca85371b9c14f829b0d6a1db499c8fbb0c9e4cba217c023085e0c0c182860511aa1f02217c0230a4a13f4277428b8cde0a2c21787ea851720ec1458de4885f0a2c50e86851f5222f481f4319866a0fac0cf428b86321a14337828b094e20ec183842f25ee1a9a217c023095a05ec217818109860d3c26e428b80461d3a0bdc31104a60ccc72690410dd637048808777057e15e43b385cd00e206c46ea817b05150c6641d8319117619ba256c83b0d0a12b445b84a6895b19bc45c883b085e0b2418c8cbd095922e6337883b060e1a1445c810f0e9622f627e84dc917322e418c883b1177073c25648b98d0a20ec183802313e61ddc97b90410d4d1d3e3a78685116f19bc1909477095922d617c907088c300f423048b19cfa3b8a455c649106a191a435c60b10d5228e45186488c7f3cf431f8f3e888b3c5c78984451d0122964ff825d0249228e30285d906311d9e11991008e8b1a5c98e85fe88d70cc453d43859b160b6e3518225892e1af208ec3210eae034481e88d30f5e3ea42f987cf0fd6512c906860505b60c0408e8681044a108c306876d017240747268b970e8902be143874f09de116c27e8321068225fc13d87eb0fda1b9c06380d11f523e8c3e487d90eae52f40a691810d46043c3b384230a021bac4cd8cb90c0a1af408384a908ae123c2f98a1904121234101939f070a17443bd80af08d5227630686290846260427748958c0e1dec7af432988960ca22ccc3ed1d5a166422348438aca435231ec8430c7a18fc3208f88911f3b1c0978ea491173b240988e2a886b187c14386c119821bea196c435096e0cb42244885862a5062437c59b0b4609aa436c34b0ce61b841ae8cbd08ad1c96392872308451ea618287a9067921ae3ca8f1c90cf18ec371c7730c6b05d431a8f4a82fb0c3c3718214808b0c3c022817d0dc71b8c10847b78c6a207a3d1c5ff1302124a027c04f08361e8c3db415782ae0ee41db839f1c7921863bb894b0ee5213626a861514391fce25b87f3097d20fe24e87590c2a1a123f9c7570eb21cb4183852887eb211426984ef097e135424e83410e460c1c1fa81150fd61f34958821e82af055c1de83a71ef11ede1d187f28cf3008c0a885958b2a008c22d883f107516563d0830706721fac3f68fa91f5a19e424e85950eb119e63db81190e86265c265415182a214f22cac68511de1a6a0a8c4d30cde19e414384b702a21a3a296c44105850eee426852d0b2a0eea124c30704912136296884d075e0e5c71e484d9c6a0e8c7b548458ef212dc195868e90873e347c586431f0d05460a88676907f13bc3a389410ead20ee011874e90630c8ca6948299c2a0e9c1d983bd1e263c448598f169047397437d4383839a0e0a40fc7731e95207621884370e85206ea6883b3074e3c8a40cc36d19751f0601185f28c6f04541a087c129d9167618c86050b3a18da40ac54b0515204628893a6901f17cc34485da90031a64068872c8feb008c3bb47f3883610fa0bdc17b10391bce2a3854d0cd100ce379877100663b5a3f7c779067901763bb805c831f12dc0c786fa8fcf0bb49ad47df8f4228223eec5d90bc11f5e7d487ca8fa7115c1ab86bc8f9740f427747b7898640f426e471991a613ba367c6cf0d3a40ac12b871905d616c41b847a7896e40f4269414b841e052a2fbc0bd0bee113420740c995da1d62002c00501911e8600292f2808700140214175800a05d21fac00507e9008e00280228f2b001445d4093800a024a222c00508891e3600292e68f0b0014a30477f800a50823bdc00525b51de600292cc8edb00149924767800a4ca23afc00516211d660028a4e8eaf00145e14753800a245a21fc005087d1d3e0028d408e9300146a24747800a33923a1c00519951d060028ce2888f0014223473f800a2772259c00509651cce0028d148e5b00145c44727800a2f3a390c00518651c6e0028c2c8df7001461046ed800a315a373c00518b11b960028c5a8dc3001465b46db800a335236ac00515651b0e0028c468d83001464346bf800a2eba35ec0051a451aee0028d248d7300145b246b7800a33fa357c005197d1ab60028abc8d57001466f46a9800a3242353c0051a611a8e0028d348d43001469b469f800a2a4a34dc00515311a660028a728d2f0014530468f800a2a0a346c00515891a160028ac28cf300144be4677800a)) (q (ReplayFast.packedGroup 6 0x8ac08c92f9097d046681e84d1174a17ba053c0a705920b340a18023015e0c1c1458779067a1fb47d6811902f61a6436a869b09c20a5c05d8977141209fca0385f082f70a2c3bc8023015e0c1c19e87ed1f5a05ec25e91650ba206b40bf92ab0b2906b63f58fa91fe640fc2fc417b860e12d4270874b02a304543614143814e0a2c34782c90df6045419382cd0a7a1b040a182970202134c27e938d207e12a403c87af04da1f3c0a88335096e063c30a80d10451054622580a726ce140436b872b048e1d9485c87150b9a0f6c9e58d028287008c143828b014e0b3428086d70cee050c3b2860d0cf2134c0bf829b0741050e01180a7059a0cd40a840a7835a050c0bd80a7052e16520d6c14302f60a2c053802326ce099c876817f04da18341f59333035a02be0578520835b09240d682970bc506b612481ad052e1b6a0d6c4e108260a5c40e414382f60a2c01182870286099c876817f09a609b430685e1053610c436085d909c23eba0bdc0a70ed61bc4123826f2615050e25b80a700461a3c09b832b06220a5c33b8151028602e4639414380460a1c39185e1053620d40f188811b264c0c3f240a78286083414582670dae4c14011850102f6211405383e30eca0bd43f981ad071216541b9883f0c2a02ec08a897f09de2f9425a8ff31412174412f41ad8df61a3c2698115096e1a3c422936709fa03440d587af0f9e1e244d089930bc219dc05c8ae91f76007c36881ad1add0f8e0a1820d05161b5c011817b014e099c42281090622140430687f307121bec34784d3022a13f406881ab0f5e1f3c3c489a11326178433b80b908962c042bb856d27964d7c246438980460a2c9b385950176112c3f983731f221fac7d4838909de40f422d43898fe60dcc7c887ed1f5a21141c486d509c24d1c504849b0cfe17442f8871d07ee172c3684389860e3e443f68fad0fe6265c29283f5096a16d44a143738dce13544cb86988287050c280828f21da18ac6ea936707d61b5c790876b0e3a09b42d58453105107e6145826d103a114444a41439e421dac23c826d0046140436b817b0622139c05d81f906e60bcc3ad83e301da0e240a1881a8713109c188828b00464d9c7fe807307120b7c00f8ae91ab21b9c39684d5100221343c385f885bf1a9416f43e3941e133c21b85fb21810dce23c80bb09ce042c790876b26ce140436b876521860dcc1f1840f141e1df486043e3a18602ec273826d26ce03b41f188ff0ff636921f1c5772486284c00f41f98176139c085826d0a4e0f8c50780ed01ca427c17a81f90eca18cc86190f70ada0dcc20144799e421dac228826d0516207478a44579e2a3c643218f1688a75374274426f923209ba21ec4a904d90bb688088cf057a0bb46d9443780d64752148c77505221dc2217c47708ea3b12203cebb08f23cc21fec455085d0f7626886110a090f6696482d08777198c1458f37077618fa1eac47f0906496a1ddcf370c82190c7a2401380ea090a005c00b002602321dac0190026036a0b2c16507b609b21d4c43704d90e36093878d1d7d0de60158537076a215c03f43758f1a3af20d1c30f06661acc36c81a308550d9e1bc826c86af0d5c1c6435d8ca620dc0ab4357906e4ddc7f743539cae4c1a1a8c26d0752402c1ee42858d4a1a74142407d80fa09b20abc3d902ae09b21a5c3d5077609b21a1c40304d90bfe1ab826c85f7221c08387db23550586188816084db09b433942f78bca188433242f186464004816426d8046115c183869f05ee1b8417d82f106ba008c22b81cf06960bfc13682c902f50bfe34f832128ee0d4217dc71b0046115c183869f0a4a13f41a942f18046115c183869f05e20bde97b86ae85e30bc434f802308ae0d4c1a78343060e4f3c38d86df09fe1d343a5810f197221b2178c02308ae0c8c1a894770dc10a46398863b023904b609692b4846f049c2208065059602320e4c5cd1aad07162cd86dd0c4e06a42c041438f6a4c1a05fc70d0915025e0e4901f06ea0f6c21e809704d6154439782fd05e20bdc263872905f60ab403890b1038a3fe405f818d021e3fd4148814701be0914306862f0e8a18ec21a811d039e2734361414186461ea204bd01f03920dd41ec90e108fe120c1ed843d012e0d9c203925b055a121424180712162407c7fb8ff50246139c9cf814707c20c4400f82d113fe0f4438887a50cca114a04bd0e1203e07241ba83d909060f6c21e82ad00e23fe405f8ff70246008c0a180ef02824e7c1fe80970901050e3d2823704620bfc0a1939f13fa171c240c66305161dcc31e43758392407c24082ad017e06341ba443d839202fc870901f055a06349e5857f02ae0dd634f835d0e360c5c33941c9855a01c40e4910f0a22420c7fa82c3087a0b3c14b837488a718f414540bfa1c20ab40388501017e0a3c4bd8452817f140403880bf01fa048a240cffd02ad114e24082ad00e2438419a872b21063fd4091801908a61cac19a80190a020a5c4df80ef03ee05044fe4481a1c20ab416885010e5601c47fb812301fa02fc19a90ed0f4a08cc3df80ee885f1c8c1ef87c723310fce227895a870b073c35f42d9896e1e84a3b86be84ab12743ac913f0865083e268849302ce17ba037c06f106d05fe46a80b50e560cd412a807502fe083c41e8ff0853f192c25586c085370c1c18685e0849b) (q (ReplayFast.packedGroup 6 0x3844017928702663a32017cee90a6a3b6c0178edf00e600947088313077e160c04b8ed91e06014c2af9353109e1eec0cb8133052a3fd4746402f804a3844189858300aa15740998e8d1db600bc9a988552112017e03f802700b704e472a402fa34a3c0a012c43f01da11ac01783cd07863b8c76f855d1db6016c14a802500be0194755809705623b6477580610702202441794f10cda36bc774406580be009421f802f07863b7c1e68ee30aba03b47708e95025e202c7468855250e3ba429a8705076615343218ee480bf009402d8edb087e00bc1e68ee30e021bfc7748eeb250e0ac4746812f1d55009602d8edb087e00bc1e68ee307ce009415880650dfe3baa012c43f005e0f9c02d82951db60f0c76f83cd1dc615740768ee1115a3aac02f8e95025e024c403880d1d1a20943e1813b03663b640cc821d075a10fc01783cd1dc60f0c0768ee10c863b947769247091a0092032c05b052a3b6c21f802f07863b7c1e68ee30aba11ac0768ee1012e0ac476c8eeb00c20e04049880710122034412882f0f86142c0cc83ad0e9a0874a7c405b9db610fc01783c31dbe0f34771855d007a11ac0768ee100b63a340528807101220944168065075611b4774910b07ce0eb431d86431dca3bb4388900280cb10fc76d86f901160b4a02dc05b1db6019421f424b8e0e3ba2032c08b059d016e76d843f005e0f0c76f83cd1dc615740768ee105063ba402d8eab1d2a202c42a8841036e3bb416988d90049016e0328ff4805f10fc045805b087e00bc1e48ee30e023ba437f8eeb1db6086c755812f1d1a1be4865402f9dbe00bc2b3856b1dd63b648798eda805f3b7c0738edd01da3b8472a83ed005e016c21f80a5100a3f7c255835e814b11ac0768ee1087e0dec20d80e11ce9016e02d8edc8123115c1d5405b88d603b4770843f004a03840738e751caa024401783ed049618ec02d8edf079210a477188b10ffa1ffc321879d105a3b9477680a5075649440fe8469014e111a02dc05b083610dc1be424b81da3b8421f882104963b7c1e48ee288d711cc012445790560d7a229c47508ee114c775443f88ae3b7c1b7843e88af10fc06183091dba393c771445385623aaa223d0911dd1024e73e8ee70832024a21fc0ed1dc110de82d83ae8863197c776442987860e3c76e8ead1dc5107e01187771dd9104e209841f06421a6a20fd4770db5104e0118746868b0c1c50484e110b24bdc36a414382860d12201c78d027908463b88904827b3ad476082231ce102d601c80f500ca04f200ac253061e07bc05a8eb30662005410843f78046116a1fac29b051617642f086b925ee17c21f1c4d9132e1afa1edc6bf227e13621dec3bd0a79082e39686e5227e13520d5c6c10daa4bdc399418b8d6e4bdc24e40d189ea04dc0d580d10316082a1dec5d525ee15d21dcc75925ee13120c5c7ab0f5e1e043e7841f0315098e22a826309a50ede2a38e92872b0bd49f0825e84cb099418480c31e4d01fe1ca807e87670e542c743af872a10fa1d6c395088d0d7e1ca835e86c30e541b043ab872a12ca1c0c39507010dfe1ca837e86f70e541bd437d872a0df21d3c3950b2d09b61d9826c874b163413643a3886209b21d0c42904d90e7e258826c873b0ebc136439b877209b21ccc49f04d90e5e1d3826c87130e941364373874609b21b7c39f04d90dae1ce826c86830e6c136432b873209b2194c39704d90c4e1de826c86130edc13641e58b1209b20a7c1e5029d04163b5810485bb1dac367428f80462182027c3a3009d09be1848968805b0cc40164269814e266a131c4fd05b9092e1d68598848f0dbc40c402581da0092067c4fd019d08fe01194a080b3016442142298ae6098a101c76b0b1507e6291852a83cf151c90941e58a020a3a0e0c1370381076e19786e8830b09840c2414f868e0c4a082c33513d5040e2a3814e81870eac13640a7848e08a487689e10c56029c081828b004610d4061814b0c01030e18380c30d2e1c9c294849281871de408285f901861b0a082c30719821b5429484d88207091c11480a701f6040c30f853d0d821a4c8c281071f9a221c12587db0bda46ac2f04103845203ec12389e123a243b43158501051e0cd405386d704de0c9c247860d0046040c3b38329047e1c3c6aa8489003e1b442a38ffd03f202ec6d2410385160c1c388834109121fac3f687f1003e3ea43e487d91f5a218c29881ed03b616748c285d90936080c39f86d512d209a432284b50206041406781e703ca1a1c2c2878286530a2c011871d23b23c642ec877b08ae17742548328864f13cc0e785c284df08a4876862b01c208d407286d7014e099c19a872b04de04ec803901512f20594368826d21ee206a137c0e1045243b407286d704ce18ac280828f23a235ec03a94670e2a1c440b2815709120dac8024267824203640d3846a849301d486b42478452278401182470046116c27784fd050e029c30283030a4a1b9a123c0fb015d08a60118229050e029c30284e50eae13bc0118287060648dc22d422984521e8405382470d2e273c36a42478452029c0bd8229060e1e8401180a705c248dc3f68fad03b508a6053861f0d8246144408fa90f4e1a3a106c5df0d3506b68c286c082f70e1428b40a7841a029a0a1c7d10355046619c87eb1f521f3408c85f10aea1a645d287588233) (ReplayFast.packedGroup 6 0x151c2a194db0b5a0ea42d5805680df199c037834a8333138424d4195860e353a097c3431f4204ba0a2c14506520dcc71c41459c820e747b6412f825e0e241898e3e825f391c1cb8f7c82533afc1848ebc82271b7c467401582ea02e41028014822312fc35f84cb07420bfc7a941039f523e8c0bb825481eb28b46e040d586d638ba061c6c105fe19da05fc023014b1dcc79040a382f61d5a049c5f114161ae200ac023002a1eda048c0a70be9016e11c805a811f181c3bd8f4680f70b2406a40738c521dac98c406588b6045437340619e523ccc1b58e2680bf39141b58f7a80b717dc481876b040611340f58111009101661d28f4280af19dc209874080ab059c00740518ee250ba027c2911e4100d61278112805f10cc4c0849c8057095c34e837080430084806402985b212ba012c02b298e00ac012802f073e003c8438057005215c480280071fd6385c2a080351ffa384c8438e0f1c3e3bf40aa804f00a2389402a8e230e260a0c2db860b0cbe476a028ce131c161c342e086551c42090c11184ae809f00a42b89005000e3fac70b8541006a3ff470990871c1e387c6a9801102aa144c2a28e2308d2014402780551c4a051423e405588d20a642b4866d0fee21cc7ef8869108e436c1b240519c3e385c6e18e0907de08045a28b5f1b564c6c05f40298ae240140038feb210e00a2027c3f907c900a613681311d710096017802b007e013c1cd8e1f0052151c2b887150b6e16f41db863b036e072c7108e13004a0a4c705404f8056421c93b403f807e0e6c0618e16807f386c1368f24805f00ac017804f1c36030c70b88830ae200fa027c571073609b47928883007f0a4c077402f8a8615c432d85b70e2a389c136802f08023ca2017c26d026604c401781031d4900be8438eb8805700ac01783970656385c2a3803f0cb6100402785b700461a52027c397009d00fe017839700560cac70b8849073e003c70f8215007e013e38a8e26807f0e5c1958e171092382410085da805f00ac70c826d1e460e7c90b826d1e46212410a885b1e661c542ed402b8056386c1cb8f2a80570dbc1cd8e188053389c1cd8f3a804b10742b2805904462172007c0251c22003c37c802906260e6c1cb826d1dc63b8476f8edd0ae210c483d4029801e1be40128e11026604c47468eab1db600ac76f80291dd61bfc37e82b71dc63ba4406901f05061f0c76c88a705aa0a540db90a4805300ac0128e111db604cc746800f00523b8c1eb8701049500a60128e111db604cc74680291dd20a0c37b4029805200ac76f800f0942009470881311d563b6c80f8ed90ad60e0440687c3100a3f7c15881331d1a1be48538eed1dba0f2c1698ee1036e16cc0ca821d20da3b9c28680591caa00fc73a402b804a38440988eab02663a3407a8edb00563bac24282b1025100ae0128e11005204cc7468edb02723954013800f09561be437f86fd1dc63ba41e083c505063b7477082d507da06dc1af86c900fd00a600780251c22014402980551d563b6476f8edb203e3b8c37f8060801f0094708800f02623aaa007c0251c2204cc7468edb0052003c0154029805e3b7c2398453024d003e0178edf00523b8c80f8ed90ad600947088055001e3b741368381100a3f7c85390971dd100ae0148ee301ea003c76e81391caa00ac1f78ee50a86048c0178edf00523b8c80f8ed90ad600947088055001e3b74136829508a60ac41c08eeb100a20247ef882f214e1b2c774866b0e2642b2015c04f005e3b7c0148ee3203e3b642b580251c2201540078edd005609b414a845305620e04775880510123f7c41790cf06c1013e0128e11001e3b74136802b00523b8c8088473012211a47748713114d00be0128e11001e3b7413680291dc60f1477081331d1a04e472a83ed004a38440078edd04da00a477183c51db6025c76c805300e600ac017807f036e47bc0128e111db604cc746800f1dba09b40148ee3005611cc04884691cb23ba2017c0251c223b6c0998e8d001e3b7413680291dc60f14770857100e600ac3c8878f0f263f7c4388825214e0d7c1b083af075a3ba424b85070a1214c429d863b04361c4c1418ee523de3bac30590c70d8e1cf446686111ffe3b9a007c0291dc60094708802f00523b8c1e08edf0796003c0128e1100aa3b840998e8d1db603d404b8ed90ad6013c406879700bd013e0128e1100aa0dfc1c0841b08e6446473a400f80523b8c2a380251c22003c09992571d19003e0148ee3004a3844007802f872e421c76f400f87ce06dc0148ee307820f2c1b48edf1dc2029476c856b1db6003c775870d2175003e0128e11056e04cc03d88051d1a013c3cd81391cea3954007808f014500a60128583005202947814029805e21540148092805f019402d80251c220c4c0178583115a4d4c1d385350a663ba477292e908020f541fd84051dc2117c88288b080b7009470883130b0615742af855b1dbe3b6477583bf012e077c15c4029804a3844014802700b63a32049d08901263b64052c0251c2204cc0528e8c81270094708831300a601fa032c02f07ce009470883131dba0194049802b0a6e41147e98360805f0094708802f1dba01940498ffb1d1a029476c805306f102968d28eda8127009470883130b0606dc78184391db501962c180251c220c4c1eb855b00c30e4c775402f804a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ff41a842118046148429e83271d660842010c0ed01ca03ac227813f031a03d422686510cb6197403b822300423fc48058331048e01f429e85050ade0c5c2ba4247856e053c71c4223889a113c07a813f1ffa03b432d865d00ee109c1a8821189e213442be83df05b10086a008020827f03b409f41f38e5a12bc1f8916b0eb106be0f98163220104fe227844d049a008c0d78757096e1e841c28517048e0ac409f8f1105921fca0d7c2db089e01f470982db089e113403e824d084e0b741118e2100ee091c32a82111c2e06bc70e42dd889e0b6c03e80e51c150b6e22680f509e213441ef824d0afa109c03b82d98a0a18741928574856f0d447fe83b0854f1dfc3c2868e84db094c32d857310de097c97f8d79141903d603b80eb01ea194418a821705f2113410a844f2016097c24c8a1b0aee0ada131c7a30c3d03d607682630b6203d4226844f04d909ce22484d30c3a12da131c02300ee1dc407a844d089e091c076806081ab3d7406a8f5681eb008c2278ffd04e603b407a81dd0b623bf413140f584e603d4165844f1ffa09342278ffd01ca008c48287f2842312dc22484d30cee196434740f581da113c7fe80f5258e05cc32d80b9042903d6139844f1ffa008c22682d1054e00a407a84db05b103d62278ffd07160a4c07a821085b303941084283822a1a3a139c0ed01ca113c7fe865f03ba008c121827322420a0c165829988061fca141c44f008509ce0ee802304e61dc46e083d884e7090c0ee863b0ed60b2c196811d013e0c1c19e843d0fd63e8c08c42638486080e482802883eb1f4c3a341af889e0d0403b8315017211340d78e210ca2097c10b849905f2286c2bb8e18835f01dc0d28023035e0bfc35e84d90daa0c1c30e93cf027e1a0c36141af80ee069401187470e861a6c183861d279e04fc3418720834b1aec17f8424829f13cc17f84f0827f132c17f86be805300a43ab411987b61aea06fc44d07ee0c1c01180bb052e479424e8433021213ec9e0860d0c3a1fcc05880750a4e48c41214085892e1b0203bc07700b6113c039c43d07321cca02dc07300b6037c04282830ed60b7433286690c4a164a068d03d1bb217ba042c08501be03441e9814e81a302140398283059a0342042c077010a01ca06fc07300ee037c042c0850269037e03b813501be01cc02d82dd02321dac2d881a50cce36044de89b082330344082c1050b92121a06fc07305060b34164831101be034419a86cd090d034602d813f053601dc06883b9096d0346422805b027e0a6c03b878d05b61c8c34786c10d52178426986fb0a7a138422a80d081bf01cc188805b027e0a0c14d82c900ee1e3492082cd0ed61c8c17982f904e6080c0828af1035e211413180df027a183408c868f03ea1b0206fc00901c2037c0a384c1201e1d8c3fd806e829f01dc09f814f0292016c14d878d0e96083e36086a9092a192a064c20f001d01ce02d807700e604d48ca93090c1a147c06486d50bba136446986be8193032424b86ac81930a6424b80c90d72234c35b42998c92124c358851680e701dc09a8077024e1e340398221859e3ada039c05b00ee01cc28f82210a2e088434b864911a6124a039c07700e50886064822104571ab424b86d4844318dc11540c981921312039c76b0b6218a4039822124be0694464836d22820a6210dc575026e086a0fac149029a3ea43f582e103e9098e16c84b683eb1aa4131867680b707d41418991108a016c03b813f0e46147c18382d905b706ac19c818b092e1fac4fc86ac85b3131435f875909962bcc25f42b985ee26c46c341f583ea01dc28f41f580ee1a0c05c81f509b60a0c4f486d900f6130426689c910fa41bc06d82b913320fcc12781b104b6119215cc1f50d060a0c03d89e9098213344e4887d01b601dc83784db1fde4c24310805b0172091c15b89a501de007c01c808d05960d6a15bc655053303b41a1428380ee04d20fac0770ed61a0c09f87a1060e0ac414c9237029f1b5434684950d5904fe03b80b380460b6a03bc63b00ee04748208dc1068e1da4306864f0eae116c27780b30d621f02059c31509de116c3ab8dc10c1a02e410b81e10d0102ae05581f5016501de0538077029e1e841588307050604fc91b829885631afca3b84ae85331364a3b8470850701dc0a787a1060e0cf43f68fad0e6e13841f186d48497138c3ef414f814e0a7a03bc0a7053e01dc0bf829b068e029c3bc833d0fd63ea40a786d50d864be426c414f8ef20a6ca3b868d0dda149427e8470827f1b54344868c80ef1cc4053879500ee0d1c21a8337060e113c0a785d10e6a22343c587ee80ef1cc405387950c1601dc1688f1c80ef37041998731014e1cac141824b066e0fcc03b813f016602e4a28424b814e092a141c0a70e621e543058009076a04340708e2302663a8a136c2470685095e2b690c30b6d092e16a886a8473058c162421d84721c2c10e42399e2611dc75b421d885e101a10dc5c309e2134427985210af6175427a84df0d260ff20f5c30306160a1a0d9c7712879009601285a70b561fd2012c1b3004a3cea02fc05f1ee1075e794832b1e65009607685a7004a151c2d581d700461ddc7ab41d78b5a075c7fe802503d5075e01285a70b5a16ac28881d683d709b41958e2a83bf3c441958f12804b07542a485ad004906ce2d3828b084e) (ReplayFast.packedGroup 6 0x1b5497c86c2809f008c21a4033802600cc153804f08921a3c028868b012d013e79d8013054e0194183833b009e1fac2198fa3012f13ec3aa821f0401014614186fa8067008c0198050809f0194183920d00f21faa009c23d0026434c15380df0df6134c224868f009e045416984fb01d6025c20c841b234646c204bc0971d79037e11e801321a60a9c032830701aa013c169833b0fd63e8c07580df1e761c2c04b848d06e903ae799870b012e12343c68eba81bf106420b875508661494372404f831a3c54027822681ab0194183813e809f106420d8f1b0b0e3a02009c06500263c540278eff01be1bec224868f031e045475b908301aa03ac43c88af03110356269868f0df646e43d8889704021eac7d687b3022a3adc27d8da70d8203d474d829701aa19dc2f08a5108ce466207ac109027229349af80ee81d7060c0ad800e81bf019418382a706721fac7d18079093a10cc34c802f04aa13ec418860d0d6a090c6ac80e1149a519a03cc065060e04fc0af84c90dc9004e1538065059e0b4c0a38013017201e418383390fd63ea47d180df04fe133426b8a090ba23acc12a815f0415037e032830710f2095410592f9027d01e603286fb08921a3c06a810104fe50cc03c896100f90356360868f23721ecc09b84d309f64b4c33b8a5108c63a6474e9433037a0e842d78e9e8027051c16982cf01be004c032829b054e0ce43f68fad01aa0a5c13f937103760e3c0f385af03ad035606a806481bf019414d814705a60b3c153801306761fb47d680df01ab035408e80eb028217c206fc70b0e2a139c05d829701be042413f85cf1e061d2c9af878d11b20824034840d07864362009c06505361bec224868f013e178408a80f5263a035430691e5052e04240094147859e008c3b986351e76051c01187730516019414d81f5027e0a5c05883a3021209fc0789370828f008c3b9863505160c441538065017221e430781ef07d20a0413f85d10a1e0a8c7a681471d4a3ca47a584d708de28241b1423d80ca15d42b7853d1b0a141211dc0e102c903ae03280eb0dca17e40a08720844b1e344ed40eb80ca0a6c9e780eb023905e62718539051504761bb883508490196011842308b613bc0bc811d00ca287a0bcc023050e108c2778179044a1a8c22d834f0eae084c46381810f8202bc3b8830500423cec4c0841d27b508960118224833b1b7c38f4179804618140f584ef08460a1c0bc8f9b023905e601184ef0846116c0bc80230c0a07ac211845b050e06741a481da833b008c302828703d613bc22d819d015e148401086830f8208d60b3800f009239448918164833b0b2c011834f03b6028a0bcc34f0ead04ce0ee8179033900ce0118771006608d40278247066e18d409980b10896139c05d849102c104ce1238023026609fc43c808e8267008c0998173017205f2099c0230c0e1dec75481331c9500ce019823585a6013a103c30702bd00ce010803300461dc412383370b664f2c33386691b0205946cf840907e6081c11d823d046a09c4485424781160cda019c0230f1a049c019422d8c9e510c38b422389a60e8433b42118f0a0c8418f831d0eb2465434c420185164f6441141c98392085a0cec19d003507d63b9808e83830abc99041a5828a17a42db41458b7e00942e0405f828a017a0b4c32102d1053e0a785bf004a0cd42e082570eb9053e47d80250b7d03d641a80eb0df6050437240eb911a1e2c4408fa9269211248dc868e81ab0a6c33b869b02be1c82061c33b0fda3eb441a869a804301dc010863b01ea035408e829b018617842fc815f0be1030e03b80f501aa008431d811d053604fc226844f084e053c075815f018619da075c44d089e109c36a80eb0d35057e2e78524829f1b0c0758720827f00c426984d5279e127207ac07700461134010844f084e03d407184e3027e177c41a888111123e8c409811905fe457c25f892109a504fe1bb85ef0ebe0d3c2f840f5884613bc2f987570552116a071c4250996178c3a182a90d3503562278337089a008c03b8021089e03d406a85dd0be217cc1bb829b197a192416481da81ab113c2268023004201dc07a842701aa195c071813f0daa1a6c24e80eb85fe03aa09fc02301c6173c18287850662008c39282e10e964bdc13d87eb0fda043c0638fad0486091441a8ffd03c2109435588d90381038e21e86bc81ab113c2268023004201dc06a80f5060a109c071874709de1af40fa845b09be04fc33085d122be205c3c5920c827f008c213844f089a01dc06a802101ea038c182889c81c70c1407185d10bbe19843a184250c1a2602071c30501c6109436d869b09c21ce40e788810c8e0b2411640e381c605040d240e389c610f407184d881eb109c2f084d30cee0a1c061c0c301d7138c2ef80e387be1fa206ac44d0042008c227865b0cbe408c19b85b101c60354074c43d0d81038e2788521029e263c2bd40d580ee1e142d88021089e01f406a91230cbe196c010802302be389c7a3800f01d2080473340d5889e1134811865f0caa0cc412982c9277a402406a859b0caa0084071911f048a0a14975402180ee113422780eb0042085480580ed027e3ff407a865f068503d60758021042a039409f80f5089a113c2138211044619542b98549069a16f46e781b1000e4f74164826c8447113422780ed027e)) (q (ReplayFast.packedGroup 6 0x3e43138331004220e438b81570a9608dc00f825b047103e6023802d00421b7c0b186f30a9e25c4079c2650a7a04342ba40c38072011c01080c30e1a1c2c33340c38186090c198824105f2011c01c8021058a03cc07c86670e221224448854d047503e61988713091203e2079c24301b2090417c804721ca049407e80f30e2619f407c40f385f2011c01086670e22055c33e80f3046d030e12180d90662090417e82ef05f23f2c02380230dba071490886c5018641bc57840c3808e00842cd83d5047500e602380390dba189c2974039808e0cc407180f9018600e436f852e81f3168c326819e8073011c19880e30042030c120803901e74adc44840e38da6500a061c60d008e465403285d1005a093c0a981870536153c45f85750a0a154c278403990720cc401680210482090c45a852d02ad00b6016807700ca011c01580390ba20844183833d0fda3eb482784bd096a20c433680c30ac2008c39287eb0972056427180d1059616c40db86f9004218ec78a8f170a6a164442888530322209422140d18042025a016c021005a025e02d8012805b147c023802d008e029c04f4039808e16c4010937907761dac3068065012e1a3c22491b111263eb401c81ad0c3d00e6023802126f21dac0098039012e1124347802d096e1b7c165896709a617840f1816a812f011c01093790ed6004c01c8097005b1b7c165802d0336515412c8d7f00e9025e023802126f21dac01585b10776025c24e801305961d6484980f901c5025e023802126f21dac2d883bb0c1a043201cc04700424de42d883bb0c1a1dac067802b00ca084401c810d0c1a1ab427b875511263eb404b84bc8073011c01093790ed616c41dd860d019e00e406880f3021b00ac2ac800481e7011c3b580130596094c087927b005612743ac896701c724342f840d1808e00849bc876b0b620eec30680cf00564c7411540cf8d1e112420586a8807300e408780cf0d1e045c35440cf808e00849bc876b00260b2c03285b107761834108802b060e4efc3aa88931f5a034433f87030e6e23842d280cf09c6424c04580f901c602ec8f640d1808e084401093790ed600ac2d883bb0c1a4efc3aa88990f16225c3d8801305960194067871d010e1b4c075817b01f2034407940eba4f609449f14039808e00849bc876b00260b2c03285b10776183401180eb021a0cc4311862703360b940ec81dd0aaa365c2f3825928261ad428f821100721d444498897000a3eb43d880c701ba07b4656840f04190436075804700424de43b5810982ba040604f8005800a00aa07cc02101720c5415d84ed039103d605c821681e737642f840eb808e00849bc876b00260b2c2d883bb019e022c76583091d99033e903835c808f011c14f40c98d364bdc35540478042011c02d802a81870c1c191833d27821fb425a84a2808f1d34032830706460084002833d018e1fac7d481770d1a51dc36a40318d2e073c36a402b8f0a10cc0328307067a1fb47d692f70d4200c401583f10026008c0fd878503021044a3b86ba807317fc0e786ba805710cc4cb8064800b01941838039000a12743ac861d005d001601c804f0b9e019418393c1008e00e4032878500261834002802b07761744061834f11ee1afa061c4bf09b249fc4c1402b804616c401580a3032607a41a780c8805716bc2d88311059247941448feb005606d46ae40058c1a030c2718005097e49fc49084bd0bde174405c825f042a0eec33280ef07fe1c24467889a800b030c271860d0b9e04dc183878500461c9430d861707be0d3c3a9817b05921afc07583bb0ba21ce444088891f523e8c26487d5102605dc0a680cf24fa457c33880f3000a0d62075c5af20460442061c4cb069e1d0a023c5cf00720194183878500461dc419e93c10fd61fb430681751f463eb433285d1097a138408c403980ca0c1c3c2801300460cc424780c30b9e076c19e93c108761fac306819b034e4fe404a81f700721dc416a8527052e0ba40fa403986621e14183833d0fd64fe40f087ed1f5a1f247d1843b0336173c9e081db091e0b2401c828b230208bc2ec83dd04de124a01cc30703b60b24177843b034e06a40cd93c10c1a123c01c80bb15e2007407790d90e22232201cc30703b60b2445581cf0db6073c0a085dc803b07dc17780bb15e200740778039021a03e402340dfa8aa4f8c15a931e8187004c03283070186183401740c3891e17c419883070f0a477c1218095034e030c05d84e701de278c0b0811b001d035688e94910a22144c31c83ba80f315ec2be850505521342027c0230dc500ce05884e701760a5c0b082cd02120204099401380660a9c03280230026109c010828b0ee618d402784fb0402184444c885f0f1617442ec860f053609e42f0403381aa134a009c0331e42004c03280230ee60a4403c830706160a6c4b3861e80f30a4400980230ee616c402784fb054e019403c86fb0d1e037c44093d30eaa18341dd85d10e72138436040df8d1e4d8437d40798522004c01187730b62013c27d8033054e019403c833b0fd61fb47d18fad0eaa18341dd85d10e72025e27086d480f30a9c19f87eb00f23c52027c065089210cc10386e48067004c153806500660a4438a823f009e0c1c04b843302be1b9204bc30706761fb47d687eb1f463ea427d87550c1a0eec2e8873909c2) (ReplayFast.packedGroup 6 0x260168007002e011c010800b006a1c541dd8833049e0e1c2cf8008801703440028007002e00b4023851d04b61b4ca66803d007627fc00587110091002e369825b13fe008433388c90e26002c07182c105d6048404d8394807700f4010803f0076199201fc03f0077174401d4049807e00b400282e301a2011c00b851d299a14540038041835e227a01fc03d002e00b428e94cd01a2011c3698005000e00841dd871505da226c936403d80ee005c849403b8a3e00b4003800503d2005c03b832d068a019201ac76b134a0ae2002c021012e001c1878017008e0084129807b05924c3c01a80050b5e00ec0d7803f007a424c34e86d307760104160403f808e005c03d82c900421b7408482c0807b001c12780f48077001404180470b5e00d400b807b000e00b4010887b10ee0eec2e88017065a01941a28039802e09cc067401d802e0cb40328a09013d001601a8007008e0b2401b801700f6094c987830f000e00b40238021011a019c0318069035e452c002801c806b001c02382c9006e00b401a808d0586019c8684035808e4d9c00b80070592094c987807b061e16bc0ce8017004204040418007002e036c06e8099042e452c9b68d8c800f005c0168047004200e401d801300ca0cb4164829b006a00f436f8007007e3bec0248157299a15e41dd85d10e3a19fc39a8fbd013d002604680090201012616482530042166c03694cd144e03ba01fc2c904a6434445f81130b5e0bac73d835329ba00fa003c6df0592094c00380490226522c17582df223900f601a8039008e005c01d8013059200b4010803d000e012406a948a8093395c2d7911f007d001e72b8efb00920d2c7578007241d01262b1911c807b003c01c80470076004c164803d1c2a01242d7887503ce077a024c039008e005c01d8013059200b4007803d1c2a008478a8065053618ec1de88bf1df60384222403d8072011c01d8013059200b4032829b007a3c5c0df83bc807b00e4023803b00260b240108f150b5e0e6a01dc039005a005c023876b014e10ac1124039805a011c010803500721dac053803d00920aac0c18e510076448c037404980462c8c007811b25ee007a01cc039007b00d401680210bc208d430f403980ca0a6c00b832d0042008c015833b01461fac0ca8fa9093a05dc0638004806b00b400b857500f2011c01680230a420a6c053802d0779007e35c80550c59007601086a909a6088c1b38f58802f011c010801d07a6005c00f81810025007e023801f0b5e03a40238021003a0f4c0328211060e001419e80c70fd63ea40bb8030803f011c010801d07a6019400983bb0c1a1a0c14d8263003e0434017401f80ca1a3c22491b111263eb40d64017808e008400e83d30026011c00e801f00420f4c00b82c904a6147c00280d701b20c4414640178a3e1a0c0238021003a0f4c108806505360cf43f58fa9005600b401a93bf000a4f04063860d02ee19941dd85750be2005c34b403580420aac0c18e512246001c1ab834a803f0074023802107a6007c009801d0072188c306804700420f4c28c80650c3e0c1c131401f803a00e4023860d0cfe00841e9801f06621a0c01a81070d82043436a4039808e0084332870f077500d60238021003a0f4c130802d004607ac28f8211005604ac19e811b0fd6001421d823127f1007e0238021003a0f4c009401d808e0074010802d020a004a00ec047232a019401a83070422174400e9167008e465403284e10d06177200ec047232a019401a83070422007400f81a703520cc42e88fbd097a413c41a84e10cfe1b6c13e815304b622946bc4035803a011c8ca80650662174401684490d06178436084e10d1e07f418680390e72094c7ad401d803a011c2d78583003e0b240c6919500ca1744341829b005a011c01c8211067a1fb43f88fad0f8a12f427084f300fa070a00ec021006a0594070801c807314f42f0861f0d821cec34982fa803b011c164802d004200e401a816505c60cc4327919500ca3fc400e800502b61a3c22484d30bc219dc77084c90d21007619880390c9e091402387110592007c0d48021003900d602380390e22193c164801f03520cc401080230a9a00d47f88415048a00743044035803e06a42a6826b066200e43278095008e0ab48ca802d004208c401a88d902ae140c230870501e2054c22e925a806b007c0d4854d04d6230c1808231008e00e4388864f055a0abc8ca8065066243741048489006a054c01e868f0892178433b93f90d2100f602382c9232a01941988211005600c4377833c8073007c0108667007200b42c38047232a001428f4039803e00843338233005a0ab402382c9055e069c0118717219a08240e0854b12de1ef40548459062a02dc05880c10276249a00fc0470072030c00f91950c1a193432785c501f201241339205008e0b240168021219a055c17182c3007a03ca024c01f008e465401c80c30c1a193c2e2864d01f20b241988021004608b412d82c5023e01240b28089049203c2024c047059200b401190150812012402586832439007e02391950072030c306864f0b8a193407c862705920cc4010850301fa044400f826b04b60b140208675025a496c95a404184ba22942f3806b00820b5a088c02d008e008401189a50566153c0dd821a81fb011c8ca80390186183432785c50c9a))) (q (q (ReplayFast.packedGroup 6 0x85410b889b059206ba005c0210002039c003894b001600bc44d802d00960852010c0070002039c6e180e10012001482985b90a36008401287f50ff10096121800500461dbc1014021800a001c00080e71b8600242dc851b01c2414c1218023004a00843b7803a804b090c3c68127027a131425084ae802f002400980350019002600081d50012005c00580a7024e001c00285a100460384073802f062a2c0414c4017801200040e981d5004a001c0208012801300040458025000a008c2db856d00121dbc0098039005203844824009804a0014000808b0b6e15b428d8042800f000400280070012005c012808b0b6e146c2b6801300870084021403b920a07ca010c0050fea33c200bc0070012003600287f5019900260008007000a008c00680170b7e00241e783cd0fea3d1ca6d877a803f007c2ea4017800a00940ea808b0349003600380050fea000400380050046003401c80210122005a01cc001000a00940ea808b0b6e05140ff4017800a008c2df8021001207d41e783cd023e02ac2ab400d800a18d4820803a800f000400381d5002e002c04380050516008c00680eb10cd0036000800703aa005c0058087001a047c36f803d00ea5152006c00d00020014011884b00720bac578808e8073000400381d5002e002c01280e3007a03841c1400b8db20ccc053800b0581005e0068001000e075400980a70f1a1082006c0070b6a00140118773014e01ca005c2bd04b2179a003c03929aa00040058017000a0a2c003800d014e019414d85d906ee178400ecf9b0bdd00360058001223e0034164831104ee39ea006c001002e447c007800d02b5005e27380bb000a008c2a188110c0616ec2e383cf079a1032006c001223e003c08d80231646001400388a3002e059c97b86b880170014011877b0c0e001e7a387151e3100060028023000e0004006801d0016448c757894b23ca07d2005c047000a003400e8023015e0004003828b0016005c2bd85750a7a3d1c5f287150e1245b2023c005001a007401180af000217442a186071022180c05d84e707c216ec225840d1cae002c2ba853d09e60c8447b401d801a000400380b91b860074023894b0092012c38a81af28ce22a444f404b8ff61aca024c0050002011c003833312961b640118091001a02e410a82ed27ba22a438a844126c5011e002801d009d00fe1968005004602bc2c1828b0ba218c440f803f0056282430984e10d7d00fe002828b096e1a3c18d8448803b001c0028331005e183c43f8fca801b000400380250596003418a80b9035e085c01f802f003900fe00680b9062a001c0008025059606bc10b85a10b6a001401180a5000a008c04886d9291a0b042fe815d08a203ba006c0070002280c16580050046003401e80910db2252c1608441238500f6002804e801b001c0008a030b4216d40028023066207e407d81c70ee6039414987b500bd000600280070516008c000800d00760244433403b800a1fd4790802300420b1c07b4015804600ea006c001000e0014011800d0122008400a803b8be6024c2f04021800a1fd401180af00120fd47a34015800a008c003800d01220cc400087f5004a008400a862b07d60a9412d84650ec2043c275820f000a1fd401181691e8e0fd422d4015866209040fb87f8801b001c1988001000a008c0068025002a00ec4088d55131a067a01dc005051601942ec87f51e8d0056032829b06ee178421d85f0801b019400080050fea0a2c011800903ea3d1c79081b3052e176484693710af5000600380050172370c0008331005e183c7e5801d20a500060038005004604d4048801501720c540fe80050fea001c14a80231e1a389c7908e6700a60b5401381b703a2107c4ec83e700021e643cf87bb0f7205b40cb4007807204d401c80050fea003400980230a02001c0478f0d1c4e3c8405d805305a20b4c7338261052e06dc0e88027114e107c0a7807f1e9a14fc0b74007862a02e46e180cb113e085c00385eb0ff633c2003c00703a23c82006c00d0073004c01ac0a7024e1e3475b8715044900be00280230c1e052c52488af21e9003600287f5002600bc0068025019900be00287f5044900b600287150fe9003619a800c804300140118811131a0c6200ec00510fe4ffa00bc0230a42001414585d70bb213c4a65857a80174dc438a81b88013001401193a8800f001401186951cf10016010805b002e01941968007060e40b400280c7002e040a003c017013d0016002800700422a22002c047000e008400580051b0e183401a8065002e027c0868307005d0016004801d000e0084023800b006a02e401d85d1007200b4003800503d200240108047001600d40328017060e092c064403b800a001c01084a5077500763068009002e00840238007001600d403280050046033c01580a3060e06540c5400981a2005c01680470dbe0024327801d007600f409089e4807b034402386df000e00f417c82f503e20b1408f8a2101363a4201ec0f5000d00ee18a8006803b019c43d4009805a001400b80d1008e1b7c0108007001600d4004803b00ce483c1dd85d105c60c5405c889f072a1f9c0f882bf144202d444284d7003900ee06880470dbe002c003802d00420b048808121023e026c01d824f0776097c176403b805a001c00280470042166c1dd82e3113d) (ReplayFast.packedGroup 5 0xcd48d384e3085a2224409915f06aa007413480a70a0201443fa864b002a1d8476a8f8503ca121430c401d800e005c33b84e309a60f7c002828b0536469c391868f026e220435489f50d81005e00380050046005c00e8773014e1aa40038084803b02ec27380090162001c2f0800f00020014145801d0a7a061430f816101b209d402c401d802e001c0048001004600cc21a829b000e134c347800f0012001414580fb05960f1c22483a3065e219406380de802f02ec27380090162001c34784d309fa178400080050516008c3fa864b235e14f400a81e507a2031c06c8fa702c2112430f89df11023ea481f92090df602443544015800a1fd40008f42801f001c002828b00461f74143400b8046001430387731e8d00260058009000e00141458023050e12dc3fa85d91e8e05c449584d280170024003800505161a3c25b803d014e1aa408b814309a500262f08007800e0014011800901220054002828b0046002c22d8305000e002404881990355002e0038023000a0024048828b064205240b481170d46459427087328013001414580230012002c3c6800f17ca05a427c86a2801f00140058009060a0a2c011845b0d3225dc27081aa8017002400380a700161a3425586d480170c143bc833b0fd63ea4011800b09de4be4373400b800a0a2c0cc815117c900262f885f91fe625fa003c00500461dcc047800500461dcc1458065053600ac00988670012001c2ec801c801300040028f4305163d2c3088641093a3cec22588d7074a1342003c00500461dcc7e48fcf1e8d00060048013006a000400381cb000a002a004c007000200240e58f208013001c0008005034207340e580230fea1dcc2da80910722519c837888b072e3852003c005000e0024005c7f51e4100260038f2100020014a6a80230ee6029c86e8007015e06342c18f1f1e2611d435486ad0baa0c1c190833b02921fc43a5813112a1001e0008573005a443c004800705921c34869848d0449001e003800904c20014000921f005a008c0578573045216e473c8547000a0a2c0118f4d001e3d1c79488790bae17644078802800f00240008573221e001490f802d004602bc1459133299a06c477d90e3059201340038f331e9a3b1c7a782290b7239e42b3866d08f6003c2988f47070205542e98826801300042b9910f005a002c00494cd1c4e04c4763400b85aa000416782af0ae6443c01691231d8e0864098801f111e389c45990cc801300240008573000a48b43074009859e00040f782d50ae616a413583150541001e0008573000a16ec2a380608003005c0058021000e00040738dc301c2002418a848f007e)) (q (ReplayFast.packedGroup 4 0x4400a800b0046149c0b084c1008a006c07f80191af604d414e80be8033005c009800d014e049a00bc011000e00040b9928b01ce005a008c01500160024003830f0002001401180b9002205cc163933902fa368c2e8810b0a4e15340408db51fd20f5c000812e8023006400a8009000a0a2c01180af00220b2402b81350bae138c0488f470fbe034c22484b70c26207a008c0130022003200cc0150012001401187730fea0b3405382c9015e211428f830702f2032200bc015000e0c3c0028023042a1f9c40a8da2802b00540038017040a004a00bc007017a00547dd867b0016000400b801905ce0b3405380370102049c07f4019800e00143fa80cb0449005e1028006802b001400780150fea00348208134802b00140078011014e002c14b8527002a27cc038828e802b001c0028009004602bc422878d024e147c75b8307255606ac2e888f68023029c0048007000a068c112400f800a0024027400b8016001c0f8830f015a3eec00c8011001200140278e4d02460034053878d018a3ada005c00703e20c3c0568d99042e3eec00c801100120014145802321ea1a540278e4d0fe6048c00680a70f1a08947f78ec1043a185435b4009800e05fc1098012800f001c0118287001e00240038001000a0a2c01184d30536005c303800b0cee) (q (ReplayFast.packedGroup 3 0x401e4003800200f40008065001200c40008065060e00ac00982f1000d00060018001014e02ca001c009000600c4347400380060004053800b15da073c399400b8002029c28f40038002029c004861f141618b2000c001000a008c048813480030024002802300020b4402e4001814e002c093878d0df20004112838d1d6e1c443858ec31d8a14d42ad800100060c4c09480ed1c1d000e00380b91ca606dc0fe808b26a6383c4288855004e1e6c84480a1000601fa005c009024e1e3411040098022005c0078009001a0064053878d1d6d00260078009000a008c048813513e601c44a54009800e02e40028009002e) (ReplayFast.packedGroup 1 0x4002801300ca0024003802300061a3c224861f062a002c0f7833126a240043078979035222042fe809c8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31294 : (runProg 6 (evenMask 217) (s31294,get4 s31294 0) p31294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h44 h64 h72 h76 h78 h80 h88 h103 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31294 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,Z4680,Z1114,Z1114⟩,⟨Z1962,(R Z5635 u106 106),Z1962,Z1962⟩,⟨Z2781,Z6696,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z173 72),Z3873,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1348,(R (R Z5262 u79 79) u96 96),Z1348,Z1348⟩,⟨Z2232,(R (R Z5730 u96 96) u103 103),Z2232,Z2232⟩,⟨Z2947,(R (R (R Z7107 u24 24) u28 28) u88 88),Z2947,Z2947⟩⟩,⟨⟨Z459,Z4354,Z459,Z459⟩,⟨Z1500,(R Z5401 u106 106),Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R Z5824 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u44 Z3066 44),(R (R Z7570 u24 24) u88 88),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z929,(R (R Z4535 u96 96) u112 112),Z929,Z929⟩,⟨Z1789,Z5523,Z1789,Z1789⟩,⟨Z2626,Z6196,Z2626,Z2626⟩,⟨Z3321,(R Z7795 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,(R Z4707 u112 112),Z1161,Z1161⟩,⟨Z1996,(R (R Z5658 u96 96) u112 112),Z1996,Z1996⟩,⟨Z2815,(R (R Z6825 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4198 u79 79),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1388,(R Z5284 u79 79),Z1388,Z1388⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5748 u96 96),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2983,(R (R Z7233 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z558,Z4410,Z558,Z558⟩,⟨(R u29 Z1556 29),Z5440,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R (R Z5844 u106 106) u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3104 u108 108),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z970,(R Z4570 u112 112),Z970,Z970⟩,⟨Z1824,Z5556,Z1824,Z1824⟩,⟨Z2663,Z6436,Z2663,Z2663⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1196 u88 88),(R Z5220 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2053 u8 8),(R Z5684 u103 103),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2846,(R Z6855 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z291 78),(R Z4230 u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1410,(R Z5302 u79 79),Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z5776,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3012,(R (R Z7339 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4471 u96 96),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5463 u96 96),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R Z5864 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3199,(R (R Z7675 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R (R Z4623 u103 103) u106 106),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1847,(R Z5578 u112 112),Z1847,Z1847⟩,⟨Z2680,(R Z6500 u28 28),Z2680,Z2680⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,(R (R Z5242 u79 79) u112 112),Z1307,Z1307⟩,⟨(R u44 Z2139 44),Z5706,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2888 u88 88),(R (R (R Z6971 u24 24) u28 28) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4280,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1473 29),(R (R Z5368 u96 96) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),(R Z5807 u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3037,(R (R Z7504 u24 24) u88 88),Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4506,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R Z5492 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2586 49),Z6024,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3260,(R (R Z7711 u28 28) u64 64),Z3260,Z3260⟩⟩,⟨⟨Z1042,(R (R Z4655 u106 106) u112 112),Z1042,Z1042⟩,⟨(R u109 Z1905 109),(R Z5606 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2762,Z6580,Z2762,Z2762⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1121 u24 24),Z4688,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1969,Z5639,Z1969,Z1969⟩,⟨Z2785,(R (R Z6719 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z180 72),Z3877,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1354,(R (R Z5266 u79 79) u96 96),Z1354,Z1354⟩,⟨(R Z2237 u108 108),(R (R Z5734 u96 96) u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2958,(R Z7171 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R u78 Z491 78),Z4366,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1505 29),(R Z5410 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),(R (R Z5829 u103 103) u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3083,(R (R Z7575 u24 24) u88 88),Z3083,Z3083⟩⟩,⟨⟨Z933,(R Z4540 u96 96),Z933,Z933⟩,⟨Z1811,(R Z5527 u112 112),Z1811,Z1811⟩,⟨Z2645,Z6216,Z2645,Z2645⟩,⟨Z3335,(R Z7836 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1171 u24 24),Z4722,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2031,(R Z5662 u96 96),Z2031,Z2031⟩,⟨Z2822,(R Z6829 u28 28),Z2822,Z2822⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4210 u79 79) u96 96),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1392,(R (R Z5288 u79 79) u103 103),Z1392,Z1392⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5753 u103 103),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R Z2993 u106 106),(R Z7286 u64 64),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4440 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),Z5445,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),(R Z5848 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z980,(R Z4595 u106 106),Z980,Z980⟩,⟨Z1828,(R Z5560 u103 103),Z1828,Z1828⟩,⟨Z2668,(R (R (R Z6451 u24 24) u28 28) u88 88),Z2668,Z2668⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1200,(R (R Z5227 u79 79) u103 103),Z1200,Z1200⟩,⟨Z2068,(R Z5689 u106 106),Z2068,Z2068⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6873 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z314,(R (R Z4236 u79 79) u112 112),Z314,Z314⟩,⟨Z1443,(R (R Z5306 u79 79) u112 112),Z1443,Z1443⟩,⟨(R u109 Z2318 109),(R (R Z5789 u103 103) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3022,(R Z7344 u28 28),Z3022,Z3022⟩⟩,⟨⟨(R Z745 u16 16),(R Z4486 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5478,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R Z5868 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3208,(R (R Z7683 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z1023,(R (R Z4631 u103 103) u112 112),Z1023,Z1023⟩,⟨Z1854,Z5588,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R Z6520 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1329 u28 28),(R (R Z5247 u79 79) u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u44 Z2150 44),(R (R Z5717 u96 96) u103 103),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2892 u88 88),(R Z6990 u28 28),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u72 Z392 72),Z4314,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1483 29),Z5376,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5811,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3043,(R (R Z7509 u24 24) u88 88),Z3043,Z3043⟩⟩,⟨⟨Z900,(R (R Z4521 u96 96) u103 103),Z900,Z900⟩,⟨Z1751,Z5497,Z1751,Z1751⟩,⟨(R u49 Z2590 49),(R (R Z6056 u24 24) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3292,Z7733,Z3292,Z3292⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4662 u106 106),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1931,Z5614,Z1931,Z1931⟩,⟨Z2769,(R Z6600 u64 64),Z2769,Z2769⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),(R Z4696 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1974,(R Z5644 u112 112),Z1974,Z1974⟩,⟨Z2795,(R (R Z6794 u24 24) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,(R Z5271 u79 79),Z1358,Z1358⟩,⟨Z2241,(R (R Z5738 u96 96) u112 112),Z2241,Z2241⟩,⟨Z2963,Z7205,Z2963,Z2963⟩⟩,⟨⟨(R u12 Z513 12),(R Z4394 u106 106),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5426 u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2506 113),(R Z5835 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3091,(R (R (R Z7633 u24 24) u28 28) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z942,(R Z4550 u96 96),Z942,Z942⟩,⟨Z1815,(R Z5538 u96 96),Z1815,Z1815⟩,⟨Z2650,(R Z6232 u64 64),Z2650,Z2650⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1186,(R (R Z5203 u79 79) u112 112),Z1186,Z1186⟩,⟨Z2036,(R Z5673 u106 106),Z2036,Z2036⟩,⟨Z2835,Z6839,Z2835,Z2835⟩⟩,⟨⟨(R u78 Z282 78),(R Z4218 u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1396,(R (R Z5292 u79 79) u106 106),Z1396,Z1396⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z5762 u103 103),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R Z2997 u106 106),Z7311,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4450 u112 112),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1590 93),Z5451,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,(R Z5853 u112 112),Z2522,Z2522⟩,⟨Z3158,(R (R Z7658 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z985,(R Z4602 u112 112),Z985,Z985⟩,⟨(R u44 Z1832 44),(R Z5568 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2672,(R (R Z6464 u24 24) u88 88),Z2672,Z2672⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1278,(R Z5232 u79 79),Z1278,Z1278⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5693 u112 112),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2869,Z6918,Z2869,Z2869⟩⟩,⟨⟨Z320,(R Z4242 u79 79),Z320,Z320⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5322 u112 112),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2323 109),(R Z5795 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3028,(R (R Z7352 u28 28) u64 64),Z3028,Z3028⟩⟩,⟨⟨Z750,(R Z4494 u112 112),Z750,Z750⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),Z5980,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3233 u64 64),(R Z7688 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1030,(R Z4638 u103 103),Z1030,Z1030⟩,⟨(R Z1865 u108 108),Z5595,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,Z6540,Z2734,Z2734⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3850,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1335,(R Z5252 u79 79),Z1335,Z1335⟩,⟨Z2161,(R Z5722 u96 96),Z2161,Z2161⟩,⟨(R u49 Z2907 49),(R (R Z7056 u24 24) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z406,Z4330,Z406,Z406⟩,⟨(R u93 Z1488 93),Z5386,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z5815,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3047,(R (R Z7521 u28 28) u64 64),Z3047,Z3047⟩⟩,⟨⟨Z908,(R (R Z4526 u96 96) u106 106),Z908,Z908⟩,⟨Z1761,(R Z5502 u112 112),Z1761,Z1761⟩,⟨(R u113 Z2604 113),Z6092,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7747 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4667 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,(R Z5626 u103 103),Z1945,Z1945⟩,⟨Z2773,Z6660,Z2773,Z2773⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,(R Z4702 u112 112),Z1146,Z1146⟩,⟨Z1983,Z5651,Z1983,Z1983⟩,⟨Z2803,(R (R Z6820 u24 24) u88 88),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z232 65),Z3886,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1380,(R (R Z5280 u79 79) u112 112),Z1380,Z1380⟩,⟨(R u44 Z2247 44),(R (R Z5743 u96 96) u112 112),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2970,(R (R Z7215 u24 24) u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u12 Z522 12),(R Z4402 u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5436 u106 106),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2510 113),(R Z5840 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3100,(R (R (R Z7638 u24 24) u28 28) u88 88),Z3100,Z3100⟩⟩,⟨⟨Z962,(R Z4561 u106 106),Z962,Z962⟩,⟨(R u44 Z1820 44),(R Z5546 u112 112),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2654,(R (R Z6404 u24 24) u88 88),Z2654,Z2654⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1192,(R (R Z5214 u79 79) u103 103),Z1192,Z1192⟩,⟨Z2044,Z5679,Z2044,Z2044⟩,⟨(R Z2839 u103 103),(R Z6847 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R (R Z4225 u79 79) u106 106),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1406,(R (R Z5296 u79 79) u106 106),Z1406,Z1406⟩,⟨(R u45 Z2301 45),(R Z5770 u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3004,(R (R Z7333 u24 24) u88 88),Z3004,Z3004⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4458,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z5456 u96 96) u103 103),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2527 49),Z5857,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3182 u64 64),(R (R Z7663 u24 24) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z992,Z4612,Z992,Z992⟩,⟨(R u44 Z1836 44),(R Z5572 u112 112),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2676,(R (R Z6484 u24 24) u88 88),Z2676,Z2676⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3822,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),(R Z5238 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z5700 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2877,Z6949,Z2877,Z2877⟩⟩,⟨⟨(R u72 Z332 72),(R Z4248 u79 79),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1469 29),(R Z5347 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),(R Z5799 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3032,(R (R Z7489 u24 24) u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4500,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1729,(R Z5488 u106 106),Z1729,Z1729⟩,⟨(R u49 Z2576 49),Z5996,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3245,(R Z7697 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4651 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1869 u108 108),(R (R Z5601 u96 96) u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2749,Z6560,Z2749,Z2749⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z3857,Z141,Z141⟩,⟨Z1343,(R Z5257 u79 79),Z1343,Z1343⟩,⟨(R u44 Z2199 44),(R (R Z5726 u96 96) u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u113 Z2933 113),Z7085,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4346,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),(R (R Z5392 u103 103) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),(R (R Z5820 u103 103) u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3052,Z7536,Z3052,Z3052⟩⟩,⟨⟨Z923,(R Z4531 u96 96),Z923,Z923⟩,⟨Z1770,(R Z5514 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2614 113),(R (R Z6185 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3317,Z7770,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4672 u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1954,(R Z5630 u103 103),Z1954,Z1954⟩,⟨Z2777,Z6676,Z2777,Z2777⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1117 u24 24),Z4683,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1963,(R Z5636 u106 106),Z1963,Z1963⟩,⟨Z2782,Z6704,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z174 72),Z3874,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1349,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1349,Z1349⟩,⟨Z2233,(R (R Z5731 u96 96) u103 103),Z2233,Z2233⟩,⟨Z2950,(R (R Z7116 u24 24) u88 88),Z2950,Z2950⟩⟩,⟨⟨(R u12 Z462 12),Z4358,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1501 29),(R Z5402 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z5825 u103 103),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3079,(R (R Z7572 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z930,(R (R Z4536 u96 96) u112 112),Z930,Z930⟩,⟨Z1799,(R Z5524 u103 103),Z1799,Z1799⟩,⟨Z2628,Z6200,Z2628,Z2628⟩,⟨Z3325,(R Z7807 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R Z4708 u112 112),Z1167,Z1167⟩,⟨Z1998,(R Z5659 u96 96),Z1998,Z1998⟩,⟨Z2817,(R (R Z6826 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4202 u79 79),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1389,(R (R (R Z5285 u79 79) u103 103) u106 106),Z1389,Z1389⟩,⟨(R u44 Z2253 44),(R Z5750 u96 96),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2985,(R (R Z7235 u24 24) u88 88),Z2985,Z2985⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4412,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1557 29),Z5441,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R (R Z5845 u106 106) u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7643 u24 24) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z971,(R Z4571 u112 112),Z971,Z971⟩,⟨Z1825,Z5557,Z1825,Z1825⟩,⟨Z2665,Z6440,Z2665,Z2665⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1197 u88 88),(R Z5221 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2054 u8 8),(R Z5685 u103 103),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2852,Z6857,Z2852,Z2852⟩⟩,⟨⟨Z292,(R Z4232 u79 79),Z292,Z292⟩,⟨Z1411,(R (R Z5303 u79 79) u112 112),Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R Z5780 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3017,(R (R Z7340 u24 24) u88 88),Z3017,Z3017⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z4472 u96 96),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5468 u112 112),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R Z5865 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3205,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3205,Z3205⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z4624 u103 103) u106 106),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1848,(R Z5579 u112 112),Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R Z6504 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1316,(R Z5243 u79 79),Z1316,Z1316⟩,⟨(R u44 Z2140 44),Z5707,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2889 u88 88),(R (R Z6973 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4286 u106 106),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1474 29),(R Z5372 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),(R Z5808 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3038,(R (R Z7506 u24 24) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4508,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R Z5493 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2587 49),(R Z6028 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3261,(R (R Z7722 u28 28) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4656 u106 106) u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R Z5607 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,Z6588,Z2763,Z2763⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,Z4692,Z1128,Z1128⟩,⟨Z1971,Z5640,Z1971,Z1971⟩,⟨Z2786,(R (R Z6736 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z186 72),Z3878,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1355,(R (R Z5267 u79 79) u96 96),Z1355,Z1355⟩,⟨(R Z2238 u108 108),(R (R Z5735 u96 96) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2959,(R (R Z7176 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R u78 Z502 78),Z4374,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1507 29),(R Z5411 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),(R (R Z5830 u103 103) u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3085,(R (R Z7576 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z934,(R Z4542 u96 96),Z934,Z934⟩,⟨(R Z1812 u103 103),(R Z5533 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2646,Z6220,Z2646,Z2646⟩,⟨Z3339,(R Z7839 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1172 u24 24),Z4724,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2032,(R Z5665 u106 106),Z2032,Z2032⟩,⟨Z2828,(R Z6830 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R (R Z4211 u79 79) u96 96),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1393,(R (R Z5289 u79 79) u103 103),Z1393,Z1393⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5754 u106 106),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2994,(R (R Z7308 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4442 u106 106),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1567 29),(R Z5447 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2519 113),(R Z5850 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7652 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z982,(R Z4596 u106 106),Z982,Z982⟩,⟨(R u44 Z1829 44),(R (R Z5561 u103 103) u112 112),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2669,(R (R (R Z6452 u24 24) u28 28) u88 88),Z2669,Z2669⟩,Z3462⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,⟨Z1254,(R (R Z5228 u79 79) u106 106),Z1254,Z1254⟩,⟨(R u72 Z2069 72),(R Z5690 u106 106),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6877 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z315,(R Z4238 u79 79),Z315,Z315⟩,⟨Z1448,(R Z5308 u79 79),Z1448,Z1448⟩,⟨(R u109 Z2319 109),(R (R Z5791 u103 103) u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3023,(R Z7345 u28 28),Z3023,Z3023⟩⟩,⟨⟨(R Z746 u16 16),(R Z4488 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5479,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z5869,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3209,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z1024,(R (R Z4632 u103 103) u112 112),Z1024,Z1024⟩,⟨Z1856,(R Z5590 u103 103),Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R Z6524 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3845,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1330 u28 28),(R Z5249 u79 79),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 Z2151 44),(R (R Z5718 u96 96) u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2893,(R (R Z6991 u28 28) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4318,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1484 93),(R Z5377 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z5812,Z2382,Z2382⟩,⟨Z3044,(R (R Z7510 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z901,(R (R Z4522 u96 96) u103 103),Z901,Z901⟩,⟨Z1754,(R Z5499 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2591 49),(R Z6060 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3295,Z7735,Z3295,Z3295⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4663 u106 106),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1936,(R Z5618 u106 106),Z1936,Z1936⟩,⟨Z2770,Z6608,Z2770,Z2770⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),(R Z4698 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1975,(R Z5645 u112 112),Z1975,Z1975⟩,⟨Z2796,(R (R Z6806 u24 24) u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1359,(R (R Z5272 u79 79) u112 112),Z1359,Z1359⟩,⟨(R u44 Z2243 44),(R Z5739 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2965,Z7206,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z517 12),(R Z4396 u106 106),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1533 93),(R Z5432 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R Z5836 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3093,(R (R (R Z7634 u24 24) u28 28) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z943,(R Z4551 u96 96),Z943,Z943⟩,⟨(R Z1817 u103 103),(R Z5539 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2651,(R (R Z6248 u24 24) u88 88),Z2651,Z2651⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1187,(R Z5209 u79 79),Z1187,Z1187⟩,⟨Z2038,(R Z5675 u112 112),Z2038,Z2038⟩,⟨(R Z2836 u103 103),Z6840,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z4222 u79 79) u103 103),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1401,(R (R (R Z5293 u79 79) u106 106) u112 112),Z1401,Z1401⟩,⟨(R u44 Z2263 44),(R (R Z5763 u103 103) u112 112),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R Z2998 u106 106),Z7314,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4451 u112 112),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1592 93),Z5452,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),(R Z5854 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3179 u64 64),(R (R (R Z7659 u24 24) u64 64) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z986,(R Z4603 u112 112),Z986,Z986⟩,⟨(R u44 Z1833 44),(R Z5569 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2673,(R (R Z6472 u24 24) u88 88),Z2673,Z2673⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),(R Z5233 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z5696,Z2083,Z2083⟩,⟨Z2871,(R (R Z6920 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z322 u8 8),(R Z4243 u79 79),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1464 u76 76) u96 96),Z5326,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u109 Z2325 109),(R Z5796 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3029,(R Z7376 u64 64),Z3029,Z3029⟩⟩,⟨⟨Z830,(R Z4495 u112 112),Z830,Z830⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5483 u103 103) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z5984 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3234 u64 64),(R Z7689 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1031,(R Z4640 u103 103),Z1031,Z1031⟩,⟨(R Z1866 u108 108),Z5596,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2736,Z6548,Z2736,Z2736⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3852,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1336,(R (R Z5253 u79 79) u112 112),Z1336,Z1336⟩,⟨Z2189,(R Z5723 u96 96),Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z7082,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4338 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1489 93),Z5387,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R (R Z5817 u103 103) u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3048,Z7522,Z3048,Z3048⟩⟩,⟨⟨Z920,(R (R Z4527 u96 96) u106 106),Z920,Z920⟩,⟨(R Z1762 u106 106),Z5504,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2605 113),(R Z6100 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7758 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4668 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,(R (R Z5627 u103 103) u112 112),Z1946,Z1946⟩,⟨Z2774,Z6664,Z2774,Z2774⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),(R Z4703 u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1984,(R Z5654 u96 96),Z1984,Z1984⟩,⟨Z2804,(R (R Z6821 u24 24) u88 88),Z2804,Z2804⟩⟩,⟨⟨(R Z244 u77 77),(R Z3942 u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1381 u28 28),(R Z5281 u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 Z2248 44),(R (R Z5744 u96 96) u112 112),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2973,(R (R (R Z7227 u24 24) u28 28) u88 88),Z2973,Z2973⟩⟩,⟨⟨Z525,(R Z4403 u112 112),Z525,Z525⟩,⟨Z1553,Z5437,Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R Z5841 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3101 u108 108),(R (R (R Z7639 u24 24) u28 28) u88 88),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z967,(R Z4563 u106 106),Z967,Z967⟩,⟨Z1821,(R Z5552 u106 106),Z1821,Z1821⟩,⟨Z2659,Z6416,Z2659,Z2659⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1193,(R (R Z5215 u79 79) u106 106),Z1193,Z1193⟩,⟨Z2047,(R (R Z5680 u103 103) u106 106),Z2047,Z2047⟩,⟨Z2840,Z6848,Z2840,Z2840⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z4226 u79 79) u106 106),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1407,(R (R Z5297 u79 79) u106 106),Z1407,Z1407⟩,⟨(R u45 Z2304 45),(R Z5771 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3005,(R (R Z7334 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4462,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z5457 u96 96) u106 106),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),Z5860,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3183,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z993,Z4616,Z993,Z993⟩,⟨Z1837,Z5573,Z1837,Z1837⟩,⟨Z2677,(R (R Z6488 u24 24) u88 88),Z2677,Z2677⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z5701 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2878,Z6950,Z2878,Z2878⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4250 u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1470 29),(R Z5358 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R Z5800 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3033,(R (R (R Z7501 u24 24) u28 28) u88 88),Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4501,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1730,(R (R Z5489 u106 106) u112 112),Z1730,Z1730⟩,⟨(R u49 Z2577 49),Z6008,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3246,(R Z7699 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4652 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1870 u108 108),(R (R Z5603 u96 96) u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2750,Z6564,Z2750,Z2750⟩,Z3566⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3861,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1344,(R (R Z5259 u79 79) u96 96),Z1344,Z1344⟩,⟨Z2209,(R (R (R Z5727 u96 96) u103 103) u112 112),Z2209,Z2209⟩,⟨(R u113 Z2939 113),Z7086,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4350 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),(R Z5397 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2396 45),(R (R Z5821 u103 103) u106 106),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3054,Z7553,Z3054,Z3054⟩⟩,⟨⟨Z924,(R Z4532 u96 96),Z924,Z924⟩,⟨Z1786,Z5515,Z1786,Z1786⟩,⟨(R u113 Z2615 113),(R (R Z6187 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3318,(R Z7775 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z1091,(R Z4674 u112 112),Z1091,Z1091⟩,⟨Z1956,(R Z5632 u106 106),Z1956,Z1956⟩,⟨Z2778,Z6680,Z2778,Z2778⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1118 u24 24),Z4684,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1967,(R Z5637 u106 106),Z1967,Z1967⟩,⟨Z2783,(R Z6708 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z177,Z3875,Z177,Z177⟩,⟨Z1350,(R (R Z5264 u79 79) u96 96),Z1350,Z1350⟩,⟨Z2235,(R (R Z5732 u96 96) u106 106),Z2235,Z2235⟩,⟨Z2952,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z473 12),Z4360,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1502 29),(R Z5403 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5826 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3080,(R (R Z7573 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z931,(R Z4537 u96 96),Z931,Z931⟩,⟨Z1800,(R Z5525 u106 106),Z1800,Z1800⟩,⟨Z2635,Z6204,Z2635,Z2635⟩,⟨Z3327,(R Z7811 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨(R Z1169 u24 24),Z4716,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2001,(R Z5660 u96 96),Z2001,Z2001⟩,⟨Z2818,(R (R Z6827 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R Z270 u8 8),(R Z4206 u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1390,(R (R Z5286 u79 79) u103 103),Z1390,Z1390⟩,⟨(R u44 Z2254 44),(R Z5751 u96 96),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2987,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4426 u96 96),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1564 29),Z5442,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R (R Z5846 u106 106) u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7644 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z972,(R Z4572 u112 112),Z972,Z972⟩,⟨(R u44 Z1826 44),Z5558,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2666,Z6444,Z2666,Z2666⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1198 u88 88),(R (R Z5224 u79 79) u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2055 u8 8),(R Z5687 u106 106),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6862 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4234 u79 79) u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1412,(R (R Z5304 u79 79) u112 112),Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z5781 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3018,(R (R Z7341 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u78 Z715 78),Z4474,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5474 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R Z5866 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3206,(R (R Z7678 u24 24) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z1017,(R Z4628 u103 103),Z1017,Z1017⟩,⟨Z1850,(R Z5580 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R Z6512 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1327,(R Z5244 u79 79),Z1327,Z1327⟩,⟨Z2144,(R (R Z5710 u96 96) u106 106),Z2144,Z2144⟩,⟨(R Z2890 u88 88),(R (R Z6976 u24 24) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4288 u106 106),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1476 29),Z5373,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2363 109),(R Z5809 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3041,(R (R Z7507 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z883,(R Z4514 u96 96),Z883,Z883⟩,⟨Z1737,(R Z5494 u112 112),Z1737,Z1737⟩,⟨(R u49 Z2588 49),Z6036,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3263,(R (R Z7731 u28 28) u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4659 u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1920 u103 103),(R Z5610 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2764,Z6592,Z2764,Z2764⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,(R Z4694 u112 112),Z1139,Z1139⟩,⟨Z1972,Z5641,Z1972,Z1972⟩,⟨Z2787,(R (R Z6752 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z191 u76 76),Z3879,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1356,(R Z5268 u79 79),Z1356,Z1356⟩,⟨(R Z2239 u108 108),(R (R Z5736 u96 96) u106 106),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2961,(R (R Z7203 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4378 u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1509 29),Z5414,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2498 49),(R (R Z5831 u103 103) u112 112),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3087,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z936,(R Z4543 u96 96),Z936,Z936⟩,⟨(R Z1813 u103 103),(R (R Z5535 u96 96) u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2647,Z6224,Z2647,Z2647⟩,⟨Z3341,(R Z7845 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1173 u24 24),Z4726,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2033,(R Z5667 u112 112),Z2033,Z2033⟩,⟨Z2831,(R Z6833 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4212 u79 79) u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1394,(R (R Z5290 u79 79) u103 103),Z1394,Z1394⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5757,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z2995 u106 106),(R Z7309 u28 28),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4444 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1568 29),Z5448,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2520 113),(R Z5851 u106 106),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7654 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z983,Z4598,Z983,Z983⟩,⟨Z1830,(R Z5566 u106 106),Z1830,Z1830⟩,⟨Z2670,(R (R Z6456 u24 24) u88 88),Z2670,Z2670⟩,Z3463⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨(R u29 Z1255 29),(R Z5229 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2072 72),(R Z5691 u106 106),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2867,Z6887,Z2867,Z2867⟩⟩,⟨⟨Z317,(R Z4239 u79 79),Z317,Z317⟩,⟨Z1454,(R Z5310 u79 79),Z1454,Z1454⟩,⟨(R u109 Z2320 109),(R Z5792 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3024,(R Z7347 u28 28),Z3024,Z3024⟩⟩,⟨⟨(R Z747 u16 16),Z4492,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5480,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z5872,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3211,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z1025,(R Z4634 u103 103),Z1025,Z1025⟩,⟨Z1860,(R Z5591 u106 106),Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z6535,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1331 u28 28),(R (R Z5250 u79 79) u103 103),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u44 Z2152 44),(R (R Z5720 u96 96) u112 112),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u49 Z2895 49),(R Z7035 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4322,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1485 93),(R Z5383 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z5813,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3045,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z906,(R (R Z4523 u96 96) u103 103),Z906,Z906⟩,⟨(R Z1759 u106 106),(R Z5500 u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2602 113),Z6080,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3301,(R Z7740 u64 64),Z3301,Z3301⟩⟩,⟨⟨Z1065,(R Z4664 u106 106),Z1065,Z1065⟩,⟨Z1937,(R Z5620 u112 112),Z1937,Z1937⟩,⟨Z2771,Z6620,Z2771,Z2771⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),(R Z4699 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1976,(R Z5646 u112 112),Z1976,Z1976⟩,⟨Z2797,(R (R (R Z6818 u24 24) u28 28) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z226 65),Z3884,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1360,(R (R Z5277 u79 79) u103 103),Z1360,Z1360⟩,⟨(R u44 Z2245 44),(R Z5741 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2967,Z7212,Z2967,Z2967⟩⟩,⟨⟨(R u12 Z518 12),Z4400,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5434,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2508 113),(R (R Z5838 u106 106) u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3096,(R (R (R Z7635 u24 24) u28 28) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z959,(R Z4552 u96 96),Z959,Z959⟩,⟨Z1818,(R Z5540 u96 96),Z1818,Z1818⟩,⟨Z2652,Z6260,Z2652,Z2652⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1190,(R (R Z5211 u79 79) u96 96),Z1190,Z1190⟩,⟨Z2041,Z5676,Z2041,Z2041⟩,⟨(R Z2837 u103 103),Z6842,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4223 u79 79) u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1402,(R (R Z5294 u79 79) u106 106),Z1402,Z1402⟩,⟨(R u45 Z2297 45),(R Z5768 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2999,(R (R Z7320 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z4452 u112 112),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1594 93),Z5453,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2524 49),(R Z5855 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3180 u64 64),(R (R Z7661 u24 24) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z988,(R Z4604 u112 112),Z988,Z988⟩,⟨Z1834,(R Z5570 u106 106),Z1834,Z1834⟩,⟨Z2674,(R (R Z6476 u24 24) u88 88),Z2674,Z2674⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),(R Z5234 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),(R Z5698 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2872,(R (R Z6947 u24 24) u88 88),Z2872,Z2872⟩⟩,⟨⟨(R Z323 u8 8),(R Z4244 u79 79),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1465 u76 76) u96 96),(R Z5335 u112 112),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z5797 u106 106) u112 112),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3030,(R Z7391 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4496 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R Z5484 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R Z5988 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3235 u64 64),(R Z7691 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1035,(R Z4642 u103 103),Z1035,Z1035⟩,⟨Z1867,(R Z5599 u96 96),Z1867,Z1867⟩,⟨Z2742,Z6552,Z2742,Z2742⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,(R Z5255 u79 79),Z1341,Z1341⟩,⟨(R u44 Z2197 44),(R Z5724 u96 96),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2927 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4342 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z5388,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2393 45),(R (R (R Z5818 u103 103) u106 106) u112 112),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3049,Z7529,Z3049,Z3049⟩⟩,⟨⟨Z921,(R (R Z4528 u96 96) u106 106),Z921,Z921⟩,⟨(R Z1763 u106 106),Z5507,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2612 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7762 u64 64),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4670 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R Z5628 u103 103),Z1948,Z1948⟩,⟨Z2775,Z6668,Z2775,Z2775⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,(R Z4704 u112 112),Z1148,Z1148⟩,⟨Z1987,(R (R Z5655 u96 96) u103 103),Z1987,Z1987⟩,⟨Z2807,(R (R Z6823 u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨Z247,Z3963,Z247,Z247⟩,⟨(R Z1382 u28 28),(R Z5282 u79 79),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z5745 u96 96) u112 112),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2976,(R (R Z7230 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z531,(R Z4404 u112 112),Z531,Z531⟩,⟨(R u29 Z1554 29),(R Z5438 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R Z5842 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3102 u108 108),(R (R (R Z7640 u24 24) u28 28) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z968,(R Z4564 u106 106),Z968,Z968⟩,⟨Z1822,(R Z5554 u112 112),Z1822,Z1822⟩,⟨Z2660,Z6428,Z2660,Z2660⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1194,(R Z5216 u79 79),Z1194,Z1194⟩,⟨Z2051,(R Z5681 u103 103),Z2051,Z2051⟩,⟨Z2841,Z6850,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4227 u79 79) u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1408,(R (R Z5298 u79 79) u112 112),Z1408,Z1408⟩,⟨(R u45 Z2305 45),(R Z5772 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3006,(R (R Z7335 u24 24) u88 88),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4469 u96 96),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5459 u96 96) u112 112),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),Z5862,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3195,(R (R Z7673 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z999,Z4618,Z999,Z999⟩,⟨(R u44 Z1838 44),Z5575,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2678,(R (R (R Z6489 u24 24) u64 64) u88 88),Z2678,Z2678⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1299 93),(R (R Z5240 u79 79) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z5703,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2880,Z6956,Z2880,Z2880⟩⟩,⟨⟨(R u72 Z380 72),(R Z4252 u79 79),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1471 29),(R (R Z5365 u96 96) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),(R Z5801 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3034,(R (R Z7502 u24 24) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4502,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,(R Z5490 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2578 49),Z6016,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3258,(R (R Z7704 u28 28) u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z1040 u88 88),(R (R Z4653 u106 106) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1871,(R Z5604 u96 96),Z1871,Z1871⟩,⟨Z2753,(R Z6568 u64 64),Z2753,Z2753⟩,Z3572⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3866,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1345,(R (R (R Z5260 u79 79) u96 96) u103 103),Z1345,Z1345⟩,⟨Z2229,(R (R Z5728 u96 96) u103 103),Z2229,Z2229⟩,⟨Z2942,Z7089,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),(R Z4351 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1497 93),(R (R Z5398 u106 106) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2397 45),(R (R Z5822 u103 103) u106 106),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u44 Z3055 44),Z7562,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z926,(R (R Z4533 u96 96) u112 112),Z926,Z926⟩,⟨Z1787,(R Z5516 u112 112),Z1787,Z1787⟩,⟨(R u113 Z2616 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3319,Z7782,Z3319,Z3319⟩⟩,⟨⟨Z1095,(R Z4675 u112 112),Z1095,Z1095⟩,⟨Z1957,(R (R Z5633 u106 106) u112 112),Z1957,Z1957⟩,⟨Z2779,(R Z6688 u64 64),Z2779,Z2779⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3645,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1119 u24 24),Z4686,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1968,(R Z5638 u112 112),Z1968,Z1968⟩,⟨Z2784,(R Z6712 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z179 72),Z3876,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1353,(R (R Z5265 u79 79) u96 96),Z1353,Z1353⟩,⟨(R Z2236 u108 108),(R (R (R Z5733 u96 96) u106 106) u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2953,(R (R Z7127 u28 28) u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z475 12),Z4362,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1504 29),(R Z5408 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),(R (R Z5828 u103 103) u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3082,(R (R Z7574 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z932,(R Z4539 u96 96),Z932,Z932⟩,⟨Z1801,Z5526,Z1801,Z1801⟩,⟨Z2641,Z6212,Z2641,Z2641⟩,⟨Z3331,(R Z7814 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3699,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1170 u24 24),Z4718,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2030,(R Z5661 u96 96),Z2030,Z2030⟩,⟨Z2820,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4208 u79 79),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1391,(R (R (R Z5287 u79 79) u103 103) u112 112),Z1391,Z1391⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5752 u96 96),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2990,Z7284,Z2990,Z2990⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4428 u96 96),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1565 29),(R Z5443 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2517 113),(R Z5847 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7646 u24 24) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z979,(R Z4592 u103 103),Z979,Z979⟩,⟨(R u44 Z1827 44),(R (R Z5559 u103 103) u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2667,(R (R (R Z6449 u24 24) u28 28) u88 88),Z2667,Z2667⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1199 u88 88),(R Z5226 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2056 u8 8),(R (R Z5688 u106 106) u112 112),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6869,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z300,(R (R Z4235 u79 79) u112 112),Z300,Z300⟩,⟨Z1441,(R (R Z5305 u79 79) u112 112),Z1441,Z1441⟩,⟨(R u109 Z2316 109),(R Z5782 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3020,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3020,Z3020⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4484 u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5476 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R Z5867 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3207,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z1019,(R (R Z4630 u103 103) u112 112),Z1019,Z1019⟩,⟨Z1851,Z5584,Z1851,Z1851⟩,⟨(R u113 Z2713 113),(R Z6516 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1328 u28 28),(R Z5245 u79 79),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2146,(R (R Z5712 u96 96) u112 112),Z2146,Z2146⟩,⟨(R Z2891 u88 88),(R (R (R Z6981 u24 24) u64 64) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4294 u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1477 29),(R Z5375 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5810 u112 112),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3042,(R (R Z7508 u24 24) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z894,(R Z4516 u96 96),Z894,Z894⟩,⟨Z1750,Z5495,Z1750,Z1750⟩,⟨(R u49 Z2589 49),Z6052,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3291,(R (R Z7732 u28 28) u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4660 u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1924,(R Z5612 u112 112),Z1924,Z1924⟩,⟨Z2768,Z6596,Z2768,Z2768⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,(R Z4695 u112 112),Z1140,Z1140⟩,⟨Z1973,(R Z5643 u112 112),Z1973,Z1973⟩,⟨Z2789,(R (R Z6767 u24 24) u88 88),Z2789,Z2789⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨Z1357,(R (R Z5270 u79 79) u106 106),Z1357,Z1357⟩,⟨(R Z2240 u108 108),(R (R Z5737 u96 96) u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2962,(R Z7204 u28 28),Z2962,Z2962⟩⟩,⟨⟨Z512,(R Z4392 u103 103),Z512,Z512⟩,⟨(R u93 Z1531 93),(R Z5424 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z5832 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3089,(R (R Z7587 u28 28) u64 64),Z3089,Z3089⟩⟩,⟨⟨Z941,(R Z4544 u96 96),Z941,Z941⟩,⟨(R Z1814 u103 103),(R (R Z5537 u96 96) u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2649,Z6228,Z2649,Z2649⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1174,Z4732,Z1174,Z1174⟩,⟨Z2035,(R Z5672 u103 103),Z2035,Z2035⟩,⟨(R Z2834 u103 103),(R (R Z6838 u28 28) u64 64),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4215 u79 79),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1395,(R (R Z5291 u79 79) u103 103),Z1395,Z1395⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z5761 u103 103) u106 106),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R Z2996 u106 106),Z7310,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4448,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1569 29),(R Z5449 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),(R Z5852 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7655 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z984,Z4600,Z984,Z984⟩,⟨Z1831,(R (R Z5567 u106 106) u112 112),Z1831,Z1831⟩,⟨Z2671,(R (R Z6460 u24 24) u88 88),Z2671,Z2671⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1261 29),(R (R Z5230 u79 79) u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u72 Z2075 72),(R Z5692 u106 106),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2868,Z6903,Z2868,Z2868⟩⟩,⟨⟨Z318,(R Z4240 u79 79),Z318,Z318⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5312 u79 79),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2322 109),(R Z5793 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3026,(R Z7349 u28 28),Z3026,Z3026⟩⟩,⟨⟨(R Z748 u16 16),(R Z4493 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5481 u103 103) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z5964,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3228,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z1029,(R Z4636 u103 103),Z1029,Z1029⟩,⟨Z1863,(R Z5593 u112 112),Z1863,Z1863⟩,⟨Z2731,Z6536,Z2731,Z2731⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1333 u28 28),(R (R Z5251 u79 79) u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2156,(R Z5721 u96 96),Z2156,Z2156⟩,⟨(R u49 Z2901 49),Z7054,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4326 u96 96),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1486 93),(R Z5385 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),Z5814,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3046,(R Z7513 u28 28),Z3046,Z3046⟩⟩,⟨⟨Z907,(R (R Z4524 u96 96) u103 103),Z907,Z907⟩,⟨(R Z1760 u106 106),(R Z5501 u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2603 113),Z6084,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R Z3311 u112 112),Z7742,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4666 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R Z5625 u103 103) u106 106),Z1943,Z1943⟩,⟨Z2772,Z6656,Z2772,Z2772⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),(R Z4700 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1982,Z5650,Z1982,Z1982⟩,⟨Z2801,(R (R Z6819 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z227 65),Z3885,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1374,(R (R Z5278 u79 79) u106 106),Z1374,Z1374⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5742 u96 96),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2968,Z7213,Z2968,Z2968⟩⟩,⟨⟨(R u12 Z519 12),(R Z4401 u112 112),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1535 93),(R Z5435 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R Z5839 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3099 u108 108),(R (R (R Z7637 u24 24) u28 28) u88 88),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z960,(R Z4558 u103 103),Z960,Z960⟩,⟨Z1819,(R Z5544 u106 106),Z1819,Z1819⟩,⟨Z2653,(R (R Z6356 u24 24) u88 88),Z2653,Z2653⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1191,(R Z5213 u79 79),Z1191,Z1191⟩,⟨Z2042,Z5677,Z2042,Z2042⟩,⟨(R Z2838 u103 103),Z6843,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4224 u79 79) u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1404,(R (R Z5295 u79 79) u106 106),Z1404,Z1404⟩,⟨(R u45 Z2299 45),(R (R Z5769 u106 106) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3000,(R (R (R Z7332 u24 24) u28 28) u88 88),Z3000,Z3000⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4456,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5455 u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2525 49),(R Z5856 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3181 u64 64),(R (R Z7662 u24 24) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z989,Z4608,Z989,Z989⟩,⟨(R u44 Z1835 44),(R Z5571 u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2675,(R (R Z6480 u24 24) u88 88),Z2675,Z2675⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),(R (R Z5236 u79 79) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2107,(R Z5699 u112 112),Z2107,Z2107⟩,⟨Z2874,(R Z6948 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u72 Z329 72),(R Z4246 u79 79),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1468 29),Z5343,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R Z5798 u106 106),Z2329,Z2329⟩,⟨Z3031,(R Z7397 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4498,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R Z5485 u103 103),Z1723,Z1723⟩,⟨Z2575,Z5992,Z2575,Z2575⟩,⟨Z3242,(R (R Z7696 u28 28) u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z1036 u88 88),(R Z4644 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1868 u108 108),(R (R Z5600 u96 96) u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2748,Z6556,Z2748,Z2748⟩,Z3563⟩⟩,⟨⟨⟨Z139,Z3855,Z139,Z139⟩,⟨Z1342,(R Z5256 u79 79),Z1342,Z1342⟩,⟨(R u44 Z2198 44),(R (R (R Z5725 u96 96) u103 103) u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2928 113),(R Z7084 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4344 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1492 93),Z5389,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),(R (R Z5819 u103 103) u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3050,Z7533,Z3050,Z3050⟩⟩,⟨⟨Z922,(R Z4530 u96 96),Z922,Z922⟩,⟨Z1765,(R Z5510 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2613 113),Z6136,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7767 u64 64),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4671 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1949,(R Z5629 u103 103),Z1949,Z1949⟩,⟨Z2776,(R Z6672 u64 64),Z2776,Z2776⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1160,(R Z4706 u112 112),Z1160,Z1160⟩,⟨Z1993,(R (R Z5656 u96 96) u106 106),Z1993,Z1993⟩,⟨Z2810,(R (R Z6824 u24 24) u88 88),Z2810,Z2810⟩⟩,⟨⟨Z266,(R Z4194 u79 79),Z266,Z266⟩,⟨(R Z1383 u28 28),(R Z5283 u79 79),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R (R Z5746 u96 96) u112 112),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2979,(R (R Z7232 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z554,Z4406,Z554,Z554⟩,⟨(R u29 Z1555 29),Z5439,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3103 u108 108),(R (R (R Z7641 u24 24) u28 28) u88 88),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z969,Z4568,Z969,Z969⟩,⟨(R u44 Z1823 44),Z5555,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2662,Z6432,Z2662,Z2662⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1195 u88 88),(R (R Z5217 u79 79) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2052 u8 8),(R (R Z5682 u103 103) u112 112),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2843,Z6851,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4228 u79 79) u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1409,(R Z5301 u79 79),Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R Z5774 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3009,(R (R Z7337 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4470 u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5460 u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2531 49),(R Z5863 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3198,(R (R Z7674 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z1005,Z4620,Z1005,Z1005⟩,⟨Z1845,(R Z5577 u112 112),Z1845,Z1845⟩,⟨Z2679,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2679,Z2679⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1304,(R Z5241 u79 79),Z1304,Z1304⟩,⟨(R Z2133 u106 106),Z5705,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2883,(R (R Z6959 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4277,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1472 29),(R (R Z5366 u96 96) u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2334 45),(R Z5802 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3035,(R (R Z7503 u24 24) u88 88),Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4505,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,(R Z5491 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2579 49),Z6020,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3259,(R Z7707 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z4654 u106 106) u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5605 u96 96),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2754,Z6572,Z2754,Z2754⟩,Z3574⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3868,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1347,(R (R (R Z5261 u79 79) u96 96) u106 106),Z1347,Z1347⟩,⟨Z2230,(R (R Z5729 u96 96) u103 103),Z2230,Z2230⟩,⟨Z2946,Z7093,Z2946,Z2946⟩⟩,⟨⟨(R Z455 u77 77),(R Z4352 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5399 u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2398 45),(R (R Z5823 u103 103) u112 112),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u44 Z3060 44),(R (R (R Z7567 u24 24) u28 28) u88 88),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z927,(R (R Z4534 u96 96) u112 112),Z927,Z927⟩,⟨Z1788,(R Z5521 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2617 113),(R Z6192 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3320,(R Z7786 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z1101,(R Z4676 u112 112),Z1101,Z1101⟩,⟨Z1960,(R Z5634 u106 106),Z1960,Z1960⟩,⟨Z2780,Z6692,Z2780,Z2780⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31294 ok31294)
