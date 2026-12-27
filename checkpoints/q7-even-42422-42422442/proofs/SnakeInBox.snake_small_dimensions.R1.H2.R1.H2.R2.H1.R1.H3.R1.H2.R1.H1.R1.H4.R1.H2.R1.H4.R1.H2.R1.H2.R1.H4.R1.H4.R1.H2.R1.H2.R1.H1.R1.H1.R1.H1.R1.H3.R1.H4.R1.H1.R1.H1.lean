import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s39315 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 1949806) (lf 57349)) (node (lf 101715094462613) (lf 5235040320) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 7822203199355556839452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 9298113875234985246772) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 79791760533807327459983364) (lf 3260741) (lf 118760544075846) (lf 79791760533807327459983364)) (node (lf 8412526040113757855906) (lf 7895891089861657165840) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705601592) (lf 7527082316872943042590) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12987084341976450695256) (lf 14227767374) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452171) (lf 9664315408) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 7896107275837910876200) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 8560262102494514708488) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516339626131) (lf 1134996726899245086) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170899) (lf 819738699360550936) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771155) (lf 9297969756748374245422) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727329415253) (lf 90170020102166) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 7305658340891777351716) (lf 7158066364012550996100)) (node (lf 1279055281468375052) (lf 112155421147203) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 101716973658265) (lf 7896026204447548293148) (lf 101716973658265) (lf 101716973658265)) (node (lf 778323) (lf 954863182198456374) (lf 778323) (lf 778323))) (node (node (lf 110512261111941) (lf 3457359) (lf 130857453863016) (lf 110512261111941)) (node (lf 127005875298439) (lf 9297870661063897497616) (lf 127005875298439) (lf 127005875298439)) (node (lf 112713432342661) (lf 963857187447767070) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 81372987424776) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365067) (lf 774708756306296856) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304812884109) (lf 85772107743256) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 7822203208151649861676) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 140746884644876) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230218758660702340) (lf 94562295316515) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740197) (lf 112160387203096) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 7822320302841473335342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298262528114529304756) (lf 118757322850326) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11074117765) (lf 3522847) (lf 130853024677926) (lf 11074117765)) (node (lf 1288081174635470862) (lf 639043) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1548349) (lf 954848888547295260) (lf 1548349) (lf 1548349)) (node (lf 6241820749) (lf 13690830912) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3391835) (lf 13624254603) (lf 13624254603)) (node (lf 57727112241161) (lf 774698305979777040) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 123155906297886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 134149546344456) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973577) (lf 1134996726496591896) (lf 1140973577) (lf 1140973577)) (node (lf 105015105872015) (lf 7527028270378879615000) (lf 105015105872015) (lf 105015105872015)) (node (lf 990904631520952460) (lf 7896026213243641315372) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127590605) (lf 118756785979406) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615582834823) (lf 95668450885678) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759972) (lf 711654507326717980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 117659421818926) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020102025498824769596) (lf 118758396592166) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 130854232637496) (lf 9597689991)) (node (lf 1351717) (lf 15033983072) (lf 1351717) (lf 1351717)) (node (lf 1135011022027194524) (lf 7895963155152276619294) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1826911) (lf 16912449600) (lf 1826911) (lf 1826911))) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447402121) (lf 819734301314039824) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 6715425583125804515368) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274567) (lf 101164197019656) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161207443) (lf 774708756708950046) (lf 14161207443) (lf 14161207443)) (node (lf 532527) (lf 783709902341521432) (lf 532527) (lf 532527)) (node (lf 16309215443) (lf 112161729380396) (lf 16309215443) (lf 16309215443)) (node (lf 909417) (lf 134150351650836) (lf 909417) (lf 909417))) (node (node (lf 1253401) (lf 1008905279020490804) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 9297915703657241051164) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 12080119860) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248936159) (lf 118760409858116) (lf 17248936159) (lf 17248936159))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 127557845188696) (lf 1204357)) (node (lf 119309428007063) (lf 123151745310784) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772813337) (lf 9297942725255005323292) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441666201) (lf 138550545711156) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 79791760605869320014209028) (lf 3211591) (lf 134153707094086) (lf 79791760605869320014209028)) (node (lf 1368103) (lf 6346382602065745772560) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 98966650126366) (lf 680003) (lf 680003)) (node (lf 141302345490649) (lf 15033172046) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 123154966773776) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 1008898681950814248) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282128667113555558440) (lf 81373255860236) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516339658901) (lf 92369916002344) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308920467) (lf 9297978751853001097240) (lf 16308920467) (lf 16308920467)) (node (lf 134705007239381) (lf 7896026214343152943150) (lf 134705007239381) (lf 134705007239381)) (node (lf 13724936101521842143284) (lf 118757322850326) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 2483101701) (lf 3277077) (lf 8560118002699601379364) (lf 2483101701)) (node (lf 10478164998020038557708) (lf 1008918473160097859) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 101717040758936) (lf 85767141982236) (lf 101717040758936) (lf 101717040758936)) (node (lf 1827037) (lf 116560447045686) (lf 1827037) (lf 1827037))) (node (node (lf 110512261243017) (lf 3424597) (lf 134156257230956) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 756683906530738192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117111747289221) (lf 7822320294045380313118) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 6124994647185017716744) (lf 1990887) (lf 1990887))) (node (node (lf 96217938927759) (lf 878301993096364056) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877763674252) (lf 6641539518842936737816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 9297942734051098345516) (lf 59928551661581) (lf 59928551661581)) (node (lf 1071986469458493610) (lf 82472901722126) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650343447) (lf 918841537910636588) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573461) (lf 10201186328) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106488855) (lf 7822338317239982850094) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798700558169410289718) (lf 91270471270436) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 9003056034351061729318) (lf 13221798021)) (node (lf 122056462221454) (lf 1008922877850550356) (lf 122056462221454) (lf 122056462221454)) (node (lf 8389140541) (lf 116558702215196) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 123151745400896) (lf 6241755165) (lf 6241755165))) (node (node (lf 909820592747806859) (lf 3539291) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 31338833158153) (lf 783705504295010320) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023044231) (lf 774711499179786280) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 6789140484234552836104) (lf 6778560549) (lf 6778560549))) (node (node (lf 79724123619464) (lf 810737553593761820) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071952929991475342) (lf 6420241640352802766872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097415308) (lf 94563235004460) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135037413930598604) (lf 134149948997646) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 118208171532435) (lf 11677319203) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 7895918118056491204636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 138550143057966) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719069) (lf 140748629475366) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 108864805060676) (lf 10134610055)) (node (lf 88255274414891845003001860) (lf 16912449603) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592287) (lf 7527046288075924013086) (lf 4362592287) (lf 4362592287)) (node (lf 6376054863) (lf 116561655005256) (lf 6376054863) (lf 6376054863))) (node (node (lf 95118293049483) (lf 3482023) (lf 95118293049483) (lf 95118293049483)) (node (lf 128105521160329) (lf 918813493921579024) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745161) (lf 98967321215016) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 7969876220142187741192) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465171) (lf 86865915412510) (lf 29139004465171) (lf 29139004465171)) (node (lf 368681) (lf 8264925054926368129048) (lf 368681) (lf 368681)) (node (lf 1744981) (lf 1135001672419491884) (lf 1744981) (lf 1744981)) (node (lf 1056877) (lf 91269397528596) (lf 1056877) (lf 1056877))) (node (node (lf 31337759301641) (lf 1135006073083625524) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669463) (lf 774704902110019612) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 8265042163909842763828) (lf 48934106603593) (lf 48934106603593)) (node (lf 140753999085758) (lf 140750642741316) (lf 140753999085758) (lf 140753999085758))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 135254426697816) (lf 1204359)) (node (lf 119309428007049) (lf 1597504) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953542185) (lf 7527082315773431414812) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622395033) (lf 963870381587300406) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 92919001325703) (lf 3375437) (lf 9445777909713082318918) (lf 92919001325703)) (node (lf 100617059377319) (lf 6346391609265000529936) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 819741998834958366) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942040) (lf 123159530176596) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 25840603766799) (lf 107212048023568) (lf 25840603766799) (lf 25840603766799)) (node (lf 7315234829) (lf 6346382606463792283672) (lf 7315234829) (lf 7315234829)) (node (lf 1663051) (lf 123156577386536) (lf 1663051) (lf 1663051)) (node (lf 128108541542568) (lf 1146892) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 117110136316053) (lf 11275624488) (lf 117110136316053) (lf 117110136316053)) (node (lf 64324987412501) (lf 963853888912883736) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771093) (lf 918829986595995694) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461525) (lf 7305658333195195957270) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 2483200005) (lf 3440925) (lf 9003074047650059616292) (lf 2483200005)) (node (lf 120956816359564) (lf 13691805772) (lf 120956816359564) (lf 120956816359564)) (node (lf 1414164371881738282) (lf 10469507100) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827019) (lf 123157516910646) (lf 1827019) (lf 1827019))) (node (node (lf 7379454317793297612932) (lf 3408215) (lf 140753461313646) (lf 7379454317793297612932)) (node (lf 31338833174565) (lf 92368640737296) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 112160789856286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 91268592222216) (lf 1925315) (lf 1925315))) (node (node (lf 711647915559436422) (lf 954852741401444376) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3154468903) (lf 7895918115857467949080) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939107644646129676) (lf 7822230229749414133804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 118756785979406) (lf 8389501005) (lf 8389501005))) (node (node (lf 47830836371475) (lf 11543085091) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973625493) (lf 9298122867041077215256) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 9298077843139431333934) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 1343524) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 8560172056890246201400) (lf 1543577607)) (node (lf 303139) (lf 1135023665269669972) (lf 303139) (lf 303139)) (node (lf 8389107757) (lf 123155772080156) (lf 8389107757) (lf 8389107757)) (node (lf 16980386013) (lf 1008922871206674496) (lf 16980386013) (lf 16980386013))) (node (node (lf 42333143932939) (lf 3440993) (lf 42333143932939) (lf 42333143932939)) (node (lf 7046897705) (lf 95667175669776) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 8264916056523206393896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 6789149491433807593480) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731948680) (lf 107212853329948) (lf 9731948680) (lf 9731948680)) (node (lf 3154485289) (lf 7527046284777389129752) (lf 3154485289) (lf 3154485289)) (node (lf 12322920488879339945998) (lf 11543248940) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135037413527748780) (lf 90169885884436) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118209782210711) (lf 1135002774548742190) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508503) (lf 6641584557038233780252) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653068487) (lf 7822239241346715402292) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060609204256988) (lf 118759604551736) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 127556503011396) (lf 13355901063)) (node (lf 125905692598437) (lf 6198790635077291409424) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292335) (lf 6715398556030482104350) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 138551887888456) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743109) (lf 3309943) (lf 95117487743109) (lf 95117487743109)) (node (lf 8560118005452542083208) (lf 9664200720) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125765) (lf 100066832859176) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 8560181037701221892104) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465157) (lf 86866653634590) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362412049) (lf 810731500105793560) (lf 4362412049) (lf 4362412049)) (node (lf 48933972254741) (lf 9298122878036193493036) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 107762072190996) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945329673) (lf 1008906378532118582) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 94568469331996) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106505241) (lf 112162266251316) (lf 48934106505241) (lf 48934106505241)) (node (lf 2105473) (lf 129755660517446) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335435) (lf 3293449) (lf 135255768875116) (lf 1335435)) (node (lf 7969822186296669536392) (lf 954873085252239432) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11511025036863824265240) (lf 98966515908636) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1008925627771322520) (lf 900819986267308086) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 92918464454789) (lf 3490125) (lf 134154915053656) (lf 92918464454789)) (node (lf 127005875314855) (lf 711647910256951312) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 900806791725056030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 138552827412566) (lf 942181) (lf 942181))) (node (node (lf 43432789794827) (lf 13087408144) (lf 43432789794827) (lf 43432789794827)) (node (lf 130303739125901) (lf 702645109048705048) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 6715398563727063498796) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 134149814779916) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283269) (lf 810742494416699427) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987297813) (lf 7822320290746845429784) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 1008901980485582894) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 7969822184643240591382) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 108862791794726) (lf 10000343173)) (node (lf 1302559) (lf 117653516173379) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 9298059818845317169180) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1135017065582231616) (lf 6510321749) (lf 6510321749))) (node (node (lf 2885787659) (lf 3211609) (lf 9445795934007196483672) (lf 2885787659)) (node (lf 2751782921) (lf 6715389541134645952528) (lf 2751782921) (lf 2751782921)) (node (lf 47834058006599) (lf 116558836432926) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 1114120) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 783713206178758790) (lf 10200834072) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026049777679) (lf 6420223625954293252120) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 819749694476828716) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824868412175078228012) (lf 101164599672846) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 118207768879251) (lf 1135001675037114412) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859460773) (lf 6198817663272125448220) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215052822) (lf 7896161322331974303790) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805189939383) (lf 134151425392676) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 9076689898154307928120) (lf 2617368583)) (node (lf 1351843) (lf 14362001475) (lf 1351843) (lf 1351843)) (node (lf 16980091061) (lf 6420223629252828135454) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 14362001472) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217707533) (lf 3539297) (lf 42334217707533) (lf 42334217707533)) (node (lf 92919941079177) (lf 7527082309176361648144) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 7379481348182792060968) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 8560036922513145774088) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 10469531676) (lf 10134659219) (lf 10134659219)) (node (lf 4362461225) (lf 94568200896536) (lf 4362461225) (lf 4362461225)) (node (lf 5839167571) (lf 918828887218683948) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 108861583835156) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026205551489900690) (lf 107214463828020) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104703966975552176150) (lf 7822176177757792567324) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061571270) (lf 98961281515572) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1139544861982818492) (lf 135252279214136) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 40133852274697) (lf 3522881) (lf 135253084520516) (lf 40133852274697)) (node (lf 125906229502117) (lf 684626312492679184) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564847) (lf 95668115193886) (lf 1564847) (lf 1564847)) (node (lf 1826975) (lf 117661435084876) (lf 1826975) (lf 1826975))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 109960827043856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125705) (lf 963862685005905960) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911047) (lf 130851011411976) (lf 16040911047) (lf 16040911047))) (node (node (lf 83418980840616371454885892) (lf 1008893184392585246) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 7896017195049270280216) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 6715425586424339398702) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 129752305074196) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988180) (lf 1135007172595253302) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651925158) (lf 783712101364776988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 12080234548) (lf 53332287234073) (lf 53332287234073)) (node (lf 8657838145) (lf 140750776959046) (lf 8657838145) (lf 8657838145)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 1998964) (lf 77978150488493595035746308)) (node (lf 119307280507029) (lf 116553870237760) (lf 119307280507029) (lf 119307280507029)) (node (lf 1515577) (lf 7895990175650529263644) (lf 1515577) (lf 1515577)) (node (lf 119311441764505) (lf 8265105214304626065460) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 79791760605864921497911300) (lf 3293509) (lf 127556637229126) (lf 79791760605864921497911300)) (node (lf 8412490009117514285188) (lf 8264825971336519286800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 810734799580200990) (lf 565315) (lf 565315)) (node (lf 1585337444088922204) (lf 1135023662652096590) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 116557896908816) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906121) (lf 109962437656616) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 8707908112678497615880) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525670547) (lf 1134993975838007326) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308936883) (lf 7527091320773662916632) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530389) (lf 819750793988456494) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727329415221) (lf 101165136543766) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 1089541) (lf 3408145) (lf 7969741127546529169444) (lf 1089541)) (node (lf 1279072873654419468) (lf 112163272900684) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 833265998702641304) (lf 8264961085922410414108) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778315) (lf 963870381587415094) (lf 778315) (lf 778315))) (node (node (lf 92919001391241) (lf 3539279) (lf 134155988795496) (lf 92919001391241)) (node (lf 6715398561535624495238) (lf 6346436645261274316816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111478853765) (lf 1008893184392560670) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 81372987424776) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387275) (lf 783715955561054232) (lf 96216999387275) (lf 96216999387275)) (node (lf 846771849111306380) (lf 6198817661073102192664) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 42336231399437) (lf 7895990184446622285868) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 8707908114877520871436) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822230220957683957892) (lf 94568939257900) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740181) (lf 9298077831044803428376) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834291348) (lf 7896107279136445759534) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041811574325428) (lf 127553416003606) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 135251071254566) (lf 13221601413)) (node (lf 10551960982613777367054) (lf 1597518) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575925) (lf 963856087936253980) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 1135019264605519936) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3440987) (lf 11476787339) (lf 11476787339)) (node (lf 3825541157) (lf 7822194185559232315408) (lf 3825541157) (lf 3825541157)) (node (lf 127008023060679) (lf 9298167906335885885470) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 135249057988616) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140957193) (lf 734173611149213724) (lf 1140957193) (lf 1140957193)) (node (lf 131403384938639) (lf 8264898033328603856920) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062962225558880396) (lf 100067101294636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127590573) (lf 127552879132686) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118207768879239) (lf 918829992434565166) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759956) (lf 7379409283991684235292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 9298122879135705120814) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020102025498287898684) (lf 127554489745446) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 134152767569976) (lf 10134560903)) (node (lf 29140078370853) (lf 1135030262339436640) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 92369580261406) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 7822338331533634011208) (lf 6510338135) (lf 6510338135))) (node (node (lf 86321394720907) (lf 3244397) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716168319113) (lf 7822239221555506102288) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745221) (lf 810740296198815784) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 8560117987306438590472) (lf 7047274535) (lf 7047274535))) (node (node (lf 14161436819) (lf 774706001822973982) (lf 14161436819) (lf 14161436819)) (node (lf 385041) (lf 7527055291976643887128) (lf 385041) (lf 385041)) (node (lf 14430134419) (lf 954857684640317484) (lf 14430134419) (lf 14430134419)) (node (lf 1056879) (lf 140747421515796) (lf 1056879) (lf 1056879))) (node (node (lf 13745439023113) (lf 12080930868) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015777091735) (lf 6420241642551826022428) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 1135006070465888308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248936127) (lf 127556503011396) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 129756868477016) (lf 1335429)) (node (lf 101715094446217) (lf 524323) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558569) (lf 6715425576528734748700) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622493385) (lf 918834384642506806) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 84122371432583) (lf 3293511) (lf 135253218738246) (lf 84122371432583)) (node (lf 88859811120685952419553314) (lf 702640711002193936) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 9297969747952281223198) (lf 1614019) (lf 1614019)) (node (lf 141302345474265) (lf 1135030259721961550) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7527046286980775231620) (lf 774708755769425936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7315234859) (lf 138548129792016) (lf 7315234859) (lf 7315234859)) (node (lf 8560262138234951729288) (lf 11274928168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 81373255860236) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108525703317) (lf 918826693899681832) (lf 117108525703317) (lf 117108525703317)) (node (lf 8929043885775664726162) (lf 918817891968090136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510599237781) (lf 8264961095818015064110) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664576213) (lf 127553416003606) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 9445561718239270469668) (lf 4630585349)) (node (lf 103914386137229) (lf 1008918479804039244) (lf 103914386137229) (lf 103914386137229)) (node (lf 101716906541208) (lf 954848888547180572) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810643) (lf 8265105215404137693238) (lf 1810643) (lf 1810643))) (node (node (lf 6198790635083801870468) (lf 3473749) (lf 140753327095916) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 7379454313390888255504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182341) (lf 109961766567966) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892547) (lf 7305586267904576503816) (lf 1892547) (lf 1892547))) (node (node (lf 96217938911371) (lf 89620398735384) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 6715326495137909162008) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153092) (lf 810742495222071340) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 91268994875406) (lf 1941613) (lf 1941613))) (node (node (lf 47830836387863) (lf 954857684640038947) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916265447589) (lf 116558433779736) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 7896125293534955274286) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798700558169410289718) (lf 101166076067876) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7231862348606289805445) (lf 3309861) (lf 9003074048749571244070) (lf 7231862348606289805445)) (node (lf 122058542669974) (lf 14228414548) (lf 122058542669974) (lf 122058542669974)) (node (lf 4094074909) (lf 9298113862040845713436) (lf 4094074909) (lf 4094074909)) (node (lf 8389369885) (lf 639040) (lf 8389369885) (lf 8389369885))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 57728185999397) (lf 7379481334988652527632) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575462789314) (lf 7379472340983537303592) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 7969732104954111623176) (lf 15906709733) (lf 15906709733))) (node (node (lf 79724123619464) (lf 85766403784732) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664260750) (lf 6641602569237720039448) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028197523471) (lf 954857684640202796) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930598572) (lf 135249460641806) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 118209782145171) (lf 11678277678) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 8264852999531353325596) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 819754092523339828) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719037) (lf 107764488110136) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 7969885260326791331908) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 16913031292) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 774706002561171486) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 9298113886230101524552) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093899) (lf 3277173) (lf 112710479093899) (lf 112710479093899)) (node (lf 828755251310133384) (lf 79170072215568) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12101532535098123534404) (lf 9297969753449839362088) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7986798631) (lf 8560172030501967134728) (lf 7986798631) (lf 7986798631))) (node (node (lf 29139004497941) (lf 918823944785068062) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362444817) (lf 95667712540696) (lf 4362444817) (lf 4362444817)) (node (lf 64327135158341) (lf 116559775957036) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056873) (lf 9002758786880050085908) (lf 1056873) (lf 1056873))) (node (node (lf 48929945346057) (lf 100059853537315) (lf 48929945346057) (lf 48929945346057)) (node (lf 100617327796375) (lf 7527046286976412385308) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 109963242962996) (lf 48934106603545) (lf 48934106603545)) (node (lf 140753998954686) (lf 1622086) (lf 140753998954686) (lf 140753998954686))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 140751984918616) (lf 1335431)) (node (lf 828746454143238280) (lf 138549404860480) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953542169) (lf 810733700068573212) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627905638552) (lf 1008906378532094006) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 110511187370119) (lf 3391821) (lf 127557845188696) (lf 110511187370119)) (node (lf 96218610196615) (lf 6420178585559972954128) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613893) (lf 7896026205547059920926) (lf 1613893) (lf 1613893)) (node (lf 140752589668572) (lf 138552693194836) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 43432789811215) (lf 9663963152) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403915789) (lf 6420169582758764707864) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 9298167911833444024360) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 118756651761676) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516339626117) (lf 1134999476013858856) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 1008889885857677336) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 95662746632238) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 91269531746326) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 9445831934216913190948) (lf 4630683653)) (node (lf 120958896808084) (lf 1135019264605519939) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564861) (lf 1134992876326354972) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 138550679928886) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793767399558) (lf 3424599) (lf 140753863966836) (lf 7379454317793767399558)) (node (lf 22542605918217) (lf 9297915697060171284496) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 9298077834343338311710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 101164197019656) (lf 1925283) (lf 1925283))) (node (node (lf 783705509597364358) (lf 954870333587488792) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3154436111) (lf 8264852997332330070040) (lf 3154436111) (lf 3154436111)) (node (lf 130305886871749) (lf 7896017206044386557996) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389500973) (lf 130851414065166) (lf 8389500973) (lf 8389500973))) (node (node (lf 47832447049751) (lf 11544059948) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 123155503644696) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 954858784151945262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 118758262374436) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 108863999754296) (lf 2617319431)) (node (lf 319523) (lf 1135023662652096579) (lf 319523) (lf 319523)) (node (lf 8389107741) (lf 9298167905236374257692) (lf 8389107741) (lf 8389107741)) (node (lf 15101304989) (lf 14227767360) (lf 15101304989) (lf 15101304989))) (node (node (lf 15944059559941) (lf 3473761) (lf 15944059559941) (lf 15944059559941)) (node (lf 7046766601) (lf 6715425569931664982032) (lf 7046766601) (lf 7046766601)) (node (lf 1035945575395639430) (lf 94569274638376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 7305658325498614562824) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731932296) (lf 954852741669879836) (lf 9731932296) (lf 9731932296)) (node (lf 4362461229) (lf 774702704026288152) (lf 4362461229) (lf 4362461229)) (node (lf 12322920488879339913230) (lf 1135001672419377196) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1957999) (lf 91269397528596) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145159) (lf 819754099167117364) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424633159703) (lf 756690503600504860) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 100067638165556) (lf 122609976533143) (lf 122609976533143)) (node (lf 1153060609204256956) (lf 127555697705016) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 129755526299716) (lf 13356032135)) (node (lf 99517145063557) (lf 6346364587667236257808) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819292319) (lf 783713200876404766) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 13690847308) (lf 15101321375) (lf 15101321375))) (node (node (lf 112709673787525) (lf 3342711) (lf 112709673787525) (lf 112709673787525)) (node (lf 1044936279962468488) (lf 1134986279256588304) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128106595147973) (lf 9297978760649094119464) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 118756383326216) (lf 15638257863) (lf 15638257863))) (node (node (lf 46731190509573) (lf 954849988058832926) (lf 46731190509573) (lf 46731190509573)) (node (lf 532521) (lf 7379508360984463310872) (lf 532521) (lf 532521)) (node (lf 64327403610133) (lf 123156845821996) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 9002893894868871446548) (lf 16443662547) (lf 16443662547))) (node (node (lf 48932092846101) (lf 12215148598) (lf 48932092846101) (lf 48932092846101)) (node (lf 135802505322663) (lf 9297933718055750565916) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287332425) (lf 9298077846437966217268) (lf 53332287332425) (lf 53332287332425)) (node (lf 8658067553) (lf 130855172161606) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1597579) (lf 3522827) (lf 140753327095916) (lf 1597579)) (node (lf 972878684850667656) (lf 13423108168) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107974313) (lf 9297969746852769595420) (lf 101717107974313) (lf 101717107974313)) (node (lf 778333) (lf 8265042165009354391606) (lf 778333) (lf 778333))) (node (node (lf 110510650499205) (lf 3359055) (lf 135254426697816) (lf 110510650499205)) (node (lf 127004935774343) (lf 711647911196475408) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681115943859833552900) (lf 918821190502973470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 138553498501216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 25840603750407) (lf 1134986279256612880) (lf 25840603750407) (lf 25840603750407)) (node (lf 103915460010125) (lf 7379400274593406222360) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 783720897457799212) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 9445561705045130936332) (lf 7449976939) (lf 7449976939))) (node (node (lf 6641530511650192507012) (lf 810742495423397932) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93089501971846011145191444) (lf 109961363914776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 11677466670) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980596) (lf 9076626829067826954262) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 8560181054193896308774) (lf 11074084997)) (node (lf 1288063580368977934) (lf 117660831105102) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1564843) (lf 7822338307344378200092) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 112155421147200) (lf 6510321741) (lf 6510321741))) (node (node (lf 9814001136676590682123) (lf 3293529) (lf 9445831973799331790956) (lf 9814001136676590682123)) (node (lf 7046766631) (lf 774698305040252944) (lf 7046766631) (lf 7046766631)) (node (lf 56630687948871) (lf 8265105202209998159902) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 118756383326216) (lf 1876069) (lf 1876069))) (node (node (lf 1187857) (lf 10939990040) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 6641584554839210524696) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 7527091331768779194412) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639757) (lf 9445561706144642564110) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 87421443301511) (lf 1135001672419401772) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702859460757) (lf 6346391615862070296604) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 8265096203806836424750) (lf 119311441748167) (lf 119311441748167)) (node (lf 1112522164304265398) (lf 140748495257636) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617434119) (lf 3391797) (lf 118759604551736) (lf 2617434119)) (node (lf 1368227) (lf 14362894422) (lf 1368227) (lf 1368227)) (node (lf 12684992669) (lf 6715371534432717832222) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 1135024762163740736) (lf 16980353229) (lf 16980353229))) (node (node (lf 24740957888517) (lf 3309923) (lf 24740957888517) (lf 24740957888517)) (node (lf 128104447402149) (lf 7822230214356251344912) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 7822203205952626606120) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 9002758780282980319240) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 13087506460) (lf 12013707411) (lf 12013707411)) (node (lf 3154452497) (lf 9297933715856727310360) (lf 3154452497) (lf 3154452497)) (node (lf 14430150867) (lf 7822338316140471222316) (lf 14430150867) (lf 14430150867)) (node (lf 131407344877742) (lf 1212436) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026202252887867526) (lf 918833285130903604) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407757334) (lf 7895963154052764991516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 954862082686713908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249001711) (lf 140749837434936) (lf 17249001711) (lf 17249001711)))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 140750642741316) (lf 40134926016521)) (node (lf 125905692565637) (lf 7379382255796850196496) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564831) (lf 6715425577628246376478) (lf 1564831) (lf 1564831)) (node (lf 1843297) (lf 123158993305676) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 7822338300747308433424) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147913) (lf 1008898681950699560) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 134149546344456) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657363) (lf 10940039198) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 8264952076524132401176) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 7379508373079091216430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16309182643) (lf 135249863294996) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330573028832560988168) (lf 112155286855744) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651925142) (lf 7379481341585722294300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691760790363645214744) (lf 1135006070466002996) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249050849) (lf 1769560) (lf 17249050849) (lf 17249050849)))))) (node (node (node (node (node (lf 1106053) (lf 3219847) (lf 2015350) (lf 1106053)) (node (lf 101715094462601) (lf 117653516058659) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558581) (lf 8264925057125391384604) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 117659824472116) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 129755660517446) (lf 79791760605869319544422404)) (node (lf 8412526037914533249156) (lf 83572547584016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 7822230222052832739358) (lf 581699) (lf 581699)) (node (lf 1585337444088922200) (lf 14362001486) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15771984011) (lf 9298113855443775946768) (lf 15771984011) (lf 15771984011)) (node (lf 1044953874296258756) (lf 112161460944936) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908841) (lf 9003056017858387312648) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 774711497837576227) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388627) (lf 8264961083723387158552) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 7379517380278345973806) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 108861718052886) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 872488965) (lf 3178773) (lf 8560036937906308562980) (lf 872488965)) (node (lf 1279072875734867988) (lf 954875276826345539) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 101717040857256) (lf 100066027552796) (lf 101717040857256) (lf 101717040857256)) (node (lf 680011) (lf 12214452278) (lf 680011) (lf 680011))) (node (node (lf 110511187435657) (lf 3375445) (lf 140753058660456) (lf 110511187435657)) (node (lf 8486322024707362447522) (lf 6420223621556246741008) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907571875973) (lf 10603724830) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 9002677715489687502856) (lf 1876131) (lf 1876131))) (node (node (lf 87420906365063) (lf 810737553325326360) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062952877763674276) (lf 6346391613663047041048) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551710733) (lf 8264925065921484406828) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 81373390077966) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309060) (lf 94562496806956) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 963853888912998424) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 109962840309806) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 129752439291926) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 3195173) (lf 140748629475366) (lf 11074183301)) (node (lf 105014031999119) (lf 138546787237955) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575917) (lf 10469621788) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 116553870327872) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 2751766537) (lf 94567664025616) (lf 2751766537) (lf 2751766537)) (node (lf 118210990497927) (lf 138549069316126) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 140746616209416) (lf 7852564549) (lf 7852564549))) (node (node (lf 1224988445433233416) (lf 878296495806578716) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 855780147877691534) (lf 92369177608216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464460) (lf 9297978762848117375020) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307497500845) (lf 129751902421006) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782161559) (lf 1008901984982138926) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002839869819446395028) (lf 711654508266242076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 123156980039726) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088509751603462204) (lf 129753513033766) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11208302727) (lf 3178809) (lf 140749837434936) (lf 11208302727)) (node (lf 88255274414894044227608610) (lf 1135030259721961539) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 6420241643651337650206) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 112163608428616) (lf 6510338127) (lf 6510338127))) (node (node (lf 95117487743115) (lf 3285391) (lf 95117487743115) (lf 95117487743115)) (node (lf 128105521160357) (lf 100065222246416) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166948361) (lf 7379508369780556333096) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 7305793433487435923464) (lf 7449927751) (lf 7449927751))) (node (node (lf 945853788350218387) (lf 810734798842003486) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362444841) (lf 783709903281045528) (lf 4362444841) (lf 4362444841)) (node (lf 16309182611) (lf 963864884029276204) (lf 16309182611) (lf 16309182611)) (node (lf 8657936489) (lf 9002749779680795328532) (lf 8657936489) (lf 8657936489))) (node (node (lf 31337759301653) (lf 12080144436) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107859607) (lf 6641602571436743295004) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 7822320306140008218676) (lf 1777753) (lf 1777753)) (node (lf 16577847519) (lf 129755526299716) (lf 16577847519) (lf 16577847519))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 130856380121176) (lf 1597573)) (node (lf 119307280490633) (lf 1335360) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558553) (lf 810733699129049116) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622493337) (lf 100060793143350) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 92918464454791) (lf 3342663) (lf 140750776959046) (lf 92918464454791)) (node (lf 88859811084653856798556166) (lf 85771570872336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 819741997895434270) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 16912449614) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7527046286980976582788) (lf 783715955024183312) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3020201997) (lf 5829873772398985314328) (lf 3020201997) (lf 3020201997)) (node (lf 1044953874296258696) (lf 116559507521576) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108474212521) (lf 90169349013516) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 99516071190661) (lf 1008898686447255592) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 83568118726680) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 100067235512366) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 135249997512726) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 8560262117887677497380) (lf 1409392645)) (node (lf 121506572181645) (lf 13691543628) (lf 121506572181645) (lf 121506572181645)) (node (lf 516157) (lf 963856087936139292) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 117659958689846) (lf 1810635) (lf 1810635))) (node (node (lf 7379382255801213173892) (lf 3539285) (lf 134156391448686) (lf 7379382255801213173892)) (node (lf 1384489) (lf 7527028265980833103888) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 9298059819944828796958) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 82472499068936) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911367) (lf 107212584779800) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877763625100) (lf 711652308303462424) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249052438445024641036) (lf 7527082324569524437036) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8389501035) (lf 108861181181966) (lf 8389501035) (lf 8389501035))) (node (node (lf 47832447000599) (lf 954857684640227372) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447573) (lf 8265105198911463276568) (lf 103916265447573) (lf 103916265447573)) (node (lf 47834326425623) (lf 8265060175009817395246) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 107763145932836) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1105927) (lf 3326245) (lf 7305793459875714990136) (lf 1105927)) (node (lf 122058542669966) (lf 14227767363) (lf 122058542669966) (lf 122058542669966)) (node (lf 8389107765) (lf 117658213859356) (lf 8389107765) (lf 8389107765)) (node (lf 15101305045) (lf 138546787237952) (lf 15101305045) (lf 15101305045))) (node (node (lf 15944059559947) (lf 3375457) (lf 15944059559947) (lf 15944059559947)) (node (lf 57727112224777) (lf 7527055287578597376016) (lf 57727112224777) (lf 57727112224777)) (node (lf 963880284776317062) (lf 7527046293573482151976) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 8560027915313891016712) (lf 16443580645) (lf 16443580645))) (node (node (lf 79724123619464) (lf 107212853215260) (lf 79724123619464) (lf 79724123619464)) (node (lf 1071961176664227982) (lf 6715389545532692463640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879339946054) (lf 963864884029161516) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1067481769849749676) (lf 82473304375316) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 100615985488007) (lf 11677491246) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772698647) (lf 86871887822876) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 7527091336166825705524) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653533) (lf 108863999754296) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 8560181070686570725444) (lf 13355835527)) (node (lf 99517413531813) (lf 5756068777307456864272) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 94568603549726) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 117661166649416) (lf 6375989279) (lf 6375989279))) (node (node (lf 112711552835723) (lf 3162487) (lf 112711552835723) (lf 112711552835723)) (node (lf 1044936279962468516) (lf 954842291477413904) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101460469257547055112) (lf 819747495453573160) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6912794663) (lf 108860778528776) (lf 6912794663) (lf 6912794663))) (node (node (lf 46731190542357) (lf 918821190502998046) (lf 46731190542357) (lf 46731190542357)) (node (lf 532525) (lf 9297942723055982067736) (lf 532525) (lf 532525)) (node (lf 46734814781461) (lf 9298113870836938735660) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657395038999380072) (lf 7969822183543728963604) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 48932092846103) (lf 100066497396790) (lf 48932092846103) (lf 48932092846103)) (node (lf 135801968418983) (lf 774704903049543708) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348809) (lf 918833285265195060) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753462083774) (lf 118760544075846) (lf 140753462083774) (lf 140753462083774))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 140753058660456) (lf 1597575)) (node (lf 972861642219094152) (lf 138546787147840) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339638497305) (lf 7896017197248293535772) (lf 31339638497305) (lf 31339638497305)) (node (lf 977398781112287384) (lf 12214337590) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 110512261111943) (lf 3440973) (lf 129756868477016) (lf 110512261111943)) (node (lf 127005338443943) (lf 6641539514444890226704) (lf 127005338443943) (lf 127005338443943)) (node (lf 46734412161093) (lf 8264961087021922041886) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668568) (lf 123159664394326) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 43433863553039) (lf 10939924496) (lf 43433863553039) (lf 43433863553039)) (node (lf 95119232770189) (lf 6641530511643681980440) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996939) (lf 138549740404776) (lf 5167996939) (lf 5167996939)) (node (lf 128108541313192) (lf 127552744914956) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 117108525670533) (lf 783720896249823267) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864357) (lf 10201071640) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 954858784151830574) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 7305739397988488773654) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 8560118003799113007142) (lf 4630814725)) (node (lf 120958896808076) (lf 1135019269370642508) (lf 120958896808076) (lf 120958896808076)) (node (lf 1548467) (lf 7822320292945868685340) (lf 1548467) (lf 1548467)) (node (lf 122060556353738) (lf 1008916274136809536) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 7379454317793767399556) (lf 3473751) (lf 9445777919608686968920) (lf 7379454317793767399556)) (node (lf 57727112241189) (lf 6420241635954756255760) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 963857187447881758) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 107761266884616) (lf 1990851) (lf 1990851))) (node (node (lf 783713206245908618) (lf 963877532842246168) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7449468967) (lf 86871619387416) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 98967589650476) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 140747018862606) (lf 7315497005) (lf 7315497005))) (node (node (lf 87421443301523) (lf 13087637548) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702591025301) (lf 9298167903037351002136) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 11677581358) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577781943) (lf 127554355527716) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 7969885253729721565240) (lf 4764803079)) (node (lf 352291) (lf 1135023667417153620) (lf 352291) (lf 352291)) (node (lf 12685058221) (lf 138548935098396) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1135023662652096576) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (node (lf 57728185999369) (lf 810727102059282448) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 9297933724652820332584) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 91268592222216) (lf 15906676933) (lf 15906676933))) (node (node (lf 1204243) (lf 954870333855924252) (lf 1204243) (lf 1204243)) (node (lf 3154485265) (lf 7895981166252251250712) (lf 3154485265) (lf 3154485265)) (node (lf 100949364644899552838074382) (lf 7896107278036934131756) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449731119) (lf 101165002326036) (lf 7449731119) (lf 7449731119))) (node (node (lf 6715326495144419672198) (lf 98966985769012) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 7527028272577902870556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068439) (lf 9297978767246163886132) (lf 135804653068439) (lf 135804653068439)) (node (lf 1153060609204125884) (lf 129754720993336) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1122313) (lf 3440961) (lf 130855037943876) (lf 1122313)) (node (lf 125906229469349) (lf 6420151563962208682000) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564855) (lf 7895990176750040891422) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 116561923440716) (lf 1827031) (lf 1827031))) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 1044936279962452104) (lf 7527172381168909221904) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 110514274869385) (lf 92364211748904) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801187861) (lf 963857187447791646) (lf 46732801187861) (lf 46732801187861)) (node (lf 335889) (lf 7527082313574408159256) (lf 335889) (lf 335889)) (node (lf 64327135043605) (lf 9298167914032467279916) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 108861583835156) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846089) (lf 12214362166) (lf 48932092846089) (lf 48932092846089)) (node (lf 135801968320663) (lf 6641611578635998052380) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 954862082686828596) (lf 53332287332377) (lf 53332287332377)) (node (lf 8658067521) (lf 134153707094086) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1335443) (lf 3178765) (lf 140753461313646) (lf 1335443)) (node (lf 972878684850651272) (lf 13422362691) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107974297) (lf 819740898383806492) (lf 101717107974297) (lf 101717107974297)) (node (lf 761939) (lf 109963377180726) (lf 761939) (lf 761939))) (node (node (lf 92919001325701) (lf 3408207) (lf 140751984918616) (lf 92919001325701)) (node (lf 100617059360903) (lf 7822131135164449013776) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 86866653610014) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 76974940848136) (lf 1892581) (lf 1892581))) (node (node (lf 43432789794823) (lf 734172511369134104) (lf 43432789794823) (lf 43432789794823)) (node (lf 130304812884133) (lf 7526974227183351070744) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 7379481350381815316524) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 108861046964236) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822122132367603810436) (lf 819749693805658147) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337380) (lf 7896125281440327368728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 1135002771931004974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 107762206408726) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 118758396592166) (lf 13221568645)) (node (lf 1288081172555022350) (lf 123151745400899) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1466539) (lf 112160655638556) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 954875276826345536) (lf 8389402717) (lf 8389402717))) (node (node (lf 9597722763) (lf 3342681) (lf 9597722763) (lf 9597722763)) (node (lf 31338833174537) (lf 7379472327789397770256) (lf 31338833174537) (lf 31338833174537)) (node (lf 47834057990151) (lf 117658348077086) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258181) (lf 127552476479496) (lf 7047258181) (lf 7047258181))) (node (node (lf 9346855575561) (lf 10201096216) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971431) (lf 6715371531134182948888) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 819749695416352812) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 107761669537806) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 100615985504407) (lf 1135014320024813612) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322458773) (lf 6641539521041959993372) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 116559910174766) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 101166210285606) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764917767) (lf 3424565) (lf 127555697705016) (lf 4764917767)) (node (lf 1400995) (lf 15033720928) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 756691603112132638) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 15033172032) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143932933) (lf 3178857) (lf 42333143932933) (lf 42333143932933)) (node (lf 101716168335497) (lf 98965710602256) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 8264925063722461151272) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 7231952413996934955016) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 14161191059) (lf 14161191059)) (node (lf 385065) (lf 6641611576436974796824) (lf 385065) (lf 385065)) (node (lf 16309199059) (lf 7896125292435443646508) (lf 16309199059) (lf 16309199059)) (node (lf 7449976937) (lf 118757188632596) (lf 7449976937) (lf 7449976937))) (node (node (lf 7896026205551489900678) (lf 954862087988478004) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957927) (lf 8264898035527627112476) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 963869282075672628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249001695) (lf 108864805060676) (lf 17249001695) (lf 17249001695)))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 8560262135479863541828) (lf 40134926082057)) (node (lf 125906229436549) (lf 7526956208386795044880) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592313) (lf 810734798640676894) (lf 4362592313) (lf 4362592313)) (node (lf 12987084341976450695256) (lf 9298167931624653324364) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234443) (lf 112159850332176) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 11274813480) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781959) (lf 135249057988616) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190675) (lf 10603749406) (lf 99516071190675) (lf 99516071190675)) (node (lf 92487031301390908245950482) (lf 98966247473176) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726246480931749908) (lf 8264952088618760306734) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1108019665060905138) (lf 9003074038853966594068) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10330573028832560971784) (lf 112163272884288) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076626847213796245654) (lf 7527055294175667142684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438467608) (lf 8265096207105371308084) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249042656) (lf 1900648) (lf 17249042656) (lf 17249042656)))))) (node (node (node (node (node (lf 1138821) (lf 3260675) (lf 2097280) (lf 1138821)) (node (lf 119307280507017) (lf 117653516083264) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772813353) (lf 95667980976156) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509721) (lf 123157382692916) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 79791760605869320014209030) (lf 3162439) (lf 130855172161606) (lf 79791760605869320014209030)) (node (lf 8412526040113556504708) (lf 6198808649475800924176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 8264952079822667284510) (lf 614467) (lf 614467)) (node (lf 1585337444088905816) (lf 1135024762163740750) (lf 1585337444088905816) (lf 1585337444088905816))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 117657408552976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972888033719779464) (lf 9298077839840896450600) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047028777) (lf 9003074032256896827400) (lf 7047028777) (lf 7047028777))) (node (node (lf 86321931657349) (lf 783718705078321192) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308953267) (lf 100065759117336) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 819750794927980590) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781667380) (lf 1228822) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 1409359877) (lf 3195157) (lf 9002758795676143108132) (lf 1409359877)) (node (lf 1279072875734867980) (lf 1008918477656555596) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 101717040857240) (lf 918820090991345692) (lf 101717040857240) (lf 101717040857240)) (node (lf 1558297154291384394) (lf 8265096208204882935862) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 110512261177481) (lf 3391829) (lf 130857722298476) (lf 110512261177481)) (node (lf 8486285992611741450374) (lf 6715371526736136437776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125908377247941) (lf 1134993975837982750) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 82472499068936) (lf 1925351) (lf 1925351))) (node (node (lf 96216999387271) (lf 819744752580083736) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062944631225090188) (lf 6420178589958019465240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59929625468997) (lf 95669054717996) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 82472901722126) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 107213926957100) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 1008889885857792024) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426915254343) (lf 9298059828740921819182) (lf 65426915254343) (lf 65426915254343)) (node (lf 1684411689229664310) (lf 134150485868566) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 8560262118987189125158) (lf 13221666949)) (node (lf 104464276177038) (lf 1008922871206674499) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362575901) (lf 8265096193911231774748) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 117653516173376) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624500363) (lf 3490139) (lf 13624500363) (lf 13624500363)) (node (lf 7046766629) (lf 9297933711458680799248) (lf 7046766629) (lf 7046766629)) (node (lf 127007083520135) (lf 6420241649148895789096) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564517) (lf 6125057697579801018376) (lf 7852564517) (lf 7852564517))) (node (node (lf 79724190736521) (lf 783715955829489692) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260774) (lf 9297915701458217795608) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 918828887084367916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 130851414065166) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985488019) (lf 1008901980485607470) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 7822131141761518780444) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 9298167915131978907694) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719085) (lf 130853024677926) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355786375) (lf 3211577) (lf 9076770962947600744504) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 16912769148) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592303) (lf 774706001621647390) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 13422411848) (lf 6510338079) (lf 6510338079))) (node (node (lf 112709673787531) (lf 3457393) (lf 112709673787531) (lf 112709673787531)) (node (lf 128104447385737) (lf 9297978747454954586128) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 7822230227550390878248) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 107761266884616) (lf 7449927719) (lf 7449927719))) (node (node (lf 1220629) (lf 819744752982736926) (lf 1220629) (lf 1220629)) (node (lf 3020234769) (lf 7895990173451506008088) (lf 3020234769) (lf 3020234769)) (node (lf 8929188018558074372242) (lf 11543363628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 893033) (lf 7305658332095684329492) (lf 893033) (lf 893033))) (node (node (lf 48929945346069) (lf 13087703092) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669479) (lf 6715389547731715719196) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 7896107282434980642868) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753999085790) (lf 134153572876356) (lf 140753999085790) (lf 140753999085790))))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 134154915053656) (lf 1138823)) (node (lf 119309428007061) (lf 548928) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772715033) (lf 7379508363183486566428) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311307448473) (lf 954863182198341686) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 110510650499207) (lf 3457353) (lf 8560262136579375169606) (lf 110510650499207)) (node (lf 88859811120682653817520134) (lf 6198817656675055681552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 7527091324072197799966) (lf 1663171) (lf 1663171)) (node (lf 123709958095064) (lf 117661971955796) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1171471) (lf 89619861864464) (lf 1171471) (lf 1171471)) (node (lf 7315234853) (lf 6198808653873847435288) (lf 7315234853) (lf 7315234853)) (node (lf 1044953874296242312) (lf 117659019165736) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 128108541542600) (lf 101164465455116) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108257235077) (lf 11274616867) (lf 117108257235077) (lf 117108257235077)) (node (lf 64325255864371) (lf 954846689523925016) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307415701) (lf 9297978763947629002798) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706483601589) (lf 140747555733526) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 9003056033251550101540) (lf 2483134469)) (node (lf 103364630315148) (lf 13690830915) (lf 103364630315148) (lf 103364630315148)) (node (lf 516147) (lf 1008892084880932892) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 9298122883533751631926) (lf 1827027) (lf 1827027))) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 135255903092846) (lf 7379454313395251101828)) (node (lf 2751782949) (lf 756683907470262288) (lf 2751782949) (lf 2751782949)) (node (lf 7822338331541218279556) (lf 8265060166213724373022) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 90169080578056) (lf 1990891) (lf 1990891))) (node (node (lf 6420178585566483398790) (lf 107212584894488) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433647) (lf 7526983234382605828120) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601153036) (lf 810742496161595436) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389501029) (lf 1163278) (lf 8389501029) (lf 8389501029))) (node (node (lf 30238650327059) (lf 1008900880973979692) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702859493557) (lf 117657945423896) (lf 134702859493557) (lf 134702859493557)) (node (lf 52232641372183) (lf 112161863598126) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577880247) (lf 108862657576996) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 107764488110136) (lf 1006706695)) (node (lf 999903581552427150) (lf 14228676692) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4094009373) (lf 9298122869240100470812) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 963886874261880896) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957888523) (lf 3408225) (lf 24740957888523) (lf 24740957888523)) (node (lf 3825541129) (lf 783705505234534416) (lf 3825541129) (lf 3825541129)) (node (lf 1035937878814244998) (lf 7822194198753371848744) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 9002749773083725561864) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731948684) (lf 89620667285532) (lf 9731948684) (lf 9731948684)) (node (lf 8781505959233624260750) (lf 774702703086764056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322848423038629232654) (lf 1008900880973955116) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135037413930401964) (lf 82473304375316) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 118208171532423) (lf 13087653934) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508519) (lf 6346436651858344083484) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 819754093462863924) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224653501) (lf 1507384) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 118760409858116) (lf 11208417415)) (node (lf 95119098552453) (lf 5829855753602429288464) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 9297933719155262193694) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 123158724870216) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044928033423917192) (lf 1008885487811166224) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12101532535098123517960) (lf 8264961092519480180776) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040927463) (lf 7969885227341442498568) (lf 16040927463) (lf 16040927463))) (node (node (lf 46732801155093) (lf 89620801503262) (lf 46732801155093) (lf 46732801155093)) (node (lf 368657) (lf 6715425574329711493144) (lf 368657) (lf 368657)) (node (lf 64327403610181) (lf 117659287601196) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986913395) (lf 9002839851673342902292) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759285257) (lf 1008906383028650038) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968418967) (lf 7822194192156302082076) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348761) (lf 7822338320538517733428) (lf 53332287348761) (lf 53332287348761)) (node (lf 135255903944894) (lf 127556637229126) (lf 135255903944894) (lf 135255903944894))))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 134156257230956) (lf 1204363)) (node (lf 972878684850667668) (lf 138551552344128) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953443865) (lf 8264952078723155656732) (lf 35737953443865) (lf 35737953443865)) (node (lf 1008925627905540248) (lf 1135007169977516086) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 84122371432581) (lf 3457357) (lf 130856380121176) (lf 84122371432581)) (node (lf 100616656707719) (lf 6715326490739862650896) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 100066161770526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140752589652184) (lf 9298167937122211463254) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 25840603750411) (lf 9664225296) (lf 25840603750411) (lf 25840603750411)) (node (lf 130303739125925) (lf 6715317487938654404632) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214667) (lf 6641611587432091074604) (lf 5302214667) (lf 5302214667)) (node (lf 128108407095464) (lf 129751768203276) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 117110136348821) (lf 783720904101576748) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325255864341) (lf 1134990677303099416) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 963865983540789294) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 101165136543766) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 9463472261) (lf 3522845) (lf 107763280150566) (lf 9463472261)) (node (lf 990895282651824268) (lf 116561319460942) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548459) (lf 109961632350236) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 13422362688) (lf 1810525) (lf 1810525))) (node (node (lf 1006739467) (lf 3539287) (lf 9003074076237361938520) (lf 1006739467)) (node (lf 3825541159) (lf 6641602564839673528336) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 10603839518) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 108860778528776) (lf 1990819) (lf 1990819))) (node (node (lf 783713206245908614) (lf 1008913529116033048) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7449468943) (lf 6346436649659320827928) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871693) (lf 9297969755648862617644) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 91268994875406) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615582834835) (lf 1135001672419213347) (lf 100615582834835) (lf 100615582834835)) (node (lf 103915996881045) (lf 138548666662936) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 1135002771931119662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 129753378816036) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1543626759) (lf 3162411) (lf 8560181064089500958776) (lf 1543626759)) (node (lf 417827) (lf 14362632278) (lf 417827) (lf 417827)) (node (lf 12685058205) (lf 6346436652957855711262) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 1008923970718318656) (lf 16980353237) (lf 16980353237))) (node (node (lf 42333143965709) (lf 3514795) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716168335525) (lf 7379508356586416799760) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166964805) (lf 783718698434543656) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 7969741112153366380552) (lf 15906676901) (lf 15906676901))) (node (node (lf 1543675923) (lf 10940022812) (lf 1543675923) (lf 1543675923)) (node (lf 385069) (lf 8264916047727113371672) (lf 385069) (lf 385069)) (node (lf 1728595) (lf 109962706092076) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 107762072190996) (lf 16040943791) (lf 16040943791))) (node (node (lf 7895918115861830975622) (lf 98960543318068) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 756690504540028956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 918833285130879028) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060608667254972) (lf 134152767569976) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 40133852209159) (lf 3506497) (lf 134153572876356) (lf 40133852209159)) (node (lf 99517413499013) (lf 6715299469142098378768) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 8264925058224903012382) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 9298113888429124780108) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468875) (lf 7822320286348798918672) (lf 3154468875) (lf 3154468875)) (node (lf 128107668906183) (lf 954855485616947240) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577847527) (lf 129751499767816) (lf 16577847527) (lf 16577847527))) (node (node (lf 83418980840614172431630340) (lf 1008895937332641822) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532497) (lf 810731501045317656) (lf 532497) (lf 532497)) (node (lf 102762974726248130400632900) (lf 138550008840236) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880275) (lf 118757188632596) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573011789929414664) (lf 13087719478) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7010591510958326464662) (lf 6715398554930970476572) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 963869282075787316) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926889394241) (lf 135253218738246) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1597587) (lf 3244301) (lf 6789149506826970382372) (lf 1597587)) (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (node (lf 101717107875993) (lf 7527091322972686172188) (lf 101717107875993) (lf 101717107875993)) (node (lf 761931) (lf 112162400469046) (lf 761931) (lf 761931))) (node (node (lf 110511187370117) (lf 3440975) (lf 129757942218856) (lf 110511187370117)) (node (lf 127005875364007) (lf 86871082516496) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907840344261) (lf 954849988058808350) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 78074452492296) (lf 1925349) (lf 1925349))) (node (node (lf 43433863667727) (lf 878288798956634136) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739076749) (lf 8264843990133075312664) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 783720898397323308) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 118756651761676) (lf 15906726091) (lf 15906726091))) (node (node (lf 7822230220957885309074) (lf 819749701120606252) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 8265060162915189489688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 7527172397661583638574) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 108861718052886) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 129753513033766) (lf 10000375941)) (node (lf 1288081174635470870) (lf 1335374) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 104466222563498) (lf 9298077833243826683932) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510321693) (lf 1008918473160097856) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476770955) (lf 3359067) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999399) (lf 7527046280379342618640) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217785703672605851654) (lf 9298122870339612098590) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 129751499767816) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140973581) (lf 13087473688) (lf 1140973581) (lf 1140973581)) (node (lf 131403384971407) (lf 756688304577249304) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464516) (lf 7822239236948668891180) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307900154029) (lf 108861181181966) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118208171548823) (lf 819750800632234030) (lf 118208171548823) (lf 118208171548823)) (node (lf 6936804533563976614036) (lf 6715326497336932417564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 9298113871936450363438) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025498824900700) (lf 1359910) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 4765048839) (lf 3522869) (lf 129754720993336) (lf 4765048839)) (node (lf 1466531) (lf 15033172035) (lf 1466531) (lf 1466531)) (node (lf 16980091037) (lf 7822176178857304195102) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 1135030259721961536) (lf 16980353181) (lf 16980353181))) (node (node (lf 42334217805837) (lf 3211625) (lf 42334217805837) (lf 42334217805837)) (node (lf 128105521160359) (lf 9297969740255699828752) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964745) (lf 95668786282536) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074085041038983332) (lf 7305739390291907379208) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 756694358199435294) (lf 12013723795) (lf 12013723795)) (node (lf 4362461201) (lf 6715398552731947221016) (lf 4362461201) (lf 4362461201)) (node (lf 14295916691) (lf 8265060173910305767468) (lf 14295916691) (lf 14295916691)) (node (lf 909421) (lf 129752305074196) (lf 909421) (lf 909421))) (node (node (lf 7896026205551422750854) (lf 963869287243235380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 92369446043676) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 1008905279020466228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249001663) (lf 1605700) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 79790579942186610048679940) (lf 3195205) (lf 9003074065242245660740) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 7822104113566684741648) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8657575993) (lf 7379508364282998194206) (lf 8657575993) (lf 8657575993)) (node (lf 1585320401457348696) (lf 138552156323916) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 15772000427) (lf 9298077826646756917264) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 1134999473396121640) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781927) (lf 140746616209416) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235091) (lf 13087522846) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 9297969744653746339864) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 98967723868206) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 9076897043945958047764) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 5235015715) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 783712102304301084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 116560312827956) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162371) (lf 1933420) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p39315 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19bc347514380e6450a924c1bf0cee1772923c18b0cb21672922c5c50995490e9208de308a234aa920c4490886111469b523f88ea1faa91ec1dd1eaa07c47e841dd83de07d47ae41d983ba00440ec523b882248d291cd23924763ed41648fd2a4770b3416a8faaa4733af475982cb1d5d48de12c804104fd101e20a840708222e0291acb7d082e3782919d2331eba3f440f28f88a46748cc7aa81ed1e9948ce0f981e71f0548c60ac819aa45f1e1462447a38c9a182c347479d8f461a843ce4751802e03ac87a474f8ea21a7c3a7522d8ca648ae338868ea4531b8438452278dba0a1a912c5870c69488e05e8102a4431dc43cd521f88664876339824ca437071c0af83c7084d0aae2398477055548665968b29080a2caa90bc47107ed48560ac81d6a4274174830875d20bd484684b90930eba4252907c159034148360cb83c2a41702f40835209a23a10fc3bc838aa21f443c31a52078dfe0aaa902c13305fa02f419546978916193432784b48d2b1a5c314869490c723d443152038ce61a3a900c0bd020947fe2ae877ca3fb02f409851fb84ba0bf401051f9879e0a3a8fbc32f0eb523ae37d875a897f121425f48e591ca23aa8fac37f087d47ce12d86fb0d7147c68728814a3df05842df8566a3db020c422c84523d723e440b51e98106221e44388f71029479e00880170261479617d875aa3c715dc8f0c901115323d445451df891613fc01e84b2a3bb13f438751db8dde1c42135c251227a09aa8ecc60b0ff91efe31e87be892f120c24b51d791ee221a8ead1d51f860abc7da51d5858e0aec7d4426784a2099a540c063015929be5408a77036629ba8e9c6ef0e1d207e40f8846a3a31d6c17d843e8ee71dcc31a51cf87261afc0188268a39b3c4409f8f2ea3971e543ea51c982b206728e3c5130c7614b28e2c1bf238719dc127410d8cf211ec3f641098212001c08650ed88e643b28e0c655093a15028dfc6750f6e1faa8dec46d035208fa8ddc46f023e09028dcc7910f161ae28dbc4510e6e1f0a8dac8d511ae21da8d9c6390be619f28d8c5b7235f203441e51ad8cb61f5a0d2c7d50fae1dc436986b8833f067c00481a4816b096401d86db07660b8c14240b3816a001405951ab808e12ba402c017002219dc09848038006201440151a98e46147a269c07109a520ae47a882a89a712342eb86fd09a5469e23c87eea34b096c1f282df0551164e23a87e88b0b16142c98634a3471b3438851a1870e10fa8cfc6550a8946761bf83f8a337011c0d05199a312219a8cbc01703ad46560ac81da90d323944345193891609640248020a323156c31a518f8daa14e425a518d85f60c8a413c8f9104d462e36e80490961220e4658882917322e48c4c8f91089461e3b887baa30b101459d51838de64602426c15b087d202e405884c916703140984839916620e2266c48d0999460624684cea2ff1be43808346a2df12348b7517d84de0082409c8410d06204c46c517b802e077a8afd15f107145e62a79177901e20fa8bac6d70e9945ce8a588faa2e30aac37d86ff0fdd45be38084cea2db1bfc154516b84b60aaa8b4c15f03a9459e0ac81d4a2cb194c866516388b6431a8b0c6650c7e153c341889b9136457e48488cca2bb06540c18020a2b705fc0c78020a2b31abc3cd515785f60d2a863c659218d455632a859aa2a71bf48a8c48d09a545068a08682a29f123438084d2a29b096c38082aa91df156c2d0481f91de207a8a5c909113520a6472882891c723bc47151498ee21e628a3c64f0a81217e409885ea28b23e443f51438e020aa2457c909115d228640088ce901f203c450514191fa233a89fc8af1167242447d480d901a22ca89ec8831196212a89dc65b0a8d17ee2fd887f11f222e2867c65d219d44e642e88f5106144de0df821aa267197c899513585f64452565c37706c22b2a899c45f046944c638e874aa25f217447a8900a25b0bec1a3512b8de21c3a894c2fb0e8a09c419247178d9a1e6c354870e8e2b1c5434e8716a24f2044482512581961cac43e5123833212a42d148e7901e239a882c44f2209448621e834ea23f03f411a511d84ba097c21f487d85f60ca2427c84f11ee21f288dc51b0c69446622e87470fb1445e034813087af11941eb4857a1f61202417c873100323fc41742f99002215c17c511584da444e22a8322a22304b4126510f82c2092a42dc8ff10b5443624784910c69442e2ac85b6a21303fc13b832aa20f059c3bf859ca20b192c39987c2a2070dfc8804c398892111c61c510185f6115421f50ff8c96089287ec16703f12af61b68377157943ee47e8872a1f3115c0c48232a1ef115419450f5846a08c422b81a087af0dec1eb50f3883e086a878c64b0f8143be0c8821ca1db06f412550eb8d9a1c3a874c6d90965439e42190e591ee213a09bc11f0eaa3cca09ac135001e04da43cc81310f1438e70e84051bd543860ac8020a1bf156c2ce50dd86ee38da178c27305e123f647f88fca1b7018409850d990e2435e4848838a1ab032c19450d385f6434622a8324a19f0404866c45b046920d63328667196d20464088834a197432c6b080d71589432e06a80df15f943263328682a18f062c11950c58d5e1a9c12581bf037a1eea861c63f088e0892860c667217f11a411f50bd81520872343c5190a7d1a16343861b0d09) (ReplayFast.packedGroup 6 0x1b74142534388760ca29a0c6dd05054cfe01d827ea563019c958533d9052212299dc18908ae197411953398dc60b04146454980a60b0404245438a8618b42a45337960e2c242f38b02a66b0d0c37d916a865b05641969214a6670d0c47f533188e60fea997c5650ef205922c1c58b0b054cb618c872126314cae3409329900e233a993c37f077d4c9637f82a6a64717bc5835321870e47fa98fc3030d711f2e3e5879ca63b165c25a531b8d4e1d2298cc0bf060d4c5e37793158d961c42989c475087d4c4632887d0a61f2004861530d886e08d21efc3df03b50f3602d83cca6171be48a853098c9a166a983c47b260b19e412653038c9e14fa46ed1d711ba48a2980c18502c94bfe3628498a5fb0ccc14652fb8866100297cc03d25ef1b3c25852f588e6091a7c0cf811f5d4bce1c081649213242481482bb203d4bc632e8230a5df1954976c59b25d718cc2a052e98c621a3a973c67304913e067d985a91f014b262cb90e8a4e3019c266525d9cda06cc70e525b8a36032292bc80910a5486e0608535235147769389282a3b31b54258517188e20fe2891c0e30041447e239921ca223194c118488d911a2154146490985a20adc81248ff8df60a9a47cc829000523de38084d091eb056490d48e9a21a4b222f0c6f70bc1236e36991d88dd3017437448d784b645c246ac48b24b9232e242925691931b3c8ee48c78caa448a462c65d223d0996128826484d30944134449b8906126a1ebc40507ad130624284c0851b094c146428b84a60a2a461c477222121ee271925a817721ec05d484190f6210241bc87b106d206e46b881a9183235c46a489991ae2262404c8cb101122ee46588ba912f23a444b488f91d2223a42ec8f510b9201e47f8806886323fc218489391fe224a42cc90910b12186484886086fb23e41be47ff91ee1ffa34dc8db0d35189e4648626917f230c313486d918a189a42cc8bf0c4d206e4638626900f2304313443190da10c21bec85906f902ee40d80ba8007201c00147ff8ffe000a404c809000549a63e386d324d14b96357874aa5c71be426552e18ca6480a96fc5ff24994a0e02f9282a52b137c94a524f891a493a155c25b0555489e12c9226a3df12448f751a9891e46a28ddc66d2375473e16591cea357122c8d5518f8916463a183c25d060d0a9e12d82a6854b096c152451f891e147a143c259050d0a1612c828485030964140428384b20a0a151c25b054512be24584ae896b122c25a44d1891a13421c5c25f0715159e248856684ff096413f50f188a643c2258c48b096112b624584aca2db01bc8b652bf8dfa4afa8d2c06f234946fe23a91bea29b01cc8a6518b8916462a88cc65b22314b7621e843b07f14b6e0da8020865b04840104327864e10dc19652d989ea460296bc321087d496e019925aa5ab005c08152d38df2460294dc71d0e9123c636a929a911723c4445510388e2440a947c8cf0cfd21be03282dd251d21564378854879b0afc1e652d18a3615121ffc03d09fe0ffa967c0ab000e04ca8b6c25b07ea45b2966c25b07ce1bfc15247518cba1d42947c25b251d491637e9244a597233c453c8ff114d496e24186bd24b54b263b9863502c2159a8a7c073229d48962ca9224a58f094c19c828c8933120c24c428f84a60a3a1e6c2530dc60f32903c06f04b60fd490352878da64a1a042c02703e20212935c25324d54b1638092c0a587030431a52c180da4542947c6ff251d174643f80848b9717442e5525580e249522c1c5830c694afe24680710bae1342267c48d00ce133a95ec5f317554a7e104929ea5031b3c94052bb8ce21a4a940c58f250121ae484886b08614ae622a83c6a56f04040ce52b58d964a42959c6af0eb54ac624686f309f6133a8a1c25b2285168e01c80aa8b3f167c31585a28967122c25952af8cb208c2956c71125571a7c3ad52a98d9a4a9e3788710a54b18cc31885d8a54710f41a252a1886e0d121e6c3cd051d4a6e245804325350eb61d6842aa53f17241f481d8a53b0eb41d1843e8f4f1dbc3d351f984a647e292ac6f3091a13dc92a5271a4e2222a94dc53d09614a6629d85350c69172e2e58634a52f17240ed529580aa49f23d5c775087d0fce1f683f3087d1ba6374848524ae16c444587ab11e3232c47851d98f8e47643cc42a984b60aa2476c8f711d94a4e129805323f31bac8fc52918e3a1d32044c479087d021e043800101114a3e1f382a8a51b120c0158498a5171c743ad519584024652944c6ef0eb54a062459280a4cf499c3a452878ee21f1c3cc5285900220ea8f5c303087d21fe8f5887ea503011c940528384a61bb414751a58dea4692940c4fd096549fe1978138a4fb121437485a7098149ee23d92798cf2092a93bc5b10ede1ea293ac005002a1b642c684b2a4e7451444452719196214a937c6310a7d49b62e185bf0c6949ae19a828ca4d31d2c933c6af0f31499624186c50ade1262931c7cf087d17863ab86b88bbf177c31785e0a2df01cc8b752618c06497e2ad85dca4bb1dc436c86b8a4b715c424c52598db216348ef50e9891643a292bc6e90b62130240cc8cb10310ffe103806301610ff61fe843907fd1c4e3668712a39f09448e752558b8e1342929c009000a0752928c00503ad132e24684caa49f01b426743c984e606641e2c3c9086a0f12926c64d2497)) (q (ReplayFast.packedGroup 6 0x47a602a91e92529541e16d8710a71f0b1c9c75505808e48c28f9c71d23e5020604088caaa0709dc1915501816e04fc07054ff8cce5292a7ec6f5054d53ee22394f988d21202a7bc4f509e60bbaa7ac1ab0479472e32b8459239553ce3808073268d53c6149829522a153be06f8226a9db0a4420f82f2a9d70644a74c4210431539e2f98af8a9cb18ec06f8227277a5332a71c46507aa1204a70c86310e9537e3918634a9bb097412d8344a9b719640628634a9b318fc9ed54d7a26600fca3754d58392073c01054d38bbe178c2ad8618a9a3156c300859aa92b0ef4a4a54cf86020d2aa66c63b2881532e3c687930d715326239867703a2092aa63c6a90d3a1e7aa62c50f0a0e1bcc8a854c38c7e5282a60c473037a091aa5fc677037e0922a5ec54f2977203c45a54b98cee06fc12554b788e6073412354b58c7e52844508680a9671994a58c63f294252be4508682a95b044c12094aba2be1a12a54c6d9259212cca53c0fd046d529612094a3a2be1a02a43c603290d528622780d5044d527e8388ef509b6420aa0dc7f52835527638f851ea937117c3ea54998ab217ac2bd54498cbe5122a37c65f28dd525e0c483c4a80f10dc2198293280d525636d8286a8eb197ca3a549385260baaa48c41f291f0a5c175434d8cea1faa1a4c34d08760d22a46c18b255d516e22b945aa36f18ec9f291b6a917156442c548985220ff2a0dd41b0f85517e3db945ea90f062c2cd548588e20a44a41d2dd068d5206087814aa8ff506ca1b547d8386086aa3dc6d1050d51e623c87eca8ef194c87c5475831251baa39c0f7226551c632886710ff61a4aa37c45f046551b607b8230a8d7225c41f54698cde181c34742a58dfe0a92a33d33502a151962b18164a8c700e4057546180d60a8aa1ed43d1201517e0e283faa8bb19c4348545b831208baa2cc6d705054fce0b393f2a7371b4c9cd874ca8af191c3e154558eee159aa29c7792745514603782a285031b5c140512fa25e0e729e1c64d2785513e29786230cf9513636d86d70fb1512e39b86470f89512622f87d6a88f191c8db544588be431aa21c78527ad5106289852ea5231b4c948543f8ce21fbaa1ec8a90af550ee14e9216a873025c0a95437889a1e143e0543584da0e041df543388b603d4117817b030e022c05191fb280150c6327868ea85303c4a14542f85f611e41a5542d84da0efaa15c6f50e1d50a60728020a84f09b4175542586fe0f0aa11c6310a89508628d8545283f1504a0ec6d50965506e40d8904a83318cc2a25417a77214aaa0ac0f902a5504e289852aa81f194ca0754118ce21fec348540fa2ca08cc01f80e902f600829ebc44d27ae1f02a06c6d90961502e3298232a807116ca0154098abe0592a03c1270689501641b88aca807194c9da540181ea08bc1948323030e4ffa121c66d023e090a9ffc6d705094ff6229864b0e561f0a9fdc7c706494fe613683c0a7ef156c2ed53f581ea44ca9f9c77f07854fc607a822ea7df19bc3038690a7db144c2a853eb83220f0a9f4c06b00414ebe35093aea7cf018409c53e5920a230433e53e381f20ca29f0d1770aa14f7e33990eca78f11dc9e353dd8dfa132a9edc16b04494f669428224a7af44bc1cf53d5878e4f4e21e8324a7a3032c11453cf832e08ca9e6c8a90aed16062c08634a78719bc9e153cba77a14b29e4c17504514f1e094921ca78b18343268690a78717fc34853c182520d2a9dfc6f505494ef644b8832a7771bf426753b9913224129dbc51f0c694ed607a8234a7670c8c17f8748a763011c8ec53af8d5e1d227c8c5910f393b4e14883449d57194c11a4ea980e2133202dcf9100b6017c02e8ea880b73e44769805b1d553e46028805300aa3e429b3c6c926cd4eb60ff9214a75700ec1415199a6f20e548cc404f809e050403f422d807e068c1168634a7531d6c34f870ea1c301a487053a78dda0a329d2c36116d54e8e0ad838aa7434e2c21f533580d64cd29cfc6710fd5499603692d28ba31744932539d8082054a97fc57525fd4cce0359332a7371abc3cf52b38d524aca9a6c02709ca4d329c2c6dd2709214e42984d51032020a9ccc2c50d8e0e6403f884504d14dfe022937ea72f1b448ed53958eea0e2a9a3c6dd00924d1a9c9c0450db60ef41425391808612ba9c7c6bf26cd4e3636e8049096946a606091a8a7171c9418353898d5e1a7c3cf538782b20ec40d05385809212ca2e0c5c10b7618d299ed33d04d14e0e2c791aaa593011c96453818a5e21b644b886ca6930b6c9a4536b8d9e4daa935c6e724d54dfe17286d126fb0ec41425379872a4de29bdc6c9092d4de63638268a6ef1464394537586fe0fea9b9c6f3249d46668cc8418a67b4cf40bb537189aa4d2a9b7c06f26914db61f18428a6d713cc25848878e020a9a040c887010109fe1d5827ea6d31ffc40e80e09503081c5405367805e0c341335365915222fa9b1c6db0509237e01a84d911be09a29b0c6290bb94d7e34e8282a6bb115443e535b81f2150a9acc19121bd4d5e0dc8164a6ab018c10280b0a6a70b9c01d8065269148a6368828291bf462446f9228910b18bc347480b910a202c134535185d202c29a7c05f0dda49aa9a6c571093109fe18d827e911b223426048dd91ba13029a5c6c904ce44f424c53498dea1b449a3c2a9054e0a148818282a68b) (q (ReplayFast.packedGroup 6 0x59e6b3c843eacf72ecc20b8d10acf319e4b12422181960882b3bc1910789563622a958d077d59d61368326ace71d648d356018eb21d5cb00567188e206f4aab843f06765522b37d2852a9959b688681a4acd71e541e3566984e60efab33c2730789599623c8759068e598e37f95b4acc3032c113565f8f2a56eab2ec2912aad596e223954cacb301840348214acaf0824125565588d256fab29c1c3098a177ab28c62b0c66151ab27c191070258fab26c25f2c05592e087834aac93449caa9564791fa200432595530f86032c395935ca84718a4a1156458c6e43e2b21c2ff087d4b6e0dd92daac83018405755fb820257ea982c47b021e4c12b1fc1b5281158f625c854eac77087410b8063015d491e301855b248d58e632587c2ac6f11bc120563587024402b16c64b08a658b4112560b825a582ab19c7fd2ab558c63db83faab5b511c9dc95aca94f064ca53562f8c120862b16d12721e158ae688840b1c6158a612680bd2ba1589e33c90ecac4b093406195d0ac471e641e156218302064c010561f9c6210345d9561d81ae586e44b9440ac3310f41a35617878a4d042cf520d88ae4832ad6c6470e6e56b263bc46708d231dab0ac71d0649584e22a843d074a0c8ab08c51b2ba1235e46b806b26094aae34e92aaa56f00fc95b560f887a10dc98f4bad975a06cc599560d887a10dc1e0560b82560082b04c17d004138ae125910f03b532565c28e2b03563252b03c3830ef958161e083c3008a0a0a6afc7331abd580e1c08020ac031154880911d07061ae2affc655093a565c2cc55fda1ae0902afdc65d046d57e6a9483c6abef1dfc1e355af8f6a56baafac293025a0d22af9c181004157c61a395e5069557be28c851b060d57b623c87b50f5e4c7aaf5c0430a1d4c7e88e931f087d57a60209228abcf010491155dd88ce5772af2c06b0551578e11a8233007e482aaf0c1131e5d577e13682eeabbb11946c555db870610faaecc1b30475575e350869d0f755756ac683c6ab731154adc55d3aa2a46f2ae8c24b049a01a409955cf808612d2ae6c01703b51dde3bb86b8ab975494aad55c980c25522ae3c3771cb95716aaa9100ab87019415155c181860c1aadfc1130cda0902aded55b2a4a0432addc49d0c1e167aadcc3252b6f0e8421f55b58cf211ec3f755b3832e08daad8c7590d7156be3d786b8aafb1964abe55ad81b25102ad5c55d0b3156a617f9376ab4f119442b55a590f21202ad1c4690481568622d81010651567e3ab9376ab3b116c080887cab3711cc21f53cf88ae4f3aaccc1b30cd608faacbc6330a7d565622a8197020208daa2bc73128ad564e13a82f4ab230c04769558fa20a192c89394a0ab1b10f4195533186fe4cc2ac5c4570465562622a82792b0f0bec1925433aae250ca9ccc031273152b633294aca9cb113ca7251e989be47a246fc6c911bd4dbe16d936e8ea3001c3a854a98db252a2aaec6632ab955160399544a8bf11d4a2f549181225242a43c55b290d53d633594f4a7b7112c9ed53f988aa4fe22a4c4e90a914d2e01a934a87bf057c1ef52fd80b24bf21bec25706f90be612a82f8a9df113ca77555388a6554a9bdc03526f54e9e02f93a6a86f190ca1b52ff80664bfa9d6c0632759512e228944aa76b116c9da53cf8cb24f3aa08c651282109fe020827ea48b123492248cb80ba232aaa3c6d72a8d550e1d49542a63b1b6498e534180924d02a4dc65f29354be628092f891ef01cc47b52278092489aac2c45f0fb21d0439d86350ac21ae2ac1c4790eb20a5489655818c761a0aa77c64929dd55fe3248481105e53baabec233046a02f48ae557b852e01841775579832a08da9f9c4530c96200447e822527e643c2abbc64302da114c112557588b206443ca83c2aae70a4490b523f8ce248faa54c4ad0cba52a2aa6c6492a99503e22d940eaae303d4a2d556f81ee5232ab6c1a9218155ae3fe810caad3198c31f8680aabf1fe4aaf51b1a36208faab3c43b2acb10cc192556388ae431a47cc0b7005a23e2ab0c66b035608faaafc5ef0d0955762f3910a9da711c4769555b8cf211ec3f55559a36a1a0aaabc1bd08e60fdaaaac43d086a09b419253e9868e0d2c05e93e8a7a711549e983c0aaa7192c1135225808e4894a0e55518cba08d2aa7c7472359553606b8226a7c319b43f587e708c61d4c9f08240aa9709b417a554988f6091aaa3c041063e0a1a1edc5330a7218d21ecc3db085e0f62aa2c70122a219dc155c2ab049552f63348559297a16d2aa1c15b27294ce60299338a63b011c98e5541806a1b2424c553f80c605640ff81daaa7b06ac0d68c96a4cf1b4c933553b80d204e2a9bc6c9006a54daa9cc0f90e9154de97f8399101547de376805f21ca47dc1465535806a1b24133553385be4c52a98c7f322821f0aa94c0412a5154be3db8400aa5b071410b552b83fe02aaa94c6d7063e0a0aa93c5030e29549637b875a810b21fc042533d8d8e0e6499e5523a1ce099a8f6c6c9006a47b413355218de61c42a8fc2b30105547630886070995546e09d8134aa33001409c55178c96114c3e15515a1b21202443c073110d544e093875a91f323e40bb55118a462162944c71d2511543e21082eaaa1b1bd4388550b8de21fbaa4ad4952a130d841ab8abaa2b345643a55495956a0db4564481f903e038294ac0452929) (ReplayFast.packedGroup 6 0x4474b7d57d38cea51e2be8c15f2f995f3e2108273013a0baabe6c77907154f26225864527915f2e32b8598af8719740c397c2aee306dcbb855fb88b657eabbbc1a92eed5f26b6b80aaaaf3196422d80fb2af1311e0b58c46af8f19dc92f57c59e1e48dc7d5513986f644e21cfc443073d5f0e07e8230af8311243e156118c6258423e2c44d0f895efea3794d7034135d621f83192265357e6af8e7d0e6a35d26afc7311abd553e22e954eaefb5df470347758eea56c2a70d75529c20f62bd4c26f2f5159beb3795beaf7b117421f57bb872e20eabdcc3230e3a1b5c3a45139889644e4bad57b78e7a1d0cad756d388f64474b6987d6af6b005c0088132af674ee4a2056d38e7a5b4abd8c6550c6a14d42d057af8e560c9abd6c2710e8a0c9abd5c7b724c15d4e2299752af5303fc19157a78ef6158c1c557a5ae8e1f4abc0ce5d2f0238c2bd1c38707f15e86148979f88e244b2bcec5650ef9538e1bd94e2af373c840a18efea9c71014a715799871210fabcbc6b5003e0e2abcac01700120412bc9c01702095e463c2864302de4f5a1cdc4090735311e0b78c46af1f1134a2b578daeb6449ca1b578b882620bc9ed5789872e5692bc3c25904b60bb289cc17522715e1613780ff064d5e0e01b8104af0310147035257890a495abbfc1ab03f15df672e841317655dee08994f4aef31924a20567d88ea59f21cec77f07393b662398ed8ae230a447698349087a5c4292bc05f24ae4e9abbad7751da5586611e81a7291255cc3ed9618aeef11b443090d707aa08ec144810f06895dd621e9572abe757cc41857738dd60a321cbc453072d5dc61c29572aedf157c2ae838aaedb10fc9c5c33f27155dae086955b218a54928acc6d322b10a9ea6081bd054e555abb0c6d72ec15da61f58344ac3b58744815767870a10fabb2c0412ec71b44142576180760a121cec26107395d7e36687110d521e6abaec6d1064d43feb90863323810e5e40088fd21fe0e5c878575b889619140ba8224aeb3192c0ba9442aeaf21ccbaac46509014496229864b100223f48925753ad92449ca2b559988da5662892d553224a1f0aba8c1b507155d3e4008224ae9b01249a2574b801e0c1a89cd139073d5d26004801101555d1e194832500824d8aba2c6310a815d0e248848b0b311e26020803f077d1e1e3c486990f0d56c63ab95b0acbb1084b2e5741800a0672b02c4592c0a1f62b9fc047077d5cf68e49714ae770f0c02283c0ae7300e417557378aba18d2b9ac34b068e01ac8fe5733801e0014083573188b21e5432b87d88a8f19542a386330b415cbeb8a803b077d4dee26a937aad0f5a1c5d9561fac3e3972b96c6a90e215cae261850cae530c04075925aae4f1b4436683c4997706b40d48cbaae4b1abc35387baae4718042ad9721893a4552b8fc6d30e955c76a3c87e90cea5c6e37f87baae231f6cb88571984ba096c1a357178cea1fbab8ac3bf2de60a0ab89c29506915c4619e83f8ae1f156c3008655093a16620e6c1cd038e0082b86d7052e1701bc1a2565d86fe5972b84c46d2b7d5c1e01f804107895c161a583452e071bec1545701ad0639728c8c65523213abe75e8eb1056a3abab7fc00502654e2e061938aadfb197ca2496d30e3a0432b7dc65b235a1cecb6956f9ab9202b2a53c65d08ae529ab18c47b03a258c2b7bc5630c6959a622b81932cd148363ca920cadeb20f4af9c82b03f128ae9e784570cba4cec46287512be6562a513ca2714560082b79c3bf0db60f0aacdc37f2b355bc60b3946eaddf435ca7a56ed8c8e1cc43e2560587821b5cb0256ebabde10fab74c0390339599e0c69666adcf01a40ea56e580c202aab71d0fb21e15a261bf9688adc320c441581f69db319dc0e8824e9da31edc9ba42a7854e0fea763ced11d8e0b2c76c56c78c52166ab52d6a52d8e3acab6fc6792219542e377950aadbb158c2ed482f905e12028d8c66b23615b667fd90030ade3f7ab4fc6452db133be677969f19f55b6e32284472db305b411256d780c201941a2543b838250eab6ac43d074e0c92b69d55b021a19e437b966cacf759ec72e56bd88aa0e84b5e56d182da5262b67c45504ee5a5ab4fd69f1c615b3622a87930e861f4ab65c0d704455b26229954cad8f0b4c15c9034ad8b114c87f56c39d72050479756c189b23bb2b23c4532c8d5afe1bf83f6ab93018cae455f788a657dab4dc0cb2d355af618b843ead77092c034824cad7311540c980fb045d5ade05596b5007208bab5ac03701555ace3cc83c0ad63018c0ea56afa3b6542c38856ad887a0c8ab55c0370159565632c9594854f1bfc03582a6ad53159c31a56a7ad4e0b2415e8fa8ad4f3ac41588eaead4b5a9415f82bd1d795a967e182d51d615a8e37887bb0d421c42b50c3a5087d5a7e2078bb2a59f0184967569d82ce0862b4dc8112aa55a06b40969980c6076ab4bc03706454f4e13c93d2a64b0194992569586960d1437d969380ca0aa2384c4d50e115a4601c83c4ac0311e4b00568f8ae61f02b46c47722015a2e07d8322a21717ac885568983a20feab43ce6f0bee3a42ad9c6592b650a96152914d054601bc2ef568588ca103424055f7a1fe43c40b395f68443059c11056838fea3a6a677d683082e10346775683970a102c5a148d78cf211ec46b5681870205641df567f88921f02b3ec7b70fdd)))) (q (q (ReplayFast.packedGroup 6 0x4a1411f58c1a7b64a14ab053eb86fe10749f558bf88ee19e4983824b036a582ac5ec63f151962ee23c87e8b1731bcc26553778e764ddac5bc7410f221f62a1ed4370f0a50f2c3dc44b04495b2e32496caacbf0644b2f579d888e61eaaecc46d2bb15dc620f9770accf1084b33563f82fe58faacfc3032b3d536622594d887130e24bce571980523ec2ac2c65f2b094fa6b8c93e8a8371124a0d540188b65002196c069065923d60da88f4aa6318f4a9858b589464c0401058a5888e62929e9c6cd27a562ce2e39898b15f62bc08558b196b217bc6b752bd8bf24af2c57c017033962b62278226b157118c21f58a9a88e2fa2c3dc44f30f5629e0078005021562964178226a6af05f49ab508f8d9e423ac51c6d9096962860889810b13f449ca23589d88d255829f9c8012aa6032c22a8329087a4fca86ad3f32aa610f486a589ba88e2aeab1bc1112c6d626603884d0b12f003c0028102b00740b434155cf8cce52ba1dec65f28de0ef4c4950578a7a573a53fca7f300541468b685d89dbf0c143944edd9dba136476f4f01a0a2136c82b4eefb06212ba774d06b1dd23bbc78058958c6618b42ce589388b21f62c48ccd506d62acac47c43908660f02c46c0170012041ac45c38323fd62262948f10b10f05740ce5885855e0b1476a581b84b2606ac41c65f0fb16206284848b093e1ae2c3fc0c3087d61f621e837f2be161ee2298d52b0f300241c081852e2956ce22b95b2b0b7616c57c53018abe4c023c7c3830f1d61de273906eaaff113cabf5803b00629eac3ad6210465423e02184b2a0fb111c113506ba0d641f426d908eb03709741924eef89b23bba835c4e109ce41aac04c63b0c7238f26d4c63b0c7236a262bd81b18ae0dc4c044c5798ae2a3a53fc5f90be629fa905d70724154d5e2b19356b0e761cc5f4835f17c561ce1b5835517f12bee31d863915f55afe0e296beb0e33f3c16acffd05aa3ae2c37d18b095a46ac36c83c4b0db1b3436883c0b0d71b3c25958698c7a18e472a5867888e11145f85865b0ca2e3c2f78e4eb0cb17d42f38b90987718fc31d8639187560c60249830adab1154b6a586388b2532c3ec58618cb614fac2fd5b729f1611e12c9846b0bb199c409823cb0b717e4542585984e6012ac2bc0f3004161561bf985388ea0fda980c3812601614636b93aaa6af0e049ab54a38cce528c11e584f8c7a18fc31d8c3eb0132a441b2981a8f1f1e3c8ff5323b01217bc2fc8e6c8b134c8c54245818b121602c26d5b508f64afc125584b878a0f0c22a8282989718f431f8639189561267208d5129de30c2b04c03f2c11611e12d82eab08b2004a77584388360bd2c20d08121261384779583f88ea1fba9eac45527a960f636a84acab9f1b54ae7583b87020f1ac1cc039078d60de2018480b02b3294c0a8c62af4711d43d797a2b06b063402555b7888e11142248bf2a62710cc1df50479e5e3c4409e8eb8a05b457c11f50298cce528c11f5025ab5e1fba811c03b2c81407e1d595b69daf0dfc9894ecdabae4522764cd3915c252d460e4ec7842a0ec410d42bf9d9a0afc76482b5059a3b1a15fcecd05aa0afc7634ec99d920b0480f4ecd9d9a3b5c15882c91d8d3b5e81a82b31dc53b368149025057a3b32765d02d1d960ad41668ed69d973b2c1609022a05b40b478082b3208d60ce2e4824ab063115402180472ba95feebfd8baf0bce2eaac17cf1102863ae2c16c43d086e0f1ac06d80d1cb160a61c09828b05717d42fc8e68b05305f40b2528d837e18242ed4c5786d6315a55ad14525190d4655a8350b00b18f431d8e42ac07115c7e3d11d2c0610fa19bc06702a10cce19b83331f8d539ea738b02afef19ec99b4351b00a5fdc1a88cc8b00b346c66b836715912ad6c028ab4b04f1aa434e8798ad67096412f96b2b04b2cd42fa8cb8b04709b4a87435bb0460d6c1af837118b1608e5498a9906b22a3a1adcc7306b63172aa8c0f72aa15ace35b86a52d6560863338240b03f199c234981d8d06457c120581b98ba319c1b38a98b033115c35795c12bb5605e72985f31c6d60562058c96b0272e542fa8e52b02311bca7f580f8cce08f21a8c35106aa2aa273bc63d0c7618e473b580d8bce394aa52c66708d25292c05c417081a2a9ac04cbaf0bda2e6ac03c3c30ee2588eb799622aff717bc2fa8e8e956b5fec55a8365154960161b5835f06e2331ac01c5f515ed60062228449158d5ffe33185b2affb17bc72c55cd801e5732bfdc35306b22a8abfcc6b50d561eeabfbc35b06a22aeabfac65927695fcebad92852b315fc6008800503455bee23d96faafdf028c0a857ed88de5582bf5ccbb049d4a46a4d929128915fa69a08281246e150abd7c65723721f52b1cc453100223f4aa9963901965ebabcbc1c1053a0ff264ac18b046d2eb65d68c948eeb5e5c3ba53398cbe59b28f8c7590f75152699c91f10a915b9e3cd869d230d521e32c948699775f4421f412f825e5b9a5d6ccbb17594e8600b838527415a2e137968aafcf19642cd56fd88f6117c88e96fcafcb03ec0c3822eafc70fa421357d187de5f4278fce9d1e3e07c478556ff800e5bfabf0c20504955f7e003800502615f7601d80aaafb719d43f6412f802e00440974777a21a1ddc31a4dfd82da37f2becc25f003a004c0eb8400afaf582ca9257d585da0bac054870eadf7) (q (ReplayFast.packedGroup 6 0x46c4ca387fd20f63c84855852914691d9653586b10d4666243a486ab0eb6006c0068105123211e444680150d6a19c4c9a992b0c9a4d74c1791cd0f42655c098824b040e1d943c390b2b313650422e86b10d561d6c535801b001a0414530993b331221f43e69006b31364eccbf900694d729ac78a8a610c9e64aa78ad1b11e2929aeaa787fb0fc229ac53058899fbe62247ff598782ce032c111598582da5b2acc1c7e111021ff24aec48d09162572cc0c73529c9659e32d874aae871964ba14a6bb2ce256cca38a6b0cb64432cbfc7e1221925764ae8506911b1ac4355875b065e2232c9dc7f914212236c9d8a1f1ff612347f58f2314c264ec35586a30916141c282895d0e2264c415682e10b4a3efc376805f1119257635586a3091a122c4ae8504b2fb04a4983597b8c7e65aa86cd89d21b253e2cbcc1ab1f1d65b6cb68a16b27312342458fdf32723faa8d8c7f30ff2285a30ec61d236124a60d98928b1936324bad597789c23b9acbad3290cfd65ce44b88d2b2e31fdcb3f51b5a36a1202c22d845119d4bfe87692feb2df2284b4f596d94622532cb5c67f11425362cb4d15f0cfd659e32e910cb18311bcc605931927e17bc52d4f01aaa24fd4c984ee3aeb650142bd4edd9dba3c0477153d7a7ae241c21795a4aedb0e2cbb6596581ee56cacb1d9191eb9658632e80f7046d657e07a9114b2631d34a2457e789161244bf3592588be08daa36c6750bc54a5e00f801507d24a5a97fc6ab0d6a1eec946c47b2971413632e946c9ff311641e14edd9dba1384273904c94ab122c24887950cae1682524c67725192866245849112ab195c2cd48818cbe44323c3d10d0f0e22044ad493788925a12440c657146229aa3c3c787110264942ba8a19091a3fe4c9884d9202924cea7788e591421a12440c01f001a06747b1478794aa007c006819d12aa3d8c2f2910d0ca224dc26a87bd09161a1483d88cf0aea4bfc4008933110253644728786926f29240b6893692ab007c006819d091625547b1857520f529562458a551fd16576087823c94ab007c006819d14aa65744aa4a55803e00340ce8a3114aa65762ba8f62b2b70b7415456a7a7da452c4164fbdad4e3ef2cacc8cf11fa50da114c5290aea08a2cabc6a3001a0c9c9ae82e705096506328992a9e475044c9986950fe23c56ca08a6a92bb02a438847658d621a8c3a4800d003604143b289fd142e253439880d70ed63c8a3b2c7f5146a257406b8f170eca3c524d4c7310e6626a2caacf851f11654e33785dab2a364ec50f594f8cea176aca6c6730ca61a42c7dc6c331f5652e23b94b8ae2318a4119506d88ea5c42835d06b09be13a4272906cb29319d431a4eeb89ae1374775426b806a09aabe5c48b09225f2aca3c7f314613bc62718ef0b28b3f847f684db1d75600e333846d300525162288944b2871f6c80c59419462256ac9fc477049964ce329992a946328c4c999937b26e123c248993b0d1264f63458634b2771234c989912b26f64dc2468ff909ae649c809593989b23ff2c98c4d50d561a8c38756c189ce5b02c69d9312d8950b61bf8455285942fe33590beb13f627ca7756bf883a5afa218c25504ae10c2518ca3131a629822b6c56d10b1634ec699927b26a401ac69d8d3326e3fecc938a4eb1a7287cc99860b31a564ce5308a318c9664cc51899373272233c40088fd2aa614a4a8b59398c9664ca9e5c0d7279564cec998682b26f122c7ef59358d161a248864831906222a42bc4a31919e23f4a8b848b100228c4aa94a3b94761a02518c0cb0e56150c51859338cca290a51dc6650cc628eac98d1272a2d634e24584910c9a634c2cd992f8efe64b60b3962cb1a7122c24898d2b25719c4886592981965926b249516b24f15bc2b8962cb24b122c7f459238aea126aaf5c0372bd5648634e86a70e99339e0b7816b17b12cee6738bd102da2ceab63c55b2d8e4fdac8fc2052d3102060288080b23b19cc34853eb8f2a4faa228c4510e6618f43e1591b8da61f1c9105913b2263fea7fbc70718c53e16c8d8f850b563fdac8dc5a90b4e3e32c8cd9191eae15bc7b059198ae615c47f359178b3650342ce5915a31603e49a059139ffa13747f559118c9a1a3ac87c2c705864172c86cd110e0e39bac85c8cf2191642622988572a2d641e10880b0aa57018ca9559058aea293a9bec04526f94a4e15e9292a4af094c92b5387808a4e1ac81d54702a564068718e36b1ff056410181dab1fb171c75458fb861e099ac7cc00f0a3d63de032803b05b202bac7ac6d921bd0aae1f282aab1e71cc4a9858f18e6a1ccc57f58ef8dde1bec17743a5874a4e8a975c65525d61682c76ceaf059a0b047d45769887a5da2c75c16d2be65a7ac74c4510e6654c2c73c6670c7a1fccc0e58e58cce54c2812c4712049638e089981eb1ab05b4b6288a131a909ae364826ab1c3115488096430eb5637e77f909d09be4232c6cd08d213a12dcc6c58dd81ee150ac6dc0610159547e014951eb1b341ec26b908cb1af0e5483b4fbd9f563ef41598eb2b1ab179cab458d38c9a1662c68c6330c5a1662c67c6550b3109ae135849ab19b3ec4859839520c95d060089740a7b3192c22993d8b19703e4193513da27a126a66ac73519a96326450867eb18f4b2c33f58c5835211b481450df8c9a17fc86f55d588aa09b4aea58c3ad8a) (ReplayFast.packedGroup 6 0x554a93fc47b221d49462ac86630b6948c63278692a05b199c816867ea3f71fe481451f79dae1eea8f9c04320ae12d436c87d8a3731c7c870c0c10a3d003600690e0a04b0034812517d801a62fa8aec00d3169456e0069874a2470034c31510d801a59327f9c00d2fad3f1e0068fc69fb30034b014f8d801a5eba791c00d2c113c5600696209e130034bdb41cd801a0732761c00d25b53ad600695b0945700345154eb1801a582a673c00d2c0132b6006931e99530034b074c7f801a56ba5e1c00d2bd92cee006957c956b00349f44a6b801a47ca530c00d281d296e006958494ab0034a6a4a4f801a456a521c00d299528ee006915c946f0034a144a31801a50ca196c00d0659178600685e0944700348fd4a1f801a46e20d2c00d03491ae600686b8804300340104a1980ce4b62042c0852699285e50b8eb709ae3ad250bc4e509be3f72508d41d0a8a12ba4fec58f233527de321943c93cf00f425749d990f2273e2029754936b4eec2ed49a7934e1ccc3988d2c934f37cc39a8d3692ff00e4031815903b64b7c0d0495d8d961d2a4adccad178631fcbc68ca892a31bd41709692927f0b74c834935a2ce106c918492f8072018c0ff80ac82bb05748878433046524b600694d729a924a6223863f2b9e089a48fc41321b124662ad85ff0b31088e0b68222922300341948325017a45f2484c2fb08e210fa465c43d086e0efa454c04926824d749a24895801a039cc2b4881801a03bc89147dd968a33a42098cfc8d6b339c59d405bb0ca016a358cd111a16334c682998117bd1a8e00686d723e5152e0049250891f0034bd195b080b7394472b85eb1725007e00f8ebd05723f0a00fc2d305763ac2006ca11001a0d844e7400d94220db44da801f14c2016c4bf8667142211a4006993b091e1a14a1788cd021e57f2006c5e5001a257494b437d8b623fb200fcff3143e64dc3f8801e81030df4435405ba3ee003200fcf23001a181c247927e803704a4a60401591522252006c081001a64ec530400d81021fc402d848f002a006cc95864d0c9e194c006854b021a04c2006c01f001a067402d801b020a24444a88a37125e1ac4511408181022984c938f2281031f744ad80810bca1a8cba18f088d4702042f286a31e12065cbf346a381021a8c35a99310f3619d4440488988d252b2040ca110fba016c33d895b123202044bf8469295a290a3eec21f0fba232c44486849197179478a801f001a2864be587950335222644487dd146218fc46788012942232c4d3892d142e53644ec8a552e62059c3a396cb13f9232e1bb888980b624623eec93f0fba05b452747dd94223c2447290c28dd34c3c46746ab8886104c240469988ee4f02248c6770ec9123633887e680b7016c50f86ab00b61a8c387993880b7016c05386ab0d461c447fe848f09171d848004081891e64cc086405b9fe6298402d808114d6007c006848b0fba1ff4440848d1f96443432b87c9033a3f5cc828f54891b284453087fd0fba220449f993b081a256c4fb863f088e1edcc988a3b14b6233446790d710026274b4f897f149e195cb6f40819fe6016c26a808107962984247848d003e005424595b508ea1fbc33a993103ae4dd424889091f963f347598f831fa2232c374861311121a642b48ab4921324fc508841313cd124600f801503ae24247c6408180b6123c00f801501023b0c7ec95b503aa3e3424881e9126a24a448f4081891e007c00a80812b6a0752a36ceb9253f3f3c0f78f5a89231234248946c8103016c26a813b091a122c7f58fdf1d723e1c7e7802b03d202027f9c48f1e4618147f9927f8ce21fb43f384752ff13fcec9a8f22928b11d43f6405b80b6123424586ab0d461c4428445c385a6405202dd94100b6123c23d95b50cf2251202dd941091e007c00a805b253e07540eb83e30b861fba02dc48d0916016c16f850880b71234245805b0a120ab426a813b05ca05447df8fb11d72123c246951f102a439493f926b1fe549fe00a801b24fe4e9aca0c48d0916141ac9fc6750bb164ce3fe86791101621607a8322a5ff06a4c0152978bca654281ac44f2d3d242649f897f0356296a161c90905860b1c1579034a3ef123cada867925fd46c63b19006a2770b0c7d850b3a14e1d8484f4f2185863b82784c93f0bea293a51ac05523d9152e2a5848d1fd5152e797848f0a9640024dec0f90a8126a6c428fb0929b190c2ac816f2879251694b824a911b02b482347a191ca53623c3c2c71f611d96094993e8d63035c0b68f08891f1d9424799411351123e3588765111a179453087a1136a64ec34288cf11fa25144de880106da123c245894d146a113c31f8787044d26f6cb6836d137925165188944946b25344d394ef13f91ac63b28a3532fe1d9435886a30e9665045308a6bb276401a51ac6b10d46659c3a649a98d621a8c3a58671221a193c7ff89a9137a1cd451a4591a9361644a3747658eca64cc3d0ca613276660c80347658f421d9409d888d0d621aac351848d09163c84535870f0e22140c26a82ad1fbe3fac75c8151005601540418343102a47dc7df4a6b94c264ec8038ffd0fc21ff43b38a6b22193c8635886ab0eb529ae3e68ffe8f43223435886a328e21e84c95864f0e911e86c9387691ffd1e1e065913a8ecb256c35886a3001a122c00d8a6b020a66243a4876514c2))) (q (ReplayFast.packedGroup 6 0x28b4490879b0336292e49390df32d62474b1687f1237d248653389b912ae27744904a2d94ce26e4189831112ae27749e889f98d4a002c00e86b70f36066c86f996b331d26e620183130622255c352800b003a1adc4ee89f90f36066c86f8fc3137225024fcc3110cde644418989df8d4a002c00e86b704be09640ce879913bd26e64dc882f14a1277e4ef83c6937311a423289812a5e27e2189c31112ae28b42018a57083a3ed418998750efe277422396e314cd0c4e52586a50d6e1e641888a2d12ae295c20e8fb50842100c223864513ba12044398801044a059c95c89b90d4a1adc3cc8957062228b452b84470c8a100c4ee841d1f6a12044398801044a059c95c98a50c0e0964b7199090ae626cc1898fb29f6b118ca5c993894af295ccb589610fe2292c4f19139237e27ca4b0c96114cd295e303924c947f11a44af4a2d8d5a1a9412d82592faa1c447da496194965e344f143118622299c4b0895692f71eecaad496192c23edc4bd4a1b8d5a1a9412d825906e6257c20f97d492f7277450d846908ca25ec9ef89f29437295c32584470d5a097400982592dc66294c84848101961cac3988873065628b440084552d8a278ccb59151147e059c1cc9905143612e47d74fb793ba100c52b836d136624844f18397080a20ec4f993df1f6e25ec0d390be92431154cc4431192ae299c188837706c2248448a49df88aa25861b689b292434f1c4e5431193ba007400981d7062224842018fb7124d2486325844712f624ec23490d92f16277a188c9dd04ba096418896c52aa6059c06599910efe43c448388791242444c4b04921803a004c0eb825b08066154cc68455124224dc4f9431193ba007400981d704b620dc48395173326100cc2a998d08aa0c42cc9c837120e545c395825d04b243444b0599184b20f1495c840312c3111c4908a5721b20db44b04fc39f862474b16598f923a3dba95cc25f04b24ae2490c36d124166363fa9988b317156477158f1883663c2ad7c77f10e656bc1e2598984be0964cb6c3c1325e0efa9e8c64b088e097412f825908aa0f041df877f02ce1f04482881127a20c8abddc1672e9d26e64dc836513255acebdd823e9427097c12c8a129e2f65444c84f0d8c9e480a509c3bf03225aca4e9c6050d290c464e9996d081a284a186c30d1e2e0c44786579188ca119cc9c9925137d3c361878f0ca1f743ec2179790b2e3199c8de59458c7a65c2b71d6e3090120be223882f2db554be239825b04be0744a9754818cce18fc24098a510e2032c86b9480b27311a42328966a9035204120592584b6097423b99449247248ca6c894693db17d494b49dd8fea299a4a9c50705d214124a4c70f05dd24c6c9c8a5c923b252448e8930929325244a989dc9347199433f492b8b92185a487c65f3249242e487837706da242a487c90f06de268a493c92b124d274e4d18921081a267a493c9d313da104c4934997b312265c1b689c0b3130d5c1b089a2ac6f199cb1b59838afe4a62cbfc2ad0d5a1a94388596d8e6627e2cb5ca671f873f0c4f1594582520d12c76c6ad055a1a9412c825b0e2247527e1c78514953ed61618990924b1d1c22e981a923b24940ba891c92a705ac4a94a17942e6512757d8ed1d5e3f0c1598fb4b2cf1014bab59578d661a94867845b0e92606a8b8c25b04be45c2ca8c0a3308d5d5eb1c9756a1f750dc87d86aab28f21e4a7c494982da05bc4a459418cd606aca91593b9d463dd426d8f70b0a719b4c295011a02216c47c458538a264e024eac44b2f1524ae4ea8409080a24aa4eac925081a275288ec45f22393ede12d825f30a5284e3998940861b0c441868fb693d325044f48413142564e63fb8a668b2731fc2c9557d8f6655f289cc405227164de23882fb0696116c21f8385070e1a8c07480fb004164d604e826f05d564ce3db867523fe3ad48d353598f2a4d62c98c6f3258163c6148919c957f63c455f8731158d64ae1a58a6b06893b967758ee4a5b71ae496d86ef0a09649e00780050209641eaf996c4aa2b545411f59058c9a12748a3860b0c66166ac5fc6670c7e17e4cb558b585b25a4ab7ac00f000a5bd2c3ac19121bd618e1bf841d078556863a395a0b0af190c40357f98a5a18942bc57e78ce648c2bebc47724395a9eb53954caf9719a425c8552a6ef0c0c9bb57b7835617bc81457af88ee04a4123574388ee5592b7ac6731d86049412456df8d9a4522b26c07903f958862f78680ac1f0484006560b849a5aec59d56098cc64a5ab01c56303921772b00c7b30f5a1ae2afec5ef2ad157b6b4c800915014b2e2f385590cfe4b2c2bd46a385f61a8aae7c2fb22ae1a8e1a2887d0d460c8aad8c72b2e6156be0b388012d8954162ce95050b31230e33988c2ab0b435c860557d8cea1f9aab2c673243a0034125552388d25bd411f5107900223f4b6291070f81547e86b91baa9ab19c432887eb034a1fb2a2ec65328b93b8e32281751dc5532e1f295c2851f00a415980532a460a3aa50c317063a10faa1ec6f10ef21ae2a19d3790ede210c47687a8a853027c0498020a81f0ae493553e9817a00fc00653c1849a4d362198234a68b1944339845f04663aaca6b921d049602f400641a58dee1f5c38e81a4a63f0becab2912ca61f01b426652db8e3a1be435c52d98a86489c7d852978c721a0247cd6c511f2) (q (ReplayFast.packedGroup 6 0x156c2ff85dca68b047c58052b988ee5ef293fc2712b0d49e60f681e91d75494667d8c5d300633b2828d14320a1493632d87d8a4971814925521784ee44321f8c2f300760bb21f5c3f107d610fa8dcc15700ae1ffa8dad711049545c63e39266a2b70e14a3250df840e57b2097c06921be04ba89cc0732691444e34e84b0a1bf04cc122987ea17f13f438a501d82ae4cf27e1c6470a26189a7dbc6750ab64a64a434fb588be620a7d4c6cd0d961f42799c249048e18a49a643b387664d8a2e8c02b09ca1742795c009000a076a1fdd4d9114257f21c3d97d05f63b4c67e847129ba0bec6548ed31e563454234847129ba0bec1a2829d070e10fc220993722ae440c76987f517be192c79981a707f61f943ed8ce91a165e344ea8d0d168a4f1468890c9119e23641cb99469e6711a46748d0b0cda5acca8a4f2b85f63b4c6314f17864e5d342a14eef88d21aaa775c7312c9138aec878fb0870f11c421a8385070e28dcae74ca988e20bec1a2829d08ba32a4bb38a369953117423882fb2342573a4fcc67513f12f0e3bf88fb2cfd299e223887110e6435c40090c103ce089252bd57128010c4e1899956947f179c9284a2d8cf249fa513c60326b1247e221891e8447191411140338066648a50dc4df1dd5284e21c976893f30714bd549ef80a6503a12fc25f287927a601c952a93c719dcb0149dda23a4d1248cc64d1231274622c93ea939708049c349c58cb662da4dfc43b195126ce29b91b8933f1cfcad444518fe611424c9d6bb1c551dd612f8774931b11e4b8e498bb07a3bba4c4c45722b5261e21c987c9303096cbec49778886538a4b7c6692c7925ae33c984c92cf1b2c9e9495f88ba5b4a4abc675234e4ddcb00493b8cea58043f54925927618fc5ef8925122a117caa88ab092830dbc669493b924a245431f837706de2f4c66491190e8e0404afd8927a7260c9a492c63b1a09248e0c595fa923b33f41b68cd2922b18f468a490da4f2583c9834909ac5252322ead1b50d010e56a8f88cc871f1feca6a433188ba1d1c9f1431384ba097c4a197bc8337066c4d9825d04b20c4cc0d832721a2110422e845b141a278c06589570622272c1af846706b2245407c895f08060cc44c9995113d10cc6065825b04b2554c4168837120e43c41c7839510d60cc47d44313833626cc3958a0d0baa250c18945d58e56097412f97bd06270c4c1b089f912190c4e4c4845513c60d8412c825d13820c444ab89d1138a0dcca8b89dd130e24144df88111246107c531422181ae59220cdca0d13660884525825d04b227044ab825904ba2704223819b062653e4438887310ee435c4009639118217544a0899f0c7e199c86090c303ce1a022eac25d04be11740444313b24a097412f825906261174492832312d6032c32498ab31490c4e12c825d13826494188898112ee58e4325896e8337066c1b989908337100c12c825d13826494352825b0016004c00e825f2f0e611c189892703363b4c4849171242e117448e81472442075c2e4859f0ab60c9c2ea83db25f10c4e12f8455121224ea110c9b31496088412c825d1382255a110ca4b324a0dcc18982211316100c20f8a3f12cd262e352825f32a245c44c9845d1785088611084031e2d0886bc8844704b209744e0896701460884492899f29022602110c6b30d4a097412c822101960c9c191845d0e910886bc88447090221cc40098a512be18dc110496784ba09644c9845d124a0c8c7da898a92bf002c009801d00326294780863f144d0c4e223825904ba292c4e0992506e6096c3de963913120c4c41d8873086611541a289e3021e27744af979112cd257ec92825b04be27bcca8921712be26340d3980e93df100ca7c8a1a93bb111ccb349c38842284a4e0c45b3109262635986a504ba096419195393035207e4ee8a0c805f00bc40f826692cf259cc1089ee928f1844901494388f6250a110c013003a028ca34894902a6077c110821486670ccc5164943941a2704c7684630866295c525825b04ba004c12c801908f21f8c09c89470666261c4cb8a67124a4fd419189c31f6a250a4a3d8ed08c610cc52b8a4b04b6097412c8f331e56265c4c48335124a4fd41918a67128e270c7dac0cb1e01252635686a504b6096405186111291299e2018a62931326241b08986938311ec5258a5731da299c531840304b63f242198a5108c61acc356825d0026096400c84790eb6265c09c901d2a9e0c8c4a183351386032c4e08f018c926292533c98906c211e44c34a638d5a1a94bc39847014e1c3a52bca0d0ff251c452e4a5194961acc3528f00949724541bb8a0c873f10141bd839e92df233c864896e945b3cac19a8f3293f30ddc1b189c093e7112caa649df8ce21fb24a7c2090851250e4a38943026e253a4dcc4470c9208924cfc31114c5258622a83be9263114c3fb840b090124862f69568923b24744b08956923b24c4188c00b003a0c4418989210bfe06744cf891d0bfe65ac35286b70f323d824cfc313062224842ff89de92430c4c18889571372299c49089f913ba096c12f89f3331228b412c8a4b06da267a525c44708ca5d54ad796e293e7292c49dc93b081a27ca525c25b04be6624516c4330f6e0fe24fcca6713720c4c18889570d4a002c00e86b70f36066c52589f89243299c189831112ae1a94005801d0d6e) (ReplayFast.packedGroup 6 0x51c4534960b12b2192c330860d0c0e293452c952b12fa19aca0d88b7148154ae2f28485090e4c1c93d810f1482069ca5e4661ac1617943308a1d090a54ac2ff95f912fa49ec7548feaac1719c4b0095a9145e193c34987f128e229a42f28661143a1224826955102ce10cc22b89e513ee2934ab785ff032a57e4486897cac071e5488c55f994b224f4afc91aeac030ddc48b55f994b217c449e55ed8bb61bf492755cf88b64594074823301f6296a8f1c483091250dc3c291e2ab5f1e942d95365a6ca15e28d7c66b27d246bcc4e55a9a8e229a4a0bc483090e505a436c11f10d9569e23c838e916f122424284870cda201c44e875f0a991986330897d0ce222dc3b28a0f06c22732a95d52b12b1505e22486470e621fd4a0b551f8ca6116c8b28eb1046522dea8f88b6a9a31ae425194d0aad307443db97c6aa3f283c2f2860b0c22547ca95ca4d127a120c24488318c8a05b441896daaa3f547c3308a6912fa256423d89dcaa3f22dc2f286050c161844a958a0f08921984526864312fa296449e89590ce611ec9e596bb0fe22534a8f89e5121628baa95c6110c161794526952b1279547e24184872a3d505ea0b9456aacb0d0c200545f86fe1074a2f48b78cc225f43309565141e245c78688b7145d448624e91210efe57fcc68872b32524702ab2c97d25c22562aa0d123116216d2a9cd4470e6e240c44b8530aa5f1dfc3e1872b2bfd54ae3258483091205b4a6ec8312aed5016a02969ea79719cc3298692a2f3117c1c748b78906121cb2d8649279521b624284870cda45e412046618cc222dca08484190da14b2313c489090e189c420823ea87b20ec40096da94431124a7c494b8ca61a3a330ca690cc222dc4a58a018ce250c24a5ca21140222dc338868f0f46280c329943d08a6252a510c8b70fe21a52330c661116e1a52330ca69089222dc24184870fe25374330861b0cda50c4510951fa8ae1cc4a0b54e3814a054aa6ec7f114d2112445b8671286250f4c888489090e289432394d58e62506aa1ec489090e190c42c88fb2879510e0528214a87b515c51754298f6e177aa07c0a5043128063368a00a8031cc4a8b48b78c2224f430285e509061224a0088a714b219ac9f488b710826274a079429287a252c322816d0af150f633593e9116e210422f838f08c65582a14c60b1499503e302860b280229642f2866b27d222dc420989d149a122424398571429500630294010cda19ac51c5401916217949f48a58a7d711d41c753cda79a22fa9f4c489090a06ac2da53e58cee4fda9e9c6fd14314d561e9828ea67311e421a843708021f6c1a7530d862a407a96dc6f504b949f646a824ea4e70c54083523bae621e54afc51f98cb21ab42d0517da4761f727fcc37f1ff1457645089f2a247121c2448806a2431954b1690f102ce2414b4d92eca23b17d4a1b89f7120a188446089eca1eb116c07a887ca1771124ad3967ea06740cc204840d1bc140ce5be840517294096440930d019140760bd8880a037381c74887851d353fce15891f89f37017c26b927d24e655027ccc03f2f2606727cac6731f1b07341254259806a09620aec15d0c692396abb85f511c93c8e3fe90069e2b3cac9aa45ab8b56169c7ca4f0986f6510a6f2c43922412e6623c912c96e73e547cd85a71f312c6e5b98de5163605d45cc4de582d605bc61a4b73981e2dcc0b68de49d87051cb5a4eb58da61c7c12e4ca9858e09a2005c00b195124ee005893a92af002c4ab490d80162432758c00b27d131fe00596f49677002cc9945938016164a531c00b28512986005960094bb002c96d41a58016069252dc00b2e8529560059564871f002c1c74a518016582a496c00b1259244600589109103002c440489580162252247c00b091d0036005800c949f002c8124a4b801645f2521c00b22b9262600589889477002c8914a3780166202515c00b1fe51dde0058776943f002c7c649c380163c8a4cbc00b1e29264600593389303002c78441cd801607324a4c00b1d85250e0058eb49217002c51548d580163ac240fc00b18fd202e005966c8f57002c59d474b8016296a35cc00b14a91ade0058a4e8d67002c52146ad801628ea352c00b146d17860058a60865b002c19643b380161782189c00b11a90c460058a1e84bb002c35c40218016008212dd4a105050966aa086c91015066e3d587d4803b01241d94019845e08c421986290495002e00c800b04b2096c8ea4019b2fe002a009c0312039002e00583111496097412c89c1324a265a005c19b13220c44005825d04b20c4c4e086b30d4a250c3a5881f0d6d002e12e82590626270435686a504b6002c00980190ca619c44cb8479068e3f641a28a63084e0074177870f0d26492c485401d8ce2194c005801d028e43d434992df12171f6c4c043138626242a35bc7fd14b9066e4c8831103360c4c4a187fd0ca6242c4a4922a833729440cd91630d4a1acc3a5901a83371a9435b89c30f361acc12c996b06261d2c40f90bb033640ca80dc81f14bb096480d8fbb03370c3c0cd494392864472506c65328d10c4618893d314190c4652e8a0d28e20c429f1c64d0c294f4e1b6819aa7a3115caa84a5d941a1fe452e4a5188be29429e2c63d21914e1e31e93e5286d4d8e22a8ed6a6b347bc31a49df88f2277a9a6c7fd2035270e22b89c2a693))))) (q (q (q (ReplayFast.packedGroup 6 0x12744d689750cf2252412549ad8bda28724cdc489090e167c42c8bc2930729642f38a4c90bf431ca468435086603bc071885e92f3413407b865d2f8605ec94b4971880a42ea4b6c18926ae516c44081c3011608524b4c6770ab6060c0ca88ab29b61ae401084c527c922ae33b855b0cb209249e092c30d7121b622d93f08b23011c964941d1f6914c62ad865911561e54b9881972b6623c42d0439fa0ae3ed200cd32912b2164400c8a69141e0e7c52691af12fa199c31c87f914290e7e4ac839f235e25f21cfc6752cfe283c22f866710da491c49e896913ea59f43a98a41073e14c24b4c6670352631420683772a4618ec48b816732c228ba436ca0f08d2199cb3f86750f2a1e2c3c889e5088621b4b3e89f5080a54540d49445127921b64a189cd10da29024b2c6752cfa11d43db845f1dae0dfc9ba8401076a1bec19e91192bde1d2a4b1c6750ab611ec35c95b5049e5f1c48dc5e30c024992456c74710f922ae32f855b0f2a065c300859c8033006452c48a58cca46da2c8ca0f0b224ca2448c47b0f6e5a222c8c7f70b22199452045b38cca28e22aac563039206049794531890a121c2a6439f91361a1200cc9592652155451e80190a6216cca378663090612240b3818b073e5bd451245b38aaa28f400c853128de059c0c591330196583c5264531a65214c44488489090e198ccba45318cc2120c244891b14662994331863b0a62059c0c596f514a514c63308a650c76198c24184870a6219fc46788930a5a03644dd845b045d14c63308a650c76198c24184870b65006651e85550cc20064a229163218e523421a843301de038c42f8531112228cc31d8a649123198431e8647145114c606586610906122424388a514ca28a44bc89af0cd61cdc42c88910a6122960658489090e198c534971110b22244b0041c1836e0704440485fac7e5c744a482468033155451e936500320e7c9f4963d28de44cc0b380cb090612242bc88ab112e46bc4b691c712e10e7e33096d3148e190451440198cc2006431b861b1cee43e49e68a64803300640c3817b073e15dc4c1439f803205ec0c381670906122424389650af2229445588ad115e225c42f839f019603d44b4896d2d36258a4b4c0f5019655044b49600873f06240bd818702ce19844cd897913c25d0c3c289f1073e28224cdc17b030e121451f81a712fa25ceb8e8f3292cb25cc2bbd71d260d00663308489090a15dc5238a5312e628943319541045e0064501845b034e1fdc4d685b5227e511a2bbc66112ca299451489790aee25a450445778cc2120c244945b045e278422d8785135e15dc8f0944a92d3198407780e301ea25244d797af06a6271a4b2c965130625a407780e3296d25a62428487046208bc00c86290866069c126810f297a29124b2c66309121214aa0945b045e116c4cd88b10b6a069c00c896912ca1fdc8f1499b8906122445388fd0aee1e144ed89d713361fdca235541819603bc07180f5296e54e6241848712d2258c4b687f72a714d9651e855526ca5504b69c6390c762892aa0c555147a4d943359541119a19faaa0c66b0912121c42c5365aa8219ac33084830912121c5328a47145251bc320816726c95506335866109061224243954121f2516cab886370196216444896012e2226bcb4d8a28ac03120c24389a52d3627eaaa0c66b2da64f3633093cc947b1554330865d2a8255bc07b90f922664134b008a65147a4f3652393cd13c14a5e11a84332e3a091c9e081bb252e2522b8ec1252e395d0ea6085972e3b048401056018cc6059cb69960114a55c463fb8a14adeb631c2bc56d3890e122431e8807119e54ac50193cd13ad5ace23b88d5048d478e32191e2947b19843348a3ca79b120c24484870c861e149e6567f8ff2283ab00c4830912121c31c9364aa83580450754b7929249ea2aac55512794bd62cb84730cb2091c12681c70c622204812931c8b2f0494a5b45558aaa25622c8c63d142915562c881ab2652198c2aa8a0f2a8229344be81ad034e29a44fa859725e9550624484870c7a1fdc995459788be51bc3d5806d0b2d285624484872655165e24184851fba163c7f64591acfe155499489590fe2120c50a946f0ff2526c50185910b2e3f8250ac4850912198c2da880d11a22854a958a68942b198c50a863d2a815a6e39b8530acff4ca424284890cc616d440688d10d0959b69479306ac7b46bc4b9552b8c7a1fdc340531d8d5a4aba94bc63120494a3e092952a917f117c32f91f3121e011c98e84b50daa3ed22d9c0cb0a5a224c9474555917e256494b8a6912fa190c24484852c7a556c3d285550cc65ffc40688d10cfd155608687532ab61e943308489090a121c51e86690b6622d440793050aa958f63218489090e1fc4b1e8663265558f63308485090e49ec9838a3d034e043ca5e53298cc2297a94bd3e90c72198c2418489252e526c3bf98c70aed4a5e31c8489090e1fc49949296a7d319844bc91afa4f644cca378eb1260d22fe3308489090e46bc33593e9101a22fc31c8a08ac1f120c24484872c1d58b60b5993aac1f190400ac52d002a15e2436c46f10d9582e28c825c8cc31984507554189121214aa055f9aa161c3a4b5d30724ca25aaad4cfb7291954ae09086ad20994d263379348916f1adc01084a90b351986ad48a2f0c9e19c43478489090e) (q (ReplayFast.packedGroup 6 0x19ecc4ac7fd237d62165c384131ba5620e73f8df11742447473a58819b1a372449b8b6ab0ff1034712587d9b1a10345b55875a6661d12ba1cde11cc21e147294a9daba644ca54bc40b14ed2a5654e8a972e862a52c2aca9930062b82a06d40d290d3bbe5788a9f150a3bbc56e57d988b606249ab97d8a6c318ac9b0584d91fa2c2c56e94371605611e5818b0b0f0a2b72a06d40d248d6116c0f8a8eb06f5b04581474586fe100239fc7450e7e0972c0dd81b00415b062fa8a84960b18f431c8b04a44b15049128544a93f527cb60997720d149f623b927ca23b05bc88e5821894e633ac0dca2324b5603e261825cad1718b406444c985f65a2a14dc4c905361c0a3bec5610ef95f9600b8563276d5a2e22d968aa927108413680912925273e22189ceadeb070cb7a57d9846e574e07495d2af8f1d0c3cf57ab8386176c0338214af273a042fa8ba8af230e14bde578b8c763902bc3c6390c7639d2bb4ce0d2206364abb3cb350d563222bacc43b2d76288aba1c4050f0a42eab8dd50b26295c4665c878519115bd60dc8020a8fb1824a3e56d3944610faa3ec02114c651f29c3c665270d5a9e07480c90c5a4332b4dc667102658dab44cbaf29b238129fdc8cb27f60f12b3fc26d222a0c9c3e3960cac7f004400281a0ac7b12743058506ac3b4b0c5d75619853e32b24eec47713b927ee4fd8344ac1f5fec5035601933e0972494c0d71251577e1c28400aba703ec0104c15888e110c60a4e859002233c8648e84ab9f226c9f655a9aa925ca40e655a182de07e2aa0d5832a731d0c39e825caa5f2eb47c154e98eaa4fb24ecc8d908862762a68c449072e53e21f9c3f30ef25c6a8dac1b502f646d2a5ed369149552deb929524a953112c11352e58d424b92a3fc03d0439512ec9391fca82f1cacb28540f86f65d629fbc61128614fc6254859ea7d3114c32587312c3a515a9ebc60d322128f651e8e04a79b12842a1536988b65f9251ec7851d1d20263338a3c8d37202434d5365a192457cb8453298c1e448286ac80121a94bce7de96a50da25aba976c6a90d5e1d6cada4d5d8e621ccc6ae52c988aa291a961c4131c094aa671681a919794a5e0b28020a373194cae74d2386da348a00cc019237123e600c88f88007006400147ff80321ffa34dc0190d35202600c88089007006440151ff88b628928f1ccbd1b8246ec74251e18cda044cb5351ab8c861e143e25141a376391a89fc46d0352448e0b698c29f6f4e448d591109e6b192c9ed4ed19da23962799c6651d093b461bb8b069cef119c6e04bc391aa5ca25d2d54b2bbe106c46b4a69ac6a440c0ed4a658f3a403a52fc6651749296624e861694a7184c7fd4a4d893a185cc4a4a47abb647da522d1212645290622698f2947f1034ae94a3d8cca32d251cd52f0f8104fe494813f303d28ce94294d8945f0a44836810f2c3128a623b97d7049606d446a4a258ca63aac119803f143b11cc7ca80bd2439283e3368a0e942b11741c74a0f8eaa047c8dd917727d9282622a826d06fe65b2503c6132025280e17d97a11da61d4c08793ec93f7057c4fd49e18c7a27824fdc06f03b527d637b952531c20dfcb9249f18232233c4ebc80111fa275a4f2c46f023e639a4f0d141288d276e09a8f3493af0064229864b2d8a089ca2b8157005a4da24e6c2fb2b41271ec2295809377195444a84a925d9245e37e8916935f29844b1491b890e097200cc91b00324ca431f8a410cca448cc8549ad8cea156c32b87d10fae1e44219893b29be1fb24c1c4751da125f6307940e92b3195c18887d0923759fc9944917a2a2134c405c06d2a911d2eb8e824c8cc3195c3ea87d1086a1d0439d881f0b2647fc4a145b3888e06cc33595148b2311d43d787ee891311a4c5244878ac2581a242c7ed0866202c31a871f0fad120eada855b0cf2552448d85dc8033198400c8a5e849f19dc35c824e8033256400c84870b6629a4242898309124a344be8a41003216cc899946f09061fc42448a0f149a18e42f998e3143a245c262901c890744cca24905709063f7a242c983090612143a59069073f117c2c894a9073e243a3a5c485090626b43a588bf1fb926b633a85e50ac6176c0dc84888e9719d42f28489137626b42ed85df0c661d2a4d6c1c3135d1d2e33a865f0c6a15843d985cf135a1d2a4ddc093135f269489949ad8a0e143424f92a90f3e0624a7449a581d603f401049698fb6069249ec6cd0d963ed2313d0c7086652e22d9c019090e16cca228a688b6719642f293cf127a17e42f78a69143a279452c946f2266156c33a967f12d218d4507897d0182110c209866708d21ab4a8a84c5034e4fda243c0190b66122449e86590bca17e42f78a1d141e2964243855b0cea25f493d930712d2536ca684489927a17d452644878fee18f424484870cce11a442c862710e207b4510499b8fee112431e93d73289243623d890c8b6716cc507457da3c215f22d9c019282e16ca4bac6290fd516ce2d98a4d0b66283c3fb863d0912121c4c18a2f251a4cec4be89e50cce51fa2d9d163291a16cc4fd89a51f6e281c33198e88b67431c220818b0c7a179424484870fee16cc33384690c4e21640d38871306e085a2d9d48d0196431c21991630c7a16cca5c95a92a7116ce4ba86630b6525d63fb818b0c7a17944cd90c70866523451797c301d6) (ReplayFast.packedGroup 6 0x2004bad8cb8aad3250c4ab45538f6e59f42a985deaa0b18f462a5395a60e19dc2ad8635018a55a423d927b2ba20724a82939501115a9eb87992f2e452bee23289d48aa71d4c25b8552955f2bec5578af0a3a31ffc40e4aaf83fa2becc5e8aaf0cce607c341810f119a236486b88792182069c56e8443139e53e45728b010806104408f8ab12eea2b42557cafb153e5a9c0fe8afb151a2abcc0d855b23a1606ea7386852fcb233c400975b16055f66a648a76af2f3b6457256a795ba2beeb5381fd06ee5e5c57d57c78b1a150abcbcc310cce18fc34188cd21ae392c71b8de12e1262fc70a89f917292bee1bb8afb194904fe31f813eae2318e462456a783fa0ddcc0b8685119e20046188de12bdb5d6c72954d1b1c604fc62253d3ae22331295cc63d0c7e30ca90dc63f0c7230aa6c9c1111b2547962ee85d903864b4a8e8c603219b35d49834f378c66618278bd385064d158622e862b0ac21f54be387d69aeb06fc33b95ed24912bee9468aae959b1b4438745498b8a1522557d4c932d52a9617d92b89543637c01e98d8953b18fc31d8c3c9537390406b8c30952b172493d4a9396065d6c5464a7f919e236443c94d091b731f464f8b2d223a329a296c0ff2f0a3c5a242cfeb1ffa13642708fdf007a3ae21e9c4a30a150e7e333868330062334ac28ae085370f2c1e9914d1f7d08de2b0873e81db606c076802083fb116c33a81fd05364a341cf855b0cb255e44918603290e062c31a940d092608dc28880cb01d25bd493085db27a6131490d82192fb2236c8fe840328ca10e48ab84850c762ba41b08acc890b2a6c24286830a5a233486b8a9c8a5b1a0c46788d9112621e429694f908862b62242ca9906c22a4a1cfc29b090a517c0e28475237e1edc33a967d03fa116c33d87fd0cbe659c53f94e7073e2a54bf28aa10eb60bec8d0825d2a723ed436d832723524794ae94aa1838a1be437d85df07fa083c1194a9b8cce199454d4a9d959246ec5754485853665d42424a8f8a1a141c36784b48b770bfc1944485853619d42dd848532ce29fc3d687b314c254e449e8fb506261b6c32f8609152a143cbf280932ba60c9a53fd97f0c1219d4b2985dd0ac62a72242c29b251a07f458284850cce29fc34145bb85364a340fe867508b6539c547865f073e659c54a8afb2fca16ecbe68089075116ee0fe829b251a539c54799670cea197c1cf8a952fca65fc22d8aa10c6a15841c58089026a2a943f7843b2d4e16ec46d408985f60222552d96708b61d6ca638fb529361f8c6ba4aa18a3e0bf406296a6952b04043a38542951f2c1424286670d0229fec2688ce91b7116c01095d3030e08da242ca99152a2a8214dc29b0cea156c32c8635219e4f3ccb690cc877b1a7425a43a995e22c0454f8ad1023e529214dca7f03fa19d422d867b303a433c8e886191e6e62dc32f946f117e0a6c4b487b70f5a1ecc2de84852a7228ec3ef98551f690a6e80386750cbe44cc0748989098a178c2b083a92cfa1fbc1de88db2a720c7cc4784290e160a6a1dec6750fde10ec22d83bd06490ea632f913301d22624c91946f219e1f8c547928b31c20ea47da4a8fa266542c37d8509012a2a3c8ea952907792a3e5478aaf154a283c5564f37a19e19d479b98850ffa197cbcb5855aa86590ac0eca7f24f55efe3d68f430716590c5305797b2ce5f929b5c66527d949b621390331fa147ce1948327008a288a53fc1a703fa19d422d983726d6433c57d97970cbe44cc8f9946f02b2574c031807114fe172493691a90fde118c8148a9e94ff141c53f579795f619ec3fe8a9f237e40a42349854a6d719ec8e885c92ab6491e8d787fca3a307f47a3d8371ff53d0e34e8f4294ff29fc7fd4f438d421a7c1c591d09e6f5efc3fe98849d3f199cc0e4549ab6a4994aa441fd8cea116cc5b865f03fa4a34cbf979724c2156cabc89230c06521c0c5924713f21eb43d989690c6a176ca0684f526d6243c75a8485098a03a43ef813122ae45349088549028265da2a4cf471e4a3cdc74f8f43066a1522cbbcef51df21d7477b5797b16e65dccb381fd32fe197c33a97970bca44cc08097e52ba66634b299988b31f0bbc212598d8cbe659c07481010a3e116c8f985e514c2172c49e850533130ddcc0b597f838606e454e5797b16e07f4cbb99672266040432f845b23e619d4bf295d301d2147c8f2c6350b7716eca3748eb8fde5ef437d91e48b7719d47fd8fdf0c12083c2de85bb041a3f3c7f58eb909b66404b3e979711d60ff2cbbc1fd32eb51d4c5b41fdb16e197c33a81fd0ab614c431a90cf226619d4cb6d1a92cfa65ae81984271f9d07f6c5b865f0cea07f4cb390cf2fca5efacb3c73d27123ed2cabc167206607e2bc9c1a92a4507f6c5b9957324604d40fe8f2f2f26044cc125923a8de0604a6b913305f611e488083a91f6a63b63a18ab599ce2ad20fed8b732ae04d41bb8b950d0a3cbc46688d121ae20ac0fe8403324663b20fed46f02ce05040fe5957a35e62daca8c7233187031428f5885a37e630c819d88520663852ca3cb6b0bea36f2c92c6670d06233486b9924b273638c7465937906a1a0ac99d5250fd96496b1b8d9ab10b40ccc42592388ea1edc22d96b91dae4dd417e990583a6072c01058ed972a329470a88352379639e33d98c78ffa630e8df84271fb562de33d8f22b157))) (q (ReplayFast.packedGroup 6 0x177a9fec03d09691e1e3c38ffc85773ff415d8fbea1ab4ff486a56d3af9a5b4a9ccc05103c64e62cc4d6150eb54d563759354b2ff512432f997eb30b1d9c85557bf8fd65efc3f644a189421422088c1111b6a044c63c597f833654e2cbbca2306455ea63f98bb6ac2b0bfcb0a5129a1ce63ea1a6d525069903b617d97a905f644a414989432f3203b2cbac6750fb6178acb6c7cd0e7a4edacb4c34307f9659ea9b8fdea8530714a1449558ab625527d0c1e91f415d76365975ca4df18a49375937ad4a221c28658df8c5618a42ed58d9870654e22ddd28b0b75249e3a389272231618633a967c9e9305047a4585b8a1a141c36791da85733ae415c8fbeb0ab2d145ef87a119d13ce679c81411dc1122e2458ffcb06f232c88a45bb8b761d6ac07c63d0c7e3152bd3cb132aa62db23d8c7b104b9481e90385daae7709b49fd56c1865244bc3a45697a2de4eec1fe56538a0e1434021870d0969456e0e5915a959b0bcc56682eaac6f0bcc17586d123a54d2e272934a907320e4a8b523da47a3a8475981f31d754c6e34e931aab2f0becb6b80af00765a5a15ecfcf1d720af47df42c985923ec2abbd963201e15d47f050b3a16642863af876721414ece9d98326a7c309b4b069114974718f431d8ba2a38f199ccb49636a25f0ca436b8322a1ef5e6439f4f998cca29026d8d7a7087d292601095d3019128ae31e863b1b61044608a8111196d289e226844b186527b671d8dd913e630a23e2c63f0be66322394d12f0f8904be27484e31dcd03fe07f812f0dbf1fe4578412f81fe1fc40978561aa9e07f63fc81fc825f03fc3f8812f0e5207f432b89ad12be1cf43a1893b08f2364a097c0ff0fe21ca40fe86750ac25b3436f812f1b26339ca3c46df8fe207f4b6686752dfa512439e94e714c231cc7258e410dbe32922b0c0ff0fe21ca40fe98090ac2392c7298e411bc22a6c61893c91066225c3b494408ac3158422e86750cbe512431a89b304691ca63fc80fe825f0434673812e8dbf144c9f041fd8fe63982097c10d260e28acb7f920105fe1c7487b40ffa00e03fc0978a490cf61ff4a73973081ff03fc0fe8af08aa719dc0df927c83fb19d409782fb01fe292422a81fd0cf61ff48e386df0112539c2a98ed70c1227b467391a714c21ca431696d5312527b622a82790f2649fc19384291f320f122a9cc3b13da517cca58e4b326e32942a988cf02263a7c400842d08da553470549edb0263fea36fc67b0ffa04bc524898b29ce3ffc36f8ce7152d1b7e22a82790f2649fc38a86de911b27b44509576825f03fc0978af0872b0e54864429b8cae289a097c12f251a03fc6c9412f8cf619d43fe8a49025e156c3ca97310cae446439e93b10c0218d428f89b3000e003c062888c825f19ec3fe80ff14920a6c3a39119025e364e09a8c731e5d0a6e07f98130cf629240fe8685119a233c86b88010536364cb1b8d9517f23644cc28b609b27327c5e08b2d330a326a14dc29b1ff531ce6398d93193931ce089811518e55626282803d0a19442622a910881ff03fc8034a9587865cec8e440ff8cf6292407f87fd152a539e33a873d0e86339c53091a6952b292407f8fff152a2a5e3af9000952b115423c82fb2bb656244a143a98c56565a07fc0ff03fa0ddcc5e8a970bca0ea454a955a952f19ec07f85e503fa0ddcc5e8a4907520a6e33a87fd08f64c1c93d96292d765744bda96ff0b7e288c06286350f9a43da07fca970cf60a6c1bb8a4901fe553c79140ffa51a4d5c33d87fd0e8e4464b988793155e04d4a73965301da09dc07f84a1013e60d2a73d4e71ff52a5e14d837714920c24c079013237e616cc1b96c1152e135424e82ad04da61367f4934b1f75603e14d81fd06ee62f4524867b0ffa1d1c88c9731306e0ea4097c675299204bc983429ba00e19ec3fe829b0f5a1ecc3ed95391e8f40041cfc75f1ffd0a6e7a38a4928be4a340fe8377317a401454f8ae5073e069c14d85de952f10a47ed980b152e2ac27a3cf47149219ec80393b18ab61ff43ca97310cae19d439e87430b32167453093b10bb2121cc074f4786ee3d1ac0ec6fd0de214324c5c4ad0db2262a557c7db155d1e5e3cb9820afcb156c2ec807124bd28ae983955b021a5ed4b7f8a2aafb353ac05493baaf2f485c191520588ca119c6c3412f88f6115493d96bb240a04ba9cac6b924f548161d39204a38f44643c9878d2ad13bbe31c8c4095ff196c51d4aaf933e2982524d1c715e2471c55797e50c0260742218a4930aa2bfc46788d9100221e486189cf02ce2b947778a9f2a5a100ca7c4affa38e07f4c5e90c930992926c2a939530aa6074c2697e50ab607f48e398bd155e432446688cf11b2452c4008879218653644e7979702ce5f640879723149212dcc5f986115fd62fe33285130a9d6186b538afcb0ab471c0fe8a8ca72b5f942ad86770cae18d4288845d309a2abc30081fd260e4e540878a49096e4582c26d1c716015f960fe91c71602607454697e5317a4322c0ecadd238f2abcc2691c706ee07f4c2a981d0c7e112c86488cf100261ec11381672e462a6ac2ac3771c95154e3328c2b178218e408990c91d3e6174466846d034e19d48a58553183961368e383771c96607431f90c9119e2004af6581d83fa5b2e1bb8c30a38f0ddc6f0456d8c7e199406b85132d9615b48e3581b919e) (q (ReplayFast.packedGroup 6 0x30c4ab68c24a46b00dc05844158fba105491a59af919a233c86b8801237a53bc6a159ad938e31b2cd5c6672b01513e9ed94ef1a69226631d88c11132513acd4c8cf100253bc5ac47f38fe639facd0c63d1cfd667631f8c3c94fb29f41b78b50b313483c11758f1a296144c2a684b70bb2155c42c58eba5a61762c40d00d0ec24022393c7270a3d34668008335866a3efa637c7310e6a31ba5fbcbf729de3462635cc6b29de2f12c19c1091e2109ee352953906520c9c17f8a2304f60972903d2070bb160ae35996068e4f1c9c21f56a18cca560295ed82b257a2e6a374d833202507960f286e8a5971034c754a49944629222d9c46d0b653c561028f14a477116491d425b8dae096a533c63f14cd43ee20990fa96cb198c96548878fea2d92152c887054915262e38548876f0edcb50543588aa50d2b04c5e72c115efe33298e899531afc6544f9588e63e524a6c5eb129924fe032893eae0307f4b804a278886289ababc0ff1da13b0e0308ec29da70bec76954cb85ba532ab71c47131e100ce3628032acfb111cbab5515888e5b8a965c6392595297638e8a5c92ff11a4a8a452783fe25fa114c527045124c62328930a67b00c499e51fb88d247ea35ac1e10d6946661659198810b1394042499188be26429d8c40d1c3d4816233846918f1435631e84490ba936de2248447187d361e31f84470ba90e8e20683a29b0353bc6a4498388b21acc3ea41f793061fe46cd89830ff239040fb8d79941e392a0fbc1f719492d9639897c0959f18fc31d8bfc9457111c86181e529f1260e5b28d810cce11a45678d7914561a0c46688d921ae21e411f81a716d655b423486ab1b9228842018d8d130635fa567cacf1af236ba567cd791b02199c31d8683119a435c5b28d872ada11a411f81a711b221e45678d8f0f6e11d423486ab06da345c9ba83730836331a6c7c36d1a312b3e6bc8b651b02199c31d86831b0e233486b956d0cea3634b3e87b708ea117423486670c761a0c46c88790d560dcc6bf8acf19bd361e5b58b651b0218ecc0f811f175136060fb8c791af30d845b24d298cca32da68fc2fd05fe147a5ffce17288e34e2414cb8b237a382a3dfc829000515ae2898683119e23f4449873128022904a6694130f7e2f0463e80cb100e56cc2b58c9e96cb366c72081f70c762b1c5b2868297eb2f049ed8c7c96cb233486b8ca52376392a567c41b04da467414c9988958f19943338c9c946b119c1a98bf4890717d462443a5a9de4f6c69541f7af7e1fe41d28d812f7e07dc51a8483158e2d9468f8db706d6511c56789072d1621e4a6492051af12d9631d86650d06233446c914b10f266745b289e11b0d2d966948d8f088a5a12563cb4916ca665c5b644839b025efc0fb8a3509062b1c7468bff1ace0d545804bff88ce11ec33b968b24f64c1cb5d81c90242220498e8bff0d0a17d41a98d6297ff233c46c88fd10f2511c3558d2e958f2ffc224844524825a2c1af8ac68907120c31d86650d06233446c914b10f266741a98b4d139e0d7c5a5968b14e53606bdf81f7334228d26bcc6ab1af224dc6c04db388aa43526c3c9371a312ffe233863b0cca1a0c46688d906a6452c43c999d17eb12042068d42946b28d41b08db717fe2d944728db3331a48146c3840d0e6264225a9c40321a928d631d86650d0623348a5999d11b221e41b0988089070d4c5a941f783ee5efc1d3c3611b6907de0fb83a5af7e0d846d741f7af7e1fe40fb432baab61eb43d9810d08f611749ca895f2a721f4c1a686570e4a4e24b2183a7065507deccd863b0cca1a0c4678801235e07dc1d28c0729de349a0fbc63b0cca1a0c466914b333a236443c88cf100246bcbdf93a5074a07dc8198483088e4f6cbaa8d7889072fdc4e78bf483ef04ec31d86650d0623348a5999d11a220ac4678893100219ec0fb8c072db636f21d2c3612f7d0e8e223975483ef156c32b994912be0c2446b851308f619dcb98879527621cac38f874332da1794a098a6105fa124cada8483090e5ef42d087532512069c1d183a502ce15340fb8fb10586136c51a59a18cf6668407f57bf9c965efc72059a7919e2004c2457bfaf7e6014cd3539581e203949ca599d8cee59f476c87533339669e332867b0ffa07f408686830ea666a2bdfd1af1c825efc6cd59a582da376abdfcb95334a1fc48df955b021a235c3d9928b135a392cc0987f1021a1d4c31d86650cfe233446788d122962004415936b021e55240d381c9237e11ec33b8c313092385422e99a72f7d6696cd28e4ab35323348a59305a60a4daacd3d8131ca605b40fc81f70806103c03a942719f9669631d86650d061d54466914b260a4fb2cd1c6b90495668693d81c90cee11ecb4594c908b61ff4bdf599f8d4a4452455c6590cee22ac07793c0ad1719dc2aa968b01de038cb8e86b904915a2e33b8555032625cc35c971d2d156676087936aab9f1d54ae7419388ae064c117599bb33603fca4a599b81fe6666ccc836306de346acccc36b06be349accbc66513c15a2e126843b2d164f0276fc51d1dbd6656b938710b327050c7595991850e0114020890eb0e70424788949530e6035406b83771a8d490eadb8a27248565a633a967d0f6e65a2cc6c1d10f6e120a86ac8fd21a94d169a28a9eaf9b1bcc2ec5345a68a2b42966c45331e5221e44392cd07ca) (ReplayFast.packedGroup 6 0x35478841e5888e18fc333846914ce1a042ea81e5205100be35e802f06f31fe4720402f83ee1af41bc81291db200bc72093b11a76307c43b88c11b6e186cce84db783ee1af41bc81291db200bc72093b11a76307c43b88c1219239ca69dc445088e2faa60fd75506da34ea017c1f706f200bc23b81292386073c0e48ed905f611748ab86a5068a0c8c37d8b3bb16a05321d9c8cf100266f2017c37903ee19ec35e87fd005e0ecc414c36d1ac10ece7218d472f7e38ea017c4770252470c0e781c91db204ec18482fb22ae1a94b8282ad222a109c8198f1b1e7602dcaad87ad07661aec138802f20550de60fb86bd1b6e2cec1bc8cb10d7a199c41499cf0c7e309c60f8beb08d2111451f4829919a435c414836d33850de60fb86bd08f236dc59d82fb08ba4344819843f06f232c43338dcd0c7e309c60f8c1108d24d726e6d9cf119a233cbbb8801183e4f6c6e64b3b8cf666d4658999d339e233446788d921ae200443c8b3b218228ac1b68bea96771edc6a38c27089e40d49ed82251c7a375c0b387952e625b8c1bf8459078e2cec13e94589b6f1af433d984f0ffa46fc6db8cb1339f199cce786809b6f1af465888d910f2233486b86bd0cce20a46db93b129f16746cce8682b39f30f45338e40b39b1af45d059c398d246f469d59bd987a4f6c6f84bbf8ff22e5235ed9bd0cf61af4ce1970101fe1fc4b7e8bbeab431024ad059c3b39a0db4ce159cdb37a03fc5ac99cd316e46bc35e59cd8d7a66f407f99c329920db4ce359cb894a0284386850ab38766f431d99c315e2036472586652b02233c4498735288167268658be8a9c31034a7059c79ace2fc46a186652b02569622395a4b38b50046f14f999c2e38347cc8dcab38703fc6a859c1881a2b92cdfc72b299a392acdec6bd0cee1d940fb59bb8c761a0c46788fd13c250045f455a591b2119420695a4b373233cb5059b7889263ca4c8c0a702a51af635e899116694056c90931493231af44c880ff336526460fb84790cea1af480a87f12fa61facbd487570eb22eec4c850158d7a4054cd9cb95335f0db45ac50158c761af4333868311b221e40fb867b202a4344cda93f5335e2c6458b89cf162966be81994fb172940560fb867b0ffa4052c78cb5929de2c8235ed8f10fe21af407f81f70cf619d423c97d30fd61d5c3ac9701132326445df595d8226392ac78c6bd32ba63c407f99ad86de31b2c78d8f132bb1af407f863b0cce657434188cd21ae452c8de836f1a8661843a98d6726d7044c9b5595d8cce18ec34188cd21ae46f446c88790d7a03fc0fb8ae50f6e65741b68af0b2bb2aec23486ab06e62adcb718aa2b1e31af454f4d698e6235a21fcc29129120fe40d3995d1425626ec4d8af2a3eb0dac6364afb88e247d235ec1f70cf62bec35e87f10cea11e4be987eb2e021d5c3ac8990a3db116c07a887d0e92116c17d80f5225d270617d89c08d7b47b4c7888cf11fa18ec44386bd15f633149fa99ab86da31b2c78c6bd1949621609194d3824e008235ec6672b021af433388cd21ae46f4a69836d1a86233c47e8667119a435c8de863b110e236443c81f71c66434423486ab0cce435c8de8dd2af4b049c1498348a9a71af4473c667119a435c8de8e148d7b66ac0fb8afb0d7a233486b90c1034e11c4c55845f11ce0dfc21f87b730c20cf43a248e783ee2bec46686bd0cce11a486b8241021e43d446c88790d5623761b68d348d7b2becc5586670d7a56023b6c65f289264844c146bd919e234c473867b119a534c9fa8e4b0a26224c8a586670c76169433a87b730c21d4cc78936b0a9a186408e84d51aa21cd4a09876d0d7a1b841b488dca9a719ec0fb88cd2296117c32f84710cce18ec2ad8e4b0a2619d43db986132921d4c3ab99510a3e63c42a680c70c0212dc21f8a1329a555e622d82fb01ea55e44e0887d225e4ffc3a4871d2f41539e7268a411bb151e64f08a411a554d762218a3ea1eb11c422d82fb01ea43d48d0912f325531ae1b68be694cf111c6358a6729f220b40f69584992320046538bc12c8e2fd2635d0c3088e299c0f994f895f707dc33d8afb0fe25c045dd8bbf8ff2392c6a8998118612eee23c867528f21d5c49d87eb0f5a1d6417d845d21a254e493f97a495f72bec5df8c91336631ac400887326ba2f041b68bbaa6bb32941d18c9698d756043328c6a9923199ccd79580977f2bec5df8c9123db20d4ac04c91919e20046358665335a2f325dfc1f708e22bec33d8667237e1edcc3087fd2b0223344678bbf21ae20041bf8459309243040d38745067a10fa5dfc8cf11b2200443c8bbf309211a43558bc586da2f925dfc8d910f2233c40088cd21ae18ec1d28a2b21812bee33d863b03ee66dc8f690150ffa43448198bbf2b0219945638c8319222bec5e24bbf919e2364400887917ea4d745de89cf177d4d7622393db2eaa31ea8f6c67b0cce40543fe90d123da5602868c4792c6a11e417d94e726ba43440788ab584f22ad28f6c667119a435c8de88d910f240cc70a846929f21aac2238c0aa02b11e433a82fb061204ecc42947908aa58d4673912f04f21a941928fbb009a5b5c36586d51d8a40547f482c509ce47b2cdbc1f70cf666d623882fb237e61843fe875908ba002c093808923420e1413d59b3919e200463694ef179966c6a6c8c30b35f199c46699af21ae)))) (q (q (ReplayFast.packedGroup 6 0x7ec01788e7005e43f42f7863b0cc61a0446788fd11261d3c30d8c67264210b4bdb461b8cf61ff42f787350c36533485c80cb2b66184a990d8f31aa543f66508d4d1cb6294633389e091cf18ec47386630bde1a0446788fd14a22004a7799bb1aa53e669c58e229e7763cc6bb4e878cf6583a648d4ef288e313a1fcc1fb005e32441fc8db7235e3a1a0fcc167032a060c0fc81a724f93a1e31d86630bde1a0446788fd313665f4a3c8d531c5f0d5c6ce4db79a9a46bc72399971cb50fe60fd8c911aca3a1c652863b0cc617bc34088d110564e1c1fc90331c5d0fe631d86630bde1a0446690d729ea043c23c865f08be234441588cf1126354439a83691c965334065890f02ce36dc20187dd05220d244b483f89d0f35940fd874f0cc619eca3c8d531b071cd49a64d65805e396269dc7350e6235da648c1fb005e5c34619c63b183f198c79d4a51b15230ca473cc2d1a9a627c72d45799aca3a1cc4f8c4283f715e452881fb15e2115401780f511ce299693d93071e560cb411748e7805e03d4ad9986514ca18ec331868111ce32920fdc57914a218ec01781fb1da22b842f798c5153211ec33c927b2d762e96ae68a692ba107ee648847b005e07ec12fc2fb0252307caa441fb805e5ff4648867908f6115431d88d721fa39643318681119a23448a5882b1a7609b46c1927b1f32100c0fd81f900ea059c5d2950b04be5854359932127a9097e23d86792a1656d48c397252bae097c1e34d83834e06b4aa48d83021e53a47064d3b8c76198c34088d1105610a470a81ad19fa103c0fd81f900ea059c69d5321b1b20f1a87ecc91005e19ec3fe955b296e04327ccd68105d5324622a863b005e19ec0ec90fd05f611e4b1a8a650bde1a144678c911f3209b488a958701e263b27ccc5ef1c2a06b4c628f9899231ff4cbc8c90a1fb18ec53285ef26ea63146524f9998ba103c2148f829c475c94ada4d3bad4a542ccca4a679c4619945334a518af218ec017977f08b64c8433185ef0d0223444158d3b15c22b540d698c52b422a64576847b0cf2294269dc63b0cc617bc34088d11056233c47e80f51a763e640d698c518fa66d420490fd121d3e662f78f99191a243c0d59956a6eb360c06a8c8ca6435dfc5838a651a7703d422d927b2fea3caccc44a658c7634ea4c0c8cf1e6656022bcc579220615e431d802f13024c8433185ef0d02233c468882b15e2229c1bf845508ea18ec07a95112b6666f4532890f02ce52643bf8fb529420f04201999c94cb18eca8880f52b6666f453285590cc6615c2898e4aa64318ec5838d9701ea5444ad98ca130ca60424c0c57906fe115431d802f1cb2198c2f78681119a233c40088a713022a2c564822301aa2bb454c959b04f249ec17e95f7039a2bcc0cc966a930318ec2f786630d02233c4538801119a1154c3a89812b3609e417e8ddd1ca6088c61848db86fe11d420d88da9bbb0dfc3ca9579078d2606c3a863b0bde198c34088d11056233c4538801119a115423a802f1bba088ccde87952e621d0c39e898126420974c559425233a4dd41509214b1571e541bf8455080662accd883c6b37b327c06a8d94b1575284b9858758c7617bc3318681119e23f41bf845508ea19ecc3a96432b9755ac3fe95caabef23f440095f6b0eb18ec53294011bb909e61368278aaf306640c281cd1c9f5c74aa4427988aa566c17e847506fe590c13c8277103e0734ada98752a9137765fc80d5178129966ce80d5194d236e9fc86b30f6a0a648ce45798c7629942bc8ddd0cc617bc34088cd21ae2bc49fa90f52af2043c09494f511b537760178b071bba4fd472d9579223a393a5fac7592e6915e6532863b005e5c3433185ef0d02233c40098ab0c7617bc3318681119e200446690d70af2043c09494f517e915e647e8801001615e4ce28c0cb3732004cdc8e46b16b1a941c28088a283073493d4a65805e62d48a08a6515e166d6bc78ca694cb17bc33d9387235e5fd4ba1861314c94e1e31d9386b363059cccecdb719494e1e65280d51b3545065838d971bba450465091af2fea391c72d9865270d45063339581119a435c8a05387a70e393ac08d811023e391ac5ac02f2eff5dfcb8658ab95164f6c56a4579a9b25e3c61942238ab2088c0b68578aeff18ec33185ef0d02233c40099b11bc15c366168ddd2ffa1e82b85c681119e20045e693db19115bc64009689ad123132b5cc30115f559a63098f88aae717bc2ea4829ad724ed4117862903025c74414551181ea116cb5c822f0b2e0604511959a8993132446a8ed2a8b303d420d826d222a232c17e8997011a0a5ca13535d887a10dc1e14c5b98b64bfe136918c940f472c503515786fe106cb3481cd2ae540ae6a891b71cc13cee2f799a70d013c6e42681a09c874f3c5294e2fade236da2bcd5110af137363ca8ff89b6f17bcbbf4d3b99424bfc7084c1fae1629a2533ce2f259a3082414c2492a7e052235ec1292e1a5eba30dce4d288e35220fbcc4517e2229462a40d588de5eda017d9cd0d7a0de435e80d5005e03fc30d402f83ee124406a802f0d7a07dc4148a6715d2110c17d80f51be20dcc88a8d0495d335842228a679962387c3338a3f88d228fa414c0d5005e1af4c5593f51051035635e8e40805f1af401780ff01aa186e57e836b1ac1035601780ff02121af46138ae91a8e) (q (ReplayFast.packedGroup 6 0x23f48828d60897712ec25e869a98e30dfc13c84552bed3196c27802f032e39e4630c1f718b7233486b8e41313a32c262cd84f005e065c111c2231cf1313e1bb8afc98875cc43ca8721078252848ba4c338cae1e54b024c21832e390260fc91f1be114be70f8dcd1ce90fb61f6882c87670c040104223876607da0cbc1970ff2088a1d2c40d2f250d3e01f98ae8447065c3f8834f04465bf460f4223832e00bc60f852f0fe230c431d8c330cc617bc33f88cd119e200445383a529de088c8e58d4a8a5f307c1a78197005e30c43f8863b12be195cc328e590cc619fc46688cf1002229c1118e5287db22bc885434f994a308460f81970fe25124a4d86d30e56117c31d802f0cce310c3a687210e3a39642f781ab0cfe40b446688cf08c611bc86b88af11261fa421f94f50f4a043c2db86250a5e032c487954307da0d3c6cd4c439842307c0cb87f10c7600bca24873d29361b4c22f97fd1cb206ac816846308de11b46cd8e1505f6164c3ac997e98673534cc08e469843307c65281970fe218ec0178c310cce39642f781ab0cfe65ec81688cf085a2004b4f8de12396394a60fc1fd032d30560b595f297ef36046144bdba066109c7c147ab835a06ac64646ad8b2e4bd409087ab263a1ab421a80ef11020734a044a67a50a6122414c45b01ea544441441f78cc658820cbc1f7316e46bc0cb4a35b33252520cbc1f7316e065c31d802f146a198c2f78681119a435cc4e8a6733552f261b68c6494cf00bc0cb81f7316e28d431d86630bde1a0446690d7313a18ec34088d910f223348a58cb706e6318c1b08c7905f6280c64b846506ee5d9ccaf8a9e946b28d4532c36d1add28d69fa8ed09427116c07a8a64940f5fec309825f8ffa404a0fbc1f704be065c2bcc36d17e107de0cb825f03ee00bc2bc95fd119e200446c8879142626e40b384472d0a5b6c31d93db29de281c51a83732db653bcb2d863b158a513c6b599c719a604a483691ca946b2fdc68b8d2108b20dcc3ca8cc708365092509c9b902ce5b6ca7784470c76119c2408a35289e35ac2018dcc940f2004a77898183ca31b22bccd6f29de20044c041f784be065c01785790bde07dc0cb825f005e15e431d85ef0cc61a04467880129de4b346bb45798af21994ac088cf100223f464895b731e635c21fcc5e50d09097e017819714260fe41b08373140e11ec33c8a6704be301c93d96bb14d12a9e22e8bc884bf18ec2f786630d02236443c88cf114e2004466845d088e596c111907d2d0a032c5ed825f22064bfc5534bdb8c761a0446788011372059c46c8879088e5a146c6847b08ba0dfc13c9643078e236c3ca8cda94cf00bc0cb8a1307f20d842f7866314ce301c5ed996a980711ec4fd954897b718ec3408373119a452c6018c4495a7195c5ed4a67940e19e431d802f032e284c1fc85ef0cc61a0446c887906c2233c4538801119a1174223965b04464f6c83e96850196299c0448c151ba22b4c32b976f0252257c43e95492b9a65b260ac63b0d020dcc466914b1bf2300e501985497b71cac3e38c1f2825281e31d802f032e284c1fc85ef0cc61a0446c887906e60d8446690d7313a233c400867b17b6281c5e6845d088e26e483e968502ce032c601910318b5300e22e8c5918e2106cb9d4bdb8c765c2a1fcced118060d841fc8dc104bf11ec12f4bc986fe590c46d43f990120fe4ac088cd11b2435c8a5887906e630545e48c4317b655b45018c20982b0dcc404844703ca5a1465a8c611406324a601ced11806119c2328469197a370471681290015300e9618c1509025bc44394a13805e065c509863b0cc617bc34088cd21ae62746018cc50cf61ff40868753119a452c9828e8c9807284c5d2c663336d299e31d8681119e20049ed8d7e94273b4433d8a1308f61ff4aad87a5174a0bec0949549068a069c037828907ea29a45338c1529c12e9631d8f330d06233c46c880111fa21e473b8e9908925f04240872b189a5a2420193f294272024cdb8cbf03ca313a1fccc7503ca300a1f7c36f1aa1065e0cb813b14260fe41f7802f1da25ff48d786632055284e0cb813b07de042478880d9339127b633c847b2c490fbe31d819702765d5c33185ef0cfe233446798b707f2452c40091af0cf211ec09d802f0cf649ecb5d8ffb0c26195c1f78ba532d50fbe09d9307021e49ec33c847b005e0fbc4f691030ad657421f7c13b2eae198c33c847b0c76144c9f6932b0ea6155cada863507de347cbde456b85fa4d8cae643f9994a15ac0cb813b0c760fe42f786630cfe233486b977b11cf0dbc6a4456b994a18ec0cb813b07f215ac2f786630cfe233486b81ab29ea5664bbd810f11ce11747068f8714260222473cc7329e915ae0cb813b07f2198c09d863b1b260cbc4738ca70ad63272473c63b0bde198c33f88cd21ae5664bbd976929cd0fe60178ed083f710b4aa6419783f600bc1fc819711ce17bc619867b1c85307e24985a091cf35346db8c2d337253ba0cbc3f911ce35940fd8197194a18ec01797fd0cc61a0446690d7183e1cd40ec88cf112619ec0d595992cd256cc06594cd1c19307e633861bab3234e20cbc02f07f2186c4738d652ffa065c31d86631c96144c99585591ca5065e1bf81972b66483420d923a91cf07ec31d802f183e239a836c41b20d9239e6168ca11a9a199c4e3461b87f2) (ReplayFast.packedGroup 6 0x5ecc424d09830e08c2629cb5f02fa50d255ac0e50d4a5bd4045821a800721a400143d587aa397242bc45d05f60c9443e84792c6a2ad235ec42121790f5611d83d510ae218a00dd7af003611dc09481b503761af43528ee492eb0a44bb88ed3083e25d25eec7fd15a5215e629997d1982314c17d885714ae34241b98e7917b93426629885705f6295c1b98d091a262f72629cd1710af5c047cc997d01463e0c8158cc108f2028c7c18e2d08d2314c224885728ad314e73c8c52a057116cab891ed18ea03d435793a3045d3e0eac1841f052253b4bd08acd0e1a123a677c08b00412b4e33c847b2ed50f561ea886292eb049c091993500410f5611d8f9932fa330423c827b1c5a0bec22e846907aa19d45dd90d11b621fc47c18649314a032c43e832332da001c0918ee527fd0f5613d82fb065e11747c18e8915a6144c33689751d2a38c4acc883b100230844dc80cb01ba03441ea83730646381c1368d1096bf0bec677427b88f20bec22e800b024e2d7c8d0827b053e1d645cc4f9986c237127c1d3f518a13c0608f94e89dcb028c0a4486386da35ca41fc17d031a00822a6c65f21f25114a24939b29350f56acc883d10c620fc40781b30cda11a4202837b06e605a41ea876324ae153273cc47908d2111c32496831c5a39e42404d138cda11a432496831cf253ec2018373070e043c120883b107e23f440788871406344a73cc87311fa221c74d4e778cae112c22e987b044e059c065859d0f8e21f24bac2fb08f211a422e8f0129f6032c438887d064644bc86b94a10482043cc95877912ea066a721ce89141e3712569cad31d1138b617d97812c5658d4677d493333d2b4e33682fb08f21fc4234845d0c923c04a7d80cb10e221cc43e912f21ae20044498089048226e40878167285e64ac673877b15a633ba6dbc41f2ee9364e22987852eb6449cb764d8194c2121a6b2c26d084260da68bc37306c23372682c3c50f8e5632677ce0702ea3a4212bc7bf02ed095612a825710d5336e398978f0c8e5eca58bcb0d03662c5a663c277004132fe2f2868e996b6544ada47ed8cd2522a2dec7ed0fd64acc37b95250f7616f4a6f4c938cee668a59ecb3d0816461259ecb3d08222dba648c64d0b39323e2299106991b102c5c34b4384da44549f0992f1195132e5a184ca98c3115cac58181110208d2414d68b1051037e324873501be53bc9de944093f759fccc3973a93eb27ecbde432b88f60434aad96cd19ce0cac4fa423b84762eca591c81f0fdd20ce1bf83c6847708ec5918b5910660d5c5b54c5b880a16ca610c64920f920ce5d095a708be2d64c788b2117521cd4419864901be586a60ac45d2b4d2e9e22e87d92e625d1a5cfd6d52e8d2e3e22e87430d9a1f625c2d0712126139477a4337a302493c19b4b7b88562bec2144b43a61e2d0a5b4c7c72b5654e25afc2fb08e25e425aecee920d63b925abcb19171e05d45b84b438df245bc1a44b398a1e1bcc2834b2ba2fa2e52591c23b08ba569c5b5836117292c7e6308b6096232dac536c36106ba2cfa06cca6d01b2035c5884a8386ae2d62536ca6d01be29ca11dc23b13832edc3fa8b9484772edc5ca823b173e305447d8907229621e41b08b6913822e9cae38a83163e65f45994b1f86c22da41b683730cda2d5c5018b4293830d845b4873108922e14baa89cf06ee0db46778b7b15062d5c136845505f627041919929163d08ee11d8ba091f3055c47c423b972a316c591823b274a4f1c59a423b98b666bc9d284690892515c47d890706e6440c86b88790902100c1c3810f047609040d3866b32d25872591cb9518b6191c2249457120a241c408887906c22ce45b593c716565d541b6840b24322c94591845504da500c8c6966116192ce6483887906c22414408844906da0dcc5108403191a2d7c5a48c211672273c58997a716ba0894065826d02ce60da646cb5928060bec224890710f2288448288111642089c0659033222a2d1263ac45b01113196542836b16b131861bb8a7498b70ddc5424c59aba64592610cb6928062d2260acbb517262f6e323888695d307645ed4937897a1fce0cb83788d5b1024297469b832e1fcc25e452f982a4f6a25ec69b0a5e12f40cb802f1cf231942f78663235e1ab470f8e41126e03d45744937881a243c0b3952319611a6e0cb8e7f005e088c7688197097a387c31e81f711b221e449b8e408447088c25e8197005e14bc73c869b08f619e4509927b260e65f4b5d95cd1e563f6460fcf99060d1a6ecd08c608a5f12f40cb802f1cf214bc34d93b11c811a6e2f78663183d14be0cb84bd1c3d088e34d852f235e088a60fce4108ca361c61e469b897a00bc2978c5924f65734983867908f612f4017869b0cb2264cca88e230a3d1ab60d681ab191d14be01781971cf232c460f8e40897b308425e852f0d5a064c22b959b032e316c180915715fa0dc46824193a4f6165c98381c71102064cb8e44c981120e1426446ad897a14bc8d786ac98e718f4be046ad832e1ab4632cc4f1c81316e57e835f1b5d1ab629784bd0d5a1a6e0cb98828a5f00bc0cb8e790bde1a14017819718b639e225ec197005e12f41118c3d1cf257f446788011c82430cb6d8167079614bc20d83731a09088e0cb802f187a18fc11144bd832e30f4c27802f032e39e40fb8c6518b239fc4678c71119e))) (q (ReplayFast.packedGroup 6 0x9dc19885bb05fa1be476d4ed98f2a5cc42ad83db11dd0d368c885190699297e092971d112a4f324f1c89502a526ee3318a5e9123198c79941d188f63b64c3088910f6e07443a2841b2665258e33c91910a3614642ad879714c2258cbf289e3033226ea76dc24f0d72178c2b1971c9d9f43e4a2d80ef01c60922750c3611d230ddc5684e7b8bce36f2638c16701965752498c8fd328a1dfc639872b100218f463890c320fa36340b380cb1262575466f4e4386ee2b72713c63d0c7e306a6fec5ed0c7e30da6eecd6b0be6355a6ddc7f12df5360631f97109a3f0d4c5624cbb8ab6180c0df93e52fb24922657c67b2646308e30b90129137268c44d97ca983f4cec905945a8fef198c23284490fee18f42069572974f0f7c60f843e8f8f11ec086955b260e1f1c93d424388de090a5cfc9bf068d22de32a88b695d3025c105929685033ec414092d8954f4a2c34e9130954b19749da41198232015c4eb48aba51e22aa51dc4731f190b062a1919f094e582a159c2b31d9e40bc160902691d704bc7794863886a4bea417c43502c91f36004800503bd1f26230843e8f8f4e2c65d42b385660ad41668eda856741241598f04825f04bc5c2473da0163afc0f88f5e8d4701a48cb953a8d333d747a681eb1d4111ae77a984109ba3bb2200c07103ad0f5600395188657026c0478020864b218c19593f5064a553c3f8845d01f21d1c43e83d5064e1004b98967504f211aa200c863064a446407c8747064e1b6c19882fd05fe0cac33c847b08ba21f41ea81e108020c44a8586992f0a324cbac927b038e109c46b82f3014e185c324926c8d33218c192845d01f21d1c43e8bac8c93479474a4401a98e1e7c2dd87712b690cae431845d064a03e43a3887d065659d45d6432b87aa0784bbe832b0856218c192874707aa1174aa88ba726ee6434883432b87aa0784bbe8863064a11743a380f922320cc4193843b05fe09c4195842708020c445748fd50cea542c2bbc7671fa5100607c887d298e1e7c2dd877128461fba195c863064a03e43a3832704e20cc417e82ff087610f422e911910fa207c195831105324b7420082e32a760522195c79f28461642192c86308ba192451d832505f61a640948477154a576c35183452c6a03c435286fb052601bca9c927d173e18a4c494325864a0cac32443258fe20c941ea886327ea192439e846b0f2a0c941ea81e10e7a10a451d847b10c64fd43f8846b0c9232bc1c087c704ee15da235c1e12cf620bc611846b1b751f1e19283d503c228ec39e84290cf211ec431864908ba4fec1e0960d109a584cb5d86a48e7b28ec33c847b0c92218c22e837f2b3609e4b2182fd0e7a0f1c3e38793064e207c07888eb039a1d1239ec8630c9228ec13c873d064e03c4486473d90c611743248a3b04f2566c17e8ddd0cf249eca64859132da071c2b343258c920c94195c863065628ea192c86307aa07843248a3b154e11ec33c826d08ba4c1c93d96bb0e7a59d4aaa83251d621a9468f83c70f9228b239ed307024219e4136873d0e861f1c3e6851f145a264cb8e8d8114c20264a9c98ef2b6936ee7488e5c905f36646028dbb2bba20ba611ce132bba308a553c473154d28ee3248dfd14760f540f0886305f6117423c90d12c3e389c21495b92bb65502713c1d92a5d308e611882f1c4d37f63248863220628ea657c45d0f2a5cc4a5083c0975b345c6cc835d19f528ee5d68cc08543197c7da8a3b076a1ed415092dc8c9339746fe934d26ea38c47038dfd08f2218c17d845d0c9204a433c9549068a5fac0d382892ab61fc44bb464986f611946fe847907aa0784bbe886305f62ba45dd87f10d561924bbb88708c9332bc3248bca9bfb3e6472e4bad9c8639ea5d3c1e1033e2eb47aa8dfd182d192632489d487ef10ec21e841f07ed270e32b8ba687ab39741ea886308ba1d1c07c887d1f3109264a4862b0c52092c1248439024a5c744e18164a6ef12749ad537584f6218a9a6d3f510c53a46628882f1d214cae0798152a643084c051972ea63b265ca3753058246533a97fc38502fe5022623d6f711292eb60cf8c471ea92ba65d68ae8a5eb0d941a98cdca59b22548ba52c3814a183c10e52a3814643ca8abc7db3116250a4abc6030ab6449c33a89572ad21eb43c59156a50b029c0a5523b8cb65b8c20d90b9217a624a8bed3a12e96075a431c8631cb919868be86610e761d043c589430b2548663f88ad2a41b196cc498aff0f261d6452751e58be239ba8cec0a50295069622c81a50fae29ac8ce518d8cb610741bf90bd3126581485c96e2a17b116423c879321794616307849d298945f6acf866112b21e443ac8592860f1cec1834591a56616428bac5430a8a12a428d8020a2af5c3c8f24487a2ae1cec3a0956914c21e3424351578cb6624cacf8aff0f261d644ab51278f22608285ec78d217a250c8ce9377053e1aca883c7151fa543f64e2865b0eae1d644a18a1f062215743f0924d07b6168285ec65b12d24ddc40f50b98e761d0440f433d887e0cf420050718e822bfa836d2a3080140ae22f865f289a66427c1d49105fa20fa73cc4391c5b10f41c1992a9a27084c2e4821c8fdb144c3f64a578242028c41f821294930bec6898a5687ab0f5473d401b85f6006a4b9c0f52e3a25cc0dd8a4898a710846294d1388b64da407a822f1dca) (q (ReplayFast.packedGroup 6 0x31e433386c31b3611a4224836d102663cc69382411b5e55c408780f9180e1e244328dbd0322359446d48658be646746d2478988aa11a4333863d0d02361c5a988ce8e37015c47c82248d873a446cd43eb907e087212bc02d04ad03460cb82771a0a1b0c63c80d11b9237042f685e71b4a36f4b2f89d11b5e1e246c640d184ee1b0c63c8dc9032e1c6ca3a86671a0a07846cd846907d62b3c34094a523f6233c4008dc1036627246d78c07137230840688d87005a00641b9886508310fae1f5874701f259d446dc37319bd1ce6a8080b723a11c6e7688d05032e366c39c8ad11b5e04fc31d8c0723f606cc38d8d8c8f1318ec15b47399a0a2b4409f8c07219e0faa38dc41d06fe11640c4890f1dae0efc3c480bf24e51b0e13b8c791b92065c14d86671a0a517c3618da90e361794ccd94751b3636f46c68daf180e11a42f99581088e3694c0188cf014a069c40094811372100cb4e471b832e0a6ca2f86c328ea199c6d48d050d02233c4008d9b1b1a36bc603846906da361c4dc8c211a4e102c0b380cb1e091b0e361829b1a0a666ca3a8d9b1b7a36042f9836d303e3694693810f014a03e40a646c3a8be51d414d84591a0a1a1446788d9100221e46cd8d8d180e36041b694fb1a4e100c205954f13f6337a1f5c36d1a4d065e0cb8d7e844717bc111977a856f06ccc014223a2be268a0cbc277056e34141f586c3005e065c1118b6716da2e945b146c387d61c6c6cd86c32b2a236c5b546c396d631e4361994718f2199c2348dc921aa105cc3e945919bd1c6e1f587390cf61ff4ca38d9b18f21c646de84690c726314bdb8d8f237e37021f5c3eb0e3603e43a3967527a2366c58888db8d8631e238dc71b0e7365946cd88db18f11c6e38d873891b71c640f288468e73651c34288cd119e236486b880110f21ce463c90c10e3228ac423c36d17c51ce65b08d1b1b2a40d45fc471b88b26584ca38685119a435c6cd8c7908d243040d387192ac265c46c789651a451c661b68b488d87079460342b78cf628d415b87f12e02553c3fc819687d712f45b5435b8f7a09b415683090a42580c3a3861320163ecc3618265108e238c39c87190e362bfc46d900d0df207643ed90111fd90ade33d8277146a5d5c22a80ff061224a43fe8caf1d0e2c7c2b4869b0a4212747f4826b1f7609b41ad81ab1f1e07641bf831707d610fc7e4846307c65edc7ed82b712290c5e18b83150a8524a66c893cf2c06065c25e8b63164e29d44948b129b2319ecbab8d9101fe294a6c8c5ef16d534163fc8d9a926358448c8419796c2065c6c8427784ee24c46cd4ba78cf211ec32a8a4d13251dee3bd838a92c752cc6ec427784ee24c46f0492789724202183c2c3267e5a9213bc931060e09dc4b142a7922e4c2cada4277a4f64c1c0908949012e11ec33c96bb107e06d415388d7297219ec55784550d4a09dc6b298351f1a249c6829657069a2e9c7658cfc974f60342518ece955f0d5c6a8496fa60e19e423d95c127164314ada49639262239a493c4550ffa3e32473c36315e1223646796088c4b12e4be5896f0ea61894ad795b48ad7239c575430792620c1c2b5434d8cf211ecb518f992b690c1e5ca8307124e11547c687f1097a19ec3fe80f90e8e59d45d343079506258c49b9307024249ec33c847b0cf6223476d834d08b24344b9883071dad0d3649b927b260e19ec3fe810d069a2a9c0e38a5f195d22364b18aaf126e4c1c090927b0cf211ec33d8edb111a116432d90d106fe16440e396eb2d51434632d84592d763cac4c995ef1f8d2abe8d79307024211ec33c96bb155d258e0e8802f2d1619ec86889630ffa0d32868c67b1db6604c90d904921a2392a493c67b124e00ba5d3c35d19f9249e49387fd174d0d3633c847b021a556c1a694b69db71fc476d9700a1a335443328681119e200481a8e52911b486c824979d111a393472a996f21912236725866506ae22346a54a4d8c662932824c35717d140beaa995170196505a813cb592b1e2c82526c655149a16827ccd50b255915ae33c847b24f657442b58a349f1b11ec086955b2a4a1bdc17f8a468ad703fc2b54f4d9182268a799c5ef17293b669148fbc99ff3324c748cfe9d9f39642f68e369d4312e44b786252ffd382e2f38c4897ff2ffc7054dbb88b236ea522c5e5148924c61b089311afd26be01c8152894f12a425389ae92e721b49da936902f618b44b94dcd9be6065c5bf493186c23a844988dcd1db23b3c6e08daf180e198c23d8679260e49ecb5d8121036a20fc3fc89c71a4e0dcc3528f059aca337a77ad2b332a25aa276ccb6b032e36ba6e6d28d005d24c61b08ea112620a9c983927b11ae04844a483732f9e337a498cea127a20d8460383611db21fe45b58dc12bfa233c46c880110f2430cb6d83a306e6059c6de8d8d19be106c6da89311b9a3722498d7bf1262349a76dc4592df53b661b087f903a218fc5b58db51b1a5694864496388b219e423d87952e6227148c88ed92e1e258c39d851b033215245308eda9db3196c76c4ba781f21154aad810d0dee16ea557c193132e19e423d96bb24f63cac886930708ae4f3cc0c8ba72c45295e04c8152854f11cc1bf94c1083a06f4153859714ad249e88c80f90e8e59d4493879308b25bec33c847b03a22abc2148ef52b69249e07c89269deb03e43a384592b1a) (ReplayFast.packedGroup 6 0x29f6315941885a70b3c1698fd289df11dc095812d067e3f1a127c03b3071073e09484772386073c0e4824f112a13ba539c06f055129a605597dd2d210ece1d99704948f11dc21e83f314e1279603280aa858f0b1c7fe490b961e2d04a778b3691eb0db45394827889e18fc11240d981b2401c33d8bbf2e0236ec49b470b8b4a3ccc1b698b08dcb1c2c386825c82f311dc0bc810c834b1a6c5db98f3174105e6aad833f0eb2291a06cc67b248e209c3f88179097a19ec0d285a5071a016c23b87fd0dca04a4096927b14d2042478880d914f91b9622c84772a921b94b4691eb087e2cb4485841b13ca23d41e381db2d325d0403795f505de4ad4b9849e5965a09d416b874d0692624c3ed8759128618acc15490b88b2310c54a48278cf61ff40bc838d00b64c1c09487f1097a04b409581a50b4a4c741c6805b08ee49ec53486e902123c4406c837317151b9621e837f180505e633d87fd034a16941c6805b164e48ec4f29307025a05e43ca927b232a2e9a0bcc38d00b619ec0d285a5260e27943fe8b2724760ab422c87f10c265fec93d838d00b6169409682a7025211dc19781a707be3cac0ed8a69232a10fc4858fed1eba055419f833b24461a14ada900d1f823c4c46687a50dca017c146802d115e55744289257104e05e406680cf1585279693d838d00b619ec3fe8b27247619e422c81a50b4a11dc79595cd260e04b446a800d221a3f1c4f28997067e184cbfd950b31012cb63c9878d0d66250cb894b278cf619e43fe8459034a16941c6805b260e2c9c2148b7b06060cfc9068741149d2c9e93d812d0256116423b8a6912162cb479581db30f22c9a596c65b06fe42f4b024b27a21a5cf2588c2732e72232a538c43d070629164a1834693cb19543ca8a4d221d265e23b91eb0d660f0a49dc2950e160bca15ccbe117ae5efc5e742599d720ae47ef8feb1f62136c12c44a78ab61954ca48519094d1e5e1a196632bc90bc614a82f08dd329c41b78b368b270bec22a95028aab01c415344ef8602496a0d2c1a5071a65f402d41a58b260e3402d8ed1005e13bc07f8bbf0aaa06922c9c38d00b63b4433d802f01fe15543fe97010cee11dc12597db2ab61d5c37485c90b9e24ec2fa87971d023a4cbdf8d6a8aab0e3402d8487005d13be23b8555294e2354b94824e845f265c117407d80fa198c2d28681176e291459041a5976e409c542407d8c7a2eda02dc0dd061609dc0d2805b00fa0d845968b9713ca2e3203ec67b2e020d842f7869b0b264ae406a81f7194e2f0446788d331aa114c40088fd111e327c11282270f861f040b380cb0e561dfcaea854718ba124c24e8c9900fa1c1c2774593a19e1a6a02dc593177e016a3f4cb2d2b322e0202dc277061603742c9836100b62c6431f8b2d072a2e3202dcbbf279e2cd41b085a50cf6016c4338b8c8b27069406e85a5061609dc33d85ef0b2624dcb01954f22320d6c3f8877f0fd2035431f863924360dcc5ec47e9925207dc4678801114e1fa41ac8bb92db6317a3f4cbc12da2327a2c9c5930fe2553c3f94593a19e12f20d2c0dd061609dc0d28a830b2619ecb8087e906c24ae23f4c0d50d85164e2c98a828cbf2d3cc748b968b271b0c33d93cf2e0211bcab090d7119a0354b04863d30d20d4c6b641a584ee069406e830b0b2611bc541956121ae233432f91cb0fe257f4390c3612091197e3908a83126e196c23a84590b4a197c76b8b110fe21f5c85c873b22fa1fa2588c0d506c2486a390c5a503b2197c8e587f11506035431f83611861197e2d2867b2ff6184c7c481ab1505164e13b86c30615069622c80dd061609dc32f86c316221fc4a4d94490f261e3459384751dae4cb4390890f0b260ed40d24b278b4a19ec3f891cb0c265fec0ec8f89035606cc3fc8b80963f40a40d98b8116270db45a64b1184ee0c2c36180dd061616949e797fb150611bca55956095ff1fe46524acf812e33ba53aceb1043528ae65b97bf198927fe8a6920693f7114c33394ff20521a04450c8a10e35272608f8d6693734ae4237866729fe1a04814811f119e30a472689ff10025e7438d496d82a6053c03080b092cb053c9f38152925318fc31c8bc691f312f459840dd861609dc06e867b2e021fc43fc8ca511f235e41bc48f9aa9e2aba471c4bd17211ce6b93870e81bb0374298c36106150376185873904ee03742988c310c7e236e1ca8e4a90cf52ac8dd4865a19232da39cc2770f020c2a298c5310e724f44ab884bd175d170e31e86391d0514c63c0853106c20d5c6a6453186c219ec29887fd10ca4d5c0c4945b12da03bc07188810c125bd404582131d8a108467e87150b852196298846f005e6594c3498130f1353fc08f8e4a8a63115ca3a802f32c20d8429898130f1223343424789805e11bc33390d7237608fc5c681a703522594706478186c2329239cd57127a200ba361c36106ae319a06ed99b1da1000e223863f08d2199cac088cd119e2364c0f90d7100221e41b990c12b32308424080570362106405b80dd00050c2e0688d7e8383028ca1341af86fe115c0c4945b03824c82040c4690892199c31e85e72c12435481488cd119e0d940d981b111fa1064ca28c7310ce1e04185808082e718fc2348667119a233c86b880121820904861907d00ae06bc0b98738832f4744a8040d181a2341431e819704ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b41f5427d8cf211dc04a867b260e595c13e947508ae431c94690ed183e3b34b19427d812a589c33d83bf2c6619e423b80952cae09f43818a4b2cce1dc43dd950b05e11c0e65d85532cce4524b6f959284fb19ec1df9633012a4c1c096812b107e19e423b965704fa0f1446587710e06260eb3287ba8e074c1c3cb867b2c6619e423b96570c12180c3d985c50e26452415f86d90e0509f633d83bf2c6619e423b827d2bae5abc13e8ed10cc602549838797077e19e423b96570bca5a9448a8681112b2254467427d812a4c1c3cb867b077e58cc23b85530f5a1ecc13e88f992862e7a381d49f1a050efe04a9307025a04ac41f867908ee595c22c870311f20efc1e283830f26250c52395b491f3025433c84772cae116449e88f904e6292a49ec37f2ce123e604a8459260e04b4095883f0cf211dcb2b85e50f2e23e43c986852d5e233cb5288959002225466948f988ee4d741e18fc704fa29c244acbdf29862ac2381c459260e04b4095883f0cf211dcb2b81d1090e0a6c304855302121524c37804b112a09f43cb871514e2265c3d987590e0522562108cbb0c12154cc379858910f0c0441f4553a6ae154a3f9d64f1292008404894ea8fd3063410c856120460f122b0c609013e08620c2c36706e2354206cc365158902562b08bbf012a0e3402d9103030a02541c6805b06b6158417d8479065200bc4dd80d901ea47b488a86a70eae57c20c2c095071a016c1ad82fb066200bc2b089bb01b203d463a9613121d03663f4856101b22c7434188cd21ae061459a47e9805e15845d7435b8ac22efc1c6805b012a440c1ad46e9a00a3e1c2d88fea86b7158404a97570cf603641ad80ff071a016c37493cf3246281a374cb1d056a233486b87e9166a56641bb8a7686b702541c6805b2206401c04a867b01b20e342b0975701fe076486787fd110e580cbfd835b1f1210a458b8a6f1fa218fc5d494ab302a638c3f445618dd202543f987f10ac1221e3fe96030c250ca623c963508aa0ca404446e98cf6221c791432988aa0bec07c88f50b260ca489786e90041221e04a838d00b612f417d87472212215a3a2cae71a8a0d9c679470b888a35da34dc63f1861197e238829d0e89047608e89f0830330744138d38812b036404a81810d365ea45d1870b0cc60ad446788fd0cbe0db45ad888716a11c2e34d802f11f22e745aa8a5117610ad63318682830302540c082a1926e2efa0c2d599170d060622c8095005e0e3402d867b097a1c2c238837f030a4f3ca6b946f15f647acbfd86131d0e06041808021053a0a847e092690e9a24f436b90092c1a3ecc20d82b513062cda0c2c0950e160dfc1c6805b08e212f422c88952e621e5457d91eb0602310c3a6841b202a1b5c5a483c7030a008414e91d5146f2cfc485c36d166d225604a8b270cc612f458e838d00b611c401780d92ff63a1c34088cd119e435c40088951216106c517490b897a260c4858373169d260e1b6893b897a2e52385c0d9012a24ec593870b130524ee04a80d9279e24ea4c1c4bd163a2c9c3318b350d02233486b87e92b322c4a49dc02f2ff612f45938b352f0e2c7c234846d170122565978b0d29de2c9204ac0950fe20e3402d867b112a5c0422c91cb235a196c39d8983090e1d6430987632019225633d97010fe2472c24397fa812b025480341999672143c38886cd0d9657fa04ac09501b20e3402d867b14a60664238837f0ffa1164b988795138a121c91d873b2172455c3c7825d053e1d142a58283078e0cb41a4419994a60e3402d80950cf61ff423c84590f2a2714243915701b20764980838d00b623d433d880903324c8c44a48f58602048c28d80e70191225630b871531012026195815102a6049c44a46e9824e38b20ccd3052f4a225401084a903320264c2c45898cc620221e0d1432d261bfc2ef42db946e171428742598d3a1a7c8384095a00e0e3402d867b17224f3c04a8b8d1da21624c5886630bde52c459040958cf61ff45c897310e7611644e28795071a016c23c80d9012a42e476b878f22ae0c0412e829f0e8a445c1a44095974a03640ec80951f1252ac5b34095871a016c33d87fd08b22e444e2879522ae2e9476886e901b2076498084790ad2185c24e82db012a0f0417282df09ee096204ac0a101290f0616d8b91174a19ec30b849d071a016c3fe8459138a1e548ab8ed10dd20f0424e94f10a110f065c893cf01b20e3402d834905de5f7c91183b125d50b6e5d2867b0c2e0e3402d87fd08b22e444e287952e62455c76886e901b20764980873b0cc611e49e783c9012a24ec534825d0706576c1e0830105b6040c1a4982f021e62f434088cd21ae2ee447a87e8977353d454f4095812a0084180851b2e6a4702534c2f312760a4c12e80210602576a374c7952e620e3402d847901b210a46198e2d14e2043c035950d14d25f7c14192390dd21a1446690d729ea318a5d3d1430a112e961c6805b0cf62e325c8ca53200d0b261648fce94a70e3402d867b14a65fec5c6c4870ff92d9e7688b5d16ce1eac0d591f496cf31943f44a538cf61ff41c6805b0cf6121c5294b5d953e06ac5374b538cba1d444c44b4d8e6251025a4c19904fa60b258ec63f0c762c72598c37306d22d3a596d74f119d286e7748b5d20d6286c7784b27897a00bc4718b0f86da2d5254ad17f2581) (ReplayFast.packedGroup 6 0x200431f907d0196102c7728cd2888b35441b3c36d02f20d9c652427d88e209f21b3c36d18620db40b9863f0cce1114340980d138e0d9a222c8cf1002233486b809502e61114c248e59231a0b22222c8cf100253bc1b3c4871c8105ce1b381730889077e30d8d4c82e70d9c5f8874506ce077c62587f302e610c2450c453100223f4b47822482e711a42298667071a02540f08d6702e626ac40990c921822284120417388a6199c04a870b1362517cc7990c902e6350a218c46908a6199c34094a52052233c02b88010862089c05b89d68fe70d9c6a8474586ce35da2d9c0a904351586bdf8aea877f5efc722436786ce0db47304367af7e0db472541df83be0d9c2b0809502760efc7058ed128be0d9c62297bf12390efe49e836782f231b45e694b3196d09f614896be83bf077c333856106d609f20efc1791a5216cc6364185812a06140ef8459077e0d9c0c891cb2e621e54c2883c5305a0f1c10884390b3e5a5401e86d52c82597c8ab9921130d0d9e0ef8179012a19ec1b394750e8a2a7c5628667266e2a344e387f28e8b0d9c04a818503be11641df8179317a2a7c3338681119a233c86b88010e8a2c1c5468ac529de1fce2438afc8e8b56645724367812a077ca3a8095030a077c22c83bf06ce199c6c087450fe652c462249979c16313249ec66729611c2e3858d6e86cf05e4636836718c515865f8813f1aa10efe1bf841d077d077e0ef893d0ac2199c4c1d8e91cc124f60ef8d50924b18f431f8bf2923b312c74687f38f6a52cc2368c248fd352cc74047459a8611b43da8d668e17179c6b545b3a96a2f32222c17918d90efe277972e84fb3544a5a8c3084bf05e465241df83be0dc41b58cd283bf036455841c38efe585a0c2c25f15e2158404a81c3083a06140ef829b04be3854236947524360efa12fc5610cce02540c281df28ea070c201846904be17942d98ac5088a12044bf8873034e200410a816704f916ce04a818503be0a6ca3a8d81012a077ca3a94d10ac1097e23486671b0e097c5448365150d097e33384691b0e025414d94ad1dde1754222837119a5077e04a81c3083a100c0bc81df0bca097c0c490f9042a18dc0d387e90b66600c70a45b38cce25fc224870a84bf077c2f280950386107420185610cce097c0c88215034e16cc5788095032208540d392b90b86600c34dcc1d296638322e1cd3926ca35222d9d5b712fd097e2b081df012a070c20e84031896097c3f943bf8f6a392a12fcc4b0cce1794adb985f12fe21cc0d38801042a059c8618a8d31c631120efc0950386100c2b081df21f24f3c31b825f0e8a33f212fc6670d02236443c85c3144262420efc185012a19ec0ef860304bd077e2b08667012a070c20e840318961a0446c887930be0efc67e4185812a070c20e840302f23b440c2845928ea1a6c2f287e90b660644b9887950cae08542cf859d26821b542af83c703be10e4b2c8e2c8b67179c705980d0b6638a234dc09528ea3b44331841d0806315c48e8ec908da06cc34d9028923b198c2348d87184a198c0d9986712fd24562bf83da912b1a04444c8cd0aa7435c164d5991c29061604a81c3083a100c0bc8ed1059206149e7980f0fd2154c3f9ce1515e24d9472547e9b35a2a7a06cc37101b11ed60898e9e8e8b025420e84030ac20efe1df86670d02233486b85c31c962bc4b848e148b87199c23485d506e260022b0c17918ad154e331837115ca60041d9c1b312fd0616768867b0766061499b43b398ae0ecc1dfd869160a22242e143b38cc6315c34088cd21ae566470a846921aa1d12164c9151562318c67e98e31a150ae664788ce83870b240bc809508f2086c10e90ef02fa06340c482b908b213bc2a983bf0cea070c97983b322da0d0c8d34553834e11e40bc80950cf6154c24381c3021230ec1d99251305e043cc22455383be625c0349047156113be1bf943b2d7220fa1dfc1df077e01bc76c42b9812a0b2410e818902f219ec3fe8ec51fb60b3c15c8835156252c466943c3928611e4b0c8348859302540bc84ef078611642a9856105921c54c3842c9812a06343da922905923ae23dad2392d4a4d045d3456188f2084c2b087b50cea070c8d392f30eb20aa23dac4790f9a0efcb8a97272a1a29c22b0c4790426344c8b687cd2bae29c4b8a455387860254a3a85e5112a1a12277c09506fe50ec1e184592d7220fc7fc878d06fe0254a1d96b9107e5bcc2388afb195a0a7c3da92dc878717940bc867b0ffa3b147ed8c57059e199c4928cff294a05041b68aa2877f48e4b52806f03be0aa4004935e84fb430c5464179b2fa025413e87032b9219e423b97e1260e04ac2b0883f08b224f43f480a9013a154c3f9910d09de3b440bc83c32b6a4a1c48e85ed077d247684a875f212d1fa622c812b2b9211dc3cb972f221a29c401d87930789158633d9633012a09f438195c90cf211dcbf0812b107e24740df81d10aa615843d9809d007a00ec9dd96930fd25b1cb6f82c30ffa2a84681491d84fa572404a812b107e19ecb1987030cf211dcbf0891d2cba0274aeb894911aa1fcc99791490f764d74b32491d84fa572404a812b107e19ecb19867908ee5f8448e95d727560f14465877113052476b1380948e07081c93d427d812a09f421083eb923a06141b48ac4877f179c734427d812a09f498382f18256)) (q (ReplayFast.packedGroup 6 0x644558427d84fa30c20c8c7b7032109f60bc825f84be2a3212bc1790006095c13e8ed10cc6179cb0494b5119e2004bad8d3484fb30c412b817900063b4433185e72c12233c400827d2eb652d469a427d84ae097e1b58bf084af05e45839609119e20040018a8d2eb62b720efcad512c634aa0e1c00315b9064620f948882f305e4cbe819132fa0d841b68d2082f305e4cbe82772eb620044399627251a233cb0481c30c7243247234179b2fa05e20e1c9cf1b120d4c6a041b1880a30920c8cd4b06ae36520c0d2b32ed905e60b9904917f105ce1b08c06823f0d84423411b8f9a629c8bd810a822f063404f821c81b723d440440cf914a3912040c10f2bb1000e040838d0006033c13b81df01a102061c681730007000c040980f01b5020604095630129036e1c680cf01ba036c00180d10102169408b811b06a617941c18c3082370d4c7304117871a033c06883951acd036e04a80812ac6036c001838d019e034495c83531249036e04080952ac60e3406780dd0cc61a04467880101a211bc81481b1119a53fc08d8117023e000c0408569012a078406d846f071a02540f08bed2f3a09541128227136e095a06dc3531371000e1c680cf01a2020406e80952ac605e406d800306a602544e885a51d9e3854b2f8a672b31000e1c680cf01ba05e406d85ed012a0204ab181e11aa22fc44d88d572cbe000c6b04179871a02540409563019e034431f872081b70e3404a80812ac6274406780d108de15a406e86630b4a0784a7f86812052045c46688cf0366435c400817906a630740c098ad01b60a6a0bcc0950102558c4e8819117cd02061c680cf04ee034436181c3071a033c06e85a501a2025413e808104be1c2a040c367071a033c068846f038605e406e8663012a07843409029119e06cc47e83c9189231545f8808118610f260c4904d035e2ffc1a98d4286cf070c1c680cf01ba16941e483672fee0ddcc0643c9b0d20ddc5824367871a033c06898a12a1109f6b228c4a83870e340678277038605e404a94751799070e0bc838d019e034404a9475038618e490d835317dd070e1c680cf01ba16940bc809528ea265c068846f29fe047c0e183531851070e1c680cf01ba16940bc809528ea265c068846f29fe047c5f64179871a033c13b81c301a205e40efc3531949070e1c680cf01a203742d281c303be097e1a9980c83bf0e340e1863f019e034423783530f11070e1c680cf01ba169438580d108de18fc4e494fe83230e3406780dd01a211bc31f9029036653fc08f8d3c82f30e340b9c0cf04ee31b2067c173019e1d120b9c25f019f05cc04a956303be033c0bc89d1083a0db45f889252b6e11a4333838d012a06442b481e104fa1a042f296170efe35dc3e081c306ce23ea13ec9252b6e11a433388cd119e435c40090c10482102c6bb4179819e0db4067838d012a05ccab181792b6e11a413e81df0cce15a40f089251aee1fcc1e490c1048217940e18bf1081726c438d4179819e09f40ef809502e605e4ab181910cae11643ca9731081617941b683c98cce0f2448e8680881711e42cf859d26821b54317855d305a0f1c4a187ef2e4a0fcc3a68de511ea231c093910c8793233486b840a819f02540b995630cce033c4e892b90d0605cc04a80cf13a2354446788fd08a23982067c09502e6558c618863f019d0e0e767989f22423902067c09502e609f46a895630cce1a0c46690d7019e3074acc8c2c819f233c40088cd21ae199c2b4838d012a07842278227044a036c06783c90537090411f805702ae05dc41287ff13d606cc502427d83be09f41b6829a86cf0954ac241c3812a0644400883710e6241cc2f99450806070a14dc37319a509f604a81732ac60a6c6a88e6108a22414460836684ab435c12082550e35077e04a817302f2558c09d81910842028c13e83830246077c1b68667124a1fcc86081a7043217946bb843117e1048e210837f05225dc4a1d97cf0042048cac841dfa572199c6a881df0d02179410c81a71cc2114447d90d7047e0f262368e1483bf233c0ef88fd08a2396c0d98e16870710840c887952e6255d41e4967726ba10e41c1838104ea250cc95930529a509f604a8179014610840b995630cce0644301829b04fa08640d3869b21820db43f9c92510251a6e04a81732ac60a6c0ef83678cce4ae434141df8cce233446790d711fa430411f846d1c2e30748828d38830b0ddc5854179b16e02540b98185084255d43ca819126ba077c1b395b30872472c0bc91572e69077e0b991cb0f2a199c04a8191030a1084aba967726ba10e413a869b119a077c86b84690482455cb25469b812a0a6c76887f32cbe1a0c6fe868483bf077c0b9809505363b444e888cd21ae566434d8ae083bf199c0ef88cd127b1a0c48ec63f17e11fce54e868283bf02540b9829b13a2435c0ef474582f266aa30dcd5d1ae1102e30d8d4286cf108413a949682e719ec0b98f22835f10740d74173812a51d40bc836702e631b21e1cd4b0bce35320b9c3c30cce0d9c0b980950e162fc431f945f090e35446b095810816607a222d0c91acd0f0e1b38bf10cce18fc34088d910f2233c400817308b202542228447294a430ca7c810f02ce100c205837f30c65bcc3c683c28817043c205461bab3235ba205c367012a350c09f8ac5088e236443c94f9119e) (q (ReplayFast.packedGroup 6 0x1c861b6871b813e31b237ec09f19491ac618583951bb10a0620f8a2e820f0a0490d81070d6230ac0018ddb1c8a432446788012952605c065919c8d630a0490d8c3100061ac4361c8cf0c4f432472541078502394c140921b0006027c08386270cce1a0446786b190025d6c6f04627850230c21d9c40507650a0614086270c7e1a6c1b686b11ac643241b088cd11b2348486b887906e643044e78ccf034e36dc69f46b18c7e5d6c4008445919e111234dc00311b9189e5f882810b3a189c34d8c411b02432234dc59d0c4e18e48648c448c4f233446c90d710f243044e7836501b3069c06c459d80062f122b0ccb1126631b2140c09f050224a4131981b10c912ae3618bc8889f199433e440b8816352cbad8d2a881753bc4138e3d02ea375a1ebd5ed0787000c6f04107a43631f40838801119e2b1c33e428180063222131c09f179906ee2348667088640a42ea81a7080a104406c41339a9633dc1318280820f2f04bad8c9e81b3047c06c8db718d503661b68bce819f4824ada409f88f619e406c80cf020e2424083809f01b261ca083c1070cf2033c001867b026651143138659031643b4525948d0086167c2cd855d2dce58ca099c3d7019e04cc0dd84a314950a6e5fb8e3a8377033c08393070376156c6ba41bb819e027c32b8133260e06ec04f95b508f619e4b1390c52bae44ac3a690b2837719e4ca886350abe157446a84ab128504ce0678657020e04cc983812b025a1adc4aa859b03765312099c0cf020e4c1c095812d0d6e167c3c8878b128656d4086912b0006033c2cf991b2165041e06c809f019e19e423d965702661c0c983867b0cf2000c3a787fd146a42ac086812b157e269cca8979b0b02041c02098cc82670a6c0678657235e19e423d96570c06183c9838703013e04cc1e1810d12d21bdc3ab8343086a25643a695572bad0f0e067809f0e064c1c307867908f6595c8d781330256195c3ed83c30afe18d428f869f0e3e44ac85943c3819e180c983812d054e000c30196272bae0f0a099c67b2b6a0d0cb1b82bd0d61027e06780d90cf211ec2058003013e04cc983440ba91a095cb14409f813e0a6e06c8a34813f000c04f80cf0cf60a6cb19846108f619e4205429b8006027c06c8ed10cc6033c33d85e5260e04ac09696330d6e1a1422788cc813f036404f8a348377157c531409fa4f6158414d8917019e195423d8679037a06ec0da97252bae0e2c31987772a16027c24e850b260e04ac531409f8ac2027c7fd83771d9d158614d80cf000649ec983812b122e06f44a495d709520f0a29fd65122a9093655d856115e5027e29f824d0006027c23080d924f611ecbe896788a7f0934001809f08c2033c23d853f0b3a49ea2d0c4a924f916760de81bb2fa2575c21f922106021adc9f889488a7f000c06c8ed1013e0934c5e8663019e1794983867d025604b446686b7089f22bc93d87a50caa069c0de89490b6e575c254855724421682205d27b0caa06ec0da97d1071647ac21f863306021adc4a484a90b3e5c7c29f43d78006118433d87fd0f8d093604f824c879306f4ba8424daab619ec3fe409fa4f60364768829b122e033c00181bd2fa25c94aeb809f0caa11ec33c96112ba21ddc37b824d0219027e0da81bb037a069cc5e86630d06233445787a50cc611ec33c8a4b031e12a41e1838b0b3e155c18885b72a160d9c04f83d2878711ec33c87030c1e595c7e7912b293e640214dc0cf01b2000c14d438b8caa18d428d88b68537556cada847b0cf249ecb1381b505365744959838b04990a6eaad95b50caa292c3ac8757031e12a418890fd0b421f3c79b413385360f0c301855b0cee06fc2ed8d7500da04ccb87851b017a45648cf429b8c06156c33b81bf0bb611dc8e28d7500da04ac14d43c38c06156c33b81bf0bb6498437e91910a320c44b8798cf1aea0f6c8e1843324990e0e8ae868286cf17b457c424d8a360934b1480c324c6467a14dc6b72e4109f6187905e82f30c3c7bc40d9819e05e4cbe80d91ade0d5c6e04179ac4e05e413e83571a8509f60bc997d2c4e36320bcd97d260e05e413b810f04fa198c14d8aaf139e21c48a58d6129d2359a14dc353155d09f6067885f32fa05e413b8d271b36119420281732afe36ba0bcc47b0cf25aec983812124f6252404b81b513c50366a5f812502421adc0df86032886156c86640cf84fa03649468179235e19ec1c183c324f6069cb138e931cea0d9c14d88fb10c219ecb1987a507ae033a14dd4471ad5033e576829b019d0d9e1b38ae284fb05e41e1867b01b20e0c8d7800304f905e606c81790cf60f22067c0cf1a950f0e1e1867b01b20f268d78bdc8787036493d81a7251a46bccbe8ed10cf658cc3d2955d101a2344b044383a4f606d423d8679251a46bc4bc865d04ae584431a94552c650d9e71095ad1a7d0a6e1e195ad1c8909f656d8d311bea37bcad68e0084af5f0c12b81b51786252212bc4772d66092c0bd91b50c5e20ba0bcc7652f5e04a43148631037606d444090251a12008206cc0d902f22c0c13e87e91ad503660bc827d01b2070e7258af1032352cc6a840d984fa05e431c80d904ee5d6c40088cf03220d7c8648db48323347c56840d984fa095c0bc863901b20644bad8801119e43241b58d6683230dac0018d3481b306fc0e1975b100221cc4e78ae501b2) (ReplayFast.packedGroup 6 0x3a32066d7bf1bf1027e0a88eb102a500663338b2d0d0100561208d51048204cc12080cd003219ec00a94451c821d3c6c14015802a006412080cd013e6034c0b8ca50502041c33389e11cc1005600c80cd002a062c95780ef0296065ca06414b813e03341208019002a511472098050499005600c8241019a027c0019809050200543ce9743201e0adc304814b0cce0a6a0a5cca70296326215bc01504820a040669809013e0936126829b8d02233c47e94471cc100561408241019a0064a37913302ce032c14d81071ca6005471b429b8032033414082413012027c1268681119e224c4539133019651bc0b38e591ca615642bd877f337e3ed20a5d4471206225c48288c10e6e052c8db88990cce032ca468c9e850309040668e40849b198c3338ca084830adc12687210cce0db431d828105361a0c221863b08d2199c46688d921ae21e4860824129f2069c0878ac51a86100c208969b19a65dd469342818c760934390836d05010ade1b680cd1ac10a6e31d86672ab2273a140c003156e638c697424d8e420db4066824d1ac2000c92086671e75093600c872108d2199c1b680cd000640aca22946f226640740458d610c761a6c221824d020e37742ea840308221014669948f1a850936045870b294a043c0a841978316521c0cb92af0946038cb7a41dfad422c020e1c1c521e5065e0c586030ab6431c9578217042a10d4071808b15d1052e31d84952366188c2954107a8de44cc80e808b288a22fc30484c50a0d005631d84950be6041c467867d0c46188400a41079126229cbfc40cd820e03346a8413386de2bc2066c36f020e0334578410786ee0db40668ac481a76564b0440cd8032554421b904d02f65f0c07b956f0cba027c066988529c6054c04594210271033692d8cef02950066255863f08a20064087809f00062b1c2b080cd1d3e1a0cc2e846d119a233c8a588010536102c0698d471a72144cc5f89f9100e16b46a640d388a212ac06681070ac103362b084ab0c7e114400c810f013e000c099924303be5f7c2b5824d032e488ca5990c91342170c6a9985d31ca233c1df872b0e5a1cbc40088fd0386467c11382250f8227e428880d3019a055c3c18ed1097645820efc4511aa2114409984ab0006077c1df81c30ac2027c563863f0032043c74f98e908da38bc70b812713f20adc7678280877f18fcbad978d1002642c72641df9a563764bdf8de2838739541df8d4a8267114425581330385065e00181de82671584228809f158e12ac31f8019021e000c74f868330ba118c216846d08de233c0d38801044e08940658167032e1d141eb83c3014a5d6c70781330522107ca7697a307ee1c3452243c388a20f0a1ebc30b2eb636520cbc4511aa21584255863f0032043c74f845108de0f5c6cd89571d9e065a1ebc4ab0c7e114404f8ac70d06233c40083d68ac3114437e44ab986211462bc80190e42043c31f981e857306dc97f42b7814a4612131ca7f2d4106460c88e4a84bf4ca457c4019813e006412f82b904c60adc55d95e11a910ade04f8ac7056e52cc57842b99862097e00c825f057204fc1cac36d15890ae604f871b196e52cc54f42b7a9622baa131cc67193a52cc54c4177872a36720b4c63b0729036662291bb180d006606c8169003205dc5f48d1b0c7e0e546a4417781b200641ab8d9a81b305dc0b48667003203640838d47334e5602083c667138e390206cc0191aa2098c0bb81690cce006408389830bca18fc4ab8ecf014a1274283850f167253148a7807101b20adc72390c9119e2004413874d31590ade15b8e1484c7098c0bb863f02d2199c34088cf10020064c244263803235440bb863f02d2199c34088cf11fa00641318106850318fc3338681119e23f4131c4511cc2065e4ab8e590c7e199c34088cd21ae098c330819706d233f2131c6671129065e23c828082ef006461841698dfa006600c816881b319846db9339138a1c4200cc721020e15a40f0801901b218fc1b68177088e18fc333800304c6233c46c880110f2430c83e819729f1098eac090c91ab105de33380031a5a5604c0f88cd119e435c400817721810366333800306da2fac5f280d92b0100663908019020e098c2b0836d0956179432a82b90c7e199c3418a7f1aed0ae631f80031a6e34bc69990c90ab60ae2255c4790b4a12aa2b0c36d08f2255c6b784ab8bca0db431f85ed1aae359c052849d2192141ca6288cd229e01c486b8373068a566466983f71a85098e390836d00062f9406c8667127906ee052849d2e46141c26286b682d30db41b08d2680330064083800302d206ec31f863b0d0a30420ddc1690cce1a04467880108d240a4a52856903c2000c1b68177088606ec2ea90c320fa065e1c980cb1f620534051933e82d3098c04f85608033041c00c84ab0a4215a40b4863f0d0a15a429081690c7e000c1858867182505a633381e1294a47ec3408057119e20041b681770376430c83e836102e205a405b8995032d12ae04f84ab0033041c39080190c7e1674342c68501b3233446c90d710f243044e7837301b1006629085690cce1a0446c8879119e20042349029034e52940f0836d02ee06ec4e78373218641f40b880b72a02207400c899d1b6e26120bbc05700062f144cc90c320fa00b40ab8177016e1efa3a6c16701964bba3a2c60f21fd)))) (q (q (ReplayFast.packedGroup 6 0x27ea02bc8cf1002430c46690d7218223f423484470cce18fc2f990f100ae15cc12a40578c7e10c2025c65511ea03e440088fd224a58e4647831d0abe40bc45494072325006e198801b002a012c08e80a502ee015c07c832901a2053408783be80af0cc400d866702ee0054025863f081604ec34188cd119e435c131845518a6449402b8e6084c7006c1e986b10662199c0bb811d014a0f5c31f86670d06233c47e82631be22f6c70443d38662006c333804b002a25d488183d307af39046f08a411cc10f4e0bb801b0c7e199c34188cf119a435c198840b0276015a1dfc63f303e37841df8e5284c70f5c2028e251c3e098c7194331802a012c17d83310036199c0bb811d014a18fc1e986b108f218843418e9f119a233c46c810f21ae20044498879285e08fc3ab8759034e132c2ae8de11ba60f5c86195990806059cb178e048abb5d6c71489cf1ca5132e22e82fb0c1e195c50f83110fb21cac3a18b693256124c2ae8e771bf2504c6f843d3802a09ec025424d802e188a00dc0150096006c0bb863f196e09341e9838d0d0a642a1e9c0150096006c1268cc5106a05dc6528447023a1c6cbc68cb90c1e4484c798cb0849b0054025801b196e32940bb863f0c4209ec38d90c913b2325a0cdc27b08f2117417d87d70faa02240cd87430eea26345cc40d18c1e029407c88f50316065c942404b82ee012c31f824d01a2236c126836101a10936126830b06c23782126c177009618fc126836111b509360bb804b023a029431f8db51b3611a486488cd119e435c40083d721825d6c8618403034e0f4c6de404b802a09340258015023a02941b084cb194917ce22588cf2f122362265d30724f6054c09080f11291012e00a871b023a31e46cd930724f64a34b138121024a25242aa8dc10dfa03c40258e7a87a7059c4be404b8d6e029430784a325860f4c02582e50849113e0df82148503109410e4219929254ea08ec1770c7e005408e8219003632ac7338835050239c422990c931e639941948deb14fe38da140c0150432006c08e8cab08f20bec0bb863f08ba09ec3108e1d08da600c74f81a7089e497210cc11d1b4a0d8471b411d82ee19f400a8281003620d417d863f081604ec26586b10be60474223870b0d06233446788d921ae200443c823f00ae089c11294f9034e028c06581670806445410c8e090bca10c208ec6b10c7e392c5058e611c2a4324c01811d1d3d1c2e31f868311b229fc43c89cf1c6517ce33e84cb0d6205dc00a8281003620d423c82fb0c7e117431086831d3e233c0878801285e0d143ac85f3019641f4a548de08be70bec59d8322899705dc33e80150502006c41a863f081604ec33d827b12ea1ff48df84cb0be61a0c46688cf21ae015c8818de080af200431f90c120fa607c1b98057016e34544c789d68be71c5433d87fd0c7e1a0c3858e4b19fa396438385f28e1729fc1b98d148d6311b42348e148cfb0054140801b106a05dc31f8683119e19f464486210d0919f61408015003620d40bb863f196e1a0c46c8879194a19ec3e289cf1972325c13d89750e1627e43fe87151fee12e426590908be712e4848444f821e2eec6d8942f068a45bccba4281850205dc31f844f11b6366a227c53102ee0a04333863f089e17b42f983611b7a37044fc868313b23632227c28108d205dc333863f0d02361ca5288cf08222004a5483610196043c7728cde85030054140824d871a03441268780850305dc31f867b0cfa366c6528bdd260e4a34140810f1c9622447678e412b9e113a33ec0150d6219f238dc24d19111c2eb138cbd13f232e237ec1771b1a31e42328405251a22446c346b1a60e49ec0928121036a252435294388d0b3314b238c888c47108441f943482ef00543118973276a55c452493f5219e18dc34286fd0cce1ac47208a4102ee393237ecc7d194e326c5638a408d0b188c00a80f5276a18dc342981f021e053a34dcdfb336e37b2342c623002a29244b9867d86c231e2311cc310c4619f434295050c4619f43428173002a0bec1988a9c8d0b05cc00a86670886607c341810f06e6236443c94f908060e1c0d8467d82e6005400d8bcc8c47188c33e86850cce560446788fd17b63152342cc190a62005423c83292c6a2d7c1b98bd48cfb188c33e86850616283c62246859832188400a467d802a30f422e80f90e8e21f42984623802a09345e6462188f210f4b1a8857310a1d0c73c91008b8717b449344ef883a13ba2cec64b11410c1e15683068b2700bc471457b8caa4b322b5c4712905132622d84c88ac3190c784452b92e6284a25ec45b32fd12ee3cb946089574f3c5a941c188420702237c6452da104be2f2812e88a34af4b4341afaae206ba21ec0f10b250fce1f98b1c885b0c2c6be440b8612005202dc38d00b503761c680dc82c7058c3bd40d1871a03421fbc1e109790fce0f0893681db0d0c07643d7888e52021e1c2ad326d0ade21e83f28537080449a4281802a1d1c07c865b08ba21f488c930724f60a0409281b522e90a069c4847b298e4a34b1386790eb6461c3f7424d803609da120d4af2d9106ee307849d30f652a40b380cb037656ec369853e8377183cadd9721033315743cd4197814a183c24e81bb0a0e64c4287418b893a06620a5d16f23a90066225863902ea0062099ca750439041e40088cf2192) (q (ReplayFast.packedGroup 6 0x3fc768825f02d20d7c18c416981ba2a7c57e8ad102d22c0212fc37704bd0c6606e8c79027e301a12fc0dd01a62a7c54680d192262c0c068825e822b0374185801b032e03fc76880d31ca6366c08a91631861045606e801b0616065c07f8e4b01ba006c76880d31ca62bc4331863d0482390418c8ca5071a4f1446688cf229622bc40081bb1c6e3b3c08a43198c7a0374c5085e522423b3a185c197176e037400d80ff1da20e3433d8e6106162c2c1af8dc9297a58cc746980f18aa1e9486488cd119e452c45788012eb627cc7498e7f03764c1c738810f0bda3a820cdd0ed08b6066a185ce6101ba006c5858cc5027e3154185863b0c7239fc4918e9286170374c9c4115822a1892181d80530d2248c95c4197832e037400a8b592f7e2ea213bc0dd0c7e0fec74294d8819b037400180cd1a6908e633180dd0d0507f65428b2129622d620d9d7a10522123a083cc5501ba18fc08394d8833749ec0da86792d764c1c4f696ff087e5b4c97683c8832f037400a8bb6822304449a240dd8ff203740d987f10cf65c04b7e8afe81bb06cc0fe80dd0fe219ec0cb970108222bfc0cd8459239609dc08696fb0eae1d641bc86b301ae1f4c3958e4b29ca0e746a880ff301906ce3fc81b306f218ec33d97010fe207f420891cb01ba065c1ad82390862526ca2481890f26243c1818d5101fe0c64c0691c7061611e46739734860719ecb8081fd08221fc4a4d878d289211640cb830906aa1db4948992106160c0cbe991f7317510c633d97010fe207f420891cb1ca606cc1bc863b08b2065c33380dd0336035c2188d5101fe5d5cc0691c70cfe0c2c46688cf05f6435c400889315f656642b68e0c88630374184983283671fe433d970103fa104422c87f10cb61f543c682592a9e472c06e819706b635441aa830b090e46344a18ed1301a62ec3d281b31c2910463fc8de0856f0adc6f2439d8c765334cb989a28627196464a42db9e963ca42d88f3e836711b40d9861d20590a8603181d683fb03740cb82a12eae07f2150c1970cf65c043f882a12dfa066c2d286630ff210c432b895f07dd0a863f8831308f219ecb8082db01ba0e7415082fb17ea12f21cec67b22665c02189c67b2e022bfc3fc84111b350b6e0cd80dd0cf62bfc0cb97010fe20a84aa7837901ae3c44a258f2f02261fe472542a1832e07f63fc83ee83371fe4618419781ba1b7a0c5c5ed113503763fc867b2e02062c72c819b032e378424380dc83371fc40c58e59237e066c1508aff03fa2efc3338e15186228cc8de41fd833630c43f8867b2e02065caa78d5105422bfc333865b0316396433a83571b365f4c23c89570eae1d643f58e5314c21eb40fe87c51f521f4471b8313014a0b6a150c19b0cf65c040cb865b071a1fc40c58e59237e19d4aad847b251a2efc213903303fa26b40cf981307a63db42de85c92f5d07f63a0873b14c1066e0cb867b28e65c020cbc7f10cf65c041508197031639649468aff06f230c47258a0f01be366c5dd8d50832f4fd42a6418b8ff2062c6f080950ff207f433d9701031637843108d510b4a1fc48e5980d073a30c431f8e4b0cc665f457f80df0cfe0de4466918d0aa5062e1ce866303162efc2f787f932f630c20c5c67b2e020e340fe87f1073a198c2d2997d15fe1fe47258c310c7e112c21886570336354406f837911ea19843588e1503665664816883b0bca3b3c40080a5032e089c0c580cb250910c631f8e53301a63220fec39d03fa1fe4618805b0cc62efc799997b1bc107f63fc81fc885f179ccc541fd83fa366c90c8aff0823392c3f88a0f06ae0de4aa78d5084873c048bb824288172d5c1e999a4848f1334754806d048d0fce34e92c087af02545be867b0c265fec0cf8bab02ea3d721e9c16b02de30aa1dfc1ad0d590e760fe9473054207f49fa94730fe21532131c177001609dc1fd955f023f110c20988cf11b2216c43c86ab085e119c08f8c0901f2098a198c41308ce435215ac8012d8a059c07c804b14b2151a0bbc40b32fa05da13dca2d0acd098e3a38327073a446212ac0f90e8e117443e41a5979a247c618411d8016006c5908bb701a62eac59a8a7f00f9002e00d893b0036069404a800b07ee2dfc5ba811d0cce66da0d2c01b0016047433384430349002e1e9811d08d2006c04a8667005e0fdc12a8b7516f218ecac0836d1d3e23345a5810f21ae002cacc8b6e84ab006c1fb8ba10c76047400d809507a6110c234866707ee3a7c341810f119a236486b8879218253e40d38403082240cc13d9775121505de00d93a4823b006c131997d00360fdc08e8177005e19ec33c927b235e11ecb5d89bb07ae0efc54141778662006c04a802f07ee10c423b812902ee2dc458a8b7516f2111c1b68663169663cc2658dcc82ef04a423b801b005e0fdc0bb8b8b0b262c643318a41138e2e5c2658b4e82ef006c01783f704aa2c3c12a817700360fdc5d04177803605dc1f983f733520ad212ac12908ee006c01783f705f60d1414495491376069c12a89770aba2e0c7698373168115765208b891da60dcc5a344cb84aa5522218c3f707a6102e00d8b9487af2d8c5208b6c87a7006c1fb93a4877f46bc43681592ad62204436845b0b764c6c8f943318036098e1fb8b3484ab0bec00589f482ef0fdc590411d80b609dc59440d188d218fc2f6892114fe) (ReplayFast.packedGroup 6 0x6f456840d5805e3b443318a9d01ba30c457883831c81034e06e80d101aa0694bab837701ba2c0c0698a9281ab03745ca8c311ca60054bad975701a7200444640d1820e006606e801901a6034406a813f00fa11743a39119138a1e2c1bb97570cc6110c03e80dd153e0ecc572836115a20bec4a197a11385035606a80d181a601f400c80dd172a30c45788ca5002a18fc333845d2eae5a6c3418d9b119a233c86b88012b3261eca548e1502ce032c0688a9a81a7006403e80dd01a6066c86781a4833701f400c80d301ab06ec1bb802f1da2198c22180dd153e2bf41d983612b022b9456888cd229606f2069c45f01ba2e545788ca5002a0c4c33389230196390431d9581119a233c8a588931c964dac3af94408033037406a801901a603fc09fc015166a2a1409f8b2081a7035400c807d03363b4408a80dd07ae005488c877f085e2c0c09f8cb8803303745ca80d3003103560cd807d01ba03540ef97570349077e06e81a5223257ec3bf816716ca097a06ac0dd15e2329472980d50c722734c92401981ba30c46528e53301a00620cdc02f1da2198cbc380dd0472233446c914b10f2066c1b089cf1d2206ec1bb8ae5037b0ddc1b98b0115fa280c55841bb81ba069600a8c6483375e1c0178ed1047223347208e530fda392a0cbc6790ab6464489385190a36298425395b5254a634437c8310831725242e1930f2a9104f622e80f90e8e446443e9389298e1d6cada87710f3e1b6c1934107a35e01f206ac0d501ba00541b78b4e81ab037453c8a99002a248c4e680ff301a2b244338aea805f037401780d381fe0052068c74721fa467c4e2959f0c62293a03ec0dd00fa0fdc1c680d301a2113488e80d50cf2062c0cd81072cda1d94096c3611b79041e1c6807d01a6034422680dd223a03540c5819b0cf603fcb199895020e03741fb81a5071a113488e819b082619e431e81e10cf6156c8c8851b027a1794300892b2a9204b40cb877f0f8225c44828f4d1c4906961c6844d01ba44740cd81a51b7a0d7c58141a588f619e406e893107ed066e33c863d01ba0fdc32e81e11ca622ac2ad998d23222bc472590330a364f1425388cf11a223f441587c10efe5c3c47785991c6e059c2f2964c8317035433c80dd00fa034488e844d0c7a034c1fb81e1071a19ec0c58ed10cc617bc0fb88cd119e234445788fd10561f0c3e0872b0efe066c20983311d2258cc3d2825f0cba07840fc8a4d0c6a155c2af85b7034e49f407e85448337078406e83f703163b442f786791ca605a40cd81f90306065481988d52b51066e76886632bf6260c6a8416991ce366a06ac07d01a2113406e911d01aa066c2098168833718f406e83f70cf6394c65298951c2a65c4c62883b0bca17e447e8a391c6d035606e807d01a2447422680d307ee0354209819b0b12069431e80dd07ee07840fb952b197a179499194f910e623f451c8e8e834b18f406e88cf11b223f443c87c314421cac515959d18d9066e31e80dd240a1204438887721ae23040fb91e281ab18f406e8e59194a5ff40d580d5318a528c6cd8e15021e392c1118af121ea5efc6a840d181a601f473080d1198a066c0d28dc9092203fc585836b1aed069603e80d31cc2110c20980d1198a066c06e83f708ce120443a882b034a59b493d94c91d26069c71985f52b410696730835f1615066e73080dd07ee07840c5818481a301f4730844301ba19ec333891f147e034474c41978ab6129c8fc418b81ba19ecb368a06827b19d48c884a731a204f48aa416983c20e34c73413d82ce1dfc4cd41079ad60dac58140d3827a01f40f0867b01a6041c20980dd071a631a09ec07d01a6041c09e816904ee31320b4c0dd0cc617bc1fd87f7034a0cc46128c0706da04a45f883731da62f7a09ec07d01a6041c06e8ed1023b0fec08ac3771519041e06e911d07ee30c472983fb1cb25a9c71b85f90f41034e083807c81a36254719407d832e01f406880dd219e002a068c0d1150a0ddc5ca407d81a20c2c31e80dd00fa2e540698baf16425e345d58ba90cca1a0c53f85f3166a1194cc68b8681a703740bb811c80fb0344185863d032e0e3406e867b01fe5d5c542866316422e541eb8241027e2e8459a807d24f658cc46797e3072e1ff47ed40d181a6065c18580d106ee04f2069c1970616037400d80ff1da2034c068813d022a248c12f413d81ba006c07f8ed101a6198c729892314823902068c0dd003604f40688377032e0c2c07f8ed1022b198c5208afc81a303441bb813c81a304f408a80dd0616006c0cb80ff1da2034c226863d151a2c0c0688a9f0cf205a446785f3100223f4232987b044e1f0c3e08ae502ce032c395877f037a0ae42d0854682d3198c31e80dd0d024ca41b340d181ba034c068413d81ba0c2c00d819701fe3b440698663089a18f41c68e5315e230c41208e411c964f1446788d3100223f4447987b044e06ec3e187c102ce032c71b8ecf0e561dfc25c8547092613b4275813d0eba062a08ac0dd0036065c1c681690cf211ec0cd811501ba006c18c83770616037457e8a8d15a2119c2f981de86ab273c5724319822a0374185801b032e03fc768837701ba034c331863d151a2b4458184670be61a042f2912106cd05a608a80dd0616006c0cb80ff1da2034c0b4916304bf0ddc5814169822a0c2c06e801b032e))) (q (ReplayFast.packedGroup 6 0x458c06980cd22c60fbc57840cd831619c4a3880d10ca603340dd81bd02c60ddc54f94bd0729058e226866b02c60ecc71441638cd611342ac8643286e23ec42c85110c6a058c63a839506d60ecc6a141bd83160344a3881bb019a2bc4729943711f606f465294bd04ae354472095ad1c9506f686b8e1532ba57620ddc1851cc103460dd837703160344306922c81a3062c9ef8ca5037a06ec1f79165219e03440658e3d19b639120dec1bb06ee062ca388e60837706ec1ca8af08377062c33880cd08e2194c2d2845b05f617848b290cf22c608cc8d08011053a159c11691a92259069615f8ab08337000c6884197800635ca0c8c0031981062e00195c7161105de0018e0682d31ccc3988d5a827f10ccaf140cd8b4a033406e927b036a11ec98386530ce658a4ae8948d018a18d4a2a92ed0acd04f600195c6819b04f41bb80cc827b033408fc36115a104760018dc4820f190c3c285230a4a15f48d540cd994a03348b18a3481ff1ccc3988d46819b03740668a351ca60346321855922ca032c8678e410e62034206ec0031b8a0d8c06c40cd819a03746e440cd86c2033206ed471019a0ddc06cc003161103560018e5c81a3614c72540cd9cc2000ca388e5c812b000cae38aee80fb000c724405b80063a6a02bc4330495006e17d84552f2e5a3200cd78d17550056427849a801764142ee40038032002c06e800308f258d404a8057003603fc17d84550cf6016c00a95db0199005602d80150032002c06e800308f258d404a805700365d5c33180d1219e01f4c07868281a3198c06e807d2b02668411c407d86ee233486b8ae52b322a7a02dc0150032002c06e800308f2025400d82fb08aa576c03e837706e62ac200ac0190016037400184792c6a025402b801b01fe0bec22a867b002a576c02d80cd8ffa58cc8f8810c80b7002c00c80dd00060bec22a8479002a576cb468095297a58d400d80ff00b61d1c12c91091286235415b95b480b70374001809500365d5c02d88cd119e20044498c3115e239047258a9b0ada5334ad88e5280fb115413695832a72561a00ac0dd00160254001801908f258d402b8015060601f465280dd0006025400d88892ead01f606e86268097115413695830e7e561a00ac04b0032002c06e800308f258d404a805700365d5c07f80152c06329433180dd2436603444a401581ba002c00180950036012c00c84792c6a015cbab801500b7198c06e82392b0218fc613405788aa1074b5c84ef06fe4c9ca1d8cc68097002c06e80030032440c04a801b219e5d5cbc58239002b233486b82c91949002e06a810701ba016c00c801b002a03540668e2700fa012c09480570892034406c801508f2037400581292a92034417d834500de0474b82811f0cc619946e78df7081a073c137967c823f04a4aa482fb08f20d1403780dd0016005422480d1023a5c14472801b0cf61a0ca9888cf11b21cac47e88792f0a6514b4281cf0efe0ad46e8411d82520f941b9838681b3037460990c911b221e41b9968517a23b4c60540d181ba05da02bce2701ba2dfc6fd8c1b2192111c46c887906e65a146758ed31ba9012e02d801901ba002c07c8309003604ec00a80d5019a389c03e867b01a2112402b80d9177a320c33290c911ca54c446788d9190a1cac40088fd10f2012c86199452d0a059c3bf8c7b0a8e625452c40d981ba079460c405781ba2ca458a8b7700ae4322068c0dd16fe322c0f28c1a819b005406a80d101ba002c55280cc81a303640684107802a03360668e0881b3035403e8019002a5d5c33180d9219e03741fb8107297a3734cdb8b74820f3204cdb8c8a81b35d5c867807d0cc6005406c844931e60ddc56c40d980fa11a433180d5002a037456f8df30c761ed434d40d580b6006406e800b04aa034603e801511b9016e02d807d802a378202dc0151c85006600c80150a61006600a80dd02d2006c02d8de0802b01f406e801507ee034408e81070826006406a80d902520954aa481a70af218fc297811f04ed036606a807d01ba00541fb811d01b209dc3d0811f8bca065a06cc0dd020e01f43de80d10032098c00a83f7023a313408f83f9032d035603e80dd002a0fdc06881070032036412a836d01a9036606e92050d5621c443990d71002536406c8bcc823b00646c08015020e034406e83f700fa0e3408e813d0af25364400836d0889047600c8d81002a041c209844303c2037441a811d304a1e845e6411d81ba11a40f284830ba9041e00c80dd002a30c431f94d910021b0a00cc0d101ba006206ac0dd13022fc2068c01501a20354083975701a5041e06e811c81ab03746188af107f65d5c0c840d181a20ddc06e801507ee433c1ca80d081a70ddc1ca40d195e20fbc06e8015219e0fda00ac07d01ba005400d8b95335e0374005801b172a117407c88ad27490066005947300f9005606e8019002a00be5ac836f1509006603e801901a600bc33c80d101aa1d1c22e89c522321e2c1bb80dd317a2c041b090c915a22364acf894310f2293c1aa40d58032034c03e802f01a203745ca8c31002a18fc07f97570e8e44643318e4b0d06233c400987b2952059c065919f2f8e18cc28d853f2e4212a40c58e36805f034406e802f1da2198c06a801503f9035606a8a9d06ee03740178ed10472236443c89cf119a452c3318ae506c2) (q (ReplayFast.packedGroup 6 0xe0018c768af3000c324456d8006345a2b0c0031759157600192f4864b000c192423b800608ea2a9c003203515360018d5e8a8f000cb0f453f800659ea298c0032bb914be0018b328a4b000c69245238006371a276c0031cf913ae00185fc8997000c6c544c98006386a25ec0031c25129e0018e508943000c72b449180063a5a243c003179512160018c868907000c651446d80062e4a233c0031cbd11160018e3e8863000c71a442f8006380a208c0031bbd0fee0018bb487f3000c5d943f78006353a1ebc00319b90ece0018cd0873b000c67d4397800630ba1c8c003182d0e1e0018e8a8707000c6d6437d800630121bcc0031b310d9e0018e8886bf000c661435b800637a2198d82721d50b8e21587dd0d6a3d52145c07100c614220fbcde10fea3822094ca8d15ba2c0c57e8d931615049e68a87f519f902868078fb31fc254dc7ae4095af420254148812901423b4c093812b2281049e04a8291055a0cbc1e581f7024e0ba41718ffd1e223ec47df938f0dc6439c145412783ee107c14897a1012a0d5417d91151da60d6c1388153024d0a6e28681850a11049e21a87571286479c40f886300d2075cc4a92df024d028613780a106b507de14880952f4207dcbae848e83ef0a44bd082ed04e2123a094c0952f420cc404a97a106aa0d7c769926508b60bec88a995105220d9c18e957b05de0bb420f80ad0252621414d81f70abe0de480387e1327a1ff21bcc7f12e0246fc147429bb2260a6c80386952e010a6e176841f0fb61f843fe886332220a6c58d8f5a86cf0254bd08291064e09c41b3841f091d0d9e04a832723165e841af82fb1da60d9c0a997a1012a0c9c138829105c6123a1b3c47106ce5b5c0564367a4ca527cc44982f15e90d7e76997a1012a09bc193829125361b2c36a86d324ca0bbc01c82ad1eb612147d8996720050d6e1ad832686631bbc196d75d0e1d0c6e0958f9483ef067c8ad8614830b182c9c641278f3a1df204ac09508e2116c17d91a101ea5e847698943099247f4138927f0d9655ea04ac0031da602f4bd0995105220ab4184835f08aa0c6c1bc82ef05d663bc20f823b012a049c07886a5030a07dc38681270eae250c40f88630712072c196879d066213f42c287e11d8a3d8c0f89012866315a426a94c50b021f84c2641f7886a1c3c38b86cf066264140fb4331a4ca0cc43fe87db0fc2218c19681610c6a19343459005142e2c6c7a88f571eb2658c7ae8f9b1ea50cc6001828f0c92308a147c6710d2a4f8c34941858fe25c048df82b50d2a19c43ab87af0d261b949f1409585220d7c18d8ed306f20bac20f8455012a1fc4b8082b52fc649eca2541158fea315204ac3091da65e841af845506420c6c148837905de0bac04a80cb022a0614aa98837120e5004627409598620254900803f0086107c1bc995105220d9c1e586710eae250c40f828f0c9a5cda147c40b2e861e741988f6b1efa3a947b28f7f0d821bac14743678006480401f8043083e08ec1bc870d24ca512c1b3837d0fe20e0c0b5993b1c6d0e0e6ec8ad527d2375a1bec095056a5f8c93d4379817a051cbc143679bc658b471c435faf423b4c14882fb06be049cc5a435f817a649cbca92012f062444137835ba5361b2c177435585f65ee443e434b9f0e63f47f54331833e5d0c3ce8f7280171edc00542438cda090a18cc7b32ce50c4e302866f28610736090855508f616440e381cd0ace0cac52f84a10c6a1b2ca8587110e3e1b92188c9bf06950c2e39a874f20e50c0e339921d29b6295217cd51f24f50b26365929a85734f1cade42b78cda44fa15ac479273d09de368950684c72b3438a425984da115488a8f83264d0906cc98f0e844f10cc9a141818cd215642f484b90b6905ce0018c5082e304ec069412d8ca6562a070c08101a902e632587f5089253ecc529515321221c4439872d0e622004b628171072221ac05c80e1103a0d8417c4119823208fa040c36d0101033e9ef93c724f625bc0da930708f6033a083c06d261502060fe8241010231340018e951d3219c43fa978d27ae3a3a040c003048207f40408c511ae65c0412a8cc118b60d847188dc512ea0dcc688408183fa02049e393df08f649ec98381b5020e11844b780cf8302033a083d27b036a4c1cb8e809718fe1a940a9408183fa090404081071aee331433883611b924f5c74983732fe634544ba8e32820f07f412080810ce204b433887f527ae041cbc68d6a820f19c49eb87f502e632dc65c866902ea156408389f70c9e32fa0b9c7f518b65e341b98226825b4f5c3fa978d025902065f88081179a4f1c0b940818ce20d846038c550fea4f5c6248373286e2f7c47d89752fde435c0408c2484af3e141be900484ab65f45ee424183fa30647048d350fea0dcc67480a3282a054c6f880cb1dd508e632789bc820f192c65c8cb102ea1564a1b88fb120a216440881072791089e71489751a19088e0018325278e1fec56941fd800651c4192413f819a3b44a5f813f297107e63ed8edf14c107de23c98610f6e55920f2c37707dd04be475812f30ee2e120efc0031cdd073eb6180d8837b000c6ef8e5f1c2611341bd872883774e8c63a41639b4235ec6c285611b4d034e0668ed1141a062a066c0cd28ee062a066c0cd1c863782068c6731451033606687f10316194c95d40cd819a) (ReplayFast.packedGroup 6 0x3e4067997d06ae0fe434083a3085a05dc07c872b044e0d5c3fa80cf064a19e43fe830b237e185c2bc8767216905de32587f50a6227540bb442d86ae65f407c80cf07f20e8c39583d7acea15821d1c64b0fea11243e198d3085a241c0b3887906c20e8c1b984cb07ae1a0e20d942c8d0303e4cbe8680885b1fd4c69816b06c210b2340c153014e1582067d4e3019d19fe3888b390e2919f63fa8e7e8cf73e5c77081eb20b513a6391854488d711acc2084e909be420a1c3c325070e0d7a333c4f924e1199631588848c5b18b467e466388aa20ca1e3c3c706fe10a2330d2df249612ca32dc42926c610aa32bcb3d080e2dc22d5c5ab20b1192623a8b228c7f19445c742e3833e0b8a31ec58d314518ee31d8fb90d8a3eb231dc6c90d8e3f9a31cc417081e38520c2c185231518b620b840d19e1189e34c862703c607c47c446279d76079c7534625986215f472c46238e625ecca00461fa70a5cfc307461d8fea3312309d24525c61232307d41d095e43a4926460181025d0a2fec64f2462508c318941e8bf718b4974451da6c251a2276c64f2e8a50c21c3c38709da283c29140e585fa0394064851d2d8110eea1e989c85ff19c421d82fb05fe64cc9cf423f888e11a44bf823f080620ecbdd821c85e30344beb809d05e117c62ad8563034116f622b8eab025a4c1c758927a87ef192c4ea439d873a0dcc1b483f68b73253425345b7808a24321abc32500b50a061929700844704741ab8196836b119c1b08522819f033c0da42198086054a0dad97d064a2f72067c54f18fe4c1c93d8121036a2b3c4f1930702424a349e38673019e18342de868b15a5033e14082231cc203fc3a78557260e048493d81b5159e4a344b593df210a033cada95d72256484426e84df1e05033e111828102c6033c1ae83571991033e983812124f606d456793c704324f7c46b8c7f2c6e5f3c10080cf0b6e1182140c2811e1a03e438181528503155c2dc8c7f24f606d4352930702422b3c9e38219251a25ac23d93df0ce62b4c18585bd0d16286c52b804713160a022ded27b036a4c1c23d85bd1dea56d22ded0c528aa4eda2dcc67327ad155e2ab8e368b6f2204888455783be153e1b081628a8f1fd4738432d8cd24fb20c3cc7f0ce6194c80e81872e3a4f02118d83d1e2d06065fd94031a39058e9e3818102c6366a0c0c5fb278e2daa0b1c1810462058a185d50b065908c61a593c7046237046d287f10ff60c2c6e4434b8ce61e8a185d3c70ce636d4334864d24f6069c98384d50be212e418585b90b6a1e942ab95b50c6a65441a58f0c861711249e386731b6a1934983810f08f65aec45888b511fa203c5ed854f1b5e144430f8a2d0a8e1f0a118c6730c9a1a4a0b1c163278e36f20c0c163278e4b7c6de416383020c2c2fd93c716d653242fe81810b6e49ec0d385690bf64f1c300860f0fea301c33993c708f653242de88d7260e0484649927b039225acb5d86532d16220481984270462059c023803902c63b74a8582628c1f4f1c983812124f637244968c068c03111c6d28d8d0bee4b2a2dbc5fb278e51c418589d32496193c329823b1b921fc4603816d31a61cc46d7430ba78e37020e6c495061506060c093c71b69060633485fd0bf64f1c93d81a728e206043a9810d2b6a1fc43d281cd0476442c45888fd1b922f6c6d741cda8e249ec0d3867308f65aec98386690ab216942b493c70c9e3c3430781cd0bca264cc7f85b70a224134458861d10023024b6d8b6c830317f4a38927b034e4c1c087867308f65aec33485a50ad217ec9e381810c02184c32797e71e1a07343f8899331fe14448268dc90c3b301c3218559103621dc5b583a31b19184e08786690476184c9f68dae8c27069c3348569113a227c40088fd101a5b6c88587a52b6a4accca8861317fa2f6c60446138ce6194c9ac92e08c0351c4983810f0bf64f1c307860083030604a5d97ca8c03369c3008d9e8c1f18547864601a7da45cc5ed45bd8ca21fec2de94108bfb4f1c6cd45fb98fe4f7c9e38673251a4c1c93d8555024206d410c8acf0bf617f43d189470c221434a628d950ca60d3402386bd010117f69e385fd1b4917ee9e382231b924f1c2fd85fd0ce636949fb8daf1b6a190c2ac86690a2653546cd45fb8bfa49ec0da930702422b3c111928d18fe4f1c3398dc31b464fdc3d18611298a36ac6dc8d97092617ea2fed28d278e17f46e084b91b6917f693d928d0aaa3faa2fdc7310c822f6c4818897282636d22fcc5eb0bf104ce0a381328bf3104c0b799408beb1fd4510416982d235b22f9ccc50e6232c22f6cbeb0e6630fa1cdcc6f18d21ccc65941ef9faa3afc0f78f5e86f70dec0b5839a8a7f14fc1fc45478e5615ea0c4c37f019a062422b93cf28ea3b449939807038a54b41fe82130c1263da182cb11060a008229fc0d5082605dc0f0853f0a8e100c09e80d9064a5c042f685ef86da065a2f6c32500b60dfc9fc845504da51643bf9327325a05ca2f4c3250ff90e761ce836d0765179e13a891a8b77115421f8fc7242e03c42dd45e186b204722ead8270e250e0e39883828b871cc43fa8469321116ee21a96ac8b430814574459981f2150c9c298ca8b27140401e84b280030f3c3b794330f52000447988551fe5162627185fb10f5161633886970d1d160680485a91fdd15f633581ab2245))))) (q (q (q (ReplayFast.packedGroup 6 0x20e2117ce3708d23994c4f8d570f7a087c3988373045e642468183610196100c6d28b43012a438a18cce3703be19bc18c835b8fe248c218cc1df0c9e51a45cd8289030239a40ef94030b3230dc395874702da0fe2144c289054b155c655428983be4b7c736866b03be0a2461b8671088e4f5ca388b9b1ce228fc091428983be4f44ab78deb17364b7c48f8e6c84e30ddc57c42278c4e08ea112c40f1b95048e70e8557044a048a0c0c36d1aad048e0c08abd01020db41b083731a3a048c66542259c3a06040ea822501021074881822706c22fea113c7f51c3a28241b0837319b1089670e81810f7a0ddc565837315560a44bd08ed3012a1d6420f97a3159a123c39f809104e247f419341d5a806034a0c0ccab0fea11a40ea82251736089c1b0836d0d5606046ab94032206303a113c87121ae627473642259da208943fa891f06ee2af4565910315ad08961bb8a7a83ab2e6c234836d0fea0fdc0ea883b10e662742fa83731aaa379c2018a091a01075623487f507ee0db422481d521b235546f3910306c2368a0eac64b0892200411284170806059c3fa846907ee0db46ab8db319ca1a0c6f540c9a66a0322094c4b131ea12ba050c22707ca01bc33a812903aa0c64cad80a083ab19d403788d713fe05840ea422f9c6e39c461b85472c91028614483e500de11e4094835b24a6459c0ea80172c6a02840a8822f039e040ca08922b305e193c11d874f157e1cf2117c01708ae12acc46822e814311e4144812907ca01bc1ad81d52c6a058400b916722d2494c113867506320aa416b82ad234a4cd419d91a71f8e3f642eb83af08d614341528153021650c4bd8929908a202821adc3e5044e469498393352b6a175c235850d0cea1d940de42a588f210fc880845908ae062ca18874f0476042439e982f157d0a2609483e5084d04a61138675234a0f940378289034e100c10282a506320aa4210835b0bae45bc8d3933502a2034c0e792df28224fdc094436b95c22bb45798a8b281e2b52094c1512d8604a20e7c151039d0d6e235850d06b61fc434a81de86b74a3433a835b28d24b7ca0886650ca6256c2ec87a51c6e30e4234848112fe21c4336886107b238621adc4c9086225dc1ad42a58cea0a24152916b229a27fc210972b0df655f4235866508620d6c3f889770991089e8a791a5089614341b5806f07ca465426582ad05ae077c33894110a2207643e684210d2a4f5ca18868f0fe21e742578653014238dcc8c8081044d14462ab81bc89970f94037970322da51448d3867103bd12f623c943e88970f9410282dd323e532c0ec997d2e910dae8d283e509aa11ac16e8f148463192c31142298ca6444411996ab00c2487a0e6ce091bfe154cba181f704524f4c234836b16fa0ddcc23844b1be21cc45ed89051022073460c808106da642461096c50c0e34d420180cb0ae615d47f081330461073632993b51a6a194c6f88dff245618446f58fb70399112e2a9836b16fa5d0c11493d306ee611c7048dff0c86193ca34808101ee41349da922b147a5f0c69a86110ab219ac2fe873328361a24288922486d75d0c2a981e108960db469a94031c8508a62a982290896194cba1836b1a6a4ed4721436b8aa65d0c1b5854f308d112e5be8c19033e112a114c5530ce637fc70484bd08ee4f1cca58add1bf228f406986690ab230641148df127ee37ac12384b91fd508a6229864301ae144c7e19381108220dc11444bd9afe0d84ba1444b9bfe5d0cb6d8837120e2004439882d21ae05b42238e090aa607dc1b9836128024414c69968506ae35fc6f88d350e56374c7699785089628f4c4e8c8902c6390a225d15b11aa62146fc93d32caa2b7221ec06d107e4f52194c647169a4ee45ed40e586520bec23c862108aa10f4b1a988501ca16ecb6b81508887062c41484572d1649ec23d839732fa3cacae68fd9045e4c643928e22872f49ec034930687230e5c208844707210e5e221844b072d031e063843e894f11e447c444d8d4a2d0a0c4c41d031111161748714885b022c2d0440b81324e721fcd8d31ce10f5e80c875f215d0f4e17a942b05d50d5e1ab8d148747026410c4383a45e3152099c61129c60294099815086fb643c7d5437b8ca20c921abcd0d0f0a33a2196c32d19aa341a196c7330e623332185c47120d9098637392c684ab102c1e98c0c844f2bdc61a8e632ea639aa000c6eb000106f686e8af882ef413c82984db1dc10386ce08af0819f15c42c4407db2fa088c067832508f6038403e927b0a56116c07a817703925a2c9d98f432ad501f6067832500fa095411d407d86ae65f406781bd00f9038603e80cf32fa0d5cb13823b01c206f42cb927b10da116c07a81c723e506f611383a306c20e0a0bbc5b710d901f603e80e1864a55ac0678325263665f4945407d819e111407080cb01ea0e5c1ab86470502188c03e40e1b2fa0f5ccbe837901c211b40bb875500f903864b9928d01c105de1ab8411089a0c9c13080cf088a191c398832502ee12f420481bd0f0a129cbfa839706f621744809701280105de1ab80cf088a0a04bc788fb22964c1ca64807d021e0cb425040cf864a55ac07c82810cf211ec0bb997d0ac24c1c092812106ae033c23683252b961c8c392871d0b765e1420880211926443c25086550b7105de0bb90cf32fa089e1b0837c82ef) (q (ReplayFast.packedGroup 6 0x329464b8cc50be61194c8441758f3a4f4c7b08bcd197205d464441fb8a7207ec04582110416199426a864f0d1e19c404545398a7207ec38a45398a7207ec10892710a3914e60fd808b040a0844216451d8a3a3fbc804846b1fc514be7ef84dd1ff514962708ab08a3b147426bc4d709ba3f7228ecfed093a3f82288c62b26c24eecca944eb88a23cb20fdc0a506ca022c10894110ce207ec2758a8706e62a2a275d43115e213ac1b98aac89d711a420184eb06e62aca275c7310fea64220fdc08b042219c4a18836500ea07ec1bb8e41028a0dd467a41fb86ee0dd45e9414581ae044c0a288211046435c40081fb2b7d139e1b98af089ab00f426a84ae89cb422483b846b213113563269916885b19bc33289b506050d9604580d30416194c119843522220844071866508590d761b28aa906ba2b221b2c37506c6335a151c5811f15022e045819b81b2025e0cd837101a9022e0cd8325012e1ff48df808a812f022c20e80d5010228c41b2408b884a04f406c839d064a022c04b80a5033608141058455054613542c49301307617548ea44d583360e7422a80d5074202242f042a381ca0a8a1b2c365032d020e26a808289c71354275449989aa126224bc4d5092d130626a84c0810f135404344bf89aa12fa091c4e502451386383812289bf139c09144dd89c6048a03dc07b024501de03b812289b7138409144d989be048a26bc4dd024512e626d8122893b1364091446b89ae048a18ec60306391166288905c856345fc235400185620002181c6070a390bc622c861e84b310841784195832a0c0a12ac42104b1002e33a800a835f09545ab4189835e062220ac6471699061e0f0841482f705ec0c3431b86365f5a130c0f114ad016602c826084ef1bd413b424d80220932243c6cf0b25058e0b1807c890b0decc49441781e22ad219ec471067903b623c80ec8827105c1fbc413081a33821eacb3d0cae2cfa1d9c48506be14bc1fb848686b31574292835907650e2e1ea850f03390d062fb8122863b156cbf2925f03720e2a12bc25732a90b5e327854483bb1c9c31a407980f2048a0bfca830e31056e0ad81dd0e02286416b815101b1056e024913902fe0d0c0ad90b285af1b7402480730e02454411bc6970cc1056e38092c102b64e3429c853302fe0cec1a0834303ba012436e87010aca172c8d3862f097208dc143831d21ed08de1c083b728c905fe0ad938d03ba53cc16b804922de1c0436e914d093a05fc2ca8533258a172c2e68677266218d411b82868b9b056c2ca813520ae53cc4c8916e8b2b1b74a79916f03ba056c9c6849d02fe13c438092c1229a1c042ca8a7d284615142ee85190f61165603980bd2a8a04e20bfc64f0a7605fa24ed14d0e0212740e592c0893b01240ad938d03ba45bca79870100e6008405e849d25a24b042b2c5cd0ba60f6a24ec64f02ff264406c415b83ba01243808a190aca16542c3815b0c5a00320adc5950b0e1594024916f093a077427894f305ae1b743808a192272190c1a1834106760edc14384b902fe056c11d44b980e60084c4280c501b218e431a415b82b6528425c92128c871c0403980490aca16542c3915103ba53cc16b8a19229a18b40108139070a58c2316c0bd018a18d431c815301b11656a7982d70e0228648b784f1093a17f22b2d16f093a13c4a7982d70e0228642ca85fc83bb1c0450c982f03ba04ec024870100e61b7431680bd0042190c32895e70aca4a6440291508acb158c2b281072c01194602481dd0c5a190c29d8073017a04044c492268c8704ec11d8171240118e638080730cde4542316c70114325b0a0eed16f09e253cc16b8701143218e40ee86430c5a3ce2321c1dd22de13c4a7982d70e02286433d462d9d6248f20eec63922de13c43808a1909725b0c3168eb103b918b631686398e022864c17462da2de13c4a7982d70e02286491e92791d623a9a311cfb1058a3b820bbc123082a10ac05981768c43026404680208c2f018cb4c911f03ad17f610e923d047517d60348a22829326cc28f80c5029116e6c8981228b6f46c480045a18012004405845998d4a62140a745898d4a65da2bcc0c5029d15ce22390d88aaf05b472945538cfe04ba2a7c1eb058a4d2c7ce44b9897207d60fa8fa08a8f141c298ca17024514ae38086f50549143e00b8011027104be097850f0245144e0918715025d14463b090608a1b1dac82e45098a061112265cfff09931d9c7fe44b99de607b475644ab864a062a1bdc37b0ca2062a24ac2e70e290a0609e828101b1123e36a91de88d7453c960834488a312e4091425583c20952225c593096a03dc0a944318f3a1ad41ab8f6e881f595c21443f98ce6595c90143ed91520c9a1ecc3d90c7232345ca43d98c5a2d12070c0e115090d6e286846b02450c661ed91d8854b1424a4f81228513286c0914271892a048a117c3ed2d3d087e2bf83a883bf035cbbc411986da21c443990d70cda11a408c95a283a728942118eb2837b106c504418183a663aa091ce3704e2155c71b8181037a048c61b41bd83be500c0de4123837a38dc10f8e710a8e048a10fccab043e39940ef836d1aae285423c8da5141e399a10fc1df1c6e51c40de81811ce2077c3389403186e0d6c091c21f02460a9210fc1811c6d048e10f81df1c6e08bc18c82891cda048c2cc95990e56) (ReplayFast.packedGroup 6 0xf22240c4551dae0bf40a9814f00c2039409c4477994206a4708446d8c2264c4283444b8a0e0d6c367844a88cf396432993b514c911361b0816288631fd474c442f88565f121e3c3c7085510466bb80df1d1910267ba839921110fee25c90868767194c630439da8e22702159c2b319f90e468448efb097241da1c3d2e327ba1fba1bcc4c509a60854443929c86cf19bc8a1905132a50d7e75f8fe509723fc214bc7f51d19031e063863484ab3ec4b8c80351dcd093620d83c4832f065c339943108e6165c9ef824b0c2a071c2bd4223ab9a3cac08541c189b63ae20cbc67308e6487412581c714bd06465f887350bd903fe07f8e60825313c49c1812909a1027604e8eb88313425484298b31f49060684e907b02463bfa0b9c557186104769c889e702a5000e0018607038a1074288821a81bb14bc7fe40038006196432981890c3218a431587b730c206042ee400381aa064406e819101aa15b40c88003027a0364b13811d02e6107c0cb81c1049a0e1c14082970899065e001813d01b20c9406a98950101064606a813d01b20c940c88002823b062c06a8003064a04740c8d895010203942f7411d80060c9406a822301f2625404082550ad903760cb811c8007062c29f80dd0722000c0b9813b064a65f4c4a828103221ff41b38fdb08560a447e4825301aa53ec1af811907f50d7ea7d887310020d7c86c8f35085d0376140853f0006062c07280dc86bf0d7c86c849081bb12ac3fe8fdb08360e72001c53f000601f406e4003850210c40b984090f7a62541bc848300060eca1bcc64b06f20d8408e437988da0de420898c10941102606a828108620e44001848110e2435c204832501b91026c4a840906bd10c60b984ab03160a04c4a807d0862119c1fd835f0ae61242218c281044606f42b0419786a6065a204c52307f65fb424844078a3625921f8c6af2746590a1f6c55510160a9a00cc01916f90f267f58fdf093a3ff21dbceff097242321b8c6a302a1012e17d84552bb6012a0bfca8302fe2d82198c2fb08e2440c78d42dd88664a8216cc3ed0a8509be0cf8430844b0f541128ced0812338a112c4070449098e38a851c84b3392c0898ca481230244308813c819b0334768412ba0f2422c25c8efc82070b7c172931e813b3ff426f8fde8123025c048810308420274095999904da552c4b383d2813b04f4303809d04b2025c081842102e21834048813b04c61fecc1796c306625c1c05e9223049a608c035802084c74e7c15a848d0872666437790eb27f10966aeb912a8207040c0f2412b883e0a44a7682630de21bbca424103828604f43068097013a560c23c90eb142a096204ec13d0c0e0244b618eb91ffa122c26d81071fd5025e1ba837719f9024604880970be604ac22a813b08f2565a04bc0970c1a024404e879d20060d5c1b89742813b02440958097012230542f94097812e024609e826f028604ec04891cd02e2181c306809d0422081c106977508f251c4081834505b20b743ce83b70c660304c14802082070c0417d8102876f11e4338879d1d9a0ad434586350ee6159cb1a92d485bb0f1412c426f8c0e18340488211041a034409d951b026222cc8fe91e7060219c4a38826f222a0b7431a85670d421aa4972870f09950b76a38868b0c9e277c3a787590e72132a137c79d04b30a5480142418842022a0d8c607226d06661db81a281a303440a1c37706c6366a095c13b06ee0d72068c13d08ee52e412082fb056203440d8826f013a0ab4beb812b0ce6092c46193df05ba18449fb99cb04b2560c50a83c9028606643ce82951fea3c6402a8eb100863d8431d8fe7010a403a0ccc6110c9a1adc251859b0332167a1e4c13b1da23adc75d85a7200a5c94910851f1d821ddc326829485bb11dca5c824105f60ac406881b104de027433993df0792575c89583d305de595c16e43c9848211dc50a94b905f60ac406881b104de0274339824b2fae4f7cada9335326a5f3c177965704021c5c26a859f09ca0a561bb9742848303440d8809d0ce605c409d824127ee17da120c295118611dca5c82a701a219cc12083c8852b11dca5c80d12fae4f7c14a834306760434ada91870f76599c3bc843f0ff611821e4c09d05de0fc4be792272cae1472120c4770ce6092ca5c80d12fae4f7ca85870f0d42575c36682b52b6a599c3fd833f079106c606880092fae04ac23b94b9118619cc15381b10c22298c12096af094a141a120d3df08ee52e40d886112fae04ac068800914c6230c153850b0086011c10e8425003607920d8c5f30e2a230c23b94b927be0a9cbeb84bb025619cc12580d102e20bec50a81b100365b3c02182a483631c5409d8ed1084a180c2f2860d21be175400f82410ab20d5c6748ee303622f4a301c51d008e51fa2fbc109305d17ce1ba894084833acc03a82411f9a010c25c8fca87930f243e445e186ea33f22eac37706ea33da2e9c855117917368ee84c08b9702a404545ab800a12ca2cad271261e05422c9cb730b2641542d890668b2716a42d5401980322c8216ec2dd05be0d6a2c4d341260654a48a345818ff6553a2b2c563001515762288fea8a8b1be4c4c45399f7a4efc91c44d58d9e474a1b2c3411ca507ee303808082eb6464abb408b83f60d9404582050422082c20186950fe2504493d8671286264440ba841d179a))) (q (ReplayFast.packedGroup 6 0x13e1928ef8802701443688fb100261b3c36586cd0e1a1a74156804f20be41cc854903f006a4de442190e500ee133c9278ef71e8a4a4cca1805880ef004c365804f20be1b3485486d11f620ab43679073006a4de442190e5207e421402f93a724d601da02cc0591df241849498123215e491484b405b8ebe421a027c2ad0d761b3436586cf00261b447d8830f009e210c47690e50d3a1c3417584cf00a2016c68c875f210e4e9c820405ba5561f6c1978fbf274e422c8299089079e1bac3d3404f809e0994c6b904e80a31b447d880130d9e1b2c366870d0d3a0ab402d82eb099e0144855907b208a423402788430ebe439415390b080a31a7438680130da2016c17584cf1f621b3c36586cd055a014442190e50ed240fc84293a70ec601de19792ab214d016e36786cb0e1a0b848b7835f0ed20edc83d4051855a013c3b49072809f00d4a9a827d26f20c3c854404d840e152c540403386ee3852017ce330fea385200ace530fea3a4a009c2df05d21b4436786cb0e1a0ab47d8825500260d7cc7d884321ca06d4156870d0d9e0ba416f86d11f6200bc00a80130d9a0e4412a86cb06be63ec42190e5009a212c44184b91eea15d40198077027a016a026cee7206e41a44f793a704ce41d2009c02f002a1b447d882df05d21b3c36586cd0e1a1aec1569255002641cc773903720ee3dc47ce830f02ae4d549cc81e3267a41e404885690b8a1852009c02f096e00542f286d11f621b2c366870d0d3a0ab4026804f215206240098f78809f0b7c0179255009a014400a86d105d21b3c12a8fb10d9a1c3435d82ad31f60c3c42588191106013c03f81e100b6126c2b486150b8a03042ba830881833da47a793551ef5016e02d813701b1014602980511f25013e34e86bb012201e40a0823b0a42126c9278f250aea3d22026c02f002a1b441748fb10d961b3477b8efb1d460c3c1cc857504d6016c09b818a805f1b4417486cf04aa3ec416f86cb0d9a1c3435d82ad0a6200bc14a804d1dee3bccc7d856f1096220c24d805b026e03643af8ef924ca5b0a026c02f0a62048c81e909531f6210c87289ef212e49947a092fd0dd61da484d87db030100be298906f20e63b9c81b98fb061e210c42590e5103227bc83a92651e7a4bf402786eb068241e495f854e802b083c0178015009901de3688fb1055a0ba436782550e1a1b2c1af98fb1096220c35d8137093501363688fb1055a0ba436782550e1a1b2c1af98fb1086439411d82df05d21b3c38682ad036a1c3436582e90d9e0b7c1568077074a27bc19292ab065e0a34375832702550056017820f0da20ba436782551f620b7c365870d0d760ab42a1803f002a186430a83f9260617247588159241e0304095815100424adc1c6804d04d228d4421832f21ca06d4bb983a4802b148435d8569002a0e941fd885113de0c94955832f274e4214834913d31f50fee8a29189093663ec83940158d763b9c00a81b487f30b7c01782e90d961b3c1d4926f041e1b4412a8fb10e1a0ab430a85e307f23bdc89481b487f33f7c24184b90ebe1da484387db21190e9681b84b920710c9e4f7832525561f6c19793a7210a1da4846432587f641d20dacee71dda3b540da82a7a74e099e19792aa805f1b2c386832524aa083c36882e90d9e09547d882df0d961c3434e82ad054e14842a1924f31724604922801104ce4d241939741256e03dc0174267841e1a7435d86190ad2099c1b7833701b1099e133884b1106126c77390371f3a4d5483c4327802200fc10785e502ce4d24ba092b7034203dc973841b1ffe5b0c1878ac115222aec55c866d07490a9e386869f0d3a0a9a192c20f0b1618647ff868b0ed2401a009c57503c6004a08fc143023e2bc2184c1e31f4d0a5677d8123213104de02d852105be0ba436886cb0e1a0ab47d8813706125d74a9a884321ca18fc14a8325036a4aac23c927f012a115422d82dd084e649c1fc91fc864b1a7c34e98b9230219bc007851f0b821a3a153d8b9230263e42e042958e1a0ba402d81370c7e194c326870d0a42016c36686cf05d21a74bae992723020e4415686d11f620c24a9a884321ca0b7c36581b5255649fc22a8271852a611a0dac1b51dda3b549a78ef8836b12e41fd89ef207104de36885211f6209c436786cb0d9a1a7409b82a70a5214841388abf036a0c9c084830f0a422afc6b4816912323b440668451047609e603c8eec836b493c8c09733208d04de77b84833172493c8c089191e8a5ccc0a0830d1585016e0da805b0d961c34138869d09221cc4338842108361b3436584850da21b3c69d95672eba4f5407a80e525561fbcaeb8919272a32e47418dbf071604da0dac05b0d9a1b2c24286d10ffa0a0429090ab0e6215340da95672b89016e38686cb05d2102413c832500b6120a204c6d11f621204386827105d21b3c36586cd0cde24642508483072214a43988735064e128c204803f03fa35b407a819f0346181c10096dc894707f4700440988120e6425c8ea289431c3413cc2e90d3a09e2248c2e9066e120e84284b91ded120638698b90e1a0ba417e43279d3a12e478e42fd9d7212e47f5405b8e62016a153c7fb262109e6927815083a3039422a8153029e3b5c03082fd03a209e409c41d188aa3b5c17e8153029e018423a8671064e12047ca81d1054e00f404c809b2e36) (q (ReplayFast.packedGroup 6 0xd1690180d886831e8c06c433fa28e036219bc66f01b10cc634480d8865f17fc06c43278c1a0362192c60b01b10c8e30380d88613181406c42fd8c9a036217cc61101b10bb63fd80d885d719cc06c42d38d2a0362167c69301b10ac634780d8854f1a3406c428f8d1603620e8c65301b106ce32780d882933fec06c81492862029406c93d7023a05de7f5846b1fbd052695880d9286202949eb811d01b9046610b82150146022a076c1fd263500ae38f8148803305dc00c802b09c22d645ca8b4501da113459a40ed83fa2edc11d89c101f25eb449c8b95175203b409d836102322dac51080e5036500ae0158ffc8367100c0d9903281db2c8406c817728062d6200cc0d904760c4c5d780d90476280400c828f200d006606c823b0c1603b43f89471176e66cca0180f903a20062076c0d9047600ac245831304ca48c43ed9005052a3fac2d88f8703b265f40b180ed132229b214ac6670527041c0a8428f873a0362146d98521490a061ec84290a1a4192132c67101b1073625e80d882ef0db45ca40f381b21bec3278a6b09d20972015c0d9047600ac500408781b219c40e6402b81b200ac07981770b6e1a2409f91a680570364079823b0a4204ec281860b09fa03d407c8b31200216dc75c8fdf073e49a4043802b2006205c8a286c5092d05fe9bd887f00ed03ce11d86ef012203d437780910a06054406c823b01f203dc07981770eae11e43389885067e0d0c91894710fb605fc5988a3682ef0a0413286ef047623240bb428181b219c4a18823a84cb099404886f51a322daa132c23b01da03d2119c0d90cde054c0798151054a08dc29e85350d3a1a7c859951300fd073623c80fc83772454a0e418386ae418a0bfc6e52f320e2423083b9075e0baa0bbc0d90c9e1bbc94486870eb503d606c81530a06140427640ed847603e40bf408987060732039c1871655003606c865308b608cc06c807308b60bec0068471109a3162006c08900e6003415486a9037501ce86780d92806034c132963f0112003414e80f5084601bc039801101da116c11d818313fa182c0bb41839da20a042c940ed81b2116c329823301b20034a0180d301da0014039806f2c7e17c42ff995281db036462c80d901120034a0180d308b600240088563030605640768331055103b606c866f0dfe1c042f1408981b2116c329823301b203b422d808908f219c4ad3800d05260a4417d884d28a6574c1aa91a681db036422d80890ce2003414880ed2bf6514c8d34289a8160362140d453011109f614780d8801b0364a0180d3001a65aa135cf9d1f3e12747d140f581ea0f52133c0672615099606c845b2815003600680d908b6569a006c0d908b6194c0068232846b142c14441b5806a4dc207dd16501b100360da80d9001a03ec8b2400da19e0032074d63d01b1003606c940301a610ac06c845b0ca608d407482fb08e2500c0698347068a0034ca883fd06621f6c3f285830d2104f68a782a481b304f406c85e90502401a12ad31b262908ae0a980f92bd1089616197612d490866b7096c483eb640c17741ef8de60cda0eec1d307910756c3581d3807a08620e7cec3064506d68678094833701d40fa867a832b031405e914683271b549fe418b85f24c1a0c0c5590bd620c20bdc16315a1050630485b2800746fc00186070bd2062a001d429038a000cb4b841f0115000e0e2916f0006218c181821502f604bc379814082f7011c4fc860f0ff9000e3dc91810006050692781ce80070714506946925be085400197f0827f1c54009912a80fb03f438a801308f244ac03e87e6826f5f5400982ec81fb57e4009871481d7054c0778151042a4074036844a818f01b4152407d8dde4ea2031c0c703b9015e02b807d00c5038e33c863480c7066c02bc057019a034c02b80cd219e197403188c51d5608cc0758a5b06a1018e02b80cd00c619cc32e8433086e487c22f84572d76092c07180fd134a2874bda81c902ba14d421182b1054a0f6438a975f2c7a09c47eb40e388ae015c97884330ce6092c0ac814108be487c21b80cd00c6433c32e81372992108c06ac3d91f9d033607b95512cda25e4826815308661d4401c8a5480af035406681d50ce6194c09f817b222208cc07780e31292015a066c0cd01ab060406a818b0326110a0c0c5bd01ab025c06a40f58826089206ac1950302035406c8ab101960b1416780f501f610ba07ac2cf058a287421182d32ec63eaa06ac18100ea065407a80ef246e03543298a1d084606d40778a1d32fa14e407186530ce603d411d843308be08ac649899313660cb40f741b5921a08ca06ad97d01a906060ca823b036a03d4cbe818101ab0d6406a418181ea48dc077997d0ca628740c084231d6614e41fb8224836b08ec06c8063036a116c8ff81d3301608920dac0d900c60d444ee874f157e3afa0cac097032a45940c4913304761d3c55f842b030e3f520cac19b031301f488886530ce64f040908eab086626bc52a41819d86487c9738527046505068cd8587032904de2a185410a322574b088a950549018e09b806313d25ad488841378ce64b9c125806108665ada066c07d251a0332095c37306b9048e108935081831bbc048c71500261c3a03fc53b188d01de01482c5010501665468a9f15fa2bc42e18b0a80271b3c386801322de0b84028c2fd1fbd) (ReplayFast.packedGroup 6 0x16e06e815302ee08841ad80c111e23fec02d84d91df21d7c77b405b80b642120bbc2fd03664e4206ec17701b907be428918926cd05de0f7817684430ac419b8594843b099415342178c3a3292107c2d3064e0c941ce827c8253444c094404f809e1d7c1af420b8abe18520ffc4e92e3a0a820e3d3ad2a7e00e40ccc473038e1d2a0cac595079106364d9857929390526c5c809c82830bf41c841378c664ebc13d41178232089a067c1d323b1032619b96f50b9e06fa045c003011602a41ac89e703660e92049c25f1ca5022e00183230152037419184ab026d000e19b8323029216940f0808b032a024c255820f0e0a08840678003015e518c26e83670076032408b82171eee3ec42eb820a819f022c7e783230e0a141419b82b106f6128c02c84e505a613541ac814900ea16940f08ffb019e3d6c0ff83031f0e06347df954502825b643ce8199043908860ca8fde843b0c8c0458217078213bc992420f841e3ff427d8fea841f0c8c0ca826325620372049c1950646019c049826284170e4c06782cb239e21244348fc1043a40120ccc3bb0f9506561ac803d032a1b7411b4195866e0c8c0a481451f5e065419b8323029205140458fcc832b121c19b8323029205147f78199090e0cdc1918149028a00f404585a503c21afc165820b2c7654b410b84e3095622ec82888e1032a1b8c384420b866e0c8c0a4814503fe12acca74199866e0c8c0a481452101065681d8f672042473c45c84e2806300c48cc418d879a174c2714145807a019c27a80ae828332e473a8b03189205147404117a0ba137482d40c989ae0652061c18d041613ec26286f326ae0d6402c84d506460b4c0618ec704ee1b442eb871108421af4139826d28fa4a542f38edf060a1f8c0cc40c3866e0c8ca2f820b0896128c0c684c50de64d5c02c84d501864534154847908420504099811728fa175c869810906020324b8b40c38416063427d89a90416063427d84f30de6543c1d2837b066e0c8c22582d300b2078438891a3041e0cb44b380c327a9083e75f8fe51f8a402c80b80530ba1082e0c681f98de602420c6c35900b20c8c19b84ab074a17641bd81b32dbe0634243938d0402074c0219831305e082a0c6c323031a07e4b9380130482141c28941f9866e0c8c25585d905a64d5c02c81f9026e298c283418d86460cdc0c684ab0bb607fc2a382018d9e08da0e1ce731d1a5d4c62241bf8366446a0d8c7f5161504de19b8091027e5f32082c55b0a19016619183a505a60dec0d9805904424c6c048810501860802082c32305a60e941bd81b3044206fc1ac8059041e4c6c04885070d96154c0e191710e9e0b2431b84ab0946135410d81b1034e134c11f81b906460cdc7588417007e08b418f8105026e623ca67914c847f0b4c0a9982f15fa1fc454f8a8d160219b412181cd047e366a110c3a506b20164107816706460b4c395812f03fe0c0c943832305a61fc41d281b306f60d6426a82612db2312473a82211d25098619b8323025e052416987f1074a0dec26a8a8d31a62c2a10ec3cf0831016602c832305a60d641d281b322e1016602c8323074a06cc1ac8193066e052439584d505a61fc40d9837b06b205d46248e751d26088458141bfa6364c54054809080b30c8c10a821d037e09841ac83a5231e074c0d997df06f613541ac90570806411c02c4261864608742018215014207140df81b909560cdcbd582d30fe20e940d9837b0c6e0d6426a812f0d960b24933874f26361c443a4870f12a6108417286af0bae129cb8b843308c64ecc06586a5026a5b0c09a836b02ea62941998c0084030e941bd83370646112c100874e841f011c8c742018646172c1008303303a1f6c1d2837b06b20cdc22584d50806618493d87ad0fbe109416f8261007e083a16fc42506f6100c0d1918f025e1b2c37282df094e0fc4287832102a2083ec17805884170c34562417da9c602f40a840c384020cdc10784ab0bb6131441f817d031a0c0c10587df253a0de451180c302a228d20bbc1771ff512761328148832b41bc840849d212503660ca80d88317062c06c4129825203620cbc19701b10d9e1b380d888cf119c06c40cd819a03621d9c3b301b111b623680d883f707ec06c45118b120362286d30901b106c60d880d88a17160406c44f194020362276c63901b10c4e18980d889d3185c06c42d785ae0362216c42d01b1139698180d889bf324406c44d5941a0362114c22901b104ce09980d886070c0c06c4185830a0362268c61301b1133e4a580d8897b13b406c4237846e036225dc9d301b10bfe17f80d8897345e406c44ab8cca0362252c58501b1128e2fd80d886970d2c06c44a1a7de036224dc5bd01b104b609680d886370c6c06c429b8536036215cc2b901b1125e78680d8856b0ad406c423984720362248cfb701b112368dc80d889074fdc06c4481a7960362235c48d01b111869f580d888b7569c06c444ba8620362221d24b01b110be9cf80d8884f647406c441398fe0362204d45d01b10e3e1c780d887fb5f9c06c43fba46203621fcd7d701b10fdeca680d887ab246406c43b9a47e03621dbd51d01b10ebea3b80d8874b51a406c439fa8e203621ced3c301b10e66a0880d8872348ac06c4389a80603621c1d11101b10d7697080d886b34b7c06c43558d2e03621a8d21f01b1)))) (q (q (ReplayFast.packedGroup 6 0x22c10980a5073e0c9c3ce82712005022e17c808a8153034c000821b042a0e642018167014a02a454f8af1151a2c2c56e846906da02e2054c37719fa32946188e4b1cc2107c35893d92b7d029621080a4811701440a4928103810006000808b0152029406ec37306ea2bc2052ccfd06ee2ac2045c0a5096e022c93840a5806210b4052813f05dd02960008031085a095c768403185f20004191927100620f2409f80a386461ba4768403186460be400080dd042208341939259091e3e1c93884871da23ffc9c281e11f6200c480287db214100c62d88f591f9a3fbc0188ff48003127410880a501461c54000822081bb0c140ca8ed105a60c9c17c80dd04860c74186813f0dd10c7633382d2861b0b4c17c83c8832b0c1424e80a50146084438a800103290c16191808b094212dcc6f405180a207e404e430182920702179c29b0d9a09ec3cc42efa4e216e2160c1d32e390a6e350972c820b0c8c19b81050952032214cc87311fa2f6c585428da2060faa064c0c9063909ee17e8327072104ce099805a8453119c7684039845200e449798db2a91082e2b1820a84eb140c225426da6660542113c61500b505de0838614825b1424174849d23461214215407f844e64fa021c04305f20c9c180404380860c24197908f00fd010e06d81770086076494084fd0c2a051c2c6824c81b7415c19288f080ff0c24197807e808705dc0ec80433086051a021c1770086185406d86d9093e04b47588150825b07640968663030b042cc53919682ef010c1758151017a01a4758971d0766058494c810b0c7a4f5206dc54b064a12d40bb833106e2036c0b0929882ef09ec146407183c207640388325028e090420d82f311ee01bc14c83f5054a075c3c7818502ee0b02038c15303c218542a58071054a0a6c0cb80f9050501c60f081d906fe152c03884010766485400b8275021607f413683150b760f8cc25982722a109d607c8283229e106c179419780fe0c240838275008612d41aa8535032e076420d82f305220dc20cbc2eb032e0544122899284eb1a7413a959305de106c03781d932fa45aa03fc6150b8e0a9403f939084bf074407b844304bd0b7e16f8f2685c30ee42178429311d0b7ea9e92a88493538c17c849d02fa104c124820183a65312018c3d10061011e1ad8507008e0802084c109007e05f4085425f877a4b020a4c2f90646097c0a441c19fd607047fe427b8ed209ea0ccc4730332092a15fc56725310aa6b83815284f3114413c42a7866e0c24153406b80d604c2101c1d109220e0c021853509661a849ac41a5828e185206ac0d504ca11d40d285c7257e15143f741a581aa099418282e107fe051c0d285bf040664140df84ae8407010cc1782de834b035418282e107fe051c9c286150412080c1cf81a50f3a4c9c22a83ea834b0e7c1e2923906ae428c7fa84db1d8103560d28323129e03520d2c31f060a0b841ff8147270a0aa493a90e90db218543e68209305e0afcb8181a4857f0e7c8a495b48553051c30a82e107fe051c9c2820904060f1415484b30d3a0c3419042a9828e0b849c2820304120f1419982a907fe00143e683670a660c8415f970321650c861cf832086cf12b4aeb835f996a4c1a199c2e1028e06cc14784af095a1f34350869d12f50aa618f82e1028e0ccc1548f2b14210cce87487cd05d623a2154c39f0412051c170938504060f14154832186ae400a154c3ff028e4e1415f806f05521aa434e91ef096618d417587cc863f0b840a38300861b29cc15f430585c20ffc0a381530603010c25986a123de4e44132929880ff14d419b815100d201fa170d8fd07910b7e2928ffc828f051c193832505be0b84292807900f62d12170c3250e2a3ff216fc147064a0c9c0598eb883bb099431a4147864a0c040a382e10482053ccc182de828f0b841928301064e1c540a381dd12d9051e120814733060a92180c325065e1652170c32f064a165417042f582a2053c033923485c30c9438a83c9064a0c9c0e9896d05fa09042bf84b10d3e438431a42df8e2a0f22165d0e7195108ce67c81ab18b907ee0e984b280030c9c17c81d3283a43a49c2820d078a0002027c1d1059d00060838001009e42cc0a89265054a4e140fd823305de0bd430a8287883e519a0fdc107270a013c8598001050e054c0a8811d01ee4ccc0fd89a919f90a1e02790b3020e000430a823382a204749328232809f041c00080c101221bcc0ea804e84f71dac84f40019ffe041c0fe879d0992111409f80c10e2a125417083d7014618547d885a50ebe418485680012081041e17c8fff0052029c281842b00e615da014c02905f20b2a014ceb905f2006418483250052102c03b810705ca4a7a083c02902a2041c13d82a4820f0c2408390b280ef05440a9819f071203dca3d828707e60a6a014c2ad02a23ffc184813b1f622a5c014810700aa3faa014c02931f6211403b42cb885601cc7e7427b85365054913427384ca0b3a131c2f90031087e02192f730d6087c94c4261866207540a981d30afe4a6497b425f86460c9c1db84cd0d3a16aa121c4ff13cd04a6033803d02510906198820e847f030409f846a84430c8c0ca40dd84ca0fea02dc05b044249c406e85b8845b61fc72540dd81ba016c27892f8844f156cc43422180b6037419b83590896279a0bbc55f2531) (q (ReplayFast.packedGroup 6 0x7c0038088803f0ab40408007003e006c27f803701f202ba01bc407067d006e045801a803f06cc19b82b1055a549c00f82ad028e0c2400083c9270a00dc01e8084806f01948ea401f866e112a00dc05b0165001e00d8007007a0ab4040803b003e25b401b99151c5500de01e85a100b602144b6893f310a051c93a80f705ba5ba49c283c6803f001c27f84f08037001c01e82ad010202cc4f296e5093e250c1a440078152019c00082ad010200ec28283090366001c9378543006e3b0cb5a83f913ca0d24145801b06161f6c167401b88520f64768809716ba3e5a003c2ad010200ec00380a90156018476180d900d6007c00d83ea81570204156803b000e01ac05482dd069202c4214837f018602ac12786d31285030e156808100ce00ec00380b108520d2403581b30516197c3ed87e5059d02c60038349055a020401d82c30dae250a035c2ad08560892003c2ad010202a4003806b055a020401d80a900ca10acbee8e2a80d701942d197dd00d60f1446586d3325639e4989406b851a10a2003c2ad010202a403296b5067e18c44f280070b465f7401d806b067602c40618429053e0aaa061c3c52cca3ad2058c2ad010210ac039837c8153019c00082ad010200ec282830932fa02a41b983d90852076400c8f970f5611da054c2ad00ce23d4195809b08e20e14054825b26b602be1b983691aa102a6156808100761e1a033c2ad010200041e4803b8076140424380b3028e016a01dc03b00ce250c054834912a21bd4238831081533b0c19f863104ea1c52033c6cb24de150c0338715011e0faa033c03704ea021201dc03b05f6019c36590d30a5a632cab397c880cf00ec4a1899f25b60bec89683490866073a01dc03b0da2019c12e86ef0dea0d2476196e500c203d404240a384ca5aba040c00b01b9007e06c90da80071924214400180060004051801f09f2112c27691d4803f000400f8309229e3aba00fc0030002112c2768eae8007028c37982ad0e2213dc27986cb24de112a000c2ad0002028c054808102b6007a000c2ad014602a400180af0d3a130c263937d016254a419f86330a36030c0978001007602ac9d5832b2ec2125c1c081652d7a0f8c0ec40c38e0213e400f40b988a63982058d37d0366150c93784e507520104158851b050a0a0c009802107424c349b68164815f0ab405180670152000c0d9825d0dae150c937827f0562004c27c830922a24b0405780b1062e2dea058c6d70a860ab413f97e90762054405840af81460ab40548067015e0972058c289312d02be15686d700ce1d6c85940678366019a054c1b30de613cc368825d00cf14643439529067d000e05182ad015e000c05480f900ce0f0c27a84bc8153128c28840678006002c05780a3055a03e416c873f0e025a9425180a8800702bc05184b703660ab4058806709ea5f740018345229e099c044834901b204c2058c0af025e056cb5240af814613e4184914f2d4902a6288806709ea08e4bee40a3a2de07e415680a3003e019c01d8084814707e40a5408b80260692044c2ad025502060338080810b02c400580ae8103051427a803d001602c202cc2e90855014e1bf8c74808f1dac7fe40318cfa3902000c2050001002e009849d02a2016ca71803106b604bcaf5827b04be05f42558047072206cc9c698a300a6016404292a30016453c30080810565021600983910366014c24e8031025e09ec9c6805b29c60d6c82b8133084a53dc14390b280b3004c1c881b300a61274018812f04f64e3402d94e32bd605f40a8835b00da008409980a1036e663a029c01300b6538c24e815100620d6c09795eb04f6097c0be810b31464e3482b843c808f004c1cc40318026050400980310232127402d80eb29c6011c2788108808f011c009849d00b600c408c94e3007e054407c9931151d011e009805b29c600c408c803f093a03ac0be82d302a204cc946831300b20c0c02380c302161edc3ed806d0272040c21240318026127402d817d02a204cca718eb1014201a4018844f074a0c4c02c81c50372135406196f50c6e0dec352842503a6102c3ce82ad01125d0c07f8f07206242dc83f904b1efa014c364808481131e7400982d30fe204cc201805b29c6032c04593d309120222045c01305a61fc4099840300b6538c065808b0912064480b408b802632e41cd90b720fe15c47be4031802600c4045839905e5022e009849d02a2016ca71808b0146121482b846c8147004c099808b083a0ebc018805b29c612740a88eb1072206cc12482550f9a046c9ea8a8f0da25482045c031002612740a880690266016c0be8425036e00840e9846c8063004c02d94e3093a054427899312ca5004e04582f90e2a004c051820900620c9c054938507a502a617c803100a1029621a8439071d028e04582f903f21c54009813f00620c9c05181fb00a1022e17c83010063081c018407b820a063c19b80c8808b000404582ad008a0be427087151d7a01ec273404581160ab4000821b042a02941d8937f27265d340228425046a02a48a7801e8153034c1ea81a3002e1592052c08b014a000410d82ad09560c0cca787b7084a450c0618eae814b00040458ed1014a3abc8a78f8105460b347538eb70b523aea052c001011602948a789a8814b022c15687151da2000412b92a70d9e141a045c0010152) (ReplayFast.packedGroup 6 0xfc03a835b0a8e01447f5801b003a012401282fd0366594c0a940258036002c0124049807e01d41ad85471fd6014400e807c804b0d1422181d8803b028403a83cb07c60fa400e80812e320094172937f1e3e01dcba6401d87d20f8c05086cf055a26a4ba6804926fe00749a0808702c201dc80f85f50299021e26f9607000212d2040c13b004e40f48f4904280fb002c214402780aa006c09d802680ef4c34af4407180360c9482b80290612010c36e8070807f002c00c80231f0e01d40a881531d624a7a011c02300a207a47e7402790a64a0a011c07500460b147d8939d0036009c192830900460b147d8807500ce078c03b402780460b147d882ad034e01d4005835b26fe189c115823a8047069c03a800b007e008cb8c8025004e01f41ad82e526fe48a4785862701f208ea03ec07500360c2419280778036002c7ad83b100ed019e131801a807f00fc028c00b003100fe0f58ffb00ea054c0f18feb1eb6032c00d83250612015409d8083102e46248a2800b007e0144083819f03421cac82b9547045205547ef8fb10b5e16b4364817f04a2126432088030a2a4e02028c01b071a0ed41d88fb1195209a436486c7214613f483b40479a1a05bc0b68ce907662f7a01ec6d50949006e023803d0036023496991830915006e00d80510139016e1d083b102c90146023937302a1011e0338091008e03b40608f46808f011c03380910dea030401e82ad0036054c7df8d191fbe3fac78882e7274e07bc7d8404780b6019c06081b3007a006c023800b01ce0144310820b0c6a14dc7a3403d8e2a00f2033c01b079100f600d800b07920bd4932848a8037020402d80670036011c03e803d05fa15fc31a815132a242ca040c067019d00f602d807d0afe0cbc17e80670036011c01e81290962000c34f863531864c1a03ec11d00cf006c023805b03a606ec265404780b6002c19b8241044d006e0ea871500360e8c97b401b80b6090406080470afe06fc048801b043e019c858875f2155019e02d80c10e2a04fc130814f011a56d40438138808f1fc403e401b87b603b2003d00705a6019400d8007008e401a003c08d0132002c003812301821d8c830401b80ca002c00d8715237e0a02032c0650ed6401a032c2d30a063ff2030c2651289013e03080c6809b07f41644039802600e41978337002611ec07e854924f6126c15282030392466a016c03d2df1007e2ac8645030205b4a6e8e608023134400140078fe2083c2018007073e00643f8801504ca013c007801f005a004410b402d84ca089caad810d32fa0ae4959869f0e3a5c940cc82d30f3205dc04d82a8803f10c472c4011887606ac3358e610c4a114c231822f0f4a10ba007c1151861001e20187f1237e40cc0038011001e0ff425d811c80230dec05282a705e1001e3f882d30fe2001caad81fd001f1fc400c91bf066e013c017840d045a30c470a8b951ca6329415b8e60800f0c243f891bf0b8a172493d87f1003208fc135847f1c2a06a46524005a80a11ba001c01300061fc413e400380060f2404583a300261854120857f0632132a001d0070662004c30a82fd059e0f2476881c1009a00f4056800f00063e1c04582ad0b1e16342bf97b10dd2636c05680650fb63fac7df8f5b1e5e3c448008157005a02dc19c92568007004c30a82fd0afe12c4803869f06624eda000c0070022000400f835b0a8e1b3c04082ad04ca616c38880050d4e000a00fc2ad0e2a0044000800706b50046000800700220a9400f8081055a0014215842900ce0ab4146808880e70bac0cc4067855a0044003815302a214f407c9341055a3abc99990b2803f00440038001038100460088007003e26a201bc265307d007e04082ad0e2a001400f8429217e001c1f3852b07c24c54937826d0fdd007e00f82ad0e2a020400284290022001c4d483e72009007e156871501020014215842906fe1e9413284752a161fbcc7083ea8023007c7ff82ad0e2a09dc85f80072a52054c0088088803f1cac15690bf0e2a150caf4831501020ab432d800480230ab404080050852001c000842b0022150c156847106fe440415295e91351004604082ad000a10a4238800700020a9436580a2800b019c00f80070002001401b8011053e0a7405482ad00e500de0038001055a00dc37d829d00e600dc054c277058a3ec2039c2a5268e48e2008c4712d4a3ef42b583470da21bc44df4005800e0af400f8007000203a404082ad0152543413b94fd0022001405580730c4502ae1bf972730da115c0ce40a98152001c00082a50156054c04440ab8a7a42ca054c007000203a4156985b006e4aac132830911fe476c0798011057e0a92033c00700ce0af416a82772275019e0038ee0806f0ab4b5293971f79007e156808107b2001c06e801f000e00040748081055a616c01b931723b613f408398dd0d9a1b44955988f2e4e58347de974106865c1201bc00700020ab415292392d4a127c9a080f901e5007e15e845904ee188a003c1b301020ab400f803701665d2400392cf088613a4aa44037803e0bac00382ad010200040d98345006e0c2404d8067002e28ecae1927b0852021615681b3068a0c2404d806702be0bac0e384ff0a060b0c0358ec301f20d44b97830680d7053c2a1824504b5019e0ff8e4e806f168438a80d51c9e00f41e4401f89e2))) (q (ReplayFast.packedGroup 6 0x1b2c010833706120c4c2218359099e045c1bd834f07164a6c5cc4021803201d40a899310001006600b802700ea054c0a880bd003a001c00d800b00520d6c09795eb00da14f482b86d5046e008409c823b1486454c00c819b03ea108a014c07502a2001c0a980bd003a036c027813900360c24152829522a6073200cc4712bbd005e03a8153003a006c00b80190612036c09e401982a6006c1ad812f2bd6453c36a8236802f009c00e800b0dea006400b95330335009e03a815302a202f400e80070036002ca9d80230612036c0ec80270a56453c14893150549009e00e80750046009c0d981531366002c0a88069000e006c18481d702c20772013c1530046036c00d830902a202f4003953b1d62009c14a804d0549009e003800b03b211c42a58347225a10dc1448184804705440a980bd000e54ec758801b00460c4c22183590bfa0dec82b80a1025e0b245cc874e8047054400380690036002c2a5803d29890076011815302a200747fd8eb900a207ac0f88f871d623d6a011c01b00460002012c0a110de4d82011c4fb099500762658017803613dc00040099c5602848ea4007800e11340b1800901f22aba004c01b000e0024039927b0626002c1cb81db02be0e7ccbe88d7121a125c03380230696054c07a899109fe0f64214854300d61164042826f12c22a9a004c01b01364caa003c00906f6005c147800702a6007403980f10e9e002400b828f000e054c00e80730082054493d8eb10036002c08380252e0e09341f482e0804b005c00d801d00120d2c1bd828f000e054403981d30612609c96082a52dbe0ee200ec009002e0a3c003815102a649ec12281250242006c184800b004665f411181db02be007408382ff0b75007699692d6802f49ec00b800b32fa006c1a5930702420074053809b07b210a435c83ed069a141425a81932556484a00ed30708f6006c004837b32fa0d2c00e815307da175c75881c92e2e0b0495592b30f3200241bd801b02a600741f693950e9e002c11d834b0e7a05d407f816906a6058a00bc01b0b2e01cca64809b040100261a2801b001200940834009804e002403980170036110c516851f0e46388a013c01b08860d2c0058027073e0e5c93d930706be076c090971d31860fa43d7832b0d3e1e6415440278036110c1a2997d06960bac005839724f6038c8f7859103b5009600d8443069606340fe813701c5008e175801b03a20d74066818900ae03bc0538151024a5c74630815d0056041a00ec54700360d2c24b81d3151d00060128f870002014400e80231f9d009600e80510002009c01480251f9d00a600d809b001600a41a5835d239100a60ac801b0136023c00596b1242a0cdc26787b700fd00967fd81f31eb5008e0f68ffa803b008c00d8001003a0d6c05395890a0a002c215842906fe00dc23a8399094a13c434e86d50dba63847d882c7065a3ffa011c01b000200741ad80652b1214143ed84a50daa42ca00ec01d00023fea00ec01b004e029c005801d1f621b4495391db006e10a200ec027004600947f5802300be006c01380a700160abc00e83cb0851009600d8501014e01440008feb0bd616a401282571f3a4a9c15786cb036a0c3c7d240258bd6169400d80a7001610a400d809b011e029c0058073242a0a8415781610a1a3432011cfbf0036009c053829b011e0144000800b10de254405083dd26a61bd4a7e85df04ae3ec498a803b025a01648698037067a0eb40118ffb03ce3e94187861a80473de40bc861a803b1bb42e64001803a3ae400080230036029c00584291f9d008e00d80a700160f62000c01b00ca0cc403385030136023c0538001064a0c240cc8023030e0ecc7c38ffd05a207f4119847d1a1a318c6878d150afa2f7a011c01b064a000405380670052023c7f58025004500a6000801b1f9e0f2c2818feb00363e1c1638ffd057601747d886e110de02d43749005200613044459276804b006c28180a700160094014810708565d8471540299f9e006c28183b10f0d00960fe801b09fe140c04d808f064a002c012838d07665ba4c438fcf1fbe3ff402d88df1f61009600d80a7064a002c2158f910305000600d800100520c240328331038e019c04780a7004a0c94011402980ce027ca3640258002007400d80251f6238ac2818f20804b00040128ffd05a23f3a012c2ad00360c240058503057a01bc9b794fd32fa152a000c01d0002006c2818eb88003006c192800b004a006c7f580011f620c24005936d004e019404d84ff005207641e583e523aa10ac7ef8fbf1ffa0e3401a82cb250500a61988073081d009e00e8eb88003006c192800b0002009605382a502a6036c0cb400180360c24005936d0002054c032808f013613fc0ff8331051e0f7c12d854302c2041c1d580628003002c00d936d064a272c13f8289003654a4083804104c60c944e5930d203e0a0c9a080bf0d420a2c08580010047011c7ad401d9fd6006c0058075007e014400e832502a2054c0118025054a01c406d82450052065c021930d2681009603a815300360c2400591a5004a0b9402092292eca4db4986402580ea054c0a88fbf0dda094c03480cb021e015400d800b02765c644d48083004e205c40a83cb21ca475c0ed93a7098212fc0aa86691006145c17b80bb11460cd42a8402380463e1a00ec0231f0e) (q (ReplayFast.packedGroup 6 0x12003c01700120e7c00780110089001600b8009073e003c00389c103ee289c00a80410009000e00385a52591000600385a507da005c3f8823f079200040014011807a001c00b87f105fe0434aad86f708f6169400887bb0ef210fc220839f003a005c004800f00621da40104011802e0e7c04a801b024d003601b8e4a80170c9416940098012005c3f884808013003465b8025166a001c2d280170016085c22f845b08c200240ec82de801b001c01685a5002e1fc4006823f00210036003800d0b4a005c012839f138200cc41e880d035600b42f2801f0cd61fc419280150ab2442c2da87a5096e0ad41dc800903b20b6a006ce4b003a117c22d83a68017005c005801f042e11e425c4007873e00ac00b87f1237e004c0078007001a00dc00c8034801b005c0068030803b005c14b8e4a801b005c0178037006a00f401f8e61001a44d4065803880270e7c0158037002e1da400b87f1008e06cc00e8013043900767308e4b002e1fc402391bf005e270400e82170cda0e7489f8042803b005c3f8810d2ab61eb437b801d1aa21cfc7ff4047802e00c401b8e610e62114c0108e4a808b005c01880450fea1042022ce4b1c82037c6a84007800e0fda01dc0170fe209ca016c0170fe21022010c021277a00ea000c0010059010e0008092800709e40014041800209c201fc097000500f60a180028077077c001403583ca000a019d77b000500ae0008ed0805347840014023acde000a010d54d0005007e0898002803b0dbc001401b86ea000a00cc00306c6366c04b81010069005e00c8037194a0e7c01b801d1862392c0018265000219b408980190036005c01b8b951cc2390400980450906069c11e883b100223f4aa995170196007c798859d1ca601ec7688ea909d5007e000872b222e031416b401d806e000c00081710032096400e845f08b60bb44ed401d8032006c5ca401980060064176802903c90066001801d006e00640688b94803309940008037002e39049838e6118620064189844b06823b442f281731ca6007cc698f5b092649ec3958eb10a85006601b8e6108f6000c13280791c9630c412581a700320d640b983650431006600080191da100760018037002e390486783ee8037000c00d801d219e079200ec037003a000c6188e612b1e354200ec003006e096465283631b36178400080371862398400d81e10056378400e8f3506b220b4b778ed0803700dc00b8e408033091c2ae40178006006c01180210032005c07d800d00a6032c01983770073000c7258ca5082a51acb8440178006005c01bc37700050066001801b0042008c1bb8018804300840014023804637247468a0f198a062c73083531aed008e001802306c636d2011c0032b5a0d8c69380fb01960ca46cd401b8006006c010c3771cc1006e001801b01ae148411881c280375b2c001c00115e2000400d800308be116c08f4003800200840018b008043000400d82ed00520e52001c01b0042000c22e845a800700040018afd153e283c56840218002000c57e8a8d01be2b1200dc00116160004001801b0476008401182fd251a2c0c0008b070002000c57e8bdb11f6191c580800100061fb457e402384ca000c00d823b00260ac2010c0010006006c11d80d300022a340008a9f000206c4000800315fa0a640008b0b00020dcca7d840300062bf439896490196008420290cb15622d0c56e40218002000c57e87312c920d841b980010006432c5728ab1012a2b4200dc001003611243fa800315fa2f6c48388792d0a0dcc1b08ae515622b441b6802280370004585400384ca000c22540078002001a001c0010036000c2858394800700040018021158a006c0d88013150a2c2c01b8b0321f62b741b98361156200ac0bd403780022c2c0018021158a433c546864b00262a1400d81b10bca0cbc0a38b07006e1cac01c8add077e047c5729785063500e6000864b00262a142f281bd01c22b9423281ad21766294c83877f18e100de000964931a6032c0b58add06c244d40bd402186da006a001c0010026006c5428a9f00060c241928b07160617e456e836d06e62b14558802b06c20082001c0010036000c3f881b12a9e0e52001c00100360e54000826516022a7c336801b00262a142858b0b08920d8451f8ad115ca11e407e8037065e0e1c00140378002004c5428b0321f6440c56e4035a26a0032015c479009500a61bd895e804f004c21340258002034a011c095158900860008ad0803b067c0d7879d2e863d8200dc00115e1006624680179c9656b46a8400b80020442004c0010269001e184803880030004245801b00160022000c0070002099c149400b89f60002004c0171d71001e00d8309066e133c1ac8313003a001c005800900320544011838b022d006600e801b061212ac053801906121b2c27d92a7327d006600d8009003a0c4c076928b0915002600e801b08860dec18993af0e9e002c11d8309066e133c1ac80190046029c0c9802114ba0b2436b80e500120b8a010c01b003a0c2400c8023014e0c4c076808f08860dec3a7809b0b32072cb498b988033006c221837b062600743a7800b047612ec18493610fb6006408b9233014e0094bcf84288033006c1848359003a110c1bd83130e9e002c19b84cf01ca067a00bc01d000e006c005807502a2054c01380170032) (ReplayFast.packedGroup 2 0x12005c3f8839f001e00340008217000600c4002802900461d4c03086b0800b005c004839f001e111c05c4003836600ea000c017073e1fc400089c1004e06cc0034001802e1fc4086955b0dee11ec00681e10002002c01a82ff0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39315 : (runProg 6 (evenMask 217) (s39315,get4 s39315 0) p39315).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h40 h56 h60 h80 h88 h96 h103 h104 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R (R (R (R Z6317 u16 16) u40 40) u80 80) u104 104)
  have u77 := (R (R (R (R Z6318 u16 16) u40 40) u80 80) u104 104)
  have u61 := (R (R (R (R Z6319 u16 16) u40 40) u80 80) u104 104)
  have good : Claims4 f s39315 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R (R (R (R Z7464 u16 16) u40 40) u80 80) u104 104),(R u1 Z3 1)⟩,⟨Z594,(R (R Z4523 u96 96) u103 103),Z594,Z594⟩,⟨Z1412,Z5108,Z1412,Z1412⟩,⟨Z2270,Z5636,Z2270,Z2270⟩⟩,⟨⟨Z163,Z3637,(R (R Z7769 u40 40) u104 104),Z163⟩,⟨Z931,Z4745,Z931,Z931⟩,⟨(R Z1629 u16 16),Z5238,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2458 u16 16),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,⟨(R u93 Z1082 93),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z5376,Z1860,Z1860⟩,⟨(R u113 Z2617 113),Z6863,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z491,Z4246,Z491,Z491⟩,⟨(R u93 Z1286 93),(R Z4991 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2165,Z5519,Z2165,Z2165⟩,⟨Z2952,(R (R Z7293 u16 16) u80 80),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,Z7492,(R u65 Z34 65)⟩,⟨(R (R Z692 u13 13) u16 16),(R Z4591 u103 103),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1453,Z5132,Z1453,Z1453⟩,⟨(R u45 Z2302 45),(R Z5680 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z183,Z3684,(R (R Z7804 u40 40) u104 104),Z183⟩,⟨Z982,Z4782,Z982,Z982⟩,⟨Z1751,(R Z5262 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2508 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z328,Z4062,Z328,Z328⟩,⟨Z1141,(R (R Z4918 u60 60) u124 124),Z1141,Z1141⟩,⟨Z1924,Z5424,Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R (R Z7015 u40 40) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z509,(R Z4325 u96 96),Z509,Z509⟩,⟨Z1335,(R (R Z5026 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2187,Z5544,Z2187,Z2187⟩,⟨Z2997,(R (R Z7370 u40 40) u104 104),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3467,(R (R Z7608 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R (R Z4639 u60 60) u103 103) u124 124),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1500,(R Z5165 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2334 45),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z999,(R Z4805 u103 103),Z999,Z999⟩,⟨Z1789,(R (R Z5304 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2528 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4114,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1191,Z4943,Z1191,Z1191⟩,⟨(R Z1972 u104 104),Z5448,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2777,(R (R Z7145 u40 40) u104 104),Z2777,Z2777⟩⟩,⟨⟨Z546,(R Z4378 u96 96),Z546,Z546⟩,⟨Z1355,(R Z5062 u96 96),Z1355,Z1355⟩,⟨Z2220,(R (R Z5574 u60 60) u124 124),Z2220,Z2220⟩,⟨(R Z3181 u61 61),(R (R Z7416 u16 16) u80 80),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R (R Z7708 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z883,(R (R Z4700 u60 60) u124 124),Z883,Z883⟩,⟨(R Z1552 u96 96),Z5202,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨Z2382,(R (R (R Z5750 u60 60) u96 96) u124 124),Z2382,Z2382⟩⟩,⟨⟨Z270,Z3799,Z270,Z270⟩,⟨Z1025,(R Z4838 u96 96),Z1025,Z1025⟩,⟨Z1828,Z5340,Z1828,Z1828⟩,⟨(R u49 Z2578 49),(R (R Z6831 u40 40) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4194,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z4968 u96 96),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2121 109),(R (R Z5478 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7199 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z565,Z4451,Z565,Z565⟩,⟨Z1391,Z5086,Z1391,Z1391⟩,⟨Z2240,(R (R (R Z5605 u60 60) u96 96) u124 124),Z2240,Z2240⟩,⟨(R u127 Z3245 127),(R (R Z7446 u16 16) u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R (R Z7468 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z601,(R Z4535 u96 96),Z601,Z601⟩,⟨Z1416,Z5113,Z1416,Z1416⟩,⟨Z2277,(R (R Z5650 u60 60) u124 124),Z2277,Z2277⟩⟩,⟨⟨Z167,Z3644,(R (R Z7773 u40 40) u104 104),Z167⟩,⟨Z936,Z4753,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5244 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2467,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2467,Z2467⟩⟩,⟨⟨Z297,Z3881,Z297,Z297⟩,⟨Z1095,(R (R Z4895 u60 60) u124 124),Z1095,Z1095⟩,⟨(R Z1867 u104 104),(R Z5392 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2652 u60 60),(R (R Z6902 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z497,(R Z4270 u96 96),Z497,Z497⟩,⟨(R u93 Z1299 93),Z5000,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2174,Z5526,Z2174,Z2174⟩,⟨(R Z2972 u60 60),(R (R Z7300 u16 16) u80 80),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3417,Z7516,(R u1 Z38 1)⟩,⟨(R Z696 u13 13),Z4603,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z5140 u96 96) u103 103),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z187,Z3710,(R (R Z7809 u40 40) u104 104),Z187⟩,⟨Z986,(R Z4788 u96 96),Z986,Z986⟩,⟨Z1756,Z5270,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6766,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z334,Z4076,Z334,Z334⟩,⟨(R Z1145 u88 88),Z4924,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,Z5429,Z1943,Z1943⟩,⟨(R Z2731 u125 125),(R (R Z7060 u40 40) u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z518,Z4336,Z518,Z518⟩,⟨Z1343,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1343,Z1343⟩,⟨Z2198,Z5552,Z2198,Z2198⟩,⟨(R Z3023 u60 60),(R (R Z7398 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,Z7620,(R u65 Z71 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z4656,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),(R (R Z5727 u96 96) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z244 u77 77),Z3741,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1003,(R Z4815 u96 96),Z1003,Z1003⟩,⟨Z1811,(R Z5316 u96 96),Z1811,Z1811⟩,⟨(R u49 Z2532 49),Z6795,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4138,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1197 u88 88),Z4952,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1976 u104 104),(R (R Z5456 u96 96) u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2781 u120 120),(R (R Z7149 u40 40) u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z551,(R (R Z4409 u60 60) u124 124),Z551,Z551⟩,⟨Z1359,Z5067,Z1359,Z1359⟩,⟨Z2225,(R (R Z5584 u60 60) u124 124),Z2225,Z2225⟩,⟨Z3196,(R (R Z7422 u16 16) u80 80),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,(R (R Z7733 u40 40) u104 104),(R u65 Z125 65)⟩,⟨Z907,(R (R Z4723 u60 60) u124 124),Z907,Z907⟩,⟨(R u29 Z1556 29),Z5213,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2393 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z281,Z3830,Z281,Z281⟩,⟨Z1035,(R Z4850 u96 96),Z1035,Z1035⟩,⟨Z1838,(R (R Z5349 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z6841,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z465,(R Z4211 u96 96),Z465,Z465⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4974,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2136,(R Z5486 u103 103),Z2136,Z2136⟩,⟨(R u56 (R u24 Z2855 24) 56),(R (R Z7219 u40 40) u104 104),(R u56 (R u24 Z2855 24) 56),(R u56 (R u24 Z2855 24) 56)⟩⟩,⟨⟨Z573,Z4462,Z573,Z573⟩,⟨Z1396,(R Z5091 u96 96),Z1396,Z1396⟩,⟨Z2244,Z5612,Z2244,Z2244⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7452 u16 16) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R (R Z7472 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z611,(R (R (R Z4544 u60 60) u96 96) u124 124),Z611,Z611⟩,⟨Z1424,Z5118,Z1424,Z1424⟩,⟨Z2286,(R Z5657 u96 96),Z2286,Z2286⟩⟩,⟨⟨Z175,Z3671,Z7786,Z175⟩,⟨Z967,Z4769,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5250 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2484 u80 80),(R (R Z5844 u60 60) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z308,(R Z4020 u103 103),Z308,Z308⟩,⟨(R u24 Z1111 24),Z4906,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1871,(R (R Z5409 u60 60) u124 124),Z1871,Z1871⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (R (R Z6938 u16 16) u40 40) u80 80) u104 104),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z501,(R (R Z4302 u60 60) u124 124),Z501,Z501⟩,⟨Z1317,(R Z5006 u96 96),Z1317,Z1317⟩,⟨Z2178,(R Z5533 u96 96),Z2178,Z2178⟩,⟨Z2989,Z7323,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,Z7558,(R u1 Z43 1)⟩,⟨(R (R Z719 u77 77) u80 80),(R (R Z4612 u60 60) u124 124),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R (R Z5145 u60 60) u96 96) u124 124),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2319 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z191,Z3718,(R (R Z7814 u40 40) u104 104),Z191⟩,⟨Z991,(R (R Z4796 u60 60) u124 124),Z991,Z991⟩,⟨Z1761,(R (R Z5282 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2516 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4094,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u24 Z1149 24),Z4931,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1949,Z5436,Z1949,Z1949⟩,⟨(R u56 Z2748 56),(R (R Z7075 u16 16) u80 80),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z525,(R (R Z4357 u60 60) u124 124),Z525,Z525⟩,⟨Z1347,Z5045,Z1347,Z1347⟩,⟨Z2209,Z5557,Z2209,Z2209⟩,⟨Z3041,(R (R (R (R Z7403 u16 16) u40 40) u80 80) u104 104),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,Z7691,(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4666,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),(R (R Z5184 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2358 109),(R Z5733 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z256,Z3760,Z256,Z256⟩,⟨(R u24 Z1007 24),(R (R Z4823 u60 60) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1815,Z5322,Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z6807,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4160 u103 103),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1202 24),Z4957,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2001 u40 40),(R (R (R Z5461 u60 60) u96 96) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2786 u120 120),(R (R Z7188 u16 16) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z557,Z4414,Z557,Z557⟩,⟨Z1370,Z5075,Z1370,Z1370⟩,⟨Z2232,Z5591,Z2232,Z2232⟩,⟨(R Z3205 u125 125),(R (R Z7437 u16 16) u80 80),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R (R Z7742 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z922,Z4735,Z922,Z922⟩,⟨(R u93 Z1590 93),Z5223,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z5786 u60 60) u124 124),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z285,Z3856,Z285,Z285⟩,⟨Z1039,(R (R (R Z4856 u60 60) u96 96) u124 124),Z1039,Z1039⟩,⟨Z1846,(R (R Z5360 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2603 113),Z6850,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z476,(R Z4223 u103 103),Z476,Z476⟩,⟨(R u24 Z1218 24),(R Z4980 u96 96),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2151,Z5497,Z2151,Z2151⟩,⟨(R u113 Z2921 113),(R (R Z7249 u40 40) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z580,Z4495,Z580,Z580⟩,⟨Z1403,(R (R Z5099 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2251,(R (R Z5622 u60 60) u124 124),Z2251,Z2251⟩,⟨Z3264,(R (R Z7456 u16 16) u80 80),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3357,(R (R Z7481 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z615,Z4564,Z615,Z615⟩,⟨(R Z1437 u60 60),(R (R Z5124 u60 60) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2294 u124 124),(R Z5664 u103 103),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z179,Z3677,(R (R Z7800 u40 40) u104 104),Z179⟩,⟨Z971,(R Z4773 u96 96),Z971,Z971⟩,⟨Z1736,(R Z5258 u96 96),Z1736,Z1736⟩,⟨(R u49 Z2492 49),(R (R Z5860 u60 60) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z315,(R (R Z4040 u60 60) u124 124),Z315,Z315⟩,⟨Z1131,(R Z4910 u96 96),Z1131,Z1131⟩,⟨(R u109 Z1905 109),Z5419,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,(R (R Z6943 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z505,Z4317,Z505,Z505⟩,⟨Z1327,Z5014,Z1327,Z1327⟩,⟨Z2183,(R Z5537 u96 96),Z2183,Z2183⟩,⟨(R Z2993 u124 124),Z7346,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R (R Z7597 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z724,(R Z4627 u103 103),Z724,Z724⟩,⟨(R u93 Z1489 93),Z5155,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R Z5715 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3726,Z7826,(R u1 Z200 1)⟩,⟨(R u24 Z995 24),Z4801,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1770,(R (R Z5295 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R (R (R (R Z6785 u16 16) u40 40) u80 80) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4109 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1167,Z4938,Z1167,Z1167⟩,⟨Z1967,(R Z5443 u96 96),Z1967,Z1967⟩,⟨Z2759,(R (R Z7120 u40 40) u104 104),Z2759,Z2759⟩⟩,⟨⟨Z542,Z4362,Z542,Z542⟩,⟨Z1351,Z5057,Z1351,Z1351⟩,⟨Z2214,Z5566,Z2214,Z2214⟩,⟨Z3045,(R (R Z7408 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,Z7703,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4683 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1533 93),Z5194,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z263,Z3764,Z263,Z263⟩,⟨Z1018,Z4829,Z1018,Z1018⟩,⟨Z1821,Z5330,Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z6812,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4179 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1206 24),(R (R Z4963 u60 60) u124 124),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u45 Z2084 45),(R Z5473 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z2831 127),(R (R Z7193 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z561,(R Z4428 u96 96),Z561,Z561⟩,⟨Z1384,Z5081,Z1384,Z1384⟩,⟨Z2236,(R (R Z5600 u96 96) u103 103),Z2236,Z2236⟩,⟨(R Z3209 u125 125),(R (R Z7442 u16 16) u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨Z159,Z3619,(R (R Z7746 u40 40) u104 104),Z159⟩,⟨Z927,(R Z4740 u96 96),Z927,Z927⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z5232 u60 60) u124 124),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z5804 u60 60) u124 124),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z289,Z3868,Z289,Z289⟩,⟨Z1065,(R (R Z4865 u60 60) u124 124),Z1065,Z1065⟩,⟨Z1853,(R Z5367 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2613 113),(R (R Z6859 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z484,Z4235,Z484,Z484⟩,⟨Z1254,Z4985,Z1254,Z1254⟩,⟨Z2158,Z5509,Z2158,Z2158⟩,⟨(R u113 Z2934 113),(R (R Z7267 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4506,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1408,(R Z5104 u96 96),Z1408,Z1408⟩,⟨Z2260,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2260,Z2260⟩,⟨(R u56 Z3284 56),(R (R Z7460 u16 16) u80 80),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R (R (R (R Z7465 u16 16) u40 40) u80 80) u104 104),(R u1 Z18 1)⟩,⟨Z595,(R Z4527 u96 96),Z595,Z595⟩,⟨Z1413,Z5109,Z1413,Z1413⟩,⟨Z2272,Z5638,Z2272,Z2272⟩⟩,⟨⟨Z164,Z3639,(R (R Z7770 u40 40) u104 104),Z164⟩,⟨Z932,Z4746,Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5239 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2459 u16 16) u40 40),(R Z5821 u103 103),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z294,Z3877,Z294,Z294⟩,⟨(R u93 Z1083 93),(R (R Z4886 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1864,(R (R Z5379 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2626,Z6869,Z2626,Z2626⟩⟩,⟨⟨Z492,Z4247,Z492,Z492⟩,⟨(R u93 Z1287 93),Z4993,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2166,(R Z5521 u96 96),Z2166,Z2166⟩,⟨Z2953,(R (R Z7296 u16 16) u80 80),Z2953,Z2953⟩⟩⟩,⟨⟨⟨Z35,Z3393,Z7494,Z35⟩,⟨(R (R Z693 u13 13) u16 16),(R Z4592 u103 103),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R Z1460 u96 96),Z5133,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 Z2303 45),(R Z5681 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z184,Z3688,(R (R Z7805 u40 40) u104 104),Z184⟩,⟨Z983,Z4784,Z983,Z983⟩,⟨Z1753,(R Z5263 u96 96),Z1753,Z1753⟩,⟨(R u113 Z2509 113),(R (R Z6756 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z329,Z4066,Z329,Z329⟩,⟨(R Z1142 u88 88),Z4921,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1931,Z5425,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z7022,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z510,(R Z4326 u96 96),Z510,Z510⟩,⟨Z1336,Z5027,Z1336,Z1336⟩,⟨Z2188,Z5545,Z2188,Z2188⟩,⟨(R Z2998 u124 124),(R (R Z7371 u40 40) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R (R Z7610 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R Z750 u13 13),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1501 29),(R Z5166 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),(R Z5723 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1000 24),Z4806,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1799,Z5305,Z1799,Z1799⟩,⟨(R u49 Z2529 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u24 Z365 24),Z4122,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1193,Z4947,Z1193,Z1193⟩,⟨(R Z1973 u104 104),(R (R Z5451 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2778,(R (R Z7146 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨Z547,Z4386,Z547,Z547⟩,⟨Z1356,Z5063,Z1356,Z1356⟩,⟨Z2222,Z5575,Z2222,Z2222⟩,⟨(R Z3182 u61 61),(R (R Z7417 u16 16) u80 80),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R (R Z7709 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z894,Z4702,Z894,Z894⟩,⟨Z1553,(R (R Z5205 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z5754,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z275,Z3813,Z275,Z275⟩,⟨Z1029,Z4842,Z1029,Z1029⟩,⟨Z1832,(R Z5341 u96 96),Z1832,Z1832⟩,⟨(R u49 Z2579 49),Z6833,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4195,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4970,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R u109 Z2122 109),(R Z5481 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 (R u24 Z2849 24) 56),(R (R Z7201 u16 16) u80 80),(R u56 (R u24 Z2849 24) 56),(R u56 (R u24 Z2849 24) 56)⟩⟩,⟨⟨Z567,(R (R Z4458 u60 60) u124 124),Z567,Z567⟩,⟨Z1392,Z5088,Z1392,Z1392⟩,⟨Z2241,(R Z5606 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3246 127),(R (R Z7447 u16 16) u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R (R Z7469 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z605,(R (R (R Z4541 u60 60) u96 96) u124 124),Z605,Z605⟩,⟨Z1418,Z5115,Z1418,Z1418⟩,⟨Z2279,(R Z5654 u96 96),Z2279,Z2279⟩⟩,⟨⟨Z172,Z3649,(R (R Z7774 u40 40) u104 104),Z172⟩,⟨Z958,(R Z4757 u96 96),Z958,Z958⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5245,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2473,(R Z5830 u103 103),Z2473,Z2473⟩⟩,⟨⟨Z298,Z3990,Z298,Z298⟩,⟨(R u24 Z1099 24),(R (R Z4901 u60 60) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1868,(R (R (R Z5394 u60 60) u103 103) u124 124),Z1868,Z1868⟩,⟨Z2664,(R (R Z6909 u40 40) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z498,Z4278,Z498,Z498⟩,⟨Z1304,(R Z5003 u96 96),Z1304,Z1304⟩,⟨Z2175,Z5527,Z2175,Z2175⟩,⟨Z2978,(R (R Z7301 u16 16) u80 80),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,Z7521,(R u1 Z39 1)⟩,⟨Z714,Z4604,Z714,Z714⟩,⟨(R (R Z1465 u96 96) u124 124),(R Z5141 u96 96),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u109 Z2314 109),Z5693,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z188,Z3712,(R (R Z7811 u40 40) u104 104),Z188⟩,⟨Z988,Z4789,Z988,Z988⟩,⟨Z1758,(R (R Z5274 u60 60) u124 124),Z1758,Z1758⟩,⟨(R u113 Z2513 113),Z6770,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z340,(R Z4078 u96 96),Z340,Z340⟩,⟨Z1146,Z4925,Z1146,Z1146⟩,⟨(R Z1945 u40 40),(R Z5432 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2734,(R (R Z7069 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z519,Z4341,Z519,Z519⟩,⟨Z1344,(R (R Z5039 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2199,Z5553,Z2199,Z2199⟩,⟨(R Z3025 u63 63),(R (R Z7400 u16 16) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨Z87,Z3495,Z7624,Z87⟩,⟨(R (R Z773 u77 77) u80 80),(R (R Z4662 u60 60) u124 124),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),Z5176,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2339 45),(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z1004,Z4816,Z1004,Z1004⟩,⟨(R Z1812 u103 103),Z5317,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),Z6799,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4147 u96 96),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1198 u88 88),Z4953,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1996,(R Z5457 u96 96),Z1996,Z1996⟩,⟨(R Z2782 u120 120),(R (R Z7150 u40 40) u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z554,(R (R Z4410 u60 60) u124 124),Z554,Z554⟩,⟨Z1360,Z5068,Z1360,Z1360⟩,⟨Z2229,(R Z5587 u96 96),Z2229,Z2229⟩,⟨Z3197,(R (R Z7434 u16 16) u80 80),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7734,(R u65 Z126 65)⟩,⟨Z908,(R (R Z4724 u60 60) u124 124),Z908,Z908⟩,⟨(R u29 Z1564 29),(R Z5214 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z5772,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z282,Z3847,Z282,Z282⟩,⟨(R Z1036 u88 88),(R (R Z4851 u96 96) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1839 u40 40),Z5350,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2590 49),Z6842,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z471,Z4218,Z471,Z471⟩,⟨(R u24 Z1215 24),(R (R Z4976 u60 60) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2144,(R (R Z5491 u60 60) u124 124),Z2144,Z2144⟩,⟨(R u56 (R u24 Z2858 24) 56),Z7224,(R u56 (R u24 Z2858 24) 56),(R u56 (R u24 Z2858 24) 56)⟩⟩,⟨⟨Z574,(R Z4469 u96 96),Z574,Z574⟩,⟨Z1400,Z5093,Z1400,Z1400⟩,⟨Z2246,(R (R Z5614 u60 60) u124 124),Z2246,Z2246⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R (R (R Z7453 u16 16) u40 40) u80 80) u104 104),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R (R Z7473 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z612 u80 80),(R Z4546 u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1425,(R Z5119 u103 103),Z1425,Z1425⟩,⟨(R Z2291 u124 124),(R Z5658 u96 96),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z176,Z3672,(R (R Z7797 u40 40) u104 104),Z176⟩,⟨Z968,Z4770,Z968,Z968⟩,⟨Z1712,Z5252,Z1712,Z1712⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5850 u60 60) u124 124),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z309,(R (R Z4037 u60 60) u124 124),Z309,Z309⟩,⟨Z1114,Z4907,Z1114,Z1114⟩,⟨(R u45 Z1873 45),Z5410,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2678 u124 124),(R (R Z6939 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z502,Z4306,Z502,Z502⟩,⟨Z1321,(R Z5007 u96 96),Z1321,Z1321⟩,⟨Z2179,(R (R Z5534 u96 96) u103 103),Z2179,Z2179⟩,⟨Z2990,(R (R Z7324 u40 40) u104 104),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,Z7565,(R u1 Z44 1)⟩,⟨(R (R Z720 u77 77) u80 80),Z4615,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1484 93),(R Z5146 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z192,Z3719,(R (R Z7816 u40 40) u104 104),Z192⟩,⟨Z992,Z4797,Z992,Z992⟩,⟨Z1762,Z5283,Z1762,Z1762⟩,⟨(R u113 Z2517 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4096,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 Z1154 24),Z4932,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1956,Z5437,Z1956,Z1956⟩,⟨(R u56 Z2749 56),(R (R Z7078 u16 16) u80 80),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z531,(R (R Z4358 u60 60) u124 124),Z531,Z531⟩,⟨Z1348,(R (R Z5048 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2210,(R Z5559 u103 103),Z2210,Z2210⟩,⟨(R u127 Z3042 127),(R (R Z7404 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R (R Z7697 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4667,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1510 29),Z5185,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z258,Z3761,Z258,Z258⟩,⟨(R u24 Z1008 24),Z4826,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1817 u103 103),(R (R Z5324 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),Z6809,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4162,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1203 24),(R Z4958 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2002 u40 40),(R Z5462 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2787,(R (R Z7189 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z558,Z4422,Z558,Z558⟩,⟨Z1380,(R Z5077 u96 96),Z1380,Z1380⟩,⟨Z2233,(R (R Z5595 u60 60) u124 124),Z2233,Z2233⟩,⟨(R Z3206 u125 125),(R (R Z7438 u16 16) u80 80),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R (R Z7743 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z923,Z4736,Z923,Z923⟩,⟨(R u93 Z1591 93),(R Z5224 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z286,Z3857,Z286,Z286⟩,⟨(R Z1040 u88 88),(R Z4857 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1847,Z5361,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z477,Z4227,Z477,Z477⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4981,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2152,(R (R Z5500 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u113 Z2927 113),Z7254,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z581,(R (R Z4502 u60 60) u124 124),Z581,Z581⟩,⟨Z1404,Z5100,Z1404,Z1404⟩,⟨Z2253,Z5623,Z2253,Z2253⟩,⟨(R u56 Z3278 56),(R (R Z7457 u16 16) u80 80),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3370,(R (R Z7482 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z616 u80 80),(R (R Z4578 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1441,Z5125,Z1441,Z1441⟩,⟨(R u45 Z2297 45),Z5667,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z180,Z3680,(R (R Z7801 u40 40) u104 104),Z180⟩,⟨Z972,(R Z4776 u103 103),Z972,Z972⟩,⟨Z1737,(R Z5259 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2505 49),(R (R Z5866 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z317,Z4043,Z317,Z317⟩,⟨Z1138,Z4911,Z1138,Z1138⟩,⟨(R u109 Z1906 109),(R Z5420 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z6991,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z506,Z4319,Z506,Z506⟩,⟨Z1328,(R (R Z5018 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2184,(R (R (R Z5539 u60 60) u96 96) u124 124),Z2184,Z2184⟩,⟨(R Z2994 u124 124),Z7351,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,Z7599,(R u65 Z64 65)⟩,⟨(R (R Z745 u13 13) u16 16),(R Z4628 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),Z5158,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R Z5717 u96 96) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z218 u13 13),Z3730,Z7847,(R Z218 u13 13)⟩,⟨(R u24 Z996 24),(R Z4802 u96 96),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1782,Z5298,Z1782,Z1782⟩,⟨Z2522,(R (R Z6786 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z353,(R (R Z4110 u60 60) u124 124),Z353,Z353⟩,⟨Z1186,Z4939,Z1186,Z1186⟩,⟨Z1968,Z5445,Z1968,Z1968⟩,⟨Z2768,Z7127,Z2768,Z2768⟩⟩,⟨⟨Z543,Z4363,Z543,Z543⟩,⟨Z1352,Z5058,Z1352,Z1352⟩,⟨Z2217,Z5567,Z2217,Z2217⟩,⟨(R Z3049 u124 124),(R (R Z7410 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R (R Z7705 u40 40) u104 104),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4684 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1534 93),Z5196,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2363 109),(R Z5741 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z264,Z3773,Z264,Z264⟩,⟨Z1019,Z4831,Z1019,Z1019⟩,⟨Z1822,Z5333,Z1822,Z1822⟩,⟨(R u113 Z2557 113),Z6815,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4180 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u24 Z1207 24),Z4964,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2110 109),Z5474,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R (R Z7194 u16 16) u40 40) u80 80) u104 104),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z562,Z4435,Z562,Z562⟩,⟨Z1385,Z5082,Z1385,Z1385⟩,⟨Z2237,(R Z5601 u96 96),Z2237,Z2237⟩,⟨(R u127 Z3242 127),(R (R Z7443 u16 16) u80 80),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩,⟨⟨⟨Z160,Z3620,(R (R Z7747 u40 40) u104 104),Z160⟩,⟨Z928,Z4741,Z928,Z928⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5235,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2435,(R (R Z5808 u60 60) u124 124),Z2435,Z2435⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨(R u93 Z1070 93),Z4869,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1854,(R Z5368 u96 96),Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R (R Z6860 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z486,(R (R Z4242 u60 60) u124 124),Z486,Z486⟩,⟨(R u29 Z1255 29),Z4986,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z5511,Z2159,Z2159⟩,⟨(R u113 Z2939 113),(R (R Z7270 u40 40) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4519 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1409,Z5105,Z1409,Z1409⟩,⟨(R Z2266 u60 60),(R Z5630 u103 103),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u127 Z3293 127),(R (R (R (R Z7461 u16 16) u40 40) u80 80) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3320,(R (R (R (R Z7466 u16 16) u40 40) u80 80) u104 104),(R u65 Z19 65)⟩,⟨Z599,(R Z4529 u96 96),Z599,Z599⟩,⟨Z1414,Z5110,Z1414,Z1414⟩,⟨Z2273,(R (R Z5640 u60 60) u124 124),Z2273,Z2273⟩⟩,⟨⟨Z165,Z3641,(R (R Z7771 u40 40) u104 104),Z165⟩,⟨Z933,(R (R Z4748 u60 60) u124 124),Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5240,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2460 u16 16) u40 40),(R (R (R Z5825 u60 60) u103 103) u124 124),(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩⟩,⟨⟨Z295,Z3878,Z295,Z295⟩,⟨(R u93 Z1088 93),Z4887,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1865 u104 104),(R (R Z5387 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2628,Z6871,Z2628,Z2628⟩⟩,⟨⟨Z495,Z4253,Z495,Z495⟩,⟨(R u93 Z1292 93),Z4997,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z5522,Z2170,Z2170⟩,⟨Z2965,(R (R Z7298 u16 16) u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3412,Z7495,(R u1 Z36 1)⟩,⟨(R (R Z694 u13 13) u16 16),Z4595,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5135 u60 60) u124 124),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u45 Z2306 45),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z185,Z3707,(R (R Z7807 u40 40) u104 104),Z185⟩,⟨Z984,Z4785,Z984,Z984⟩,⟨Z1754,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6761,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z331,Z4070,Z331,Z331⟩,⟨(R Z1143 u88 88),Z4922,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1934,Z5426,Z1934,Z1934⟩,⟨(R u113 Z2720 113),(R (R Z7045 u40 40) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z511,(R Z4327 u96 96),Z511,Z511⟩,⟨Z1341,(R Z5030 u103 103),Z1341,Z1341⟩,⟨Z2189,(R (R Z5548 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2999,(R (R Z7372 u40 40) u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R (R Z7611 u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z767,(R Z4643 u103 103),Z767,Z767⟩,⟨(R u29 Z1502 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),(R (R Z5725 u96 96) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1001 24),(R (R Z4810 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1800,(R (R Z5310 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2530 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4132,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1195 u88 88),(R (R Z4949 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1974 u104 104),Z5452,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2779,(R (R Z7147 u40 40) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z548,Z4402,Z548,Z548⟩,⟨Z1357,(R Z5065 u103 103),Z1357,Z1357⟩,⟨Z2223,(R (R Z5578 u60 60) u124 124),Z2223,Z2223⟩,⟨(R Z3183 u61 61),(R (R Z7418 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3581,(R (R Z7711 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z905,Z4703,Z905,Z905⟩,⟨(R u29 Z1554 29),Z5208,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2384 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z276,Z3823,Z276,Z276⟩,⟨Z1030,(R (R Z4846 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1833,Z5342,Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z6839,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z455 u77 77),Z4203,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u24 Z1212 24),(R Z4971 u103 103),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 Z2128 109),(R Z5482 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2851 56),Z7212,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z568,(R (R Z4459 u60 60) u124 124),Z568,Z568⟩,⟨Z1394,Z5089,Z1394,Z1394⟩,⟨Z2242,Z5610,Z2242,Z2242⟩,⟨(R u127 Z3254 127),(R (R Z7448 u16 16) u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R (R Z7470 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z606,(R (R (R Z4542 u60 60) u96 96) u124 124),Z606,Z606⟩,⟨Z1419,(R Z5116 u96 96),Z1419,Z1419⟩,⟨Z2281,(R (R Z5655 u96 96) u103 103),Z2281,Z2281⟩⟩,⟨⟨Z173,Z3651,(R (R Z7775 u40 40) u104 104),Z173⟩,⟨Z959,(R (R Z4765 u60 60) u124 124),Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5247 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2482 u104 104),(R (R (R Z5835 u60 60) u103 103) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z299,Z3994,Z299,Z299⟩,⟨(R u24 Z1107 24),Z4904,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1869 u104 104),(R (R Z5400 u60 60) u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2670,(R (R Z6932 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z499,Z4294,Z499,Z499⟩,⟨Z1307,(R (R Z5004 u96 96) u103 103),Z1307,Z1307⟩,⟨Z2176,(R (R Z5529 u60 60) u124 124),Z2176,Z2176⟩,⟨Z2979,(R (R Z7305 u16 16) u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,Z7546,(R u1 Z40 1)⟩,⟨Z715,(R (R Z4610 u60 60) u124 124),Z715,Z715⟩,⟨(R u29 Z1468 29),(R Z5142 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z189,Z3715,(R (R Z7812 u40 40) u104 104),Z189⟩,⟨Z989,Z4790,Z989,Z989⟩,⟨Z1759,Z5275,Z1759,Z1759⟩,⟨(R u113 Z2514 113),(R (R Z6771 u40 40) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z343,(R Z4080 u96 96),Z343,Z343⟩,⟨(R Z1147 u88 88),(R Z4926 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1946 u40 40),Z5434,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 Z2736 56),(R (R Z7073 u16 16) u80 80),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z522,Z4343,Z522,Z522⟩,⟨Z1345,Z5042,Z1345,Z1345⟩,⟨Z2204,Z5554,Z2204,Z2204⟩,⟨(R u127 Z3037 127),(R (R Z7401 u16 16) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z88,Z3496,Z7688,Z88⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z4663 u60 60) u124 124),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2356 109),(R (R Z5730 u96 96) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z249,Z3758,Z249,Z249⟩,⟨Z1005,Z4817,Z1005,Z1005⟩,⟨(R Z1813 u103 103),Z5318,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),Z6800,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4148 u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1199 u88 88),Z4954,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1998 u40 40),(R Z5458 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2783 u120 120),(R (R Z7173 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z555,(R (R Z4411 u60 60) u124 124),Z555,Z555⟩,⟨Z1368,(R (R Z5070 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2230,Z5589,Z2230,Z2230⟩,⟨Z3198,(R (R Z7435 u16 16) u80 80),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7735,(R u65 Z127 65)⟩,⟨Z920,Z4733,Z920,Z920⟩,⟨(R u29 Z1565 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2397 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z283,Z3850,Z283,Z283⟩,⟨(R Z1037 u88 88),(R Z4852 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1840 u40 40),(R Z5352 u96 96),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2591 49),(R (R Z6848 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z472,Z4219,Z472,Z472⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4977,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2145,Z5492,Z2145,Z2145⟩,⟨(R u56 (R Z2861 u40 40) 56),Z7241,(R u56 (R Z2861 u40 40) 56),(R u56 (R Z2861 u40 40) 56)⟩⟩,⟨⟨Z575,(R Z4470 u96 96),Z575,Z575⟩,⟨Z1401,(R Z5094 u103 103),Z1401,Z1401⟩,⟨Z2247,(R Z5617 u103 103),Z2247,Z2247⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7454 u16 16) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R (R Z7478 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z613 u80 80),(R Z4547 u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1427,Z5121,Z1427,Z1427⟩,⟨(R Z2292 u124 124),(R (R (R Z5660 u60 60) u96 96) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z177,Z3674,(R (R Z7798 u40 40) u104 104),Z177⟩,⟨Z969,Z4771,Z969,Z969⟩,⟨Z1723,Z5253,Z1723,Z1723⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z5854 u60 60) u124 124),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z310,(R (R Z4038 u60 60) u124 124),Z310,Z310⟩,⟨Z1127,Z4908,Z1127,Z1127⟩,⟨(R u45 Z1880 45),(R (R Z5415 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6940 u16 16) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z503,Z4313,Z503,Z503⟩,⟨Z1322,(R (R (R Z5009 u60 60) u96 96) u124 124),Z1322,Z1322⟩,⟨Z2180,(R Z5535 u96 96),Z2180,Z2180⟩,⟨Z2991,Z7344,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,Z7582,(R u1 Z45 1)⟩,⟨(R (R Z721 u77 77) u80 80),Z4616,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1485 93),Z5150,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z5712 u96 96),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z193,Z3721,Z7822,Z193⟩,⟨Z993,Z4799,Z993,Z993⟩,⟨Z1763,(R Z5286 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2518 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4100,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 Z1155 24),(R (R Z4934 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1957,(R (R Z5440 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u56 Z2750 56),(R (R Z7081 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z539,(R (R Z4360 u60 60) u124 124),Z539,Z539⟩,⟨Z1349,Z5049,Z1349,Z1349⟩,⟨Z2211,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2211,Z2211⟩,⟨(R u127 Z3043 127),(R (R Z7405 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,Z7698,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4668,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1531 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R Z5736 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z261,Z3762,Z261,Z261⟩,⟨Z1009,(R Z4827 u96 96),Z1009,Z1009⟩,⟨Z1818,Z5325,Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R (R Z6810 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,⟨(R u24 Z1204 24),Z4960,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2003,Z5467,Z2003,Z2003⟩,⟨(R u56 Z2797 56),(R (R Z7191 u16 16) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z559,(R Z4426 u96 96),Z559,Z559⟩,⟨Z1381,Z5079,Z1381,Z1381⟩,⟨Z2234,Z5596,Z2234,Z2234⟩,⟨(R Z3207 u125 125),(R (R Z7439 u16 16) u80 80),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R (R Z7744 u40 40) u104 104),Z141⟩,⟨Z924,Z4737,Z924,Z924⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5229,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z5799 u60 60) u124 124),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,⟨(R Z1041 u88 88),Z4859,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1848,(R (R Z5365 u96 96) u103 103),Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R (R Z6857 u40 40) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z478,Z4231,Z478,Z478⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4982,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2156,Z5501,Z2156,Z2156⟩,⟨(R u113 Z2928 113),(R (R Z7257 u40 40) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z585,(R (R Z4503 u60 60) u124 124),Z585,Z585⟩,⟨Z1406,Z5102,Z1406,Z1406⟩,⟨Z2255,(R Z5625 u103 103),Z2255,Z2255⟩,⟨(R u56 Z3279 56),(R (R Z7458 u16 16) u80 80),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3372,(R (R Z7485 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z617 u80 80),(R (R Z4579 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1442,(R Z5127 u96 96),Z1442,Z1442⟩,⟨(R u45 Z2298 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z181,Z3682,(R (R Z7802 u40 40) u104 104),Z181⟩,⟨Z979,Z4777,Z979,Z979⟩,⟨Z1749,(R (R Z5260 u96 96) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2506 113),(R (R Z6723 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z318,Z4050,Z318,Z318⟩,⟨Z1139,Z4912,Z1139,Z1139⟩,⟨(R u109 Z1917 109),Z5421,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z507,Z4321,Z507,Z507⟩,⟨Z1329,Z5023,Z1329,Z1329⟩,⟨Z2185,(R Z5540 u96 96),Z2185,Z2185⟩,⟨(R Z2995 u124 124),(R (R Z7354 u40 40) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,(R (R Z7605 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R (R Z746 u13 13) u16 16),(R Z4631 u103 103),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),(R Z5718 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3732,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z997,Z4803,Z997,Z997⟩,⟨Z1783,(R (R Z5300 u60 60) u124 124),Z1783,Z1783⟩,⟨(R u49 Z2525 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z354,(R (R Z4111 u60 60) u124 124),Z354,Z354⟩,⟨Z1187,Z4940,Z1187,Z1187⟩,⟨Z1969,(R Z5446 u103 103),Z1969,Z1969⟩,⟨Z2769,(R (R Z7129 u40 40) u104 104),Z2769,Z2769⟩⟩,⟨⟨Z544,Z4364,Z544,Z544⟩,⟨Z1353,Z5060,Z1353,Z1353⟩,⟨Z2218,(R (R Z5569 u60 60) u124 124),Z2218,Z2218⟩,⟨Z3158,(R (R Z7412 u16 16) u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,(R (R Z7706 u40 40) u104 104),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4698 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),(R Z5197 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2364 109),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z265,Z3793,Z265,Z265⟩,⟨Z1023,(R (R Z4835 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1826,Z5335,Z1826,Z1826⟩,⟨(R u113 Z2558 113),Z6829,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4184,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4966,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z2115 109),Z5475,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2841 56),(R (R Z7195 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z563,Z4442,Z563,Z563⟩,⟨Z1388,Z5083,Z1388,Z1388⟩,⟨Z2238,(R Z5602 u96 96),Z2238,Z2238⟩,⟨(R u127 Z3243 127),(R (R Z7444 u16 16) u80 80),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩,⟨⟨⟨Z161,Z3632,Z7748,Z161⟩,⟨Z929,Z4742,Z929,Z929⟩,⟨(R u24 Z1611 24),(R Z5236 u96 96),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R Z2456 u40 40),Z5809,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨(R u93 Z1076 93),(R (R Z4873 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2615 113),(R (R Z6861 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z488,(R (R Z4243 u60 60) u124 124),Z488,Z488⟩,⟨Z1278,(R (R Z4988 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2161,Z5516,Z2161,Z2161⟩,⟨(R Z2942 u125 125),Z7284,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4520 u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1410,Z5106,Z1410,Z1410⟩,⟨(R Z2267 u60 60),Z5633,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R (R Z7462 u16 16) u40 40) u80 80) u104 104),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3323,(R (R (R (R Z7467 u16 16) u40 40) u80 80) u104 104),(R u65 Z20 65)⟩,⟨Z600,(R Z4531 u96 96),Z600,Z600⟩,⟨Z1415,(R (R Z5112 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2275,(R (R Z5644 u60 60) u124 124),Z2275,Z2275⟩⟩,⟨⟨Z166,Z3642,(R (R Z7772 u40 40) u104 104),Z166⟩,⟨Z934,Z4752,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5242,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2461 u16 16) u40 40),(R Z5826 u103 103),(R (R Z2461 u16 16) u40 40),(R (R Z2461 u16 16) u40 40)⟩⟩,⟨⟨Z296,Z3879,Z296,Z296⟩,⟨Z1091,(R (R Z4891 u60 60) u124 124),Z1091,Z1091⟩,⟨(R Z1866 u104 104),Z5388,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 Z2647 56),Z6875,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z496,Z4258,Z496,Z496⟩,⟨(R u93 Z1293 93),(R (R Z4999 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,(R Z5524 u103 103),Z2171,Z2171⟩,⟨(R Z2969 u60 60),(R (R (R (R Z7299 u16 16) u40 40) u80 80) u104 104),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3413,Z7498,(R u1 Z37 1)⟩,⟨(R (R Z695 u13 13) u16 16),Z4602,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R (R Z1462 u96 96) u124 124),(R Z5139 u96 96),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5688,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z186,Z3708,(R (R Z7808 u40 40) u104 104),Z186⟩,⟨Z985,Z4787,Z985,Z985⟩,⟨Z1755,(R Z5266 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z332,Z4074,Z332,Z332⟩,⟨(R Z1144 u88 88),Z4923,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1941,(R (R Z5428 u60 60) u124 124),Z1941,Z1941⟩,⟨(R u113 Z2726 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,(R Z4328 u96 96),Z512,Z512⟩,⟨Z1342,(R Z5031 u103 103),Z1342,Z1342⟩,⟨Z2197,Z5549,Z2197,Z2197⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7374 u40 40) u104 104),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,Z7612,(R u65 Z70 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z4655,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),Z5173,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),(R (R Z5726 u96 96) u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1002 24),Z4811,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1801,Z5313,Z1801,Z1801⟩,⟨(R u49 Z2531 49),Z6793,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z380,Z4134,Z380,Z380⟩,⟨(R Z1196 u88 88),Z4950,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,(R Z5455 u96 96),Z1975,Z1975⟩,⟨Z2780,(R (R Z7148 u40 40) u104 104),Z2780,Z2780⟩⟩,⟨⟨Z550,Z4403,Z550,Z550⟩,⟨Z1358,Z5066,Z1358,Z1358⟩,⟨Z2224,Z5579,Z2224,Z2224⟩,⟨Z3195,(R (R Z7419 u16 16) u80 80),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3582,Z7716,(R u65 Z118 65)⟩,⟨Z906,(R (R Z4722 u60 60) u124 124),Z906,Z906⟩,⟨(R u29 Z1555 29),(R Z5211 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z277,Z3829,Z277,Z277⟩,⟨Z1031,Z4847,Z1031,Z1031⟩,⟨Z1834,Z5345,Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R (R Z6840 u40 40) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z459,Z4206,Z459,Z459⟩,⟨(R u24 Z1213 24),Z4973,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2133,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2133,Z2133⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7218,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z569,(R (R Z4460 u60 60) u124 124),Z569,Z569⟩,⟨Z1395,Z5090,Z1395,Z1395⟩,⟨Z2243,Z5611,Z2243,Z2243⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7450 u16 16) u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3335,(R (R Z7471 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z607,(R (R (R Z4543 u60 60) u96 96) u124 124),Z607,Z607⟩,⟨Z1421,Z5117,Z1421,Z1421⟩,⟨Z2283,(R Z5656 u96 96),Z2283,Z2283⟩⟩,⟨⟨Z174,Z3656,Z7776,Z174⟩,⟨Z960,Z4768,Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5249,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z5840 u60 60) u124 124),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z300,(R Z4006 u96 96),Z300,Z300⟩,⟨(R u24 Z1108 24),Z4905,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1870 u104 104),(R (R Z5405 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6935 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z500,(R (R Z4301 u60 60) u124 124),Z500,Z500⟩,⟨Z1311,(R Z5005 u96 96),Z1311,Z1311⟩,⟨Z2177,Z5530,Z2177,Z2177⟩,⟨Z2982,(R (R Z7306 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,Z7554,(R u1 Z41 1)⟩,⟨(R (R Z718 u77 77) u80 80),(R (R Z4611 u60 60) u124 124),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1473 29),(R Z5143 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z5696,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z190,Z3716,(R (R Z7813 u40 40) u104 104),Z190⟩,⟨(R u24 Z990 24),(R Z4791 u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1760,Z5280,Z1760,Z1760⟩,⟨(R u113 Z2515 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z347,(R Z4092 u103 103),Z347,Z347⟩,⟨Z1148,Z4928,Z1148,Z1148⟩,⟨(R Z1948 u40 40),(R Z5435 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u56 Z2745 56),(R (R (R (R Z7074 u16 16) u40 40) u80 80) u104 104),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z524,Z4351,Z524,Z524⟩,⟨Z1346,(R (R Z5044 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2207,(R (R Z5556 u60 60) u124 124),Z2207,Z2207⟩,⟨(R u127 Z3038 127),(R (R Z7402 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R (R Z7689 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R Z776 u77 77),(R (R Z4664 u60 60) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1508 29),Z5181,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),(R Z5732 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z255,Z3759,Z255,Z255⟩,⟨(R u24 Z1006 24),(R Z4818 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1814 u103 103),Z5320,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),Z6803,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4158 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1200,(R Z4955 u96 96),Z1200,Z1200⟩,⟨(R Z1999 u40 40),(R Z5459 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2784 u120 120),(R (R Z7180 u40 40) u104 104),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z556,(R (R Z4412 u60 60) u124 124),Z556,Z556⟩,⟨Z1369,Z5073,Z1369,Z1369⟩,⟨Z2231,(R Z5590 u103 103),Z2231,Z2231⟩,⟨Z3199,(R (R (R (R Z7436 u16 16) u40 40) u80 80) u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R (R Z7741 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z921,Z4734,Z921,Z921⟩,⟨(R u29 Z1567 29),Z5220,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,⟨(R Z1038 u88 88),(R Z4854 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1844 u40 40),Z5358,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2602 113),Z6849,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z475,(R Z4222 u103 103),Z475,Z475⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4979,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2150,(R (R Z5496 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u49 Z2895 49),Z7245,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z579,Z4494,Z579,Z579⟩,⟨Z1402,Z5095,Z1402,Z1402⟩,⟨Z2249,Z5618,Z2249,Z2249⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7455 u16 16) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,(R (R Z7480 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z614 u80 80),(R Z4548 u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1430,Z5122,Z1430,Z1430⟩,⟨(R Z2293 u124 124),(R Z5661 u96 96),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z178,Z3675,(R (R Z7799 u40 40) u104 104),Z178⟩,⟨Z970,Z4772,Z970,Z970⟩,⟨Z1735,(R (R Z5255 u60 60) u124 124),Z1735,Z1735⟩,⟨(R (R Z2487 u80 80) u104 104),Z5855,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z314,(R (R Z4039 u60 60) u124 124),Z314,Z314⟩,⟨Z1128,Z4909,Z1128,Z1128⟩,⟨(R u45 Z1886 45),Z5418,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6941 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z504,Z4314,Z504,Z504⟩,⟨Z1323,(R Z5010 u96 96),Z1323,Z1323⟩,⟨Z2182,(R Z5536 u96 96),Z2182,Z2182⟩,⟨Z2992,(R (R Z7345 u40 40) u104 104),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R (R Z7589 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R Z722 u77 77),(R Z4624 u103 103),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1486 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R (R (R Z5714 u60 60) u96 96) u124 124),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z195 1),Z3724,Z7824,(R u1 Z195 1)⟩,⟨(R u24 Z994 24),Z4800,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1765,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2519 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4104,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u24 Z1158 24),Z4937,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1960,Z5441,Z1960,Z1960⟩,⟨Z2754,(R (R Z7099 u40 40) u104 104),Z2754,Z2754⟩⟩,⟨⟨Z541,Z4361,Z541,Z541⟩,⟨Z1350,(R (R Z5054 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2212,(R Z5564 u103 103),Z2212,Z2212⟩,⟨(R u127 Z3044 127),(R (R Z7406 u16 16) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3517,Z7699,(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4682 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1532 93),Z5193,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2361 109),(R Z5738 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z262,Z3763,Z262,Z262⟩,⟨Z1017,Z4828,Z1017,Z1017⟩,⟨Z1820,(R Z5329 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2555 113),Z6811,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4178 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4961,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2083,(R (R Z5470 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u127 Z2828 127),(R (R Z7192 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z560,(R Z4427 u96 96),Z560,Z560⟩,⟨Z1383,(R Z5080 u103 103),Z1383,Z1383⟩,⟨Z2235,(R Z5599 u96 96),Z2235,Z2235⟩,⟨(R Z3208 u125 125),(R (R Z7441 u16 16) u80 80),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨Z150,Z3618,(R (R Z7745 u40 40) u104 104),Z150⟩,⟨Z926,Z4739,Z926,Z926⟩,⟨(R u93 Z1593 93),Z5230,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z5800,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z288,Z3866,Z288,Z288⟩,⟨(R u29 Z1056 29),Z4861,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1852,(R Z5366 u96 96),Z1852,Z1852⟩,⟨(R u113 Z2612 113),(R (R Z6858 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z483,Z4234,Z483,Z483⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z4983 u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2157,(R (R Z5506 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u113 Z2933 113),(R (R Z7265 u40 40) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4504 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1407,Z5103,Z1407,Z1407⟩,⟨Z2257,(R Z5626 u103 103),Z2257,Z2257⟩,⟨Z3280,(R (R Z7459 u16 16) u80 80),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3375,Z7490,(R u65 Z32 65)⟩,⟨Z671,(R (R Z4580 u60 60) u124 124),Z671,Z671⟩,⟨Z1447,Z5129,Z1447,Z1447⟩,⟨(R u45 Z2299 45),(R (R Z5677 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z182,Z3683,(R (R Z7803 u40 40) u104 104),Z182⟩,⟨Z980,(R (R Z4781 u60 60) u124 124),Z980,Z980⟩,⟨Z1750,(R Z5261 u96 96),Z1750,Z1750⟩,⟨(R u113 Z2507 113),(R (R Z6740 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z320,Z4056,Z320,Z320⟩,⟨Z1140,Z4916,Z1140,Z1140⟩,⟨(R Z1920 u103 103),(R Z5423 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z508,Z4322,Z508,Z508⟩,⟨Z1330,Z5024,Z1330,Z1330⟩,⟨Z2186,Z5542,Z2186,Z2186⟩,⟨(R Z2996 u124 124),(R (R Z7362 u40 40) u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,(R (R Z7607 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R (R Z4638 u60 60) u103 103) u124 124),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5163,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2333 45),(R Z5720 u96 96),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z998,Z4804,Z998,Z998⟩,⟨Z1788,Z5301,Z1788,Z1788⟩,⟨(R u49 Z2526 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4112 u60 60) u124 124),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1190,(R Z4941 u96 96),Z1190,Z1190⟩,⟨(R Z1971 u104 104),Z5447,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2770,(R (R Z7137 u40 40) u104 104),Z2770,Z2770⟩⟩,⟨⟨Z545,Z4374,Z545,Z545⟩,⟨Z1354,Z5061,Z1354,Z1354⟩,⟨Z2219,Z5570,Z2219,Z2219⟩,⟨(R Z3179 u61 61),(R (R (R (R Z7415 u16 16) u40 40) u80 80) u104 104),(R Z3179 u61 61),(R Z3179 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,(R (R Z7707 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4699 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),Z5201,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2365 109),(R Z5745 u96 96),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z267,Z3794,Z267,Z267⟩,⟨Z1024,Z4836,Z1024,Z1024⟩,⟨Z1827,(R (R Z5337 u60 60) u124 124),Z1827,Z1827⟩,⟨Z2574,Z6830,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z4190,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u24 Z1209 24),Z4967,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2116 109),Z5476,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7197 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z564,Z4446,Z564,Z564⟩,⟨Z1389,(R (R Z5085 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2239,(R Z5603 u96 96),Z2239,Z2239⟩,⟨(R u127 Z3244 127),(R (R (R (R Z7445 u16 16) u40 40) u80 80) u104 104),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨Z162,Z3633,Z7760,Z162⟩,⟨Z930,Z4744,Z930,Z930⟩,⟨(R u24 Z1624 24),Z5237,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z5814 u60 60) u124 124),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨(R u93 Z1077 93),Z4874,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,(R Z5371 u96 96),Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R (R Z6862 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z489,(R (R Z4244 u60 60) u124 124),Z489,Z489⟩,⟨(R u93 Z1281 93),Z4989,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2164,(R (R Z5518 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2946,Z7290,Z2946,Z2946⟩⟩,⟨⟨Z593,(R (R Z4521 u96 96) u103 103),Z593,Z593⟩,⟨Z1411,(R Z5107 u103 103),Z1411,Z1411⟩,⟨Z2269,(R (R Z5635 u60 60) u124 124),Z2269,Z2269⟩,⟨Z3317,(R (R (R (R Z7463 u16 16) u40 40) u80 80) u104 104),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39315 ok39315)
