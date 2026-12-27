import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s26435 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228021) (lf 57349) (lf 57349)) (node (lf 7449468967) (lf 138551351017536) (lf 7449468967) (lf 7449468967)) (node (lf 44535523139655) (lf 1130485979237498892) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298226494919463764140) (lf 8707908120375079010326) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 110512261111941) (lf 17046986878) (lf 110512261111941) (lf 110512261111941)) (node (lf 101717107957911) (lf 864776895999770652) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120885321) (lf 138004682702958) (lf 8120885321) (lf 8120885321)) (node (lf 136905641320629) (lf 134153572876356) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429905047) (lf 109964249645128) (lf 14429905047) (lf 14429905047)) (node (lf 12684992669) (lf 9150503889449974857772) (lf 12684992669) (lf 12684992669)) (node (lf 876647) (lf 12349145096) (lf 876647) (lf 876647)) (lf 2089211)) (node (node (lf 127004935774343) (lf 11274928168) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436416071) (lf 1080969471202066496) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243913) (lf 134149814779916) (lf 62129454243913) (lf 62129454243913)) (lf 3359031))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 4362461225) (lf 136353133035596) (lf 4362461225) (lf 4362461225)) (node (lf 12396716473473078771784) (lf 1130512367651176462) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1144046262788374758) (lf 107763145932836) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1155085) (lf 918826693899681832) (lf 1155085) (lf 1155085)) (node (lf 9076653868811560468630) (lf 8855220874082240544808) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778267) (lf 1130538759688732742) (lf 778267) (lf 778267)) (node (lf 69826975260727) (lf 9003074085033454960744) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14832345229) (lf 131954482479182) (lf 14832345229) (lf 14832345229)) (node (lf 1564855) (lf 819750795330633774) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 9003074032256896827400) (lf 1990851) (lf 1990851)) (lf 14093884496544902398014)) (node (node (lf 7046766629) (lf 131952938975276) (lf 7046766629) (lf 7046766629)) (node (lf 114912455614661) (lf 9298122893429356281928) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 6125057704176870785044) (lf 136904835899593) (lf 136904835899593)) (lf 3293509))) (node (node (node (lf 13221568645) (lf 11678277678) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 123159664394326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135158341) (lf 1130537656821645332) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584161873) (lf 7674737338654227218470) (lf 7584161873) (lf 7584161873))) (node (node (lf 1171471) (lf 1008900885470511148) (lf 1171471) (lf 1171471)) (node (lf 516147) (lf 9298059825442386935848) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 1130537662861443182) (lf 8389402717) (lf 8389402717)) (lf 135805995245751)) (node (node (lf 1368227) (lf 1135030262339436640) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 1080959575597416494) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 7305577262904345001996) (lf 15638241477) (lf 15638241477)) (lf 3326217)) (node (node (lf 8560118005452542083208) (lf 139649654702126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302231115) (lf 1135043453861691470) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 7674728321559367811092) (lf 15906726091) (lf 15906726091)) (lf 3277145))) (node (node (node (lf 4764917767) (lf 1597524) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025301) (lf 7379454319987958022172) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164759) (lf 16845668388) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880275) (lf 1071971072872398928) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801187861) (lf 963869287243235380) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575917) (lf 9298239969427482083368) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 8559955857719852957704) (lf 6510338127) (lf 6510338127)) (lf 1693419988264583272)) (node (node (lf 8412526040113757855906) (lf 112160655638556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217785703672605851654) (lf 1080962874132299828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 8560036924712169029644) (lf 7449927719) (lf 7449927719)) (lf 3260709)) (node (node (lf 7315234829) (lf 12214452278) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114897932) (lf 1130480481410842632) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 7231871356900223533078) (lf 139104127639725) (lf 139104127639725)) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 13422461000) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 1130512367516958732) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574767) (lf 134150485868566) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 900812293645844612) (lf 819744752848519196) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101717107859607) (lf 918820091528314908) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967253) (lf 1130512371275055172) (lf 8120967253) (lf 8120967253)) (node (lf 136905641205941) (lf 9003056051943247773766) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 188425) (lf 1135017070347386952) (lf 188425) (lf 188425)) (node (lf 1564735) (lf 1116987273641574444) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 8707745983091911983112) (lf 1892581) (lf 1892581)) (lf 14020088513050675347548)) (node (node (lf 8486322024707362447522) (lf 138549740404776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4899528713) (lf 9298276011418640646208) (lf 4899528713) (lf 4899528713)) (node (lf 108807751456828358694338600) (lf 882806691564388366) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 7583834157) (lf 14362001486) (lf 7583834157) (lf 7583834157)) (node (lf 132506252353741) (lf 1130537656418992142) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788341934) (lf 114360215797796) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95118293049483) (lf 1080956277062172707) (lf 95118293049483) (lf 95118293049483)) (node (lf 106115288719529) (lf 8855256902879259574312) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810635) (lf 1130534362313244752) (lf 1810635) (lf 1810635)) (node (lf 113038991888536552793096246) (lf 135255500439656) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1564823) (lf 123156241842260) (lf 1564823) (lf 1564823)) (node (lf 2089151) (lf 900815588220796974) (lf 2089151) (lf 2089151)) (node (lf 7315726437) (lf 135249057988616) (lf 7315726437) (lf 7315726437)) (lf 1148555360443547838)) (node (node (lf 92919941079177) (lf 98967723868206) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 1080976068271784012) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803241) (lf 9002749779680795328532) (lf 136905372803241) (lf 136905372803241)) (lf 3293511))) (node (node (node (lf 11074183301) (lf 12885450816) (lf 11074183301) (lf 11074183301)) (node (lf 11363464594523139899412) (lf 139652339056726) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 7852433477) (lf 138001058545686) (lf 7852433477) (lf 7852433477)) (node (lf 132507057856721) (lf 114360350015526) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11745222791) (lf 1144008874291871788) (lf 11745222791) (lf 11745222791)) (node (lf 1548467) (lf 8855355982071061905448) (lf 1548467) (lf 1548467)) (node (lf 6241820701) (lf 16846323828) (lf 6241820701) (lf 6241820701)) (lf 135805189939383)) (node (node (lf 88255274414894044227608610) (lf 1144046257687216240) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115941660810297348) (lf 7379562419573154644020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 8781316788803793485836) (lf 15906676901) (lf 15906676901)) (lf 3162383)) (node (node (lf 90068884478223274941366282) (lf 112162266251316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772246155) (lf 1117010363385823316) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 8560181044298291658772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539291))) (node (node (node (lf 11208302727) (lf 15033720928) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759956) (lf 7084324429206577840156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 1130517866820010022) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 15839199340) (lf 2007157) (lf 2007157))) (node (node (lf 85771907383428) (lf 1144013272338382900) (lf 85771907383428) (lf 85771907383428)) (node (lf 4094074909) (lf 783720898397323308) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 8707538817509052563464) (lf 15101321431) (lf 15101321431)) (lf 136905641238713)) (node (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 9372080995515052818484) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 12349177868) (lf 16040927463) (lf 16040927463)) (lf 3211559)) (node (node (lf 103915460010125) (lf 131953610063926) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 138001058430984) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823917) (lf 91269531746326) (lf 132507057823917) (lf 132507057823917)) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260774) (lf 136352864600136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523156041) (lf 1130534357749841932) (lf 44535523156041) (lf 44535523156041)) (node (lf 110620845065368920025317422) (lf 8707610890496253411364) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1006739467) (lf 1080971123422527516) (lf 1006739467) (lf 1006739467)) (node (lf 135801968418983) (lf 1144000075715428380) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967241) (lf 1130537660042870852) (lf 8120967241) (lf 8120967241)) (node (lf 1135041812513980596) (lf 134153707094086) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286173) (lf 112161125466188) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 1116987273641623596) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 8707754990291166740488) (lf 1876131) (lf 1876131)) (lf 114852565098911132447113276)) (node (node (lf 1384489) (lf 100067101294636) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 8855355999663247949896) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 12349194254) (lf 132506789404873) (lf 132506789404873)) (lf 3440961))) (node (node (node (lf 2483134469) (lf 136350381572163) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 16912449614) (lf 1466419) (lf 1466419)) (node (lf 131956429430988) (lf 1130494775867523092) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856946257) (lf 882806693175001126) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112711552835717) (lf 1134999476013858856) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184565) (lf 9150449844055423057960) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056415) (lf 1130533264412213352) (lf 2056415) (lf 2056415)) (lf 140204444672231)) (node (node (lf 1843357) (lf 136350381572180) (lf 1843357) (lf 1843357)) (node (lf 106115624304824) (lf 7896125293534955274286) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852630117) (lf 6124958620587021942796) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 128104447402121) (lf 112161863598126) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 963882476215369804) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063144) (lf 8560036929110215540756) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3539277))) (node (node (node (lf 1105927) (lf 13691543628) (lf 1105927) (lf 1105927)) (node (lf 101716973740181) (lf 139653010145376) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1130534358420930582) (lf 1761367) (lf 1761367)) (node (lf 132507124990160) (lf 135251071254566) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14161191059) (lf 900815593925050414) (lf 14161191059) (lf 14161191059)) (node (lf 1564843) (lf 1080956277062484008) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 76974940848136) (lf 15101305037) (lf 15101305037)) (lf 9150697582724241866934)) (node (node (lf 99517413531813) (lf 1144052856904466556) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907571875973) (lf 9150449850652492824628) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 9076473701182937939980) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391773)) (node (node (lf 11745452171) (lf 123157382692916) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 1144050653250650196) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 8707908119275567382548) (lf 68727060930637) (lf 68727060930637)) (lf 3490145))) (node (node (node (lf 13355835527) (lf 16107044931) (lf 13355835527) (lf 13355835527)) (node (lf 1499191) (lf 783712102304301084) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1130537658029604902) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727597867093) (lf 7674737355146901635140) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 98966516703364) (lf 963870386754863158) (lf 98966516703364) (lf 98966516703364)) (node (lf 8389107741) (lf 8264952087519248678956) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 8707601867903835865096) (lf 1827031) (lf 1827031)) (lf 1121531563521933496)) (node (node (lf 88859811084653856798556166) (lf 139648446742556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 9150548930943806783542) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 107761535320076) (lf 16577847527) (lf 16577847527)) (lf 3309867)) (node (node (lf 1062952877763674276) (lf 109964048269376) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 1130531058946473992) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 12349259798) (lf 139104127590605) (lf 139104127590605)) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 8781505959233624260750) (lf 13690896460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 1130485979371716622) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058031) (lf 1107986674409717796) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11476787339) (lf 819747502097350696) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925158) (lf 9298275991627431346204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449786155080) (lf 1130531063107223622) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 69827109511255) (lf 129756331606096) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020038606860) (lf 1144026468625399884) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 7527082325669036064814) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 8707800026287440527368) (lf 1892515) (lf 1892515)) (lf 1139548161054572732)) (node (node (lf 2751782921) (lf 11543363628) (lf 2751782921) (lf 2751782921)) (node (lf 7047094345) (lf 1080973869248577608) (lf 7047094345) (lf 7047094345)) (node (lf 128108608430249) (lf 130851414065166) (lf 128108608430249) (lf 128108608430249)) (lf 3178821))) (node (node (node (lf 4630814725) (lf 11275624488) (lf 4630814725) (lf 4630814725)) (node (lf 16308936883) (lf 16107044948) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 1130517865612050452) (lf 14430134419) (lf 14430134419)) (node (lf 7584211025) (lf 7305793449980110340134) (lf 7584211025) (lf 7584211025))) (node (node (lf 918828891447050372) (lf 819749701120606252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1116998273120780468) (lf 900812290088566824) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1126021967398977738) (lf 16846225512) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 136905775440055)) (node (node (lf 303139) (lf 1117010366271782998) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 9371864819434403758126) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 6051198665889813790732) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 128105521160329) (lf 123156980039726) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560226109437932765320) (lf 117653516222542) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052578913616040) (lf 1044936278552674324) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211601))) (node (node (node (lf 4764803079) (lf 639043) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447573) (lf 138555109113976) (lf 103916265447573) (lf 103916265447573)) (node (lf 65427317907527) (lf 10067337238) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986913395) (lf 13154844740) (lf 7986913395) (lf 7986913395))) (node (node (lf 1220629) (lf 819754099167117364) (lf 1220629) (lf 1220629)) (node (lf 2056363) (lf 1134999473396285480) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 828743704423596040) (lf 14832738461) (lf 14832738461)) (lf 66528440393833)) (node (node (lf 99517413499013) (lf 98966515908636) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026930679425286276) (lf 9298059832039456702516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 7305649320498383061004) (lf 7047274567) (lf 7047274567)) (lf 3522845)) (node (node (lf 3020251173) (lf 139650057355316) (lf 3020251173) (lf 3020251173)) (node (lf 100344237589254090412032012) (lf 9298276037806919712880) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 6125057705276382412822) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 16644595832) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11437512784544503578646) (lf 7379508363183486566428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120885333) (lf 138001998348358) (lf 8120885333) (lf 8120885333)) (node (lf 112434676557187077582389332) (lf 114362363281476) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429642899) (lf 105564055699520) (lf 14429642899) (lf 14429642899)) (node (lf 16980123837) (lf 9298023798844391161900) (lf 16980123837) (lf 16980123837)) (node (lf 15101321425) (lf 8707610875103090622472) (lf 15101321425) (lf 15101321425)) (lf 1024123)) (node (node (lf 96218610196615) (lf 100066832859176) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453701) (lf 918839882737614912) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 108861046964236) (lf 16577781927) (lf 16577781927)) (lf 3244337)) (node (node (lf 1062952877763625100) (lf 117660629778496) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707800064226900869260) (lf 1130538755527983112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167116) (lf 107762206408726) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342703))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 7449468943) (lf 139650862661696) (lf 7449468943) (lf 7449468943)) (node (lf 61028331806791) (lf 1130494775330652172) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298240007367613317292) (lf 127553416003606) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 92368171745412) (lf 17046683715) (lf 92368171745412) (lf 92368171745412)) (node (lf 135802102669491) (lf 900805693018800156) (lf 135802102669491) (lf 135802102669491)) (node (lf 712777) (lf 138005085356148) (lf 712777) (lf 712777)) (node (lf 139104664576181) (lf 135253084520516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870385950048390) (lf 963880282359513160) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091053) (lf 9298077842039919706156) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 7305793433487435923464) (lf 942183) (lf 942183)) (lf 2056435)) (node (node (lf 100617059360903) (lf 11274977320) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 1116998268757901376) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807751488355205487820872) (lf 8559955861018387841038) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408183))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834159) (lf 138552156323916) (lf 7583834159) (lf 7583834159)) (node (lf 12396716473473078755400) (lf 1130531059349127182) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9372026984762366017710) (lf 8560181053094384680996) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 42334217805837) (lf 918841537642201128) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115288719541) (lf 7379508369780556333096) (lf 106115288719541) (lf 106115288719541)) (node (lf 104576584825608356753915930) (lf 16845946950) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975162455) (lf 129757942218856) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 103914386137229) (lf 138551552344142) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325175) (lf 9297978763947629002798) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 129751499767816) (lf 1990819) (lf 1990819)) (lf 14093884496544365527102)) (node (node (lf 57727112224777) (lf 136350985551916) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 9371909869724328706120) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 828752501322055700) (lf 136904835899561) (lf 136904835899561)) (lf 3342661))) (node (node (node (lf 10000375941) (lf 12080930868) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 1130538756333289492) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107241) (lf 108862791794726) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9961593105863866925062) (lf 1080958479508570156) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 417835) (lf 9371846801737359360040) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 1130538762373087342) (lf 6510321693) (lf 6510321693)) (lf 140204310323415)) (node (node (lf 1400995) (lf 1117024659922944112) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 9372026949020989390894) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 7674512144379207122956) (lf 15638241445) (lf 15638241445)) (lf 3195149)) (node (node (lf 1044936279962468488) (lf 100067638165556) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7181279307) (lf 1144050653250650190) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 8560172037099036901396) (lf 15906726059) (lf 15906726059)) (lf 3359067))) (node (node (node (lf 4765048839) (lf 14362632278) (lf 4765048839) (lf 4765048839)) (node (lf 134702322458773) (lf 7527028272577902870556) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 138001058676774) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880243) (lf 13960151120) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 1008905283517022260) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575901) (lf 9372026945722454507560) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 8707529810309797806088) (lf 8523620447) (lf 8523620447)) (lf 136905775554793)) (node (node (lf 8412490009117514285188) (lf 10469621788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 1116991671688134708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 8707610877302113878028) (lf 7986798663) (lf 7986798663)) (lf 3309861)) (node (node (lf 59926403915789) (lf 12214501430) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 1130481580922486792) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 7305658333195195957270) (lf 130307900154029) (lf 130307900154029)) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3277175) (lf 1138821) (lf 1138821)) (node (lf 131403384971407) (lf 117661166649416) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465414) (lf 1130517865075179532) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 135249997512726) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 109962438189190) (lf 864780749122306076) (lf 109962438189190) (lf 109962438189190)) (node (lf 135802102669479) (lf 85767544750108) (lf 135802102669479) (lf 135802102669479)) (node (lf 794709) (lf 1130531062973005892) (lf 794709) (lf 794709)) (node (lf 1135043461982863588) (lf 127556637229126) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 172041) (lf 1144024267454660680) (lf 172041) (lf 172041)) (node (lf 4362592311) (lf 1135001672419491884) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 107761266884616) (lf 1925349) (lf 1925349)) (lf 14020088513050675347516)) (node (node (lf 8486285992611741450374) (lf 139649252048936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 9372062987713613070400) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487591464) (lf 891813890819145742) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 7583834153) (lf 15033172046) (lf 7583834153) (lf 7583834153)) (node (lf 132506252353737) (lf 1130538755930636302) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144045712696983726) (lf 8707908128071660404772) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112710479093899) (lf 1080971124227833896) (lf 112710479093899) (lf 112710479093899)) (node (lf 136902151184567) (lf 9150404808059149271080) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056413) (lf 1130537660848177232) (lf 2056413) (lf 2056413)) (node (lf 140204444672243) (lf 134156257230956) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1564815) (lf 123158389325908) (lf 1564815) (lf 1564815)) (node (lf 1581121) (lf 8855337970971087274030) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 5460875833932270125068) (lf 7852597349) (lf 7852597349)) (lf 1148555359906676926)) (node (node (lf 128104447402149) (lf 100067235512366) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 1117004865827618892) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 90169885884436) (lf 132506789159081) (lf 132506789159081)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 13423108168) (lf 13221666949) (lf 13221666949)) (node (lf 11363716799950764785684) (lf 131956428636256) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5704818709) (lf 1130511268676403222) (lf 5704818709) (lf 5704818709)) (node (lf 1085498367919587536) (lf 8707908129171172032550) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 95667109314694) (lf 810743601377476654) (lf 95667109314694) (lf 95667109314694)) (node (lf 1548459) (lf 9150503887250951602216) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 16846340214) (lf 8389369933) (lf 8389369933)) (lf 9372063017957968363734)) (node (node (lf 88255274378863047984037892) (lf 1135043456478969976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 7527136372163099492404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 9076464693983683182604) (lf 16443547845) (lf 16443547845)) (lf 3326223)) (node (node (lf 11745468587) (lf 12080234548) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 1117024657037197396) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 108861583835156) (lf 1941613) (lf 1941613)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 15033172035) (lf 13355786375) (lf 13355786375)) (node (lf 9002839869819446395028) (lf 7379472334386467536924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 1130531060959739942) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727597867123) (lf 15973417070) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 98966516703378) (lf 864791194952532022) (lf 98966516703378) (lf 98966516703378)) (node (lf 8389107765) (lf 9297942734051098345516) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 82472499068936) (lf 17114603743) (lf 17114603743)) (lf 136905708437736)) (node (node (lf 30239724216359) (lf 131951865233436) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044231) (lf 900819986669961270) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 7305793435686459179020) (lf 16577798375) (lf 16577798375)) (lf 3260711)) (node (node (lf 130304812884133) (lf 136351656640566) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 1130511267736879112) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091597) (lf 882806692101259286) (lf 139104396091597) (lf 139104396091597)) (lf 3391851)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 1071952929991475342) (lf 138551887888456) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412365) (lf 1130537656284774412) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735787) (lf 91270471270436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2885787659) (lf 1134996726765027356) (lf 2885787659) (lf 2885787659)) (node (lf 135801968418967) (lf 1080949679992766492) (lf 135801968418967) (lf 135801968418967)) (node (lf 794697) (lf 1130538759554515012) (lf 794697) (lf 794697)) (node (lf 1135043461982748852) (lf 8707908152260916215888) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10478020865789331144716) (lf 112163272949836) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341879) (lf 1144008871808499756) (lf 8523341879) (lf 8523341879)) (node (lf 1925351) (lf 9002902895471056437256) (lf 1925351) (lf 1925351)) (lf 139104664527037)) (node (node (lf 2751782949) (lf 105564659515436) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 109956800561224) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 108861181181966) (lf 132506789404841) (lf 132506789404841)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 10940022812) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 17046683726) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430984) (lf 138001058529300) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584211053) (lf 936849888703545382) (lf 7584211053) (lf 7584211053))) (node (node (lf 112711552966797) (lf 1144006675268616232) (lf 112711552966797) (lf 112711552966797)) (node (lf 136901614280873) (lf 9298023796645367906344) (lf 136901614280873) (lf 136901614280873)) (node (lf 1728715) (lf 1130534363923857512) (lf 1728715) (lf 1728715)) (lf 140204444672215)) (node (node (lf 1843393) (lf 136352529055828) (lf 1843393) (lf 1843393)) (node (lf 565315) (lf 8855355985369596788782) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 7305550241306580729868) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 101716168319113) (lf 11677581358) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035209) (lf 1117004865827668044) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855486620552901755048) (lf 9002758786880050085908) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359055))) (node (node (node (lf 1006706695) (lf 13690830915) (lf 1006706695) (lf 1006706695)) (node (lf 99517816152213) (lf 136355548954736) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667591) (lf 1130537656955863062) (lf 7986667591) (lf 7986667591)) (node (lf 132507124957392) (lf 891820490707484740) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12013723795) (lf 1080959579020197934) (lf 12013723795) (lf 12013723795)) (node (lf 2056383) (lf 963862685006069800) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 78074452492296) (lf 16980386013) (lf 16980386013)) (lf 9372063017957162926262)) (node (node (lf 95119098552453) (lf 92369446043676) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878649893058) (lf 9298023803242437673012) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 82472767504396) (lf 1892455) (lf 1892455)) (lf 3440925)) (node (node (lf 15772016811) (lf 131953475846196) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 1144052852273938516) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 127553281785876) (lf 68727060930605) (lf 68727060930605)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 16107724912) (lf 11208417415) (lf 11208417415)) (node (lf 65424633159703) (lf 783712102706954268) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 1130538757541249062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867061) (lf 8560181070686570725444) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 9371756731943835041836) (lf 12953559221) (lf 12953559221)) (node (lf 2089183) (lf 90169080578056) (lf 2089183) (lf 2089183)) (lf 136905708339384)) (node (node (lf 88859811120682653817520134) (lf 94569274638376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 7527172407557188288576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 8560181039900245147660) (lf 16040911047) (lf 16040911047)) (lf 3457325)) (node (node (lf 1062944631225090188) (lf 112163071557696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 1130533257969762312) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 7305793441184017317910) (lf 139104127590573) (lf 139104127590573)) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 3154485289) (lf 117661435084876) (lf 3154485289) (lf 3154485289)) (node (lf 62128917192783) (lf 1130494775464869902) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735727) (lf 12349374500) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13624270987) (lf 900812295390167080) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 7084324435803647606824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 1130533262130511942) (lf 778333) (lf 778333)) (node (lf 69827109511223) (lf 130855843250256) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663780156267462668) (lf 10939433038) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 9297969756748374245422) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 114358336749576) (lf 1990891) (lf 1990891)) (lf 1139548160517701820)) (node (node (lf 7046766631) (lf 11543412780) (lf 7046766631) (lf 7046766631)) (node (lf 5436416009) (lf 1117002666804412488) (lf 5436416009) (lf 5436416009)) (node (lf 136905372803301) (lf 135249460641806) (lf 136905372803301) (lf 136905372803301)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 16643981396) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 1130531059751780372) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 7674728331454972461094) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828892453707914) (lf 864785697394393132) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1116994424628740264) (lf 7896107275837910876200) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810525) (lf 1130534364192292972) (lf 1810525) (lf 1810525)) (lf 136905775308983)) (node (node (lf 319523) (lf 1135024764781297750) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 1080959575597367342) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 6124985642184786214924) (lf 6778560549) (lf 6778560549)) (lf 3178761)) (node (node (lf 828755251310133384) (lf 131953073193006) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044945627757707400) (lf 131948912214094) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 1098979474081218580) (lf 7449976939) (lf 7449976939)) (lf 3244369))) (node (node (node (lf 2617368583) (lf 1597518) (lf 2617368583) (lf 2617368583)) (node (lf 134702859493557) (lf 139654620758136) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 16845553686) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 936857586492899398) (lf 16577896691) (lf 16577896691))) (node (node (lf 3557007381) (lf 864790095440904244) (lf 3557007381) (lf 3557007381)) (node (lf 1126004373065187498) (lf 8855401018067335692328) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980353181) (lf 7231790284410349322248) (lf 16980353181) (lf 16980353181)) (lf 8121147509)) (node (node (lf 125906229502117) (lf 100066027552796) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 9371846808334429126708) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 8707601870102859120652) (lf 7047274535) (lf 7047274535)) (lf 3178789)) (node (node (lf 4094009381) (lf 105565330604086) (lf 4094009381) (lf 4094009381)) (node (lf 100344827885064449117683724) (lf 137997836312584) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091627) (lf 7305649325995941199894) (lf 139104396091627) (lf 139104396091627)) (lf 3260771))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (node (lf 11437512780695877238806) (lf 9371756723147742019612) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 712789) (lf 138002669437008) (lf 712789) (lf 712789)) (node (lf 112434676557187077582389300) (lf 127556503011396) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 118209782145171) (lf 963875884313002048) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 7527172396562072010796) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 91268592222216) (lf 15101305041) (lf 15101305041)) (lf 1040507)) (node (node (lf 127005338443943) (lf 105564391079976) (lf 127005338443943) (lf 127005338443943)) (node (lf 4899528773) (lf 9298077853035035983936) (lf 4899528773) (lf 4899528773)) (node (lf 15503777959) (lf 114358605185036) (lf 15503777959) (lf 15503777959)) (lf 3309873)) (node (node (lf 1433647) (lf 123158187999296) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 16845438984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167084) (lf 7674737329858134196246) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3309941) (lf 286725) (lf 286725)) (node (lf 61026049777679) (lf 112163608428616) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523106831) (lf 138001058463756) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 129752439291926) (lf 1957999) (lf 1957999))) (node (node (lf 109960357789828) (lf 774708756574732316) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091751) (lf 9298059818845317169180) (lf 105015777091751) (lf 105015777091751)) (node (lf 991319) (lf 138005219573878) (lf 991319) (lf 991319)) (node (lf 139104933028069) (lf 8560226107782356140102) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1543675913) (lf 1080973874818842696) (lf 1543675913) (lf 1543675913)) (node (lf 16980091037) (lf 9371864818334892130348) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 7674728314962298044424) (lf 942187) (lf 942187)) (lf 2056427)) (node (node (lf 127005875364007) (lf 123156577386536) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 1135012667535818816) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487820840) (lf 82472901722126) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424567))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 4362444841) (lf 139651667968076) (lf 4362444841) (lf 4362444841)) (node (lf 123709085556937) (lf 1130533258372415502) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796782) (lf 8707755005684329529380) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887652997285959254020) (lf 107213658685480) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 101717107974313) (lf 810740297540993064) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827037) (lf 1130531063778312272) (lf 1827037) (lf 1827037)) (node (lf 69826975162423) (lf 130857453863016) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 990895282651824268) (lf 139651063988302) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564847) (lf 9371765740242601426990) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 130851011411976) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 115457101795695841518534718)) (node (node (lf 7046766601) (lf 138550008840236) (lf 7046766601) (lf 7046766601)) (node (lf 110514274869385) (lf 9372062992111659581512) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474212521) (lf 7231862348601457147924) (lf 128108474212521) (lf 128108474212521)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 12215148598) (lf 11074117765) (lf 11074117765)) (node (lf 64324987412517) (lf 136353804124246) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820741) (lf 16845537300) (lf 6241820741) (lf 6241820741)) (node (lf 132507192107217) (lf 8560226090190170095654) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1216014783430647814) (lf 1116987276527599660) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 94905178124558540946620442) (lf 918826688195428392) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820749) (lf 16846274670) (lf 6241820749) (lf 6241820749)) (lf 140204310323383)) (node (node (lf 1466531) (lf 1135039058432458864) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 9298276001523035996206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 8559955859918876213260) (lf 16443613413) (lf 16443613413)) (lf 3244301)) (node (node (lf 1044936279962452104) (lf 105565196386356) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772262603) (lf 1144052852273938510) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 107762072190996) (lf 16040943819) (lf 16040943819)) (lf 3473755))) (node (node (node (lf 9597689991) (lf 14362001475) (lf 9597689991) (lf 9597689991)) (node (lf 6936804533563976614036) (lf 756690504942682140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 1130511269750145062) (lf 122609976533143) (lf 122609976533143)) (node (lf 16309182643) (lf 1062977067757174888) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626117) (lf 1116991674574110772) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389140541) (lf 9372062974519473537064) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 9076464691784659927048) (lf 8523604055) (lf 8523604055)) (lf 136905775554745)) (node (node (lf 8412526037914533249156) (lf 10469670940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 1135006070466052148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 91268860657676) (lf 7986798631) (lf 7986798631)) (lf 3326245)) (node (node (lf 90673421238057828838834188) (lf 117659958689846) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 1130484879457419272) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 8560036930209727168534) (lf 139104396091621) (lf 139104396091621)) (lf 3260777)))) (node (node (node (node (lf 1204357) (lf 3342711) (lf 1204357) (lf 1204357)) (node (lf 131403384938639) (lf 123158724870216) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465358) (lf 1130531059214909452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61030076637231) (lf 828753601907441700) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 109962438189188) (lf 900827138327379996) (lf 109962438189188) (lf 109962438189188)) (node (lf 135802102669463) (lf 1080949679992717340) (lf 135802102669463) (lf 135802102669463)) (node (lf 696393) (lf 1130533261996294212) (lf 696393) (lf 696393)) (node (lf 9298276040563618513076) (lf 129755660517446) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 153933104447496) (lf 1144024269602144328) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362592303) (lf 1144008871808450604) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 7674737322161552801800) (lf 1990885) (lf 1990885)) (lf 14020088513050675216444)) (node (node (lf 8486322021408760414342) (lf 95669054717996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416069) (lf 9372081002112122585152) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205353373736) (lf 936849887092932622) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 1369129474180087848) (lf 16107044942) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 123159329734856) (lf 16845488142) (lf 123159329734856) (lf 123159329734856)) (node (lf 1974385) (lf 9003056033251550101540) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049477) (lf 1116985077504344104) (lf 95118293049477) (lf 95118293049477)) (node (lf 136901614297257) (lf 7379562412976084877352) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827027) (lf 1130538760359821392) (lf 1827027) (lf 1827027)) (node (lf 136905775538391) (lf 135255768875116) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 122058542596238) (lf 131952334995540) (lf 122058542596238) (lf 122058542596238)) (node (lf 175926223028284) (lf 9371846805035894243374) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258181) (lf 5534662810227242549260) (lf 7047258181) (lf 7047258181)) (lf 9408965512754617893054)) (node (node (lf 101716168335497) (lf 105564793733166) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035269) (lf 1135019264605536332) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 7305658332095684329492) (lf 136904835670185) (lf 136904835670185)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 13422362691) (lf 13221798021) (lf 13221798021)) (node (lf 11363716799950764670996) (lf 136354475212896) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7852433429) (lf 1130512368188047382) (lf 7852433429) (lf 7852433429)) (node (lf 132507124990184) (lf 127554489745446) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10134659219) (lf 864786796906020910) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 9298077839840896450600) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 5460866824533992112136) (lf 6241755165) (lf 6241755165)) (lf 9372063017957968363702)) (node (node (lf 88255274414891845003001860) (lf 1144050655733727352) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 864790089736650804) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 81373255860236) (lf 16443547813) (lf 16443547813)) (lf 3408153)) (node (node (lf 11611234443) (lf 12080283700) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1135039055815114836) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 8560226080294565445652) (lf 68727060930667) (lf 68727060930667)) (lf 3375457))) (node (node (node (lf 10134610055) (lf 15033983072) (lf 10134610055) (lf 10134610055)) (node (lf 9002857884217955877012) (lf 6715398554930970476572) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 1130533259983028262) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306159701) (lf 16376070260) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 98966046916740) (lf 918834390481076278) (lf 98966046916740) (lf 98966046916740)) (node (lf 4094009373) (lf 9371729710346070769708) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 828752500516749320) (lf 1843423) (lf 1843423)) (lf 1121531563521933496)) (node (node (lf 88858040197222780681601030) (lf 136349911810076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035945575462789314) (lf 7896107283534492270646) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 8560172032700990390284) (lf 15638257863) (lf 15638257863)) (lf 3309863)) (node (node (lf 130303739076749) (lf 138550679928886) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1130512367248523272) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091565) (lf 891813891356016662) (lf 139104396091565) (lf 139104396091565)) (lf 3457387)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 1071961176664260750) (lf 139651399532616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843434573) (lf 1130538755796418572) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090799) (lf 1044936279626416164) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9597722763) (lf 774711505823563816) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 1116978477548601372) (lf 135801968320663) (lf 135801968320663)) (node (lf 991329) (lf 16845930564) (lf 991329) (lf 991329)) (node (lf 2023543) (lf 9003056057440805912656) (lf 2023543) (lf 2023543))) (node (node (lf 10478164980977407000588) (lf 1135019269370642508) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341871) (lf 9298276000423524368428) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 108860778528776) (lf 1990887) (lf 1990887)) (lf 1139548161054703836)) (node (node (lf 22542605918217) (lf 109962706092076) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899512329) (lf 1080973869248528456) (lf 4899512329) (lf 4899512329)) (node (lf 136904835915977) (lf 114358739402766) (lf 136904835915977) (lf 136904835915977)) (lf 3522881))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 2483200005) (lf 2483200005)) (node (lf 12282405043) (lf 14362001492) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1130511268542185492) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 1044936279760633894) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 774704907278172292) (lf 783720904101576748) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 136902151184553) (lf 7527172394363048755240) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056403) (lf 1130537662458789992) (lf 2056403) (lf 2056403)) (lf 140204444672183)) (node (node (lf 15033958556) (lf 138549404860500) (lf 15033958556) (lf 15033958556)) (node (lf 581699) (lf 9150503890549486485550) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 8707502790911056789516) (lf 7315693605) (lf 7315693605)) (lf 3449251)) (node (node (lf 128105521160357) (lf 11677630510) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044949476249747652) (lf 1135019264605585484) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150634525732254580904) (lf 91269397528596) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457359))) (node (node (node (lf 1543577607) (lf 13691805772) (lf 1543577607) (lf 1543577607)) (node (lf 134702322573461) (lf 138554572243056) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839052823) (lf 1130538756467507222) (lf 5839052823) (lf 5839052823)) (node (lf 132506990739664) (lf 936856486981271620) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14161207443) (lf 1135002774548742190) (lf 14161207443) (lf 14161207443)) (node (lf 1466539) (lf 1080956277062533160) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 6051198663690790535176) (lf 15101304989) (lf 15101304989)) (lf 9372058511608756486326)) (node (node (lf 125905692598437) (lf 94568469331996) (lf 125905692598437) (lf 125905692598437)) (node (lf 918844288368394372) (lf 900818887158333492) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449944167) (lf 828752500785184780) (lf 7449944167) (lf 7449944167)) (lf 3473693)) (node (node (lf 8633859947400709554314) (lf 136351522422836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 9371954913417183887446) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 129752305074196) (lf 62129722466349) (lf 62129722466349)) (lf 3539297))) (node (node (node (lf 13355901063) (lf 16644333688) (lf 13355901063) (lf 13355901063)) (node (lf 11437260579116744491030) (lf 9297942725255005323292) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510272597) (lf 16845684774) (lf 6510272597) (lf 6510272597)) (node (lf 66528305913909) (lf 108864805060676) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5838921751) (lf 1135007172595253302) (lf 5838921751) (lf 5838921751)) (node (lf 12953559213) (lf 7379562415175108132908) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 828753600028393480) (lf 1843297) (lf 1843297)) (lf 136905574121656)) (node (node (lf 88859811120685952352403462) (lf 95668786282536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 900825484228100160) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 8707754992490189996044) (lf 16040911015) (lf 16040911015)) (lf 3178801)) (node (node (lf 1062952877763674252) (lf 12885540928) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132676) (lf 1130534357481406472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 7674728322658879438870) (lf 130307497500845) (lf 130307497500845)) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 4362461229) (lf 123158993305676) (lf 4362461229) (lf 4362461229)) (node (lf 62128917192781) (lf 138001058480142) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 7305793448880598712356) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624500363) (lf 900827139132686376) (lf 13624500363) (lf 13624500363)) (node (lf 9076626847213796245654) (lf 7379472340983537303592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 1130534361642156102) (lf 761931) (lf 761931)) (node (lf 66528440148023) (lf 134154378182736) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10537312397) (lf 13086916686) (lf 10537312397) (lf 10537312397)) (node (lf 17114341567) (lf 7379517380278345973806) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 8707908112678497615880) (lf 1925315) (lf 1925315)) (lf 9335178535360133824700)) (node (node (lf 57727112241161) (lf 117659287601196) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 1144024264971288648) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 8559964871516177481748) (lf 132506789388489) (lf 132506789388489)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 11544059948) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 16912449620) (lf 16308953267) (lf 16308953267)) (node (lf 1089988771729391762) (lf 1130533258775068692) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7584194665) (lf 8560172046994641551398) (lf 7584194665) (lf 7584194665))) (node (node (lf 7527046286980775231620) (lf 94568939372588) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1116998273120780456) (lf 8855337967672552390696) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510321749) (lf 1130537662727225452) (lf 6510321749) (lf 6510321749)) (lf 140204310421719)) (node (node (lf 352291) (lf 1144031964036055126) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 1135002771931119662) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 828743704692031500) (lf 15906709733) (lf 15906709733)) (lf 3211529)) (node (node (lf 1044936279962468516) (lf 136351119769646) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044949476249747592) (lf 136347495596110) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 109412288176133265261412394) (lf 12349243412) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3293521))) (node (node (node (lf 4764852231) (lf 1335380) (lf 4764852231) (lf 4764852231)) (node (lf 101716973625493) (lf 139654889193596) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 1130494776941264932) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 1071965575314260038) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704491029) (lf 918841538447507508) (lf 5704491029) (lf 5704491029)) (node (lf 1548349) (lf 9150548923247225389096) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 7305577260705321746440) (lf 1826911) (lf 1826911)) (lf 8121147497)) (node (node (lf 125905692565637) (lf 105563585773596) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 918833285265195060) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 90169349013516) (lf 7986864231) (lf 7986864231)) (lf 3195173)) (node (node (lf 3020201997) (lf 109963377180726) (lf 3020201997) (lf 3020201997)) (node (lf 100344827939109294114947084) (lf 138004682096667) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 9076536757075279380502) (lf 132507057873101) (lf 132507057873101)) (lf 3309923))) (node (node (node (lf 9740205152082650513412) (lf 16912449603) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11437512784544503480342) (lf 7379562406379015110684) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120967255) (lf 138004280049768) (lf 8120967255) (lf 8120967255)) (node (lf 112434528969722038816768052) (lf 129755526299716) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 1080969474624847936) (lf 12282159239) (lf 12282159239)) (node (lf 12685058205) (lf 900814488709169196) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095056) (lf 1044936277747367944) (lf 123709958095056) (lf 123709958095056)) (lf 1007723)) (node (node (lf 100616656707719) (lf 109962437656616) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259987013) (lf 1116998268757852224) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391797)) (node (node (lf 3154468903) (lf 131954281152576) (lf 3154468903) (lf 3154468903)) (node (lf 8707854107422429315212) (lf 1130481581190922252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 108861718052886) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178869))))) (node (node (node (node (node (lf 90119) (lf 3342709) (lf 90119) (lf 90119)) (node (lf 96218744414351) (lf 13422411848) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806735) (lf 1130511268005314572) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 130851950936086) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 900812293645844612) (lf 810737553593761820) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802505339063) (lf 9371846795140289593372) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510256201) (lf 2056376) (lf 6510256201) (lf 6510256201)) (node (lf 139104933028021) (lf 114362497499206) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 188437) (lf 1117002669690388552) (lf 188437) (lf 188437)) (node (lf 9298023808193998979228) (lf 1080958476085739564) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 106994141370981130044981282) (lf 8560172030501967134728) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2072701)) (node (node (lf 6715398561535624495238) (lf 131952670539816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028807) (lf 1144019866924777536) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 91268994875406) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 7583670313) (lf 688206) (lf 7583670313) (lf 7583670313)) (node (lf 132505178579145) (lf 1130534357884059662) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374702) (lf 108862657576996) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9887797121270128132100) (lf 1008898686447255592) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136901614297269) (lf 7896026211044618059816) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810643) (lf 1130533262801600592) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 134155988795496) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1237135) (lf 117658683621460) (lf 1237135) (lf 1237135)) (node (lf 17114325167) (lf 7527172397661583638574) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 134149546344456) (lf 1876069) (lf 1876069)) (lf 1148555360443678942)) (node (node (lf 101716168335525) (lf 139649520484396) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035271) (lf 9372081006510169096264) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 8707601874500905631764) (lf 136905372803273) (lf 136905372803273)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 12886237248) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 138552827412566) (lf 64324987297813) (lf 64324987297813)) (node (lf 6241820693) (lf 1130494776001740822) (lf 6241820693) (lf 6241820693)) (node (lf 132507192074449) (lf 9002947947960004640806) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745222795) (lf 1135001675037114412) (lf 11745222795) (lf 11745222795)) (node (lf 1564861) (lf 918826688598081576) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 1130538762775740532) (lf 8389369941) (lf 8389369941)) (lf 140204310192311)) (node (node (lf 29140078370853) (lf 1135039060579942512) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 8707529812508821061644) (lf 15906676933) (lf 15906676933)) (lf 3293453)) (node (node (lf 3154485291) (lf 109963242962996) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 1080981565829988436) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 7674737328758622568468) (lf 16040943787) (lf 16040943787)) (lf 3490139))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424759972) (lf 9371702679952213475356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1130512369261789222) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 15570763880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733704834072708) (lf 1135006073083625524) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074925) (lf 6715398563727063498796) (lf 4094074925) (lf 4094074925)) (node (lf 8523604047) (lf 81372987424776) (lf 8523604047) (lf 8523604047)) (lf 136905775456441)) (node (node (lf 8412526040113556504708) (lf 117658213859356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 9150666023434607001652) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1062950676525318156) (lf 6912794663) (lf 6912794663)) (lf 3162407)) (node (node (lf 130303739125925) (lf 123157516910646) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 1130494775062216712) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 9076545764274534137878) (lf 132507057823949) (lf 132507057823949)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 855780147877691534) (lf 131954818023496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1712209) (lf 1130533258238197772) (lf 1712209) (lf 1712209)) (node (lf 69826438094895) (lf 7305658340891777351716) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1138699) (lf 89620667334684) (lf 1138699) (lf 1138699)) (node (lf 100617327796375) (lf 1116978477548552220) (lf 100617327796375) (lf 100617327796375)) (node (lf 991317) (lf 1130534361507938372) (lf 991317) (lf 991317)) (node (lf 1135043461982863540) (lf 130855172161606) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 237595) (lf 112163272900684) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 1080958476085788716) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 8560181037701221892104) (lf 1876163) (lf 1876163)) (lf 14020088513050138345532)) (node (node (lf 8486322024707295297670) (lf 98967589650476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 918844280381472840) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 1071957875914293262) (lf 136905372803303) (lf 136905372803303)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 1369155862459154472) (lf 16643981390) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 131955422757064) (lf 1130485979774369812) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946281) (lf 127554355527716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112710479093893) (lf 1116999921246863400) (lf 112710479093893) (lf 112710479093893)) (node (lf 106115288703145) (lf 864783493069537320) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827019) (lf 16846028880) (lf 1827019) (lf 1827019)) (lf 136905775538359)) (node (node (lf 1581213) (lf 131954482479188) (lf 1581213) (lf 1581213)) (node (lf 12953559225) (lf 918829987132964910) (lf 12953559225) (lf 12953559225)) (node (lf 7047258149) (lf 6051171644292049518604) (lf 7047258149) (lf 7047258149)) (lf 3187075)) (node (node (lf 128105521160359) (lf 109962840309806) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912455598217) (lf 1144026463994495052) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 7674593213570546450452) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490125))) (node (node (node (lf 7231862348606289805445) (lf 13423370312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973740197) (lf 138553498501216) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 1130531059885998102) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 130853024677926) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 900815587817930787) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 9371864816135868874792) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 5534653800828964536328) (lf 8389369885) (lf 8389369885)) (lf 9372063017957968232630)) (node (node (lf 88255274414894044026257412) (lf 1144052854756982908) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 864790090139303988) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 7305586270103599759372) (lf 15369543845) (lf 15369543845)) (lf 3375389)) (node (node (lf 15772000427) (lf 117659824472116) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1135043453861691476) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 114359142055956) (lf 68726792478797) (lf 68726792478797)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 16107462768) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424645268) (lf 7084333436405832597532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 1130534359494672422) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329415253) (lf 16510287990) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810733704834072708) (lf 100066497560630) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107757) (lf 810742496161595436) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 7305649318299359805448) (lf 17114587351) (lf 17114587351)) (lf 136905708437688)) (node (node (lf 88859811120685952419553314) (lf 138548935098396) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 963880284776317062) (lf 1080963973643927606) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 8707745985290935238668) (lf 15638257831) (lf 15638257831)) (lf 3326247)) (node (node (lf 846771849111306380) (lf 139650191573046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 1130517864806744072) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057627309) (lf 1044936278686892054) (lf 132507057627309) (lf 132507057627309)) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 1071961176664227982) (lf 13690847308) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750412361) (lf 16845471756) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 1062950678135930916) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624254603) (lf 810740302842593320) (lf 13624254603) (lf 13624254603)) (node (lf 7010591510958326464662) (lf 1144000075715477532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 991305) (lf 1130517868967493702) (lf 991305) (lf 991305)) (node (lf 69827109511283) (lf 127557308317776) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10478164998020038606868) (lf 1144026466477916236) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 9372062976718496792620) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 8560226073697495678984) (lf 1892547) (lf 1892547)) (lf 1139548161054703804)) (node (node (lf 57727112241189) (lf 112161729380396) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 963880277192114248) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 127552879132686) (lf 136904835915945) (lf 136904835915945)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 13087506460) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 15033172052) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 1130512368053829652) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 12349390886) (lf 7584211049) (lf 7584211049))) (node (node (lf 918820095354028164) (lf 810742501865848876) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 864792845495992488) (lf 900812289685913640) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056395) (lf 1130538761970434152) (lf 2056395) (lf 2056395)) (lf 136905775440087)) (node (node (lf 1335331) (lf 139648916504660) (lf 1335331) (lf 1335331)) (node (lf 614467) (lf 9298077843139431333934) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 5534689831825006821388) (lf 7852564549) (lf 7852564549)) (lf 3514795)) (node (node (lf 128104447385737) (lf 117659421818926) (lf 128104447385737) (lf 128104447385737)) (node (lf 936859236700815496) (lf 9298239989218691383372) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9150666052579047833768) (lf 882806691967041556) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178833))) (node (node (node (lf 2617319431) (lf 1335374) (lf 2617319431) (lf 2617319431)) (node (lf 103916265447589) (lf 139654083887216) (lf 103916265447589) (lf 103916265447589)) (node (lf 7986667543) (lf 10066550806) (lf 7986667543) (lf 7986667543)) (node (lf 1990771) (lf 1071964475802632260) (lf 1990771) (lf 1990771))) (node (node (lf 945853788350218387) (lf 1144009973803499566) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056371) (lf 1116985074618368040) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 6124985639985762959368) (lf 16980353229) (lf 16980353229)) (lf 2039929)) (node (node (lf 99517145063557) (lf 95667980976156) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 7896107282434980642868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 7231862344203410636812) (lf 7986815079) (lf 7986815079)) (lf 3490077)) (node (node (lf 1417261) (lf 138550545711156) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 9150666042126304673878) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 134150351650836) (lf 68726792233005) (lf 68726792233005)) (lf 3162467))) (node (node (node (lf 13356032135) (lf 16643981379) (lf 13356032135) (lf 13356032135)) (node (lf 11437512784544503578662) (lf 9371729701549977747484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839167561) (lf 138001864130628) (lf 5839167561) (lf 5839167561)) (node (lf 68727329169461) (lf 8560226106682844512324) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159251) (lf 1144014371850010678) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 864785692092792876) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348688) (lf 8560036922513145774088) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2056315)) (node (node (lf 100617059377319) (lf 98967321215016) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 9298059838636526469184) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 9076689873965052117004) (lf 16577781959) (lf 16577781959)) (lf 3211569)) (node (node (lf 8707709974640019669132) (lf 12885590080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 1130537656016338952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 8560172038198548529174) (lf 139104127393965) (lf 139104127393965)) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 7583686701) (lf 131955086458956) (lf 7583686701) (lf 7583686701)) (node (lf 12396716465226540220488) (lf 1130511268139532302) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 140203773452463) (lf 8560172045895129923620) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 909820592747806859) (lf 918826688060915747) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9076653869361651826838) (lf 7379481348182792060968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007711) (lf 1130537660177088582) (lf 1007711) (lf 1007711)) (node (lf 69826975260759) (lf 135253889826896) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12684861589) (lf 117660831105102) (lf 12684861589) (lf 12684861589)) (node (lf 12819292335) (lf 7527091332868290822190) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 127552476479496) (lf 1925283) (lf 1925283)) (lf 14093884496544902529086)) (node (node (lf 2751766537) (lf 123156845821996) (lf 2751766537) (lf 2751766537)) (node (lf 7047028745) (lf 9150548940839411433544) (lf 7047028745) (lf 7047028745)) (node (lf 132506789388457) (lf 82473304375316) (lf 132506789388457) (lf 132506789388457)) (lf 3260741))) (node (node (node (lf 11074084997) (lf 11543273516) (lf 11074084997) (lf 11074084997)) (node (lf 16308920467) (lf 17046683732) (lf 16308920467) (lf 16308920467)) (node (lf 5704933445) (lf 1130534358286712852) (lf 5704933445) (lf 5704933445)) (node (lf 7584194641) (lf 107763280150566) (lf 7584194641) (lf 7584194641))) (node (node (lf 918828892453707908) (lf 94568939421740) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1116998273120764072) (lf 9150485872852442087464) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6510321741) (lf 16846258284) (lf 6510321741) (lf 6510321741)) (lf 140204310421687)) (node (node (lf 1351843) (lf 1117015865977405536) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 1144009971320078382) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 7231790286609372577804) (lf 16443580645) (lf 16443580645)) (lf 3293449)) (node (node (lf 1044928033423917192) (lf 138550143057966) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044949476249731208) (lf 1080981565829988430) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960235) (lf 7305793440084505690132) (lf 16040960235) (lf 16040960235)) (lf 3211609))) (node (node (node (lf 2617434119) (lf 688195) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025317) (lf 6641584557038233780252) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 1130531060825522212) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662515) (lf 13289062470) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704687637) (lf 98966985932852) (lf 5704687637) (lf 5704687637)) (node (lf 4362575925) (lf 9150666016837537234984) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 7674512142180183867400) (lf 6510338135) (lf 6510338135)) (lf 8121131113)) (node (node (lf 6641602578041397330052) (lf 109961632350236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768226848834) (lf 8855355988668131672116) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927751) (lf 7305658327697637818380) (lf 7449927751) (lf 7449927751)) (lf 3227941)) (node (node (lf 7315234853) (lf 112162400469046) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939107644646129676) (lf 2056219) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057873069) (lf 90170020102166) (lf 132507057873069) (lf 132507057873069)) (lf 3178857))) (node (node (node (lf 110512261111943) (lf 16913031292) (lf 110512261111943) (lf 110512261111943)) (node (lf 101717107957927) (lf 7527136358968959959068) (lf 101717107957927) (lf 101717107957927)) (node (lf 794711) (lf 138004548485228) (lf 794711) (lf 794711)) (node (lf 139104933028083) (lf 130855037943876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 1135012670153392192) (lf 14429642887) (lf 14429642887)) (node (lf 16980091061) (lf 918828887218683948) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 1062950676256882696) (lf 843877) (lf 843877)) (lf 2072827)) (node (node (lf 127005875314855) (lf 112161460944936) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 1144019866924728384) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841)) (lf 3424565)) (node (node (lf 3154436111) (lf 136352327729216) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898083468) (lf 1130484879725854732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368015970476) (lf 114359276273686) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3195253))))))
set_option maxRecDepth 524288 in
private def p26435 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x113c33e474990261d2280cc1e10a660f547fb50179ed208ba80ac03d0111404e02080848f0f20943c382c4a0230bec1364fd9827606647ec500f8322022a806c55f08120d82312c51b0c490dc619d8370a01700f40425009867615b41b8c3ab06e1401e0a08efc8fb31aa43ec876ea00b1aec23750038372022a1acc33906b1400601e80828a17142c3124fff896612bc2344ffd8076020a7b4cf690ecd3fee165820e9ff300ec0424feb87623faa1f8c339008e0fc2128c25904a20b6a7fbc5bb0bb13f367e687a887e30fcc1ab43e787e20f9c25c4ff588ba12e27f9c1fb01953fc608e8043016d3fbe3558524901b01642b147d98f1620323d0c8150fb2141a0c6c14103191cc639887a09fdb15b41d18feb8a8216d205ec01b01793fa6145818c9fcf0ccc01683489fcb16fc3124fe388a209c40814fe18c863c6a7bcc1d305b51e6e7bc879a81df048c0774fdf805a3f027eec13b0aca09cc0b94fdb8276159c0b94f3b8ade3cea7ecc1ff02e13f5e08e80431e9d158e19a856308a60d8a7eac11d1fa700247e8c01501d13f3e77f87a69f9b1f2c3b64fc98f523f242c14fcb9f8e16227e4c7cb0fcd3f1e7ae87de9f8b08040b84fc38a361a2a7e0c3330a6e11241a44fbf8d9a18742924f65945e294c3038a5a88e30cec1d28f6488df11bc25684709e2f01dc78b4fbd88960d223ebc3390fad3eee021811d1f253ee61398fb09f6f158c22d83628e7f1f2c39f429f80ce022214ec29d059e0a7a7dac53f0dd216d27d8c13b1f613ece0fd86269f63156c02f81729f5f196c37286d086db0cec1b6426f80e20dc2135c26f059209aa77ec0771df91a4e09f804502bd1a3e06680e68c071a4c286868e8bff180c28585fe9f5b0b34163872a8ee71fec3b94fab8ce619d45c24fa98ab216227d3c54f02cd3e9604a80b4850f0a1c14182da831f0c84192818e9f470c7c14b47e98f161fa27d0c5590ab639020a5c1390062078c0a546d38b7e1802367c6cf0a2a1b4a7cfc579031d3e7618c8f10839b032c0e6809503ed3e6e19c84d106b53e6627884688f0b20443c24f978d9a1b2c14a846a9f2b0a342354f93812a02da7c8c7a70fff20543ff4f8f828607340114f6d80b23db27c6c1fb0c493e2e00b85249f13159c1b0c33506c13e1e19a806306c51d863b088038fea200a7c2c23505b53e0e02580e89f0305042ba85249eff18a439d480f870a203a7becf7d13ae19c44e64f7d8ce619d451e4f7b80fa1d763ae8f79902a1cf27bbc7e30ef320243bc4f758b0e3dce0b88f718c521f7a3dec7cb0f793da64098774901f203c7b4807c9edf3d743db4f6d866a0d847b5c07d0f4a3da6409873a9ecf072c1074f6580820d627b1c5250e06198425c480f866a04ec3b387a502e61a741b147358e6a203a1a3c333068d3d8601880391a7d3d7e3ad8f5d90261e927adc13902951c2e37c870a9eb3019c0424f578ad216ba32ec7030cb93d56199852d071e0d1a7a9c7450ebd197632e84b89ea314b41c985889e9f033407440bf89e60ca439540bb8176002c05f4f4d8e0213bc3638728893b169c213865487c30bbc2eb870e87b70f6c24e83e09e971c0418e872a8e37135c38d4f4988363d1e3038e9a81e31bfc38c871b0cb6151429240eb81d60034078408d827e00fc2a6825f03660592045c08d0012022a7a2c5c507950dd603a83749e8713dc3918f4190461f321bac33b08ce15dc1ba4f3f864e1cb279ec54106a53cee0a08289035e063279cc6370aaa162a79bc52f02953cd611e82da9e6708d414c4f31809603b2797c8130fbd3cb606681028e5b1c043964f2b867204fc0268022900b151c1f7835a8e631cc44024f299e461f82793c54f009a0d5a792c7cb0f413c8e40a875c9e430e9c3b2c56d1e391cce39987648f831fd43e04f1f89720b34092436f86760dba78ec33b06e13c5e19d8f169057054c01147098df21c223dac82b0f693c6e2df86209e331c040c785750af21cb278bc57b06e13c562bc818c9e2705040c74f1183960852787c5771e1b0cec1ba4f0b867615ec1ba4f09828215ec0c7474590121d123d9c8250f651fc640487f09e0f196c3454f0589a63c0e17f8f018dfe1c6a77fc8150f353bf62bd818c9df720643e74ef98f421f2c3b14ef785ea3b5a3dfc79b102a1efa77ac77f10221d4a779c79b102a1f82778c223135d3bbe33982eb0e193bb62df85fa9dd71dfc408881c9dd3072c1084ee78ad616ba2dcc5090d9916de2db85090b713b9628a851b0c413b8e284850b0c413b8639b881e9dbf02842e58ed69dbb15c43664ec585da3b1276dc823102d3b461748ed084330a8416a82189db3050c0a282da9daf072c0fa4ebd9d7a283a76ac2cb04213b4e37f83030bee1c7275bc6f91d6d3b4637c84cf0ce61c32767cebb06593b363c7875190361d42765c15105f607ba764c78f0efb206c3be4ec7867a0cfc25c4ec5899e174c3874ec3846a3b02542c2e505c62a12760c1cb05f60b6a75fc10f099e045a75ec22913293aee40c878e963b0c341858b1c9d7308cc13c4eb7899e1c323ebc54b06b11e563ad862990261d9a313c6270a2618a239cc7390f291cbe39787d70a0d20ae3fd882a9033206c40c4823904a208a75ac2fb03e11d5e41188250f191cde39b87569d67268c0518a209d63106c27084f69d5f043c26182e3022d) (q (ReplayFast.packedGroup 6 0x432e01881dd1eb543262a68164a18f00e41be814d1e523ea27bbc22f1eee13fa862c4a508d9430e2848f1ca18300fc04450a7836e00fc03490a6a17f150c0b150bd8336417c7b88f50a1773c8c3f08586a1731e8c399814ca16f018c2b38fc4a16b112c1a450b380ce0ec404250b1807214bc85683490f323bfc31487e102e2087c2c350af807e40f2856c1a1072642a2855c45507020d8a854c53b1eb63be41a450a78ade150c0c6818b02ca3b0c0b150a58a9e0592851c2d103e942860348ffca13f153c0b1500980d6402284ec03f02bd426e0358764a13300fc0415097875202127f1c0391fc60532832c55b20c90ffe2ad819d02e109e63c1827887f30fe425483fea12b159c031820108063c627f9c56700c618a47f98170a12717bc3275091841a423e2ba8f129ddf08347774e1f9c3e3dd2846c43b0cc6035a810c0612041422e2458a34a05b02441e8902ca1130c5c198508780660f447e6c41f0f721edc77f8f5d1f9942162bc818aa107074c29250819de613fa354c4570d513f267e48360a0ff144c2fc507d9de6160a83dc6e920f13d5e2b88f56a0f315a429e86430b6141de0358082a0eb0f3c7aa507389da13f2838c32305b541be2698714a0db14a431d8fc8a0d714a431d8582a0d31d5c39150678ae63c3281fc52d207d419629686410b0e1f7c3148fb6a05b030c81683449eeb00cc7ba50638a6e0d22830c0f506c5417e0ff8170a0bb0b1c150505b808215041ab50598ab6159c71145b58ad61b9c2da5057808201ac0425055846e035a7e7c1b100d2021a70ace15033638322c6cfcf06c5162e3dd879c89ff163427f858aa0a71f7c2c1504580d60dba412c06b1049408e279812ca0330f1c04f4219863e08627ecc3d1068d3f361a384ff06c13f2e098895e9c3f3bcc7b74e1d9c3e388c1c78e1c9f7f3dbc29680370fc23bfc1a44fbd8ab20d827dbc05b03fe156c0b847bd8f7a1f9a7b7c52d0b0d10867b784209f2f3f347ed4f7587a23d527b9c6f50cb61bca70fc38306f2387a78ccf191f113d5e77286ca9e6f3b8c7ab4f198f561dbc0b84eef8aea062a762c57b06e520962b68372901f1594407481b8ae23efa40ac5791f2d031602d80c49023010c822480b8ab63dd2404c55b1ee51fee0a08f188feb0ce47e547ed870e408a3f5c63320311f7602b8fd88fb70cd47db47d382723cda1f0c6f907c1045e08781168e231be43884149827205220a7c139029d053609c814c8233043c08c411b821e046a089c10f02250456087811486870ccc1a1434586660d121a5c333069505d609d817482db04ec0b64363866a0d8a0b8c13b02e105be09d816e8e3f1bec38f47258df61c92390c6fb0e411f4637c8ec48f971be4777470d8df21c321b2c33506c91c3e37c870e8e471bec391479787263ef23acc7970eb11dc63e987708f5f1f4c3e8478b8fa61eba3a0c78b0e811ea63e587a88e8f1f2c3a345bd8ff616f23d6c7fb0f591dfe408877e8f8f206c3e342c590360b123c4c8250f111e0641287808f931fd440547bb90121eea3a1c8150e8516f63f685bc8f8f1fac2de45078fba141a3e2c7db0a0d128e3e484a28f871f1425147898f86128a3b8c7c709450b163c482c483931dc40e450518ace018c2028360a09f15cc1b6500d80ba4032826c0671ff93f6e0318fda901b0e24406426f867609ba0c7c141031d3e9e09f8fa6829714d40a54f8980c63e227d6c4eb1f593d8601a8f609e8b0cf47a2471b8dfe1c6a402c33910093cf619c8f3c8ccf1c0c33341d582860752393c7010e4d1ca638087288e571c04395418b8282062a0c4c14103110f2e19e83ca82cf04fc0b34165827e05920b0c13f02c1058e09f8162830f05040c3435586720d521adc33906b5172638285c88e331bfc38c47178dfe1c5a38ac6ff0e290dce19d837284830514120443d867e10f20afc13f02bd1c7637f871c9d6f0bc475b435786720d5a1a9c33906a50a5603982948ff315dc3fc4f3b80e63cea7a6c3231e9902fe38080be9e1301dc7844f2786723c9a769c4d71da53f2e1f5835686bf156419a8fcb06bd412e3168620a05b1d243cc4f15872640b20fcc1ad203d05ce2ad813b1e2a05ca0f9c1f3059607e2824c6bb0de1411e0358f1c9f7b00dc7de5045823a039c00d80b49eeb066c7ba504380d641062b98f1ca07f155c78a8fb89e5f16fc2fc47678ab21d9c7978fa887e3151c1f8503d80ce020a761c31f1d853f8e12180ec8f4b01a40d68fe88edf1e2c3b7476782760cd43b387a502e63f8c1b1503b878e0fea13fc27f05b53dce0cd813b1e7208047b9503980ca021281bc083206b002c0654f758276080431b8f74a0673dc42c3503182060034041502f89de3cfa816c0371ea23bcc7de4f159ee2162214ac141052a3c52815cfc70b0d40a60a0828b0af206227f4c1411fd13ef6199852d1f79408619a9020a04f15e41458fae86930ccc1a45025827605ca7cfc07302820a547cf50238a561b7c7d4501f8282407a810c45506c53f1609d8fc49dfb05041458efca03f0a2477e501d812e12e280dc0711e193fd629685550c6e161a7f4c5791fd13c2e03b8f0a8fd31d043f485869e871fa43a0446388c63fd23fcc33b00ea119c1b9474b89c63d0a062c1ff0ace102480d87f90f161d2c062501b881216ec31986108fdf20543f748138a6e) (ReplayFast.packedGroup 6 0x48ae91485250e0608e4760522982f6186477452278c3602fa76aced506613d067a08720a2370c7c88d510589e64412251c3c1098a128a8a4c6870e2d45161088215012a4512899c2fb056605448999148a44b0b948965223899e0462910c04b22a5487e2fb871a9fdf1ac47f7521d865213cc05f87290c2e3fba90dc223141d408e1949022a43301140f6816687df0f941f784b88b1b069c7f4427d8a8a46fa13dc559005a14b413d8fa9091e12142c6834884f700b43f087df1dfe3d741a4812388f64702077c27d058209ea05ec043024602f40775217819e197a1ffc05707fd41f62968fdf0dbe41f28f4c3a923d13f8e7918fe2a42b012c1ad509b8762426a909c5bf242315cc310520f8aae1b642c4520d848e0532905c0091e3940ce8198170a4131b7c2c4520787d217e2902c52d0726202a8ffc53b23fd42e629d803921713c660318f18a3ff00e48ff50b9a0c6091c85c4f8d8ace018c3148f8d02e1480e01c853b1eb548062f780b69f1700647c5417982f2083a8ffc3471df23d6a7b6c4031ed93c662b38f18a3fb037c06e8958a3f7015c40551f983f605c2830c6291eba41847ed51f7879a47d62968346a37b0e848de51f3874247c61f48f26a3db01148f651ef97a22ef43038bca90271b1c15047318e62204a8f6c54903da058a7f5c56b1fd547ae01e80e8a3d300ec04351e7807602da7bdcf7b1eb547960ca807ca3c714a40ce8586a3c3160c7798f74a3bf133c178870ea1a701dc86951dd899e1c3a8edcfe908d93ace759896c8eef43dc3bb822ea1bb0e1486e50178402405c2b051d98a7a16ca8ebc6b308d146e62a38041075e46e2843c3d1210d4756502895f01462652843c3790066107c84387b9000e1d0c05351d38c72100c20f51d18cfe1c628e7d1cf23a2264c10f89fca3a3087411189a0a39f26ec4c6822913593db62af8f6ca39b1ba40d785b09ea73d4c05351cb8f2a05c28e4c19f2229468602491a09ed701647b5880ca38f146c30050f180b243c28e2c21d1329470e031880aa1ef068487b4f299e5246ea8e0c05906c546fe2df8f80a37b151c8dc51bb8aae1b742c451b987d20d5a8dbc5130c0146d6323842e8fd3016431e8529034a0e2c2ac87e88fe71fcc79283468eef3c8c3bb47f78f521fda8d9c203045d46c605181188bbb17742f38524a337104c25f80a3023244948cd51af898246b6767870ea35713c435d810108d946a618284db21e63c0433f919884eb0c2c13a832d0f0a1e428d3c7050b8a12e28d2c4c32275468e07c80ff00454686131918ca33f074410a519d86720cf41fa519b897e45828ccc5e50bb614928cbc3bf076e15b4786424586260912057c0af0249465625984af08d9464e73b8d1706fe3a128c8c391071e347a8c7ce791a160e7473d51678b820f2a879c3050e3138ae87984b89c23136c8b34cf199e238ac0ce8e10a31b15340b3518b864e085e35984ef0e51084e10b82d1042546260bb829ca30f186c8c05185887e1e228c1c4eb23030c9c395517f89a63c028bec579031145ee21c80d6a2f3129c236517780de061a126c2e7028e09328bac54902c545ce265870ea2e3198421e516f80e6061a0b0c54902c145b635a8728a2d345a4770811a8e3f182438f516b8a9a152438e424589c609128b4c5d709961c428b3c3051e014596411914c87c3132c1f051638cee45428b0c3c107b9457e3438718a2bb17a42ef8524a29713948a5515b861e1c828a6c4e722994566410912aa2af0bac33b870ca29f134c18184eb06463c04394872b0bc2453a8a1c303228545563048722a2a7151c1ac478b8f160f5a8a8c2eb1dd61c328a1c4d32285453e2b880f0a29b181c391514b8d321c828a4c15104cd10361e0840ca28f0364135514580de008a8a1c5ed1e0145061308602a27f15dc1b647b58f6a102a89ec60f0e4544ee06d81169dd73bac1255139904e20643e551378e461ed4206513584da44ce16a81f0a2630b440f8512f8b960f5a896c4c70ce21c32895c6711d6d1dc63b8882ca2531a9c39042458d361c820f2c24503c9449e892811a8e9b3b8c2b485b2821b1d3408651258f5a1d52891c577208d1e2e3c5881ea24315340b0511f879612e23a6c7510e994476024815ea23705dc10751198a86058288bc07506dd445629d90caa227150c888c03f02c520961d58824a21f0334795510d8ace05c2885cf7b219544260678240a20f1b5c27f509180de4242882c3290e51440e2758728a20301c482050ff8c8e16ca831c44f20c53bbe0378eee8c4b145431250eb8a9e43aa87ec76d06ee1cfc03e50e38092438a7f1c53b1fc5197e32f824081df010c07750fb80e60a240c650ed8e7e43b287cc0490a9a098c0b250f78a5e432a87ac54f009a0d6a879c0971e8943c62ac838b005614bc3f445c78b8e0752877c0d1087943b6013805300f9407e0d3901ea1d701341ac47e98fd201f2874c3e309711fd61d087f4a057155431a84032055439e2a083ad0fe9439602587d68feb011c3fa4fc58a72432a2b0c5611f893e9608e8fa4a1c706d42a190e184ba059286fc0750ec943562b690d49fb314ec7ec50dd8abe009c2018f6ca1b70f142e450d9846a0a6a86bc37721513dfe03e8f7f02e143561d3826ea1a715ec0c550d1a06a0212867c05b0f2a417a815d02b06c143361a38ef30b0d))) (q (q (ReplayFast.packedGroup 6 0x38499740b182a602c40f9535f861e0cb29aec5eb0e294d6e3c68823229517c626b85f0a6b3109c9abc5ab0ca946360de918d03854d5618c9353856a0cc22f8c5f126a31a1438a52ab86464aaa9a7c67504954d362b68524a697002406552f786424bda9a4c31b05530aa4198533fa2360b549184099841602628c6c03f23193b5699f8ebe84ef09dc39281690c0a3b529a3c0db04950a3e147820ea68b150c0b253438a8607ca9a0c0db02254cfe3ac88211da14cf633486eea6771d1c09e4ebf899e42d275bcebf1c36091c75b533985d213240708116a2c7133c0709162a66f1d4499ac78f255d3b7e17884cf0ea220649118edf0e1d4cce189914ca663068c73350a5809a4292124c7530efe0922997cef504954cb640f873721694cae006801501054b5e26782f125ae488a864c04521914ca6187914ca4a7187492953278a5e0532984cf4f26114c96009800901714c8e1b383bc815707440559018a28f19a48a353218756397a834c4e720d14c7e9528722a63b050c0a08210a61309949848162a63715242fd53198d4e1c927bcc7051ef103f607e80f70045499e3819266a62f085410793158aea06322e3c2ff22bd026604c85c6a6273ff401d801301694c4676c84db1c224a242df80be8cd719ac39740af89b20bf4057530fa0023ff4092530d8cb616e434552b586424ad2985c8170e1d45b6191916ca61309942a68268a60f0c8414c527d84ce152493e5305837a07140348f12a607040496c530180ca020a97fc5a70de94bf675d8eb6a5f70bcc19852f981ba456297bc4f1020204b297ac73710594bce2d48654a5af1d6496b52d38ad24b4a978c5ed1c214bbe766832ca5d71324975513789ce44da976c4c905c64bae06e8116a5d30194034820ea5131bfc88280bf09e615c494452e7855e4af2898d13106611c7e188871ea5cb0bec0ac92b69fa3400401e8fd0a5c713c407f812c830f004c0c352e1834a066471a527f85e23afa340c4370d5a1a0493f52df8766022a8b2c31322c94b761be8d0ca5b70abc19852d9846a0a5a94fc2f1099e4a7a673c10719cd4b5e4108710a40348040f752d58b261492969c56b0e594b4616a81eea5634ac467d52cf81d20992966c56b0d9945661788ebf0eb24562086c2f1021a3afa965c25305b54b263c0874ea06f019481b52c780ce040a962c78501dd4b0e18c8330a583019c032812ca063019c81852bf80d2063295ec31b06614aee1bb8588a11f01a484752b9864a3b0291ec5e924794ade05681eea56b1aec080829aa0a7132c1e9870e8d4b1a84352872f20a54ace00481869e1345f4784818700e611ba958ccf3032e347a957c30b0659493e06c924e8ec31d8433e47fb89e60ca43fd52ad85ca1c32955c6c70e594aa634390f29e7f17b48a4471f8d361c7a30fc61f1e7d4a9e2f781f2a43b02fc309921ca5133b1c07847fb8ff64a2492b471b8bd61c6a89ec4e72279472e02f91caa54b492c41752a3894e12cc1fe52a18b52193294fc70f1dc2488a94ec705039e0b6a94dc065010d49de0599276a53316a40a881bca52f08dc7605293899e0bc49498116a507032494140af81ca02ba94ad04d02594a4e7708eb6a523109c84947318cb21b643984e2b824202cc715528f80e6062a946c0e301ca008a945c5bf03e13e7e17d82d504a607ba3fdcf9f0ff601bc811450b8a12142a944d0910ff601cc09652438bea490a943c2d50596420a942c2d50596099a941c0c700454a061de83e9077549fe11c86668e631cc4831527d84ce09a40248162a05f1acc817527b85f63b0476c82390a4949e62ce8654a4ef136409252758c36194a927c66904d91b16362924ea4e7496c00480411e1a0ef2936c21124da0852938c047077d420e76c908305b549be1858ecf244949b6037818ca4d705440df52698b4e194a933c23905b5499616d8ed9039e1492931cf8b0195498603987faa4bf011c1ad525d8036040a92dc3bf076a01ac786525985f607c4127c24f05b5495e2798726a4ab19f440187c4a4a7187c2925251849e07da927c6bf0a49436e0e790daa49b0c2c767524b8e720cb2924c4f31e7d491e18080b303e9491635a9104a2e717448b95243869a1542337c66f0f41490635786b90a4948fe0a881c4a47b0bec0ad923b839607c2907c6150c321492885c19f221542f62ad90bc8e971bec3a54ed586323b5213dc37d04f541f61cf907ca41b0ecc7e751e38ab6478a8d7c2e5235d466e176919a9ed70e247b550ad807242b2815c3832055431e29d90c69c3f0e3c70f5065871e41928aac31522a94736295920ea27714e490650f18ade473285ac2e9227542ae03090aaa153068c8784fd980623f6282fc03921511f1e01b90b48dfb016c82f45bd8dfa16f20e4c6fd0f8d04f609e81c8a3630bb48d85129862644a28a4c2ff2291488e1789222a3d301ac8f4510d80c644328abc4c722ad3f7e1ca8fdea0c700dc8314fb783363eda3edc0610fb5184620486330abe080c2dd8610a433152490c521784aa485a90ac54b2429427e026909ea2ff0be48bf50f389b643ca889c1b72225416e1d8905a9d8b01dc7624fa7809a3e9a91cc4bf083a13da8d8c4cd236148de266832d1d9a46c291ac17d00ca06fa919c4c701ba0bc408b523182ee3e8a894c4e5225148be27583230e5148b6268842909f9) (ReplayFast.packedGroup 6 0x6442d685a90362417c71b81d70a0639ac84a85611cbe017c3fc8df08a0718a42df8eed1f1a1c1c72f86792202140c37e8d908fd739b42ff8e1b00723f043d187330a6e1fcc5ba87eb02992dd673685ff1c3600e47e087990c5215ac0a390a11c6e1fdc73590950ac2397c02f882508ce37c23fbc5bf0c8647647c693208fe7417c3f5c193214238da2ffc1b723d9141637383ed1cc62dcc3718e6d1cb214dca0d86d70c7e0f3c1a1879d0f3e1fc440185ff0bb2141433e82430fd6386c0db93448fd71b8c373941b1cda396429b8b7307da398c1e783430f3a1fc431f85ff0bb214043cc8f5d0ad6417c0c881931c6e0a5495f8df10d7642aca1345ff83ae077c8898e1a87db2dcc37386e31cda396429b85f10ad60ecc1f685b30c92191c7348e6b0c2217fc6b4461187aa00cc3f987ea8bff00ec8f4929b1cbe364480687f70c210fb65b986e30dce506c72c8191036e16a470d905f03ae077c0ee8e691ad20fb42ff90f301752dce3738e590ad60ddca0f4aad9cf20dec74340bd817a1504373941c953b00e477c45f1a84202f20a7c039029d02f65cc91310b4614f42a185a10dc647fc54e8b77155a38448a4937f0e2e17c453e8b4916ea2bd45b980e1028e028c2ea8da7017a356a54ed1ff1732168c2a0853d0b421b8ca128ac126fe17c455c8a9d1d562ad2a12c22b17313aae2ea8eaaa3ff1b9c2a1853d0a822e64a128e591cd2386c2e885d323fd50965cc86e30dce16842a0913104565092a13c8251cbd5096a0d8b74a02b01a480a4b99a8421b8c37385410b42166ca0d8b98a8471d4493f52a5a54a456aa10c6e70a82168472c856b283f0dec1ca8d01208e397a898c6e70b4215042d186e30a7a44c4a0f9419142544c637186e70a8244c4a0dce59089239b2898d1310b3628e2256c4ad09f93aaea0d8eaaa26314f43738e690dce16842a1853d0a82168c8984f4189c63d02898c08b226250742e98994a2630bd4898541f8116507668083951cb13be677c834aa837112473e541985f21c5a928c2fb05aa4942a0bc4f7282b492c3ea53f98d0e4fe2a09c2f90e3550461958e3286db15b41b6540f8b2a0ed2a06c2df06594ece1748116a5330acc94c427b80b209ea832c19b20c92be61718af8a6ff0c0c9d9513d862a44f289dc035227543c629f90f0a34b0ba48d2423f847e4dfa3b3c0630ecd42c62ad90b0a28b4c748a24fcd86f23f32407c063101d50261719408964b0c3c186830b1649502e177870c95f30bb457c5409a5de0462a03c751246550162a5835aa8073b841f053f5a7ea262aa00ca0113e60f844c953ff8af6149292fc3f324bd4f1e24993c6a7fb122c4c153fb852a11a29fcc2ff0e393d067a084f6a7ef138c8ad53f5844a269a9f9c0d101d14fa609f93e8a7e3136c38e53ef861e1d2a842c06f21092be61788af8a46f0bb491b53ed97d2069463e449195ca124456153eb85c604629f4c14303e14f9e2a48600a1b3122c4fb5085a2ee421486c53e5897e12f450c4fc38a8a3f0c30053e396f627ca970c54106b133f69708cfd033633d267ed2e119f9471e28691c6a7c317942f5835aa7b304fc9ec53df9082087441e51118a9244428dbc509236d1cb6814872d05794f764be89f1044226ba9edc26b04d20bec0b1526585f649929ecc14103754f5e3a891b08e5b0c8c396513585f644d29eac54706a5497e2a3925e8d7f0c8c35f9382a7a70f5457d53cb85ca0cb2860c06b2181093e12b824ea0e31c0411a9070a787049c06b53c185aa0b2c1364b9b892a122c2498b9a9c6713d409a4b7b936208744cb49ada78626b254dc4c1097e2dea4d6c9ad27824f2c54d416b82d638ca9e8d22505ca3b3a9e7c81907c14f3624a848b17054f2e10d897aa79311fc24a848b17914f0e9e1898d044a25d29e3c48b14114f1617082e513494976009925ca78708741108972a783086c4c94293852604b28eec2f10ea2206491191dd271302849c453bf8cea4cba154c2f705514ef62a6868ca777153434853b98a92059a149c29305b54ade0a992b6a6230ca4380830526214ede1949245042e040a9d8d38b275d0a4e14993b0a76b00ec7c9534b80164d2a9d9c5f30d0a1c5a9d8c0d3275f198c12053ad8a8a1a4293bc30124ed4c661899318a75719a49975121a242058438b53a985f24d8618b9360a74f08cc99753a585be092a7b1c2e71ec54e8e02481ee95e30b7c1708af0a73308ec9cc4f6384663d8a9d0c2e50e1d3bae7758710a73f1ab421b8468a73b1ab435b915c9ec7037c12542c58aee3d8a0e3c1c705ce0b129cdc5ef248d1c461758710a7330ab4918521f8606487a8e8c30323a14e5e18182daa72b05540f952d58b3e4b529c9c1ef0b7e4e462a485f8a65f0ba49979338a71f026c1e5528986521c0476c92891e014e3632f938b8036005406552898bc24a229c4c5cb03e53bd677a90b484930ba406d824921694e1e18e9352a70b3b7c3c746658cca10e41205383847a0a629c0c177063e3ba298fc30f263d4dfe21d866684eb08cc13a537d857206f29bdcd1b1b9e04146ff53798e0608fc16d53778a32147c31053758036003405b5373803602da9b8c677098e037c8a8536f85be4d7a98cc4e526314db63348710a6d74ce47709156a6d316b43b2536785e24a929b2d2ef21694d8e09f814103794d861558330a65f)) (q (ReplayFast.packedGroup 6 0x15846d38fb716e6156c71b87df0fce1cfc28187f50ae615c46978c2119423ee40938c4c9a5f2dcc0c88da70ab63edc02b85611c6e1f7c3f3873f0a061fd42b88f5d0ab640844068d2f18a91fd67ae854f184e30443fa8095193a3fcc810806d18a138de0c880570ac22dcc2a783391b4e321c0da8b990e0a12dc38184b109561bfc09f8eab1c6e15c41628cbb193a0fa430087ed24d6330437293bc9c6f3aac02b856116e63bb42b98e369ddb2dcc2be91f319753aae31e91e29c6f2dcc1ff81fb0e0215f4313862d0c8a478c65f4da7990e06d465c4d7f83ae2dcc02b8573196635fc60681ed1962364631990169aff2dcc2b98cb303ae015c16c82cd014207d480b91f30c7232926b6c7030e021b2c366845104e235b26b7c699199535b67cb85049ad71c14381833b2699359638284b7096212ac6498c8906760b126b1c02700522ffa6adc5290c5e16126abc607198934d66518c9506fe2fea699c109189134c602d90bc8eeb08bc3ba87790c521f8c88685850a5631c2668c7050e023342697c127185534b66348063192d33462b9862a973306cc6434b758ae218aa5b9c7050e0604fc19c854f0a492bf62988449079e0d0a57dc7050e02318c63b855b1fea3dbc640862d24212ab665d8ff5191929ae1008f188fd314b42958c9087bb43ac21290f4810f10a432380bb010e35f2070c1b30115021e07084290176021c668411b80c61e7a043c42901761914215862d2086021c08d806520260f745358d751ac635bc2ac819b0a5a1fa2535c0bb07ba14a46bc8d650ab2066c3f4c5870fbe066c0328ff3001602121eec06520260f720a4c1df1eb5046e043842b208610a405d8645023605221eec387072635aa08dd04302350f660208354829310a405d842b081e18b41ee81a10a5e1fa42ad83d90b0e34d43f081df1e4605223f4c52f0342358c6af81df0ab242ec0a443dd885210ac31683dd1ac634d46ad83d91e4e14b46b743dd8c5a14a41ee8d5f1a660f6602d83d887bb14a4215862d0ab20f746988d2f033600fc2c387df1eba3d648108d2c87bb14a4316805d1aca0f660cd81ff0f3d021e2159043085202ec322862d010e046c6bc8d5d0ab202ec20781a10a5e161c3f08f230292077c6bf414995f629ac57e81491eb6480c1e084cd05d200d489383d882370e1c6bc408780d200fc0d4808681c32ab421486470c8a10ac20780e107120f740d2807b017626545038a0512be25f41e082ed037e3c9c13d84cd07b235bc3d887e90eb200a408d43dd8852191c05d8d7c81c310a405d8647085603841ee904100120e7c1ca83551ad90f761cf8d7281c32ab403d84290176191c322842b081e26545038a0512be0f041ee85d71426134c780917f0e2a0b1c16582ff13e2271c112821d12fa26bc0df820f234244046a080e114110f7626683dd0f621d648d84aad885202ec2158f171af210ac21486450c8e02ec5568d7d071618b4854897d132a28145b981a71ab61fa42eb802d0052284c6ab8d3909a6439438a4b7380f607147938d7f0fd200b46b84aad834a35f23fbc2b125851fce3f98a550bae287a3f9c5d50ba6288a3f5c4490a6e19f23eec55b0b111e8e1bc83cf0a660d8400083468f3f156c819428f85aa0a3a304c6090e951e7617f84d322bd1d16016853306910fc60d48ffc8357097c86440c5818a06ac68a43ed879a10ba033c0671d0e0e3473a41ab872a39d2062c37b0712342a033c35d07022ab2003c5f10dce15ac003806706ee06ac2d983f107da340484d8e5f0702398c8dc920d0c8e39a471b8e6b253603146c843ed86ee0fb21f8c009008234041cd83891cc63c8472f41ab80ce0ddc00386e70356012c0208dbd1a020e2472f87f9020a37c20d5c377035634041f6c3891cbe1fe41f641ab83220ddc84d81b70362397c70d8e370702159c73191b921ce39a46b4814b0eb618a40d5437184e218a47ed41ab8dfa40e46c840678dce001c0338d012136397c1d880411f9e38dc0318567035637c481087ab0ede022c042819100ca05c40ff8d908357001c37380671a02010485940678dce0fb400386e700ce397c1d187f880cf1b9c02c81ab00ce38da0d5c0070dce1b8c73682950b5a16a40d58e1b0a7200ac8858d6921ce0fc47318e690c7e283a033c0070dce019c39d86290ace1b9c1b8406780b21d143d580671cc6439c6b48503804e140a3a2c5670ede0dc609387dd1b21015601591e4800f1b9c72c86e31cda001c6808fdf0f461d040168b730bfe38dc1b8805900aa397c6f887f90b5a0a521b8c07d03220dc22ffc0570a07066403e43ed821237c21b8c109052a37c20c5c10b1b79019e82881271b21001e5b986e70dc639b472c8537283615ac1f68e630a0635a41e883430f321e743d18f5d0f761ccc2ff800700ce062c72f806b06e1062e01983d123a639ac2828e37052a01a40c58eef1be207ec6c88061080a40b2282c5671f0d019e22888251cbe11546f8829500ce38dc0c990991c35001e37386e31cda396429b85031ad2506c5b983ed1cc60f441a187a30e6617fc3ce87450f3218a40198c870ad6432c70d803f2226429c28281d71c6e39a405387f7000e158473545ff832206dc8658e1a8a071b9c1f68e6316e61b8c7368e590a6e506c2f8856b0dae00ec2828e690bfe386c01c8fc10f321e7c31488030fd6) (ReplayFast.packedGroup 6 0x1414635467995822ae433b8aa2868700fc12e932b01d9001629686590db2160c3f08eff0ffe1fd41a483430cf200145f94bc9a15e0eea5b4cc25191a01742968fc8913b332464a8b691889219e02490e090770d1465c474599721b646644345907634d440687a71dfe0d147ef810b18ee438c61a43459a6a20ec44e869510ce150c755880d0f4e3bfc6038c9119060d14871844b18810d160168745068a2f241e68ca690cf150c3828703027e165429284b106ba12d434a846908a6219a41dc89d1a6a150c0e487050e0604fc64985950a4a3e2c00893451df21b9c6998295107606646314ef99df206341538c849df33c646394c939a6a301c77c835d0e0612c438084b5192615ac40a8f2b18c93be625a85431d5634d41ae8c070e0a1c0c2588701027e332c2b588150a4a3be46388f2b833235b278cc19910753be62248860979312d4258835d08d232f46468bc91d593aae38186ff0d15369e66090f9187d322661e90f91979227669a8da70392150c6448c070e0a0b6438182d3027e3aac44e85250ade08446bf8c749d573aac2b78eed833231d2755c543180e1c14381813f109e14926d3c1c90a8632246624d7f84022a7a69ac1c925be2fea5e4c4490db6114c5e44d2f8b2a1492653c7050dfe19242fc4c898ad243fa603cc89180e0ddc8758d3487eb072425b84ab07ee47b41fa4c8986ee31560e4808a98a32e6409f854f171631ac0e4909f033235fa58bc6d70db231dc58b8c90983f16ec31785d8980f301c1bb90eb1929301e1c98bee980307240444bef99722e6609f85431ad52e36016907497171c14381833b27fd173e38286ff263617e40f683cd17c200cc8fa40058b9e00143d041c98392069c64347438e061c042bc86ca8393072463a40a586760e5c38284b7096212ac09f80a518e60b142a4854d18da31c431e8fdf0dbe4202052c3970a5a00b438186ff0aae1b748dd8f150fc230c477f825d1f824eec638408f873a2dcc2b98c6f09620ce409f854f09561c1425b82c518e6013436e8f390fc21d0c084810b188e30c4066807504ba039c7958fa70222047404781d71806009c0524b6986fa418a58bc7030dfe34ba38fc7050dfe18b4320863d17de481c5f941c9973207245fd45038dbe3d420e4cc87184e369c0e486290fbe1c7c1c58191162e3aac3b6873f00ae140c2ad87050dfe1fa42c3862d16d247346098b8b19792da66d381c90c521f7c0c8871f0716156c2c3862d1f521b5c02b8c87162e202c755876d0e7e140c3d4850508a21c045b48b8d0d9e15c41528aad243230425c6c7050dfe3ab460a8b8b83da4c6a5b4c7050e0218846b68cc2962f321c6d381c90eda1cfc31487df0e3e0e2c60080570322140c75587ed18262e2c90c8cbc8e3f072431487df0ed23bfc6d3855b190e064438186ff0e3e2da42a78b1707872dcc2a783390e0a12dc25884ab027e141c29583c3193e0e7432082c509fe1b74663471f8e3e2da661387e916d22dd40168397091e0d225bac6df19212da61cf87dc8feb14b41cb8fe68e3f103c38f8c0107851c7e600855b0e3e47cc8f88c9f06ee482238fd0eb06ee0e847558c9a8a0f141c1ce866d8c82161a283c705096e12c42558c9719560b142b98cad19521b6431b85848393369c1cf81c8878714a42958cbd195647cc64f41c9990e309c6438da70fea07241e180570322369c3fa87e70e7e140c3ef85611f6e0ffc0fd8c8f183e301c04a85071f72312c0368cd11fe63222283cc8f0e0a1c045ba8c928787321c6d387f503921f9c39f802d0bfd07263f4819100ae15842ad902504e20ffc0fd8eab0b0e162431686d707864734283802d06660ffc11181fd0322015c2b0855b204a04ec2ff873d0e7e3bfc8fa81c91fcd141e381870119263b7464743c38e02189c66041c98dfe1c0433a86710cda141c1e181c9104e1c7c5c682af16d1309e38186ff04be4eea600c54f0e061bfc58bc25f0d211fd602b8da70ab6321c0da81910ac21fd458b8ca90c82300412f825d198230fc29580291813161c7a185fe9803015c2b08fb7184e153c19c855b204a09c438284b7096212ac380813f1812330c1628c9d1816140c60892191976478c3ef8f5d0a0a03d4628806d1801302e39d873f1eba1f9c28284ff08a21b5c3674c0980ae15847db8c2716e61c0c37f86951f7215f4628807118023044281873f0fce473427f8cc10dae4ef2600c0572432025465d8f2b23c603343f38c3f0e7e00a403e4b178fea369c7db8b7307fe07ec0c8855b00ae409464387030dfe15c46048e370a06315458b8eab239a2e2c6539219181630046094ca78e061bfc6538cbd1803190488393bc9717153c38286ff04be054465e8c1307e6180258bcda70322321c2ad8057204a3edc3fa8b730ae230241ff81fb1c6e31547dc85030e021f7c7ae85050d3a1a9c3138c01056605441578b17043a2e2a600cc87036a30040938eed17f930066008eeda432195262ac0570a0630ac6568c150c8201f40148c4304ba486475691e30fbe3d7428280f5024e315271bc55b0e061bfc380873b0e7e3d743f385050c4e18b427f85870dae1a742958d2f198d30265b985710ae63edc38186ff1842328464b8fb90c823134604873f0fce473427f8c9f0dae34be12f93bc981301b402b850300fa30240148095221e30da3fac19100ae)))) (q (q (ReplayFast.packedGroup 6 0x72416c8703059a12c416984b5027e434c2bd900700ee2e2c8ae815d1e1a07d48a280fb08d9048e16c82d30422301c0e48c7504020ffc54f83a917f5030e38286ff27cd0176034808280071fd464a834302460fd460381c90e0a1c0c380813f07e201742a185691f16149400890bf0186188416c82cd0c5a07d465f83cf000630b47778eed1ffa2fea061c7050dfe190c2fc405d992a072402e83cf07a2030c65891ed1819030e64a805d07a2072445483f1192a017444f8559079e030c3168343180e311c3ed819b080a31fc6368b690f4a023475686d91979030e09183f50fd205d4658405d87e2048c1fa835d180e072402e87e9083e32c4061863f17221a841dc441f80ba0fc40bac89f01871c1416c82d30e0218843138575041d01761f88c9502460fd460381c902ea20ec8f68c0d0e8a227c5fe40038a660174202841f1f9a1ee43db80030fde3bfc7ae87490f46030c280821b0bb11f6e2ac8c07039230944518575034a2f8c60e87a5011a43ec6158c2918321b6483687da913f0d0c0e48eef113e06943508be6913f066c1a1474586ba101434b8b8f0f4e0ee477f91f5006e311460b811d1fa105d60918655192a18b460381751972156429691e082eb048c1fa854907e20d0c0e4889f18ea066463a834303362fc436b8343180e07240cd8c7d011a219c65a8745187605d465b48a39846066c60d489f8e063bbc8df890f080a30b21f8c3f119891cc6032860c87e3048c64a83f50806227c39888a50fd232c431a8ba902460fd464a835d113e100c3988c07114a1fa46588635172a0ee41e88c0f114601a41f847e98e0a1bfc9c8473182460fd464a835d113e100c60381c90e0a1c0c37f813f0c5a22ac8f685490c021cc48ae8901121e0ee41e88c0510ce02343f48c13089e2472398cc95080607248f6812307ea1c1437f85490c02075c5638343180e22bc1e881a5033630145f08c0310ce023401f85790fd2304c0b28c1504861cc2457cc95080607248f6812307ea1c1437f85490c02075c563852d06ba301c5c783b915720d1c77f88ae958f421c6064ab98a9207248f6803700662ffc531c867180922be201855f180e07243d3836100a24262455c12307ea3254325889f88061c14381813f0a86227c292890f079e0f445e4489f8a86100c38286ff0ade227c2fc88a511470b641698211114522961e786311751228e636863904022cea44fc56f0a86301c38282d90e060b4c09f862d0b22227c1e783d116ea31b410882011651227e5d48b8f121e164429246a180ca426234bc05d080a3ef21a1c34319290d161a288ab1a5e2b7a1a2c5a70b2222bc292434382460fd419a8c0703921c1438186ff0e0204fc1a18037068a14cc35085430fea0f3c55a8acd1146227c56783470a4a1e642a985950ad215ac2c88acb159218c42e68cc30d2e1cba350c345068600dc09183f5180e072437f86a10a9a22942ac8a631956113c56c8ac70ba23efa531d0751de62b4a452cca5196a0f3c2278ac68d430d142998343006e048c1fa8335180e072438287030dfe1c0409f88a514c632941e78acd1146227c56783471592173429287990c62154c3148cb30e5e3e042b88c6b196e1a847ed4a63914a0d1409183f503921fd41e7863b159122961a285cb1077048c32a4345824632bc1a1812306ba301c0e487050e0604fc41d854d189e112c55c88a5068920ee1a1812306ba301c0e4883b0afe0ed42258ab890770d0c09183f506ba301c0e48a6312fe113c55c88a5076a20ec0e487050e061bfc09f91ed0a92303429285910bf1298e06c81c9059a12ac05083d1024a2b1c06e8a62979332fc5bac1c911512b4e2ac863b1edd25fe0e48cbd23da304a1a1c3430feb048c65743438392311487c87f5079e0f441a1883b115347b460b483b8a86301c0e487050e0604fc65e883b0a4a15bc2b48c6d113b425465d483b889222921a1c3d1079e0d0c60281c923da31fa33ccffd181d0d0e0e490f902460d7460386ff10ce09742a48cbd0cf20d0c1dc47f582460fd40e4897e8fd307241e783d10cd730f48f68bfe868b503c2924123980e0724335883b0ab2048c87c8c4f0dae0d1413d8f511e2a1f7c5f28f5d007e156461743458246072487c8c35068a041c62543458246072487c8c35215e042c5f5412390761564335834506ba301c3f4889d16ea16243ef8f5d2042312c45487f502462faa454cc0703922f2455c489d90761564335834506ba301c0e4827b15a6312455c83bb007e227445487ed0dbe1f7c78a8f5d185f408481e8c2e9153156462087970f323d744544c498892112c5fb889d18812b4e569844919052b4e335834506ba301c0e48ab907761fd41ae84b1096a11ac5698455189119ae1a2866b1971313e2a68eaa8cd719ac0d28bfa988f06945f9466b8cd60234643466b868a19ac63e889d18761fd40838c4e9153408481e8c52913b07241a1466b8cd622a45e98c070ab240843d38eff03920d0c44e4bd38336318a454c66b0fea066c62347f5807e072481e466f88a631ca335c0690c1b00fc0e480828a6f182c30388a90cde2b520bacc8b0a6e2a8c63580630ace04ec19a86ff0e02113c83187990c523d743fa85051f1215c42288cb30d9e09c40ba860f0c1a2f443358bd295471c0c380857905161b323fac7030e021b2c36684510516) (q (ReplayFast.packedGroup 6 0x12d4234807b081e0ef464c8cb708a6282a001c07b081e0724000909f03ae2dcc0528c510c7e030c1de8002818715a42b5856f0186048c25884b508d2319c201866f177d048e02b81991b21030e25884b508d232746618c6f0332114c56d40a58c7607240d28986800743ac000c34300062e64000807b0246103c1df8f168007000c1a18b990002048c60380c30c7614a40528c6500ae140440581fb19a2323a052c1230006301c00083431732030c31d8b8d1dfe1f848f181a5014a2bea061cc8b18d600b429983cf02ba0d1a001c343173200040918c0700063234658802d0a5a030c636819d833a156c3208c088187000c09f87030e0a0d0c19d80c3197615cc292854d197a0004646802d180e072477783ff184a014c03e873d1dfe3f7a061c003191a0d0c5cc8cb10a5a0ccc091840f180e072437f8701027e181431a8555018631b45c5854d197a0ffc3278f6f15c62b843f0853715a1030e0018c8d06862e64658852d0002301c8fd40038b9e0d0c5cc833b0002048c20783f5180e0724381813f23da15243f480c322ba2e2c2b9800307a230346088c030a5a47ea001c13f068615245c58b990002000c6038c8b0bb235946328b1700ae2022306c2010589173e000807b06862e64091840f077e048c20783f5180e072455a83ff86862e6419d80010246103c1fa8703027e06940cc8cb118d61fa4061857b22b90fc63188ff68003000c0008b99194500060008342800b4c0461040018246103c1fa81c9027e00141ff800117e62fac8f685490fd218445f08b8b0c5a15543068be6800301ac00085d90c220fc460781c91ff90fc600085d90c2204fc3818705067632ec2b985250a9a32f422485cf0a5a048c20783f50e020f447ba8eff0fc2412c09f87030e0a0cec2b985250a9a32f40358c070b06156c1f88c6c8c230cec091840f07ea07243828703027e47b42a487e91716149431685530ae63044637860d8336387a2ecc33b0e0a1c0c09f8c8d191e15242b985248003048c20783f50006301c09f8635000232342a480c3171635940eb8c65162e066c1008f76800315540918635180e072429685cf0b061f8477f8f750f2e00044bf90f90cd500066038555024618d429685cf0b061f8477f8f7500d6072409f8fc1000219e48f685491716481460145cf8676048c20783f50e0604fc36b8c4f0dbe1b7465e8cc70fd2030c2bb915c87ff001419d8123081e0fd460381c90e0a0b6438182d3027e32c464591ed0a9230345c5852507a231ac2b98cb3042208045938367166211ec59740058392001401f907687e304fc5c5854d0392401c2bd8f0d07e21b7c8248bb287e3072425884b5203e476a002c0050b960cec091840f07ea301c0e487050e0604fc5f88bf517d618ec2b983cf0a4a15345fb86df07e241ac3f08eff15f90fc65f8855b0aae2f9c5fc80771fd24fb432a8ac8800b048c0b18beb079e0ccc5f885550a5218c430285cb0676103c1fa8c0703920b6416986ff05ae12d420f86110c9e2ccc5f08ac9176e0fc4108804527da01c480f8fe9228a309c06b8bf917ee0974002867716bd0fc6564860505b20b4c10a90d31666080c451416380d61832091c34317de3254657812302c506ae81e8c4c82c7000c65183f117f5048e1a18163195e048c29483ff03563312280c19d0a0106ae38287010ae618ac31081fb0c5a06ac0d28c07014a140602b879e87ff0cec65781230e0a1c0c09f85010aa614942a6863d0b9e3bfc1ff45cf8afe01ec9f68c070fc213fc281c6df190514062bf807b27da048c2948c0707fe3bfc3f0863d0b0d0ffe7ef81c918ee320c3cb90f91865058e657834302c60fc601f806b075230020b1ccaf06861554091862f0a52301c0b18beb034a161c3ef862907e231940d58c7687e308041ff41ab839212c425a857b200e01dc80f828b08da3c320b1ccaf06861554091862f0a52172c60381c90c22321c1f88be103562fdc2808eff0fc23fd42c181630dae1b645518bf88a030ccc2aa8c07039211247e0800500022fe44058efd17cd0fc6603862f03921bfc380802d034a3fd43f087e31dfe1de41f891f4883f07ec10090d317cd0fc64c4898b0bae2604307822e8687000c65141238006048c651415d8f3617fa091cc0703921c14381813f06762e640918c8b196247b42a48c0d171614940198c6b0aa615cc6598201058a05745f842c58332015c7bf412386761c14381813f024615cc2928549197d05d67e08ef30a05048e09f812302c62e2c2a48f170752311a0b1c1c9033606945f3815d87524302091c1750246301c0e487050dfe057465d931b0186109c4be415d980e155431b8ff50fc23bfc1628c07039205740b1815f0a9a32f48318c3d04ba31fa0aec03f02b90b1660381c922ea030c01291f682eb000c60381c905b20b4c09f8c8d191e15245c58d6518ca084458b820110122a7c02b83a917d5048e19d8c070e0a12dc25884ab027e048c5568ff50a922e2c1628afb1986309c8e68cc082471f8477f8c070392048c65d91ed182200cc3cb8fc11b4d048e3f08eff0a5a301c0e485550c6e048c55e83a902ba15243f485cf079a00b41a3415d83922fcc3cb907d1911048e31b85550676072438282d9096e1c0c16684b1095604fc0918577058a45742a681f5197a47a483e8bf282471f7c31481230676) (ReplayFast.packedGroup 6 0x37452f408f80b200ac7bd402980821f5a001c03906910006001802918f6023c001802903920004852824316e6153c84f8c0704be219c6558c3921ea113493b80c3194a14ac0918ca90c6e424c16686ff02320ac41538ad5179a2a4c5c08b6f04420bc495793851681048e2b985750ae2325c6968123195904665e58ad70c6e066c654857518d1030e001802903920004852825f1956153c4338c39089a43ac0478b730e0215a42c8859523de32a2047c003005200045b981c9214a31ec12f8cab0dbe1b6c656856b1949013635b846880530724000909f21ea0fac1f482d9059a07d2002c2f11d9e477a001c4b10002153c0148471096a2dcc001857908d2072484f90eb011e15fc87a870506721c0c7c092910c8201340618119178e0014640808d10ce33042268c3e800b00a406184030009046608c84031942115c0d54119993a114c66140c3811e00042a790f500061c1419c87031f0219040e4909f21d615fc9488a2c8007000487a854f005243ac238808f0afe2dcc0e4909f05b20b4c0018641042215f494881190d2a1bfc3808ae315a22a84061860f0d6e3c1c56f86df198104660e48001213e43ac047857f21ea000c94886410a9e00a4238819b17a6319c637808d10ce100c63881191861030e37b86ff0e022b545718ae115a22a8456d84c709ce183c18a8435193a2f7439284010ee1000e25880010a9e00a423884b516e615c423490f5011e15fc00181c9213e0b4c38082d70186057409d90f910ce140c14c86f10c822f4c56f8add15562b942f786a71d59030e25880010a9e00a423884b516e615c423490f5011e15fc00185530392427c60387030dfe030c04686f30d15057625880010a9e00a423884b508d243d404780030392427c16982d7088e11340ae808d0532058c2f78c7e82c71bfc380864117a62b6c5548ae315c244a476d8708827730dc61e8c43027630c20aecc9f197a331c638813b8bde1904229819b15b5030e09d8cbd0bde030a09dc52b0dbe190406185830bde1f7c64d8c6d1d5a3d740318562824719642b18f910cf9030e3208ad5178e066c3378c66811f00a4001800116e607242a7909f067212c425a8163011e0ec46588c99018602344338cb5187643d422685ef024604ec2b88cb708d2114c51a413b98d60b641698211196618e41008b40824732643828703096212d47c08579196632dc234840308a62ee2061c0290002023c1d88c7c811f3154014c0010a9e0724061812310ce04ec0478c5100022dcc2a98c07193230dc2b4856f005232743068c66811f04ec0e480010a9e048c43390a504be030c2078b730aa6427c0eb8339180e1c14381813f011e327c61b852b00520694320819d0a0e319c3f18f810ef2327411791b3020a07ec6108c4d051245da047c13f0002153c5c5813b02460694047800116e60724852813b034a048c12f80c30006103c2a98c0700ae07f403e873f0fce0f0a09dc1c900024294091825f0186427c0eb8b730a9e301c09f8bed17ee2e645c5857317e22f9c3208bf50dbe066c20f8f7682472fa4061800116e6048c2bd8ca28247030c00181c918fe47b463c800116e6154c6038573027632043068c6281872fec0008b7301861c1419c87030a9e3e042b7815d27da32041628641081e000460381c90806048c7b68ad121f2358c92f864e858b000c0e48cb1196647b486e8c0c82bb2fec382800106721c0c2a780c31f022dcc2b781c9214a097c65c81a5198a048e02c800321ba40ac295897e818700045b9854f0246030c38f863917e215a45fa40c3824618b4001800116e6301c0e486410c7205746598cbb18de030c2b591ed0686330c0138f6a82bb00045b98553180e07243808569196231ac8f68c0d004e3ecc1624123980e00045b9812302ba000c2a981c9213e1c041a28569196231ac8f6813b058a07ec31385ef21e90d161a28c6b18c6438c0858c30868b000c0008b730a9e072484f8c070e0a1c0c09f8199212a32ec65991ed0ad60d0c6618027101e0d1479385ef1579057616c82d317ce2fc42b4821117ea100c1008b290b222cea091cc07024605745f38bf5033642520aec57f06ba00045b9857d00060724603870100b206940ae837100fa009c1a191ed11390dc639d837118150d0e84a8c1082bb000c0e48c6d18de47b486e8c028247000c0008b73039215c409181a502ba31b463991ed02763daa0aec1a5000607f4603815d0bfd07f6000854f039200a409d91ed187a219c63f415d80022dcc2b88c070e761cfc3148f5d0fce3f6c886850509fe07ec34e8e37190904ee000854f0392009c5318d62824700045b985710c0a0cd4001855303924294121909f03ae153c60386f717b62f9c5fc813b03362fa412f886717ee2f9432c86d9239a14ac3ba87e10fbe07f43ff87a11eba19ec33e85051f12131c2218459080216f43e1400380062fec0e48001213e172c16c82cd03ea12c41698731252904662268bba800b000462a83a5039201342038004814b0ec404540038b96000c207800116e602945cc85730c9d02960e4800116e6301c05285690ade1644503897d0186100c0cc8c668187066463740a58392000484f82d9059a07d4050807b081e2dcc60386ff0e020ef43278f270ae2186492380a5034a298455b8a9f15822b0c26782f102324bd489e40a58962))) (q (q (ReplayFast.packedGroup 6 0x1fd46658c870002318416686ff05ae15b47da8cc904da091c1378c95089e2d9446f8d6b0a7a32fc32c85390db61fac5b188070b361ccc5b085d3029d09be0088c4500023184664824705ae0b3413687050e061504292844d11bd05c63fa8ccb09620b4c16b84b502e232541378c5b08da115c7628c75054209cc5b68393072a32e44128bfa84df05c43fa8ccb04de437c65c426f8002318464a8039190e1c0c37f85570dba0e4c0ba8f151ea2332462287e104c203347f18043275a1e8a0b8c7f502e215ec2b68cb90cde09bc1cf8bfb06e701047ac426f8fea05c42bd856d0cde31d41b9826f17f519be6658cb90dba31d425882d305ae12d462d846d0542115c1398b71020e1fa437541718fea332c0008c61096212d43fb8cb90a5e05c48dd87df0c5219bc62d846d1f723b1463a466f8fea332c3fb8cb900023184297817123761f84791826f17f600ac3e9837318ea05045c585470cdd0dce0008c61199632e429791bb0fc23c8c015814d04861f7c3148557190e015c0859025188a09c4872804b0d1e1bac09782b884df01d480941718fea332c3fb8cb90dba155c64384b1096a0e7c1cc8bfb195e01ac82091b904de0dcc6628cbf185a11b46ad81f90fbe31d4314820500b605c23fbc7050e0615047c58f1c8feb15dc3fa904717f51fd63fc810918b51fbe78b8c748fd3439462247e78e061c0496647db802205043828703070e0dec65c8c950ade150429247cb800231841c0838706f632bc65c8c9521ce46e460b814b197d1f0e2b887030e023b7436a845106c60e1c0038cb88f6f06440008c61033e064c5fd901518e91e8e64a8cbf0002318416c84b7059a12ac60b81f707fa078c9e947a1802207d40f8809510551de617880a322d11dde0d081dd0eed046670e8e28818704640614775802215248df46bf80221afc929477189162c4a3a2c2e3255d00463a280108e930c3c27194168e8b122c430445b88b6332a39fc30f27951cc627587268e3f0b8c9af432386461caa38bc4f31e95182618a86088e130c64774464fa562193c0d28e2e8d4338540d081931c6919ee2d386f28cf30be49a942ed85da4baa337c1df197d19ae1c1839d1a05193e0cf8193034233da008c01110d918fe706819919d918f615a92bc8c6303b409243719cf20dc4743444785e6111a308c1df1ab91836717819b1c2517ee6858d1506fa347a2eccf8d0eb603122e7d2590661170e3ee8f7102dd16f68c8918e8b63000416c82cd03e1160e2ea919a8aa70b948b9454f855a462229bc2f30a0d0e2e1c58d048a6b4f5c3e7452186063c0228ec41309ed145e19482168a1f16ac042450785620cc2281c14704660922280c5eb1c21137e18185ed0e2d137633982e50f96454441082c12495121e20a916088e317b491d433d861e0cf222cc3050249111e1519088867f135c2e3433d85be4d6c9af41179d9a045a19cce7907aa35ea14bc2e5255d0a1611a82a3062e0a5a13fc5a70ca907260d6818c8023111c13f801108b200440d5c4d320e5058e269802189d613f2008c1630356004443f8021106d06ae26a81c882c706ac0b18011067e147428b8621050a24544918951082a3d1a142c021026220da0d5c01109b9058e008833f050a143c28e85fb0672134419e83f70166058c41b81ab10fd0cfe28e85170c42143c23885f9084a2414480890d0c0e331419f4471867e147428b862108e2109448289011aae2432238c487121e24842388922890f147428b8621090e13764a3802102622242243cd5712a22464238c5d1197d116637f833e888f004442741639212058c44644438d221bd221ac4e908d5107e18c8f66845b3da411644018f2a3f120a4c53502910ffe26984e909f903160ef920280230044062433b87120e7c1ca8e72818b0ce419d80c487f3135c38c433f867a0cfc1fa428589a246720b1c021050a0fe40b1833b06f6328a1fcc33b067a0ce419f806707eb13ec1e1c4f90971058e19d833902c6103c033437186fe346a1a2c39725b9097e12f927e80230ddc0084343a80646c2142c28510c1006617a9386802300640088084850b0084243886c833b0bcc3fb402180420674430427f86760064008833908560edc1da85ab01050086430834304fe00840b184cf10da0a1427b94070f9d0d0e01084cf09ba0d0c27b87cf0ea248cc43043438042058c436428586760cfc26f84e109c6247c8eb892484ff21e40108163092a21b20b1c27f09f6058a13fc3391cf106ae21281aa8043213c142840f06760ce41da80210b4e1484383850f0d16103c0d5833910c221e442a867104fe3a02142c40f06720cec1da80210b4e0a1449f92f912550086142840f06720cec1da83b70a2e143c1a285b1037206dc436840f02221c1c287802100221484074868b04d606ac1a1891326d623721a2c40f06720cec1da83b7003200442d68082835713440d5434390e6105442d4285881e0ce414287cf0ea22064162922323be02842e583f92466244a162c2f10ea220648299222850b133c245840f06720cec1da84951266169c4978eb1123909fe1e883cf253d097e77091de83fb19a406c929283931c042758ec683570cf419c919d07ee172c050929e833b1124225929282c70ce464a84f91d8d057601d927082770a1413f41238b7e170c10a411981be036c53240c3954a) (ReplayFast.packedGroup 6 0xe146e0489b99ba336c1bc8cde909704c4419884309a60ba427684fd081e217426492eb0e9e1d5441187ad11462144246884b0856215c43783c1113619a4224912f0e29226e99793a7058221148a6889a91472174212848d1095227e21284fc913b0c0c0f7489b8d6a2202448c11711d12236174936490ff208443cc739281921ce007801f028a04fc96745c38ab6170a436c6ff060a3b62430c8c510b722dc33988c690ab22dc06d8884909f1054206483b8ada406a41bca4d14a21a6c4f347f38fe6265c4d085d11349177610a85dd041d20ae4069316904b401c384481b9496104c5164815842a4c74399480f837a1a8444a480d8026002405b480b8ea24bb2404cd9f08aa372a078c0f10e51201e21c80f908d91ffe36186bd08891d5e187914b0eae1c7a3fbd2c7001a3d6208bc2e3022e1c7a3fac0d928451fbe18787eb85be133c9b247e985fe1c623f3c4eb09a61ca4078872a8fbb0b8c97792ea83cf079c0f582da8fb715ac33184448f971c6425287291db217fa2b0c1990ac11f0e18191d126fe3c042f0844481e315c478085bf01e11ad635a922e8f6f16fc2b984448f57169c37547a78b52194a3d1c2e524dd1dbe75d82968da31b4483886ca8e3b011c92f835b0a961c72008c01124c91d9e008928c81fb004407e474380224e723a0c01124a51cce00892828d8b004493d46a58022420a34bc011250d1a3e008921c8cdf0044362460b802248aa2ffc0111fdd177600891be84fb004413e45d9802245722dac011241d162600892408ac700448d1455f802246a229dc0112331149600885dc896300448a744918022206a240c0111f1d116e0088f8081e30044078444580221492011c011004510861c184210d2d0d7e1538f328517010c7d2426f80964b82102cba7150e2d6c9b58b9c80ab015c02a4173800206840cd8c5c80b7081402d879e829f4f3c3c740bd899e5022036c1a1032631aa001c00118c2321c0a78ca300da32e400187b7188a05cc64a853b06f61f1c3cc8f5d04de31d403185050ac6114422280bd199509be643814f194601b465c80030f6e31140008c6102e6325429d837b0f8e1e647ae828b17f6112c79d826f0f4a316c22d8b96851700046308195101a31d46658007154505ce008814f194601b465c80030322321c2a085b519961edc622800118c21c1438184b1096a11a42298173120614942b78c75032a2fec020829f020e316a0b9c06d197215040a78ca307122fec0b8c04106b1000e0368cb9029e328c64384b1096a000c0b886e7088a11a4145838906f62fec64a81b900820a7a0b8c00300da32e40a78ca3190e12c438084b502e205cc1c4838117f632bc0dc905b1fd616dc5728491085211a42408bd482e70dec64a417180da32e40a78c87096212d40b887e71f2a02f20b8c14f096212d42348ccb02e2000c0368cb9029e328c64381730517316c66582d305ae0e243ed8bfb18ea0a840dc8273154d05ce0b8800300da32e40a78ca3190e3cec63a817315ba1a6c7ed87691e460e243e58bfa82e701b465c814f1946321c0dc838917f505c60368cb9029e328c228835f017b1c0c380856b0d95000e0368cb9029e328c6438701017a1144222800318ea06bc3a18ac31ade2afa001c011190e053c651806d197202f422287050e061c040b88cc50ad2000c0b985250516242a222c6e706bf114c665428b88a21c0c38086cb1ade241a0b9c5690002318438285410a7a167c64a85d9197d000e008806d197205c46628569017a11440a78ca3190e000463087050e061bfc380889b15822b0c7da85251992149c2a08c9500061da47ed82710d4e1b54665417182e218140b482d905a608446bf4171802218140b4806d1972053c651870505b21c0c16987010422080453588d1165a181c96a8b2a817b01b465c814f1946321c0b980bd198a157c0b887ab0ede09bc85b8c7484df12c425a8f3b08d505c6282836318ea018479d8c5a817b00440b9806d1972053c6518c8700023184382870309621bfc25a856902e2226c5608fb50a4a33242938541192a42e462280030f4e141463a8f3b202a11cc05e8aa2800700e477f8f23000619dc0a64171800205c4630417380da32e40a78ca3190e00046308abb02e306bc0dc8c7517f6141401587ab0e8217fa036c14f19460cd4643800118c204e42588701096a14bc1c38173198a01b4665846908a61b745d18b9f02e22aec1af82ad0c0e182c3528b6c80db321c0008c6100da065c0d18c750f4a2fea036c173198a053c6518c8700da2a8c63a814f194605cc66283870002318429791c280db0e1c2ac800118c214bc36b86e50b1233243f087df1e463d7489d9021201a311462d8c2d019a0a340368767020631d422887a523822fea0b9c14f19460e1c2ac8c870002318438184b10e0212d40b98c750aea09bc40a828b0f4a1b9436a8bfb199211440d191c11f8e1fb2137c0110e061c140a78ca302e631d47c083870afe321c25886ff096a332c23484530dba2e845cf86eb0d1219a42a58b57172e3254222844b22a2311411987b716da0ab455d4173870e0004630852f032e018c0b98ccb23763f1c2b1417380c600046308197070e156429785711ada1b5c3ee81730fbe09c47ae87c282e300040d08c60829f00046308171029e32e40cb87ee829f05c43db8c450322)) (q (ReplayFast.packedGroup 6 0x22ca430c30f10d21c7c3ee82fb0f1e206449687d1117d217617d885d0452231497c88be90bb250c97c892c8d371e3c40c88608c2320cc42e887b25f221d20ecc94b11ca4dac498413785f60a7200bc13710661a6c00b861103b20bec41841d9906604dc34d88851daa076442a888727bd10862028420910f1844267813f05f6232c186940927120012442c01710e920c648185072525032e0a2813f2021005e09b883109d645b400b801f0196040c8114831826e0ca4291832b09921c042888519028a0044101469b9062132434d4831826e20c417d8610906304dc41888c6908b1e3c3a892ed126920c6114821d128a215446a41738282050c0b9937704211fd6334878f0fea09aa14ec145027e07f613381fd04c904de09b84c90a32148c14e86d5054e20c4264887305f61a8a418c13f1066132443d869f861e0b8c2678830853b04dc264869f0566007c00b829d020620cc0a0813f108a0bec44288f51276253c45886a701ea37740c98de6910b13244408869861e21a2431c0dd126d211609b84c9053a20cc43186a3061e0b8c196878d104644a4422487f918e0894458486985c6051409f84cf05ee493c08b469f826e132414e883305c604fc43982fb0d3e24ec478893d099e0c2c418c2f7228e045a34fc69f0d47232411280b911651a7e18782e3027e0cb43c6878f10461d4489488f51172001491181e31c350a760a082a7053904de41982e3026e220418788691062252c49c84e50fba1fbc38f800505ee1e3429888230e46456c2dd86a30d3e495214ec8a3053921a6440875710c5218643d88752256217242bc4eb24592156275918690870bec0fb480f85ca4934386480b90fe0b049b8468d89824ab217bd2fd0659039e97689368173203c17b8089108e039c12d80b910661844440871f0f1e202c42e40b985ee039c1528845107a0224423880f0cd202e443d82970f1e2064a0584c1110d02e604482f701ce203c12d8261001e007405c40e78112203c17b85110a46039c34684c910d2122c42e468d8d1a0ae4190886c81cf203c17b8833001e210c41e80890a22050c00f8523028a04fc073813501b6132434682b90dfe0c8416d871312123752407c2f70112203c42a8861110a221c447883310860ae4190885705824efc42e48578112003c0a1801f27be080c40a88570c0a186c44090690e3d223e442888710c2215417b82a5108a0c2c007801f028a04fc074885d04da4f4417f887a910f04c44344813864205040a281011025221624a8861901e21d242dc4d726b921560448846901f0bdc15984c9055a02244218845026a08cc879887b26e2217205cc4db024a02e438d82028def10a432a469b9296121449d46118e020ca476c45079136223c46f445989ce4c7a17bd3d926c602240078017010a16ac10142eb89b61162101c84703b320f4114886e82e705cc45a88cd0452234a0b9c1731176088c4614173843a087c47e40898636022205ac2030402361a044c089016a05cc28885230dfe1a344758cc882e7022417b82b503b205cc44a41d9811202d426482f7056a0aac0b986f70dfe1c0409f8897116222cc453889905d61304119831317be31840ec81df0f0e4c2a17bc089059a0cc205ac089059a141c04482cd25b602241668331011202d40448173828204fc63a819318c102d615188ad1132148c38085190d9a22cc34d8cca80db050409f817300da317a044c143028a022417c82da811302240a18145065e0b6a044c8551db202d404488c3118e0bdc44284cf05e622dc09f8611118a132446088870f9e3ac445e461185e6144429186d710b61a3473640898c220bcc288852301121a344308e6c811316a42d380888c23050409f880e816b02d476c4089801e005c04440b585ee240405a813f03c2184205ac00f003a02d242ac9011db20cbc9ec82f31216225442a88b692174f6441c8141027e077c31f490983be36aa481c90311be19c4472490192023b62483c38f2199241670b81dd1acd215619782f705e6050409f863f003e003c0738141028e064c0cf885519ad240e33986771261240617b82f3106621ec42184cf265a477a47dc143028a0bd416d48eb90ea21ec339884291d317dc18193e891a30bd40078143027e007490093e8911f036c44748a38282005c00f8145260e040a449d1dd2669221e40c875105d63ada264c1330991212e21592688993132446f88870992212c44981310a2e228a452c78f0e3d228e49a888f0fde24da449c4c911f1221e098888691231a9c75c48878992212c4438934911302140df48878992223c443801f001e039c26488f90fde24dc26790b50ea21e3c00b801f248a4edc444829711e1032e00b801d244e032a444c0db0a32005c7868808910f237c264c84b0a22003c00f85230d2203b4452813111a21324922887b098e22244488886911319dc45188328993212c452813111a2222426482e50cee221c46c933725d91326425813111a2239c44988f509920c2c44648899112239c44993a711e922264449293110d222646e929311112376119937091a3236c44588ff08f623ec45588eb115f08cc8b148ab8282051419081010d760a82454c30f10ff21fc8ab48a58262226a451c1411b6604fc6d48dbb055a064c45887ef1165226e06e80df110d0dfe44d837f1b8e0e446df437f86fe) (ReplayFast.packedGroup 6 0x85e10b885f091a213210bc2170f6a085c2158425081e21241958333066e214c19a888307b621f417284cb0f150f6e19984d3027e04c441f88350146175426683db0f621d649f5433590b2139c19a4217842e13b40b9887c90c3172c325485d846a4ad23c5c5d10f1645ca106c20d0541085e42f8131106a212410b888310a30c3c3ee4217842e04c441a42178652212442f92ed0eb22084912847b10ee085c432484982662122420c415226d0f7e3d683de8f6b10ac4384335866a0cdc42c884910e2210499486070f69211e268889e90832164429841510e120f62e891de90730bcc7c24833823a4e8c07648318e6604b2409ca23082628c2403c1cb059208ec0f88ed7008a008a3ffd0b525923ae23fac04326e603a21f4c3e927a909162609139048902d618e82f909ae02d23b0c2b101d50a7e291829e8db7074404f46978d2e036c06f8a828d2f29e406e8b54848f091c34b46a98cb21b6c35446978ec205322e0c5450b8211122c2c52f03421612007c00f0d2d02d600780b481cf003c07347b7801e1eda3f3c00f0ffd1f0e00787c28fb7003c3f347a1801e1e8235fc00f0d7d1e7e0078d6a8ecf003c3b340fd801e03f23a1c00f0e851d0600787408e67003c399468f801e1a3a337c00f0cdd09d600782748bff003c2ff45d9801e17622dac00f0b69162600785888ac7003c2b1455f801e157a29dc00f0a75149600785248963003c2584491801e1242222c00f0889008e00780228e37017c7ee40b9833e33ea044c19919e5003e007871b0111003e05c800f044a211a3bcc4e91e1902e641c80b90e37075c00746b399e21acc72581951a391ace0d1819719f116f68c785bd1d2e0e5c68d46a589d248b2351c155247507fe4fd89e703fe274234fd00727f51a6e32985bf0ca91a5e06480c7004603f49cc46238b52182e0e1803f037917e611d917a8ac313b49164529860a4fc2291c00d0012040a28fc30f09ce1c8c43c882e83cf00040f34519899a1de2288c529183d0d161c78344851f0b3c147447180ae15820a2c1450fb50c26278880681e30b4407842a98bc6436a14ec3a9208509660008c60823f096408f80ea84eb48f4305424f833642c20ffc2df04e9050e000824e82830c5c154413f86064a22078c2d90d2d039e27787ff0e51032e11e8666816b03c47a5406d863a085a00fc4c1097a2b6200bc1cb2735003e41e851f0a3205040a18145001e005c17a93e900da007c2f680e70c46210409580b51b3207fc727401f825e007a036c143028a1c0418e82da803f21ec0a1813f05ea07bc05093e90b964a7c4194017907a050c09f801727d23ad418183010196007c47f806d1115005e007883d108e005c184829d0b9617b42f7887b03b2214200bc017053b2104111886e81cf1bfc9cb40178b9617b42f788510286051407382db0602005a073c70101ce21ec0ecc2e5099646b2036d36b11f1003e41e851f0a3205040078709053a1c04310812f11a1003e423883d065604fc036811103b20c0c238800e83b301b4088832b002f005c09a406d83f6147c28c85110282050c2918145027e0764419830127d207bc05985f90c5a0c94108820f0d4a190c0018c6100da32e463a83770a5e049c3cf805f18b507660ec88328c7f0c9c16d4611861e0012283c0311ea63d6a264c4cd281111f60c981a11c9911d631f8193033e33d2226c23327490a7618c88fa84071c6c182813483b30c94436417389a613f2073c30f061a235a00ec43d223d003e007801d01ce080c47480b681cf050c09f80e7113a080a073c143027e0be40f780888197236c00fc0170196007c47188e50912237a00fc0cb002e20cc073801f1281039e47582e30986076407393bf05824d92073c2e3126a0bdc187830b126e23bc23e8813124d032e41982e30196130c073893511ce11d449d887526c9039e07388df0a0e3abc23a875111c21e3c14b88ab11b1039e9b584c3111a0c2c477847f1156249a065c01710662504471801fa6d624a200bc0171066007c43080e7019605040a2813f0d3e0a740b982c705321b1c3514173827e1a7c0b988b911ee0d0c11488ed10ae23ca0b9c2e306164abc3fa82f6826f0c8498140cb90c2032c418883281cf218406588331062218400f81371065032e00f84c910e60bec06588c7044a02e445840cb9066132400f887305f60b1c00b813f042e032c34f88c8819720cc00b801f099221cc16382fb06860cac2748217044a05cc05c922d1141007e065801710661acc264800f003e03a4073866904b64a4c434851710c5032e41980cb0d2a1844882844c8c231a6c38f444d929e253497c89368197184400b883310c2032c26482e3001e007c07480e70cd2096c17b8ccb06123b62073c4c9028a04fc13682c7042e1324159844c819720cc43080cb061e1844882888081970b8c0a2813f065a0bdc3c786690ea249fc06c8831019609b442e923305c60cb43c787510f1a208c44288571236039c273915a90c3005c419886110eb0c3c185894f102623d2430c7dd12691ace41982e309920a9c47a830b0d660cb2422d17909f91ace42288328c23005c419861109920acc35986e5089a003c00f887f01d2032a226c4cf09d20b8c007801f10c248b407480cb10ea0c3c08b82f7089a22164888343117d21d648b83431191218643089490456))))) (q (q (q (ReplayFast.packedGroup 6 0x1204032826704b200442378edd0ad64a441de8cfd130e103c4c58975003e1822018d27701c613d405784f1024e20c409580b309b20c04018818900de1d9c0e683c70bde10ca037c12b024e00c40c4868124ee038c05784f11062019403788d304a2262c4ba897b130225f400f860f082e4fba128c64f08ea1b9c23741898d0213c4237846b0d6e12d44664031a4ee038c05780b30602235c278812702560c04032806f031200c4131843724ce11cc360930d057a4a12018c4f103120ddc93b80b30602075c228825124ce07dc01885f50bc616647c5425189e2062416a82d924d616942cc82590021070603888d10902499a018c191038200c41284267a1d64a8c2354259886e11aa018c259182e31d46518cb9006214147af87d284c702cc237846b04c612d446585f5069a4a8a131c301261a0af41334189a4ee02cc26c84f50da211aa03cc1ef04c6054412e818908de11ac7848853096601e42f183fb075e0ff20c4c08b00f245f40c4856f0dd9234605792770166136418080710ece12041e388c503ee17bc2fa85e3088a0d9c219c43311a1235e24081ee91ab49dc180815b04a64a74429846e919b2334180929d00221684344924291a701bc032801305664a640e086270b46165c154926284cf233413346d189661b44468c3f724420fea466d27701663e7a132c26d0dca0992465c2350d920042027c08b009d2326180814303dd231e37582610de5231600092ca91630b440ad81ee8717464c1a2838b1ce10566340836702b21a2422281cf25c905660ac830104da0b5497240ff81fe158c240809e87931a0441a80ff0152040418080e50ece120404f84b70792094416d92171162214c2f886f491633ffc37885a10ec902a605488b091870adc37a4631894e10e431848c19e6200f41dd45a18b2a16842224831864a20c245fcdf102123402419c43708d917ee6ff81091a350cee19d85fa819f072c0959277016613642788301106610e40679379061222dc23582db0aee000422285f503ed20ce0e59277060220ca453c8852716229a45ec5f50bc6214c236846f086e22ee34888b88da31b4421948b98dde1bac9b482b6916f469c15448b581fe049c2b18481203122ce278830908da3cc495148b1815a158a456c1cb060220cc76b81ef024a079c253846d0d764eba450c1cb114122ae056836b807a0baa0c0c36b030215f2453d03501d9199e21b86669147006c21c911e91430c0495b4879815221e244fc49509162f4244ec49509162ef244dc06b212d22660e581ee87af0f048c283d68c37186c8174897947628fc51e89cd048a278a44ac48914b1223e24489d4911728fc4f788dd13b102e605c8e12910f04ec43182118b6a0842442c015001203b2441c607226d22060bb82a081a7034c107487f8a764d4243ed37f0bfd21e6056802290e74dfc438c0bf220a10f6355874081ab198406a843c90df17cc2f0844490d719d406f93a490d315e436a42419dca0902414d2c51051219626084f71df60f82401c5a90dd9085e33e8803042d218e3818f348f8b21941ac4217842e1f12397c2170e5d210e21580208e230bd49b044c7898e19dc388481589a210940104807876a15dc92d474784761cca395c7390e7d08de0e58301064a48f493392e50b6a085440a80e3252e08dc25a93c28da302cc953427585f609d40a885df24751ac693386d089430c6c29b449d8bde127224fc5d9100d126e358873086070c0c3ed413d90c627e44218747027a134c098813f12ce267443c830d136e08a4434413d9086218c4fc874706521c0439584a1093e126c52382e510d6259c437813d133921be421886310e627e2435c1310e8d2196006843c9087292439584e7145107f617d8151046a07f23a3c72b14821384514472ba116290439584d3026627e43a38a49027e2674437908b148204cc4fc8747149204c443e89668e8f422c52088652116290409989f905c61d1c521931f0c0e28a23a3c72b211629048a1899d026627e418784ed246e48b450d472ba11629044328a470df2422c520810f099e0bc443189f910e226744358a490e020ca409ec87d1486088c4db872b148a3b544e78ec31d822794118874506161e343c7800528121e1c3a885d10b9a024c09e927f0e8e00bc053472b90fa290c11189b703960ca426784ed0d6a2794394872b06161aac446800528121d044e785cb0142056c421487d90aa26dc18688798fba28d2435c30f10d6290c5149367229921ae438899d2116290451487ef10f21c7c4e789b70f1e0bec435487985e2183c98f4871a116290443c8a4910de2154438487990a228d2431d08b10c5034e069887890f7505428e487980e6040a43bc4130c1e4fba43ac41b0c0e4fba439c86f244e21c610e89b690df08a4521486d8cf6169c32a8f730ca615c42ec45358a6a48e2435d1431dbe291a434c85514852196098896690c704cc52048598aee216242fc54b06a52166786837500e2408a1efc3df0ea9214e35b86ad088920fe0e880fc842f085c41f886a909b16b415b484989e2158c096444d9d92113241fc48b10bd20d621c80f901c641523dac4f301691c7630d93808a530c1426d871d05d6012c90a835b0a8e14a23d8c0db06fd146633885188f174b4c2d743db8cfe16d219bc0751e390cd6266888c86670d541a980092185) (q (ReplayFast.packedGroup 6 0x69c44c849f0c421c042778729048a38ac0fa416585ea4d540b241838396060a067c0cf00de128400840cf802204bc075806f0022033c17a831b066204bc9b0819b0b4e166c373858f08e9066e00882f526c20cc415a82531ba64ff4784819b1b6917d696085f48b2b01b4037449da1a640a4144846e830f45dc0c340cf819e01ba12ac04106b5033e00882f509ea033c90f843104a20c6c09783310a6e1d841298dce819f00440368627019e00c424e840f04a912762458a391e92289a0c3d2f7030e127226ec3670b2a13720fbc0eb04a6180c0fb8f7d1bad177e17a92e689bb1adc2be42558916095226ccf9d0c320c640e582f509b24bdc2ec82bb0b62496226cc86324ce0aea059d27701661372248c1cb25d213620fac2af03960bd433193af26ea22640fa81a709221c2226cc1cb09b2177a332c5ef26b1193e040834f077111ce36086c908e5080674d8dff1af63a5c7248e2921ee155410091ca8c7f3eec9bd440d89c21032318c59f088918ae1dc90f5037d0d962b383648b9f16c417a85ce81cf0c74073449f839e4a2a0c1c183093e0b6a133c1cb05ea099a24fc23d030a127a239c28308e517e629e93428beb400484c826a8b7313bc95545998a1a16e224ed2f725662122065c437019511ae43c811d01f703ec2fc40cb8d82032a1b4c1c306d206ea22ec12708d9090617a81cb26c2067418c84b509e24d540b2845d024e0904236849d0e86099e77b826703e111762788319083e1a7c0964241824e1664235416585ea072c0ce8319096a13c40368241024e11b423586b724da3b8c909845d03e200340b2401b803600349c5884888eb0bd4278831b08ea17d4236404d894e1294026418b831634022fad0df08d1090697b82408bbf42640f745a18a1241fa2ccd101104915be4068ff88ad7019486845058ca61a6c31544439ee6110a120c31905ea3e7420f82411dca3b8c7bc845a84830c640e593171f3a005412044dd83de07d443344d9a5d23ff20fac1f50a9207ba25ece490332346a25ac4b50cca0b6a259c4c1097e2cda23ac4370cca11ce94e844488bb214c9d7929c886708cc9a3441d876a01041de441b89de461a20bc6890b361bd203cc079082622721fdc5770ad60ef21e4ca8b09122a3a1e3c517152d0da62a185ae86131a443754267808a3e4a071cf7d01c5098e1318a3e81c7038c51d426392e227649b58a5c84b30b94171896e84ab28fc51c8609136900460088e3284a747f44b280db13990946128841b0826287a128ca2d083a285a122c701039618fa0fbc48b147500460378517002102a60548830839b17149c7418983122d445c48677170506267d58b530ce22d3a072c3290bbe17a40734011802200c203cc4951441004600880e5031201bc29481f725e24f9427184f5039a01e43c987af09ee48e440d41f789b64fe434386810be617849e3886f10a616541b386f1077611bc15988ab207901e618781f710ea01e20fbd40d13a5073650b8875143d062600889f309c6039497889fd24721f3441187b30312276c97b80c113ea181c42741c193b6062699989f481cb03949e3415b854e2172072c0e50061049650c8413144d0396278806f0602039409286bb02b64bda092c0e521b20c3c0ac806f024a0b94196878f10321a3433486eb109a1bba092d0d9061e138c092815881ff0c0416d929d039618aa072c15921b201bc072818901fd03960ac90d900de03940c4c30f09c6049634a81250e4105662458a3c824b1cac41740ff831204a40c480a9061213c418083c9024a129c254846902b203fa0c4c30909e20c04096846f232a04dc168836910f2049404f876682b70c848d581010612129c802807110f2049445688a68257138451940e5906a13c4180812b024e11bc09b846d00e212d443c812501ca120446482db04aa1bba09bc4a72189038e52c867713a901e6a0689ca80df122c24a8a3a8063122c51f4011a43e004200fc5f50bc61112008c031003e004497b807900de49dc4428f1d0a2a142435b88ba80df02cc00892f7003e00c403c806f24ee2214180836701c6033445a8467007a012445c813711323c4a09bd0d9026e1bcc23a85ad131225dc4548982826f1ba40df82b681c70d9c93b888525ee13c405984d9060204b416888bd116607dc22e86ad116e11142d0854d02aa230a03cc48b112d00c600f801109e249dc05980af01c622d409682d120321d9c1b493c6803f01e40088031003e4f1a037c88b14b9007e93b92f709e24e7c88480b3060201bc06688b50252007a037d277110a4bdc27880b3060201bc235834f117a4a8a03cc03100224bdc27892770166136418080af01c622d4418812d05a222c480c80790ecd00c65cd801125ee056c018927701b202cc18080cf026e225c0c480cd116a3cc401e83b7081e109c9f78895111e13747b2418989e211ac037846f086e10e496688c082b7004497b80cf026e49dc059801109e2038c05788b5025a0b449e6889d10ea4e6c2458a38826f280c52e8a5b147e1e8c4f740cf898212f451e406f89e218c42354031940628044ff89db048a2712008d277024e004406788a6803f4a742d088c0802313d4095801f243e004200fd27701c602bc18081c0802349dc07180af09e2049c418812b01660c04018800102a2056c129825d118a079c46a9085026e) (ReplayFast.packedGroup 6 0x188424e87cf09ee1384271851c893b1df44ed89f71ec62712116c12f140604bc271822c85cf0b9c11980df269d111e313816482af055c0e24165802e004427a81f5088e12742a784e3092204d426c81648a9f12fc27b87cf0ea246c425e449d802e1dc400b84bf09c613dc3e78751132612fc0ce84dc888f005c25983e1913e12fc271860909ed07d600b84bf03ea12741f087cf088e13da1f0c751103246c41f0896e893b004424e8017134e067400b84bf09c613dc3e7875109bb175c4aa449d802e1272223c4e109c61652216c01109ea4bdc08080c9088e04bc30d85cf0c4e0c1426d855f0d76153c30c8185261e137421685fa8c4f04bc9e64621802e264a30dc4e109c62dfa2e7c12f0459111e27a81350b9e111c27084e3092a2f0a223c4f5026a173c25f84f7088e18263e787512362177e4b6848912c9111e25f84f70f9e1d4427a8135088e005c4aa84bf0baf42d44c745cf85564d8416492b48b2b2c3454883431789160e2a3854b28311036303840c88e70c7c7c241838c3211ca000c0010305147630d8b7e881b0304206449f962a14d45ec416588ea0be405d863d14f603ac0b2849f14cd136617c80170222028c05d889f08ea18f44ec825301d6262c24fd121093d079617785d70df246c4051874f0eaa4b5c3c3877303c912f62458964893f051c69c44758d0e1a048a482b108ea14ec2d486b70dd90046008819b89162862008c4bd093e104c0cd801114620d0c0978962897b127c25ac413002e2662259c49509162c4224fc0170336127c4df898d10ca13844d9449f8336127c008806d002e12cc095ca5d134e04ac43244b3802e12fc27183150e96183c4cc88651461127e24f812f0021127e00b819b093b12544d18a59068625b223ac2f90d0e452479f853705620b3c93e419b83364f1a239c5910ca511764b591b11341066e0cd8125891604920cdc011093a11cc17c84bf063604bc00b847526a600c427184f70f9e1d440cd84bf0b4e0c547a0874b0d2a181433d86eb08ba19fc32684dd0a751276008812f002e11cc25f889f09c613dc3e78751093a066e0cd8956893b12fc27184f70f9e1d443e68823002e44f44b191b1133112464b880a3134d11d625f84f50c4e10c474d847509c613dc3e7849f0ea2124430389ba88eb127423a449f8f9e1d443e68823097e44f43048a8d23622c1a23ac475168512764d3821f14ad124653891b115d111d659f8a770b062bb2239c59500210a1e25f851c80c30184143445d893a3c22206c413081910ce1748432862f0c5c41c428186260a0220fc01702790f1e1d2905686d7072c88d42f78a5a241a15dc2e305ed0a1e2b39060849f0e4c127428181ea22420bac39302e90906186830f13810046008801727c5059e171931e802300442098241002e059a120c143002108b600b824113e507d654d828103ea138c27b87cf0ea208b4534886514fd08b6245822d16f10a062458b8483eb122c5c34165878e037c53d401182ca43640fa828700222ce459b84b3061e138c27b84950faa2cd439c940d052e2c640ad8b1e80230c340088baf175a138c2608221043a13dc24a8ac515fe1f3c3ea8bab10321ce49d092ad281a172c334913316b900462708011050213dc26082ba850f07d4143848b165d0a1e0fa90d90022125414342bb843a2c0a143c21d0a2e2c020fac16521b200440fa828705762ba459f8b3d09c6219215dc4bf09c214743ea873905760b94432935f15d90aee5a38473061e503458d849502b62d12143c4bf050e107c22e84f709c628ca0fac01121b2059415d89b3097e138428e87cd0faa1ecc39c81f508e621941b5447395d62c8c17092ae8577004486c81650576125428b8a2e88bb1f3c40c83e11331107e10e8b0a85774f1415d436b852e2b9a198cb0917820d0c54742bb861a12fc270887a84cf0a5c4f44165a1b200445bd8165136643641338165138212fc270851d0faa1ce418782bb05c20cb215dc01113190596008826721b20594143c4bf10ee08744d342818f9a0874411913d160909f6170935e84cf4c447194241940221944c9422d95f246c49758af683eb13c495592f70c0a07d20fbc0dd169d07d6060840c833746c44c641679366059610e8998828727cc20989f482771d9c17540cf82ce012402282ea816700ec1b540178022033c17a83190662072c09d921f002e4d249b08447016607da00bc13b0022033c0a18017048201ba0a1c011019e0594037413b8022033c17a83190662072c09d81430e224d2443184d9025e040413385e90bb2221c239818505ae0a820a1c06f019e04ec00882f50632072c0ce84b5028613c4097845d0e86099a0a1c0cf00220bd49aa831903964b8c98b413b8022033c27a82f506320cc40e581fb0656075c0a19349092210c41288caf05b604ec14382811c9212f474f8dff045a1c6a0a1c011019e13d417a83190662072c21882510336049c0fa85df0286124431f81ee83eb0044067819b024e059417a831906620aec00882f5019e072c18c84b504a213d4218833109e204bc65782db03ea11b20cdc011019e13d40b2825108620bd418c83310396075c7ce841f0aea066c2ef81430b9e499c98b907903de38a424f8f8b04fa004c2a38e9d1fe239e46e78e97089e42b20cdc41f1f3a15d40b282f506320cc40e584b50576))) (q (q (ReplayFast.packedGroup 6 0xc3c008806f147a4f1c8d784270b4e21820c2c32501fa061410c874705411386008850107e300c4101936f09161e344118a39044f4ca45134203825e4362000c1cb063e218c2da81cb063e218c7748185000217640f84017840600c400b83f1097a46943a78823227a089a1f8c12f08fe107c24583f084f3088c4fb4031806209e403744dd8916266a26cc229133505960b28a5a89af4ec414944c19336051c4c144bfa44e4914347859b017e184c8828571056a4c1437986f50a9a17fa10fc59f043d07de0fb80db01be2a0222ec2cb24d90cfe353833e8277064409d41c18602070216ac50d08b9080616a8200892b0c7c443423b918203b201ac0350475124e051899089231244512447d92e225644ae833d12d9106e2bb901a87e30fc44fb43c9a2ca205a19fc82922510c5e68093311c35081e1038a1885d74c9417542f38c821dda16ac47d0c19039e0088243002e039c03782d5056238ca16ac2d50486005c073c0ab01cd0b561218017064a13d497d813483a7074c10a40d385aa034a177c3bd083a4c02057c1d1203102ae1928835015e1ccc0558848848b143428486d4843f179c32a4017802e080e24589b4802f005c0eac48b139904ee350909d19f902d60de860b2771005e00b82030836004427980b5025e0914179813b05de4af4157821f0436261a09dd105017e15c4097824505e6184c0ea813b0d7a1f9c292833f278d0a8e97c8a2683ab02fc30982f30e0208d41519349062e02640ea433f884e49e209dc571065204ea177c9a312aa266c97c89a483ab408c0ea800b2611080e10193cd08fe005c176c5170279059634e89ee802f059410180170022135c2e385df025e004400b833f2799005e86c84a105da04bc073801705dd0c4634c86a713d50bbe1e4913d104e20644b7896d12aa0bbc896896485db04bc4b841658406089c008816509860bb489e882d0f5e3ac42458a39282627da176c4c31406504c52b8eb10f9e1d44176921f134d0bb61768a3e82cb00c489e8827098611fc245841f027a13c403789f706360bcc158935302ca269410d898882cb20643a882f10e1a49fc334810b02c9089e2458a2684070c44101822713790fc610e899a8623080c188801727910c4624a821d1345080e10182230452106c4c642038622080c52a83f113a5080e10189bf08fe107c10e89a487e30cfc008420380220cac27a820286230c4424983f11351124e18883f1043a263c20dc47f083d0fc60ad80e686230c44195847f083e473a188c49306220fc405f89ab044208744bc841b13210fc600883cd164a124c17286d7235e0cb43c6878f0f26208c40c87af0d1a27bc1f8848b1641124e13c84bf06160b9426086d7052e46bc407878d0f26172c29888230f5e2704271931f27ee122c27b84930c0a15742dd8659081e192c33e85a70ffa233c39744bf8616130436b8011052e0f348d7880f0f1a1e4c41187af00620fc629884c109c61c8c9fb84f70916196433e88010fe208741f84311938609e417292af0f1a208c23f841f13520874579913d15dd09e628b80e6838f08cc18881c704f112d63a88ebe89670b2482e449f9a2e0e1c686449da4e6501224dc0cd1f0512262b88444890f171422d430588ba1112067c30509b645ac0674239859e0b5411c85dc88e70f04303884085ff0bfc3ed440b8626139c20593190e4a0d7409e869508d1117618f8177055a16249c144478b3610b62f48654883716a41599299211e48fa209c66f245d1036215935687c31a0c29d43438c2e126a19cc4cd0baa028c8d89125090d0cc615f847305790a1e2b98f1704250a161df856d076d09f672c8d6907a2398a134c6730575091e17d8142848b0c7429b423b8a72091a0e0c245047607020facf3f04d1073e05f91050ae213cc17c86ff063649140fa887d10e63f940e7929d28324e34149426985fe1a1c8a482a7046a17942ed927d0b12200a128c22314a908b615292d8844f12244da413b8d6202640ea925d204502b60058009015a04ea103c9652362266a0fac2fb0e021a1c8a4937f0bc21f2a0e0c8a10e660daa0cdc2d5059609a20a1c151113104ae15681770c46003c88d883f267d0496450800f06d5039e23f813c802311fc008813c80f31bcc14d82990b52163c9474011833601e4008812504a1004603c8011231604ac0738143092a08a45294143802e12ca073c627002e02ec09584f5086201e4008813502861c5c30e80e70b060ce42458495096622748cd8a948287070424a8142838325544cc84e1050e1f3c40c89a5107a26820a1c33109c2219424f8a98825701e4092c41b002101e6092814300f2005c25f812b0062138c27b87d50e724dbc13e84b32552263a095c017278a12fc3a4812a8287504403cc07904a201e40a1812f097e280c4fe84e309ee1f3441187b303824bdc20689f482cb17d46804143828601e425f801102ca07d44ae89fd0c3614d20fac01105f20f849aa8031002e12fc27184f70f9e1d4422e91b1044e254a0b2c6ff002e26844c989a709c613dc3e687cf10461d4426e816513224ccc4cc4165a5ee040418b82070509050e11681f480f3005c008832502ca12d403c8143033a04bc05d83430cf20be40758253224236ac0ee8d4c868712d420988130686258a0b2c4bf002210b40b28447025e08b487992a90cd2) (ReplayFast.packedGroup 6 0x495a0f4c2b30de507361e487d0838f037428c41c3861e220a0e0c42502e506d6093821482e3441435580bf0ae221fc347416f846619dc775416d8a82151c32a414d8ba2097a047c2c925a101561c4802b032a015429c8f6b011e1cf439d8f230c52053488681c71fb505661d8817082ab06b402e4011802207fa0a9c011106d05060088420824b00444f34119802226e2089c011149503fe0088a1c81f7004421140d780221262068c011146d032600889d0818f00444cf40bd802225a204ac0111309019e0088a2a80c30044526405f80222942023c011141900060eb819102ee0dac9c08001008e120402f837701f6018404a80bd00ce07cc0df83af0752031c79785270b423c6c2a285bf059207ec138820d027a032406880d7090a170a06bc45508f6378482f8dd881a312142e18dad020e378a064c0c901a203fc73940d19f1a1e6422a8d9d08aa1f1c6fb40c99b62041c6f2406780be02541b5938102ee000402380fb0902035c0aa80c70966019c39940c7818e03f205ed38102ee0004023805f0902035c164831f0bf211dc0f981b51f460a6435f81011ead02561b59381039a00040238481059a05dc02f80fb00c21ccc21880d107e901860bb93810002011c02f80fb0902035c18081cb1d960dac063873301fa12cc03080bd02aa0252030d3810002011c240817700be03ec1b580c701fa12cc2b882c92462035c1bb830103963b2c0c881d703f609c40dc81b303e616fc79785451e36149c2a3820d10b203ac06480611c5239dc74a90b91b9901860898f611eb61d6c3b18f2500c203fc7ec8f8d1ac101866fb8e3d00c239ca089c0e31c59032606481131c420464092816f0ed23bfc7ba8d5c824b094c6d04119a0b2156470741139ec23d6c3b18f231e4a1f84336855b0ab238fc7ba8d5e819338a47d08f611eb61d6c31480c902de417c723844f1b5d03ee0a980810179035e1b58177055a16b4305800e80bf00049c0804706d6017c06b85690bf2003c2d740d78002011c9c0848100be0dac0bb80d703d648d444440d7800207cc0aa80472702120402f830103963b2c1b5831f01ae4ba404240d782ee070c15680c70e6603f4259809581d6019a02fc09506d64e04000804709020b240eb815303e605dc797853d037e00f42a385270a8a16fc2d08025220206440fd82711e36049c106813d01ae03ec23d81131c423d6c3ad86291c7e05b4886805f1be5044e82f83490f3218a40898f8d1c25044e07f8e0f1f62376a07fcdc91d1242e471140fb823212347ad875b0ec618a479280fb06f20e3c1a583d11ae503ee07d8e731be63ec471c40fb87063f6c71e40d79c523d6c3ad862901ae03fc7ed80fb1c7503fe6fd8e851f62390207dcfdb06fa391206bc0c908f6417a064cdf51c76018473840bd891607ca04ac047085d019e2b8908d01f61d0436540478002072c765938106d605dc18f871d2452185402385b5087a0c1411e886301fe0bd404a85cb0c8a07ac32180c7037e48d40648067024e12cc360847d0279019e0428041220202f44eb80d700ce184410240d796a207dc8ac8b4e819306fc91a823d0102008c07e843b01d6035a05ec0db2202021401e812709661b04404813c812b0dac063800103e6054c9c080470b6a08f40bb8095036a03f47d14095800207cc0a9831f03964e0402385b510c60bd4914843d0e3a08f407f836b0caa0734399843b07ea04d2023c5e92729000600081c1024a0004450836b012a03f40bb831f045a00040a08047027a04c4008801714a205644e8404780020dac064846a80030dac00082f505f607a40bb93b5037e06ec02380bd055a15fc050811303e2488c3ac882106e220f44e48ed514410dc61b88b6726d62f2a1b8c48f1daa2d820f8ca590313123c51e411392de25b44ac8673022606244058a92831317444b0411385ba1c2c40e87350dc2121434a813d020212ca05ec95d055a3e4c02181f70312180c6eb4047800207a40bb836b276a06fc2cf93810c2a0c7c914871d000207a417d82f505ba0dac04a80a102ee0c147c991e7008e010c0df86470b56440405e811303e227fc1b88ed516910dc61bf837101b62d342088b4a83e32d4c3d88b768227044c53e40bd817a257c089c37112c210444b140bd817a276406d81f11dc2044a0f8c0db06fe2e947688ba6817b011405e8751114902f69a089d6808b0c3c05e400186d602540e584bd000207c402280b6800317a400044bda7020dac0bb81cb012a20349ba8f9323ce1e840a9848b9e5e14f40df448183964e4c76b447f8d86187a23bc53d1e5d10f638187050889001e003933d2559109e0039104867b0cf41f8441f89a61f0a1f8c32722050cf621e918286230b1c85142a1920a077c0f08d54841b0c9c2dc86c7041909460088af0843300444fd899f043a26e2101c301090221e40f7406f802227440378a4e83ab09444df4165942611dc51e4159867a2932073c011149d01be8ab8a3680630c440b2401793f6004607381d504320044037803102b2130c271847f083e005c8d287510eb21f3c41084f723be103c2e5827f278d005e9b591a50eb220848ef84dd0ba628e2008c20300de005c17c9355043211fc20f9121002203ac06d848b098236aa10cc0110979080e71980118022039c0ea401189c20fc4101803109c60b7c98f848b0c0a)) (q (ReplayFast.packedGroup 6 0x63c09780f9077a117c23283bf024e061c07f805f002e0c3c0e48023114214a4063814f01cd07361e585c503a5072602f830f00160584101862d018e053c0a9418782ba048480e856281df065479d81871e2e011c0b284f101de11a425384fc81df0a24039819d1e26063c0b284f1039206340b5816901e61a540e680ef0f061e143a888190f2213f425584bb09a6134485a81cf055e0acc36685990a361b143a29400839f044434b927f16b1073614489dc83933f2c023419d832a059479d93230af615e413384f108d2129c27e8046832b06b404581f91e7610740aa416b82ca0a2403984ef0ff611fc0e4816509de3cec193816b077a119c394417b944e123c517416f9432123c510416b9e7605940ca828902d605bc0bd419586ee061e78b826682f7011c4f889dd02620c2c1e4416f89de0a2418e82af24c211fc87d416b82ca05ac2778289063a4984380832f23021ca48488209052505ae0b282890a2e0ae20b2cf0b02d63cec0c383bd032a067479d8187077a05ac03982891e5a03cc0b2816f008e058c0d38169026204f409989dd14221a740778783103205ec53e8b7705e2133c38687d11da21c3c3348af51692172c89a417b8f0a1e4454292ae82df0a240e641658512073479d8187077a05ac14481a70566148c3fd817b027a011c3fd832909e61c041de802102c604c405f833d220a12ec268909104121a5c7d783550526154416e85cb141205944ee816f138d06760fb819d1e7649d40ce82890ff507360399315052a49248b7419d9e76061c1de816b032b0a240b4813d01e611ec5ce833f16d5061e14481ad206105ae79d828906ee099c0d6829e821b020c045806b076902f60cb814b03c61d7c3f88510817304bc00c406d8866017a00cc2bb026a09440e680b9017a0064064806d00be0ba40ce811905620c6c0fb8125028e04f4033810d01ce487c33c80ff086202540c3816a821b067408c9155104e1d4491980d080db01b40c94019817209440e68125017a08cc0fb810f0032039c90f81cf01fe034402f84cd26724cbc03386fb05d21d543ac8669094610541e087ad28321104897401981b608cc2678ebf04921d3c4118781054204f407a810d05560a04077805f032a006404a42ab8d2a1a9c882805e854301b4033933300bd09460e68125017a18b40a98135063614dc064823322c603420e6c1350e2202e60e680b901ce4ea4128412b8446005a05cc0c7017207dc2e9812b0179086e9948066839b02e405e80c7024a086c0648251046607dc033833901fe0a8402f81cd01ce0be406893ab07f10a860fb8067067203fc3da80e70ba60bac06842518172031c0fb824b8452005a10dc4a1026904ae226825e817304d405e80b90d2a04ac15581e5043616a4379421b81920aac063809504364ea4073421b81b63afc3a9877f267a09320f2c15b032704f40a3c47b01a104ae18d8537018e02e409280bd0c5a064c2678695019204ac281809482570ad42d4824b0dd902e6063843900be0ba431680bd043604640ce80c90172064c09284cf062608cc2818095056a12d412840b9833a032406d80c7021e0aac09593a9012a039c0a380b9099e09246d18e1905860b0440886b90d5e0794150852501fd086e18d80c70872017c17480bd062a086c33c853701ce032475f874f1046108c392421b8436031a226c0dd01a110e69138135023212fc10dc21b012910ce89e80668847183c03342eba6723b84263427780e2419a128c8270f0609da0a9c1f70326039c09a801721e619a4988812506160bac0a992a925e2032412880d101be113495742eba622017c174829922b6018441792a90e72503406442e989ce019a0dec4e7040906ee280888505d502ce0dd81bd0166143a125c6690495064e0c980e685cf135c16d419383ee064c068847b027a11d4143c48f00c1092e77a8432832707dca0982f9024a03fc09780c9063602f411980db05d213349d987530efe092c33484df018e140c068809505ce4d4c030416183a2467c04f820f1dc63b94243415f850e411a05cc19103ae058488c911d0d26057c21181e11a79022605c81930111108e73281a1034a385c01f8cfe88430f447ba858b01f50fd61fa810b020e333a1facd37021233321e4c95f14121f744f843b192ba27dc97c8a0086ff0dfc6df83931b910e2e4b28a190146266a1bfc38706f6370a1b8c109073e042c6ce43458b2618c2182c60301d6094c0718dba860316a4045404f82c2013a15dc0610533123c06841138232005c111821925e2044a0a7c2e1029e0cb2138cd1b080a334a133c26707360e641c08d0e82d710540b54267893e0e7c1c48e84847b33846728cd50a5e3ca43e94215842a0e2c1a2866a845b3fb403a9196842b0e2c10a839106f2343a10acd07070a39ca003c4cf061e1c7c15d878f0cd2206400386f4841b1a6410241f7822611ec51c41139472044c0fb8a5509a604f4099813113fa25ac97687530efe083452b8329027e0bfc28b8f4d1342274c52982e713d1083651c8113026225ac099885113f9081618792a483ef044c0fb813112d507de0fb89fd040a1e3c3a892ed147108161028a5303ee27f4089820d14ae1ad4133420d83ee1cfc4fe4205822604c44b592f9147103b621c80ec83ff134c3f441f78266044a0f8d0d5204607ae3fc80752082) (ReplayFast.packedGroup 6 0x3bc202dc0471f96016c508802f06560b8c4d7830d010e284c134821d138e265404993dc810f00bc4d7804703ee450c8e2405b813a283c017832b0d1e021c02d8416810f011c04e86b513ba023c0438a0f005e145c09e80f5220a1a54006895f163a284c50289c709961ffa047c047013a00bc053808f1655029e42b8046813b027450a40938166054444989dc805f027450a804710aa00bc0eb8ebc805f07ec04e8047064a265450a81310e0221540fb830312be2a14509810f0df2030c4e38ec325722774118830b052e1e343c787870ea22064911927f0aa6477c01780930b9a4cec05340c3813a285402387eb1daa0c2c50886b513b902de2f786f681670a940fe409d861e0cac1e480878262011a03cc00d0611016e15993dc809f129c256401d89d22112006c7070c5a013c0a98133010e1c1c316804f02a61e7412987070c5a013c0a9801d20de176c2f2885b0f3a01e415b85a90dd6214c006835327c2095421583fb24e5003602d87070c5a013c0a9801d20de17942ed879d00f20adc2d486eb10a6021c075800d09a61c647d6885b0322212c09e87070c5a054c8a180bb227e0dfc8ea847b1a7e35246a28d3b1a822e4c5ce852d0c1e046a02dc7070c5a013c0a9801d20de17942ed879d00f20adc2d486eb10a6021c075914310b602ec0c8800d035a3c2c3d3884b07d2030c02d401d809e1c1c31681530f3a01e415b85a90322021c8a1800d01d600740d6864d0f4e212c2f583e91e2e02ec19d869700b7475469f8d45199a09ec6a0401d8e0e18b4027815300f21e7433f82b70b52003405b87070c5a013c0a9800d00f21b94269879d010e03ac33f8685056e16a40c891430dfe1b5c289857d09da48b427e80bb08560d4c00e818100b6021400583cb0972117c129809d23aa12341c5409d9a7e34dc6a28d4b1a760e4c81f405b8e0e18b40a984d309da144c37f88a30cbe450c2be80eb032202cc093812908be12e41e5809d05b61c4c12980c30176475469f8d491a8a34ec695805b1a8d030e061839f072a370a059c0eb0166094c1b880c399c20e4c66d40b3817603ac8ea83f4803b0dbc00980150039021e383862d009e04c40a940798e0e18b40278153026201e406780b3010e1c1c316804f02a6134c00686490b1e16a478082c708b9021e03c87070c5a013c0a9879d0852450c215800d0dea1a141a980c32542022c04340c38e0e18b402781530dea1bcc7b9879d01d6450c29d8579231a04ec0618dbc819f1c1c316804f0266054a059c7070c5a013c0a99143012e02cc00686f31ee61adc05bc53b0c99016e299805a816701e4383862d009e054c3ce84d302e210ac8a180b3011616a43798f730dea21a48c640b380f21c1c316804f02a61e7407584d302e210a48a180bb0856025c3798245227e0d4c19d869723aa34f204bc5a91359021e0758253012d01e6383862d009e06ac0a9404f810e134c03c84ed009e192427e404f80f2021c09985ed01660ab44d680b3055a021c03c85eb0bda04c405d81f501d617942ed8589001a194c42583e9009e1bac03c85e50bb6162400686ff0cfe1c4c29d849503a20612059c0790bca176c2c486f2812f02ec69e8cd91b7236dc1cb91d4810f02e409a80790bda021c0638095044a005a043c1f500f217b40dd855f019e0ab40bf80b280f338449d48135001a1934269906f1e021ba437182c9058e0b2c14d81b500f10036383862d010e054c006858f0abe02da006c7070c5a021c0a9800d0bca17b42ed858927521bac04b8218801b003432a40af893a496a043c1ab001b191470887070c5a00340a98429228610ac04391d509a63c0416380af0d0a0d4c8a4864701de413c880904109d201d409640ef81d6094c1bf400d815e1a1404b86451c22452432386ff275203bc2698429228610ac043835323aa03cc4d682ad0de6463435d858902fa171419d8085001a45c41e140f3a09e440497b40ef8c8a384405bd3a9026902be322809f9c2250648378134812f1a141ed408f90ae486a039c4e5041900460ca81651e760a240398169033a3c4c0c681a701de0efc04782d7059a12dc16c843d0a8e0d341a8854b0b6203cc07c85630e66027c05d8fd7026204bc1368010811f02bc1448f3b032a03bc1de816508be11941df819d00e60634789816b031e04c40c3808f02ba02ec7c980b71e22025c25c88051f361034771408f82ca03bc0ca8f3b077e0ef4232845f051202bc0c38073033a3c4c098818f08ce0ddc0c681a7032205ac0b08547024e04cc091808f24263c442fe408f8a8e048c22281fb0c5a0ffc30081d7011e1b1433382b9242a1b5ca028253004a08f41178f770ef635148768d8282c3059407781951e760efc1de846508be0a24057818700e60674789818f031a069c0f981610016049c0e684b909a610340fb87f31d3219047514161851201cc0ce818d034e07cc0b280ef032a3cec1df83bd08ca117c05781871e2604c407c818f02d6158c3998161233e04cc1ff92f30c0a05bc0bd81cf04060b8c0e9420393fe07e624789f683a7116452d848f147d073e4b8895512de25740e4c30f029d061e1a784d107ce0fbc81d8562815f0a2479d819501de0ef40b2845f08ca0efc039819d1e26061c1a783e701f2158c39980ae830f006479d819501de05941448073033a06340d38f1302d6)))) (q (q (q (ReplayFast.packedGroup 6 0x9462a3825483c30784097802f1cf509360b2814701a2340a099c5b700763b9a098c017026604c44f9896104da277c1288a2504ce07dc1268a23096209a2128c017026627cc0988961061e0942136c017026627cc098896106160942134c229132d099e00b813112c221544d8813313e60c34128c7dd1431093600b86b514423b544e4870103ee08a44cb8ec3044626c20c9c6350aaa03ec3de819283bf09242db803b064e3b9c0ef87268497266c24789a284931e2c01d85b681eb0ca407a42458926256a118c9730146254a104ca2312de028c4d241439cce39640a18e5e801f003c00041df8ad2142c2d741b188f6121451d4199811e2c3a0bdc5690b6e16cc3a685f10461038e0cc805721fa11c2062c02b033e01f201dc03b03be05ec731403b818a077c2fc859f03ee08243198e6b1dc600ec28540c58492167c0fb82090a12169482385a30a82031479b86331d1e04ec73f40c5802e09240d881330a7e16942cf842f079a082428490470a8615042938191239e07ec01d824501c639d47488e2708920312071c13b221a3a0471084011ae100ee12485a5007606c41939039002e14f429f906f03be150c2d1820f250a038c73640c5953a0312124c5a504923c5c2a081e48493167c28481df0b4616941b442459c7e04ec72141e583ca05740178e748413077c29e8e6883bf08240ef81b90a7a169411c41c78aca071a11cc02f1a45082610481df047206e42a1853f0a4e06446798d270072031422487631e4a09241a5420983be169401741df8a8214f473e85a30b3e14f42a085430472091486a85a51c42077c0d781f70c6639fc0b7850b0412268a122c245037215046858e750b4a0572122c5a5005e06e42a1853d0a7e149c0c8824b19de344c6888039018a1d8c7928449048a0d2a125c5a5027509262cf85a507d909161e6859f04721694217423d80c60d9211cc1b90a82169410d4237846e34140ae8e70846f00bc09d8d0c8467118c89f420984121a8a002c00507aa1322118c73107e2142a0bdc59f03ee16942d1817b02de28ba117c65304ee017a029c05300f905fe73c8d1b02fe3a5a110c2e305c2255210dc21b1cf20594685421b81a200bc68d421982de033c51d4215894a129c7ca8468842707fc32a420d83fe49a208cc1dd02ba34540978e8a803f0c1c173400f855a0dac08c8177001e02c43058597003d08261638ffa8407100c2028d8e83ff10ac00b41fda1aa191c10941f5955e2ac43388ab283e302ec0e5882a83cb342c09d8d1483c3347c0be8d0a83bb347c0ac8d1481ff0f8407f41d38826184c19141cf80820d5c2849046839b013c21a41c78e3609cc3ec41bb80120d620dac42b07fd06ae0d589be821b043405541ab936a255c4de89b1038e26320d3c65b0911067622b8d4e832b254c110895680fb0ddc03e419386ee161a07dc37701f5063e1bb8348831b0ddc1a340d786ee035a0c3c37706c506161bb836083030ddc27f402f872a00ba0bfc397005d05f61c9802e82f710640174171882200ba0b7c497005d05ae1c8802e82d30e3c0174165873600ba0b0c483005d05761c4802e82b30e1c0174153870a00ba0a7c383005d051e1c0802e82870df4017413b86f600ba09ac379005d04be1cf802e82570e740174125873200ba091c581005d034e16780d282430e3c210411b874e07c208cc51b05a9035623080d4822715040ac40ff83fe005a07ac2ff002d03ce3ce801681df13141eb40d3851e034a073c43d0d89037e822836d015503461c6802e819f123401740c98d5a20ca063c1cb05ea0c6416d40c39302181c4c540b98af601dc3bc40ad824202ea055c5bd077e00ba054c4851761029e26683df022902760b6835a806300c409e409589da005a049d22d002d023e0478d5903be35d2047c1dd03c23892043c561002d01d6098801680e704cc05c406f8852005a036c3bd00cf099c017406180ea419a02fc3b9042a00ba023c33b005d005e15d804703ca005a00cc47b0279005e0c980170a2e006202dc76f0aa5005e068805b01ce02e400b812506164f4403040198172019c063805f00b6039c00b82e505d20494189804700320864102814f0d4e03fc055813c80cf017c03381f700b6039c00b8125052e011c00c823702321e34411806c80cf005c037805b01ce005c14b812480b70494383815300b602e400c84db008e3c0c02f829900c2051c12580c70626011c3438ed301fe17cc37f801900ce11cc060811304724ae202dc019025e011c00c870702a6005c17e805b00e608a411580c702860252039c019008e4aa4030801700e6121409e407389e6011c00c8073106a02b405440738452031a02dc70702a604ac08c40478172006400b80c9008e034402d81f710164bc4073405b8172005c06482df00b6017c187832d00b6017c05c801700df1e34411821a80b703440a3813d0a2e0a1a023c0b9002e032416f8047027a016c02f830f00e60cb4030878d0f1e208c40c806f001a086c0fb404781a2032405c801701be0b7c02d805f061e011c043832d0f1e1df438380c705d20c9498f820500ce181c34a81f702a6003408080610cea21ac126823111020252043c05b00be02e400b80c901ce22a4068405b808e031c05c80170452489c0fb4047818e046405c821d002d00be01789f10266011a017c05b005e) (ReplayFast.packedGroup 6 0xa4c1218073244e18b405f83290c861b4c003816d0a923d3400d80ab23d609ac15e81910142029c06e801112d9029e4fb824b043a06aa008c0dd0022255410e895c814302846e980a38dbe375a050c0bb1d6635141a98d42809b489c109829f0b3a074c2d5800500ea02fc88283290c26069c0a287e7013e01cc15e80a1025a4e2c9a580e900990286291833f009b4f6c182401194ea29b453787a314e500160ff85a7000a145c16582c304aa001e939880524b5001600281ff009e0c848d5800725fe1eac156828d0021001e0ff8005012a024c02791ab0b4e001c153832e800f01342d38005001a110c1568006809b169c0ff8005012a024c02791ab0a1202ba022c9f7147a28fc3f789cc8023169c0ff8095025a106c177400783fe013c2d3800d012a0c848d58299000e49cc20e85150d723c2c3d5835f0d21001e155810c800b00142e58254800b001c17481ff04660a4c0398131000a0034008804d008a03744fb8a3d0c2228fa026d29f13d901160ff8007046612ec002800d05d20a4c0988073002204543a7810f008a297451e8a310df6139c1e08789087e029a022c1ff000e08cc25d8005001a0ba4149813100e6004408a874f021e1be496b866925fe1eac0228a0313ee27d427383c10f1211040534045800e00140228a3f115e09544ec874305664fd2008c95d12e225bc18781d8800f0014006807500e604f4008800708f628fa008c47b13ed001e003847b1479001e27282e5008a0d2c102400580ea07fc027800d0146001451e847b027a095443687431f3200741aa8127025200447b34005814607fc04a8299000a25c44f78a3f08f622bc09e89d90d02095410684470bb21edc026400583fe025414c84bb01260724172800512b6203c33487ab0d2a06f44b14005861e00143ee89e2800b1fbc1878131014207fc40787dd022e001c30880050cd2273406c85cb07a61eac17d92511cf243d413241c9812a024c098807313b625744fb82f125d61d3c3ac88230f66208417a81c90c0a08320e4c4e707820c4c0ff82990976013c392840b0d2a0f4c9b687aa81470034043813100e60824248824501460c4c0e489550fba266a1abc0d70f7e063a0cec35708a606721abcd5108aa35da1aac3550ae608321aac5a703fe14121a9c1810fc23bfc79183531a723dd46d243539ec24c9a1a8c1071bdd0cbe37986b9015d028e051899282e30cbc0b882ff86a60bd603989f481ff03fc17a42c5858a01cc17f835114660d4e1a9830f0fba289a1a9c07512c50d46207816301b50b161a8813081b701d40fb807305fe04c41a88a3112c6174411482c504be26643c780db0e8a08ac4e589e1016604c44c08351882a07da1a7c095025905a60b581691a3d0d36685812b1cf50d2e4b886a712b50d266ff81691c050cfe29180751e9d0cbe0b88a3284e7398c733814f1cbd08e62b48fe0826b04d46fe423385420a620a4c6550ca61a6c0b68575087a0fbc30040c5805605243ae80c4811f07cc047824a820b041419741c7807610bc1a683fc820b08e41a581c706920cfc78b8e7d069e041487586b2820b3c5c725828902ca3a4c1f182331d5a041488b813d08ae3802082c565054212e422f8e0104e61c6c3b587c9020a1aa46e890e51d410d3e0dd8e7c869b0a8406483c5232a17c4222434b866639f21a4ccb1191a15043cf43478f2a44ea19fc1c71a1234740ddc54103761d920e3c12f1a122fcc0928d19038e34848728ce310be0a241f182331d5a0cfc15084b908be041c67441c7824a34645f981c71d5a0d0e11985771e3a00241aa423385120f8c11941c7824a34645f9857f06660a241f18f1719f20cfc22882a121d612e4359845f038e33a219fc13d222e115c67441c78db2071a124c5690a7a3f941248f1a8443088498f40559bbe37f46f48ceb18b2315c02a8e08828f051c0b2815d1d0d051e68a81471a35071e32c81c6867b3f4c9bd433b865e18cc692815d1d1d0cbe691815d1d190c9e09d8e56864717fc92b41359bf204d46ff431d91320b1c774431b846e0c0c04581b905f10c6679e835307b20d54284920b00d905c60b88130849b0a241fb84af053108de126823684930a7c4388248862b12a414c43099b7a041c6f843038612049418143098612051c0688e7286130c2473b430d861a04ec0be8e8a861b39d40ac8e7a861304ec742430382b205f473842ff826207dc20a89f485fb151478342f985f20a1e0a3828685f3395409d8e5a82f714fc2f886ee802f05ec00b42f59e0a005a0e6c1cd002d074e0e98016836b06d400b42eb886a005a05cc0b9002d0ba6352801685cf211c00b40b7816e005a027c04f002d007600e80168383070400b42e18dee005a0b9c173002d0b5e20f801685ab0fc400b42cf881a005a165c343002d0b2618180168587210c00b42c1902a005a010c021002d0aee42b801682c7058c00b42b787ba005a158d143002d0abe258801685573e6c00b42a189d2005a14fc4eb002d0a6e2128016853313f400b429789f6005a14ac4f9002d0a4e26a8016851f134c00b428989a2005a143c0d11ca509261938248844b04c41258231044a028e051895c850309fc6738cea84ff042c0848d9e84f701ac83342778c8207da023c3bb008d09b601c90d6807716dc01d85ae84d3167c21642678a8e02aa12ac1ff04fd)) (q (ReplayFast.packedGroup 6 0x3421780351c0e33ac1d68df9005a0a0445f90e31bbe0a540cf81f701c6030c6f487172302109c396403599d6009c6ff83ad1bf200b41d38dfd00b20a0445f90e31bbe067c7b580c5006a382c70281af01be015201acceb004e37fc45f828121c6377c0cf8035074e37f402c809920f6015201ac0271bfe0eb46fc802d001a43c47778e091b0a3f7c3cd8052804f02a416280351bf2019401383a31bfa02a482d85ab00f2100c2028281117e381c6c2921521c63bbc02a4027881e00d46fc80650152009c6fe806d083a02dc03c84051b0a4c0412882ce804f380c05b8065006a37e41d28ceb0152103c31682810096485402181a51c12354c29586df004e060402b87e31bd21eec05c80fb05320f4c4028e04816f02a4162406580ca02a401a8df920b60ccc67581531bf902a601a8df901b202a405b8dfd02a633ac05280d1837237c205bc0a901b200d40dd8df881530364032c0351bf2380c095814f19d6415c6fe403580ca00d41a0840f02d604d48048cea80cb0364162811d006a034405b8065081e013c1d582eb000a16ac8008ffd1b3e354c22583d101522eca05bcd85075637f42028079058900d609080b70069048670181211aa502de3208e02806b103c1a4812d006a04b4701852d081e0d241e680fb0f723bfc0c680371b3e04a41e68e03016e36140a08dfd00d609ec7fe8e070322064a05bc1f7016e0a2a096c40f0692380c675811d005a0f347aa858b01f500d61a083b500d6380c0fb86530caa3ff42b9819120ce08cc00e8293015a037c3fa81ed0bb238246cf8ddf0cae1b7c224803482431904090411d82620f3c7028ceb02d60d0420780ab01d20a1408e823305320a7c162901b00f208e46c284071c0d047609883cf1c0a026c6a9816b052602b40eb81ed1bbe067c136844b0fea367a04dc3d1026101de6a98fbb1b09012603a93f2801733ac0858d9f19d604bc0058e0b0aee0e846fc829b0086354c0138c5b117e0a5414b81a5009237a42ad81751c12196c03b846321de12e203bc5c11c0a0f5409840498016382c1d08df90536009c62d8f0b00ee16342318ddf0356026c88a8d850eba014a021c04319d604bc14d8162808704742bf80ab19d637fc09581a5008637a4024812907e63f4c0758f0f1c0a419c4638e0b0c76192c36e812d17ad01262ad8ceb02563eec90a8d851c121b7c29592bb0fbe18a437e4043823a02e417387f480170ea41d38e0319d606941d38e03052a0ea41d08df90502155c34a8ceb005a05d470480431bd23c2c09b846d117e002c13080ec808733ac016852d0dba015a005c171074e380c1d08df90a5a0ea4675829b04fe316c0058009008601246a98ddf034606ac0de81a71c1506f62318f0e835700347a291671c0e381431781f6834f155c36e92bb0fc23c8c8e4417182e20f1c6fc817d2012380a0b8cceb005e04bc6fc8e0302db09bc1404163823a1fd20a2c3e30cba152c0a1c7c50971037e2df80de827700341814129853604a2096c48508f62f2a094c2890465046e14d808a822f003432941158a8e1eda074c3b7046d039607682ea80af156c02b92bb00fb3d0c03e40df8a8a069a01dc56d007501e6039807512c601e415182ff146628c491389f500f21b5c158824b043a26ca03cc0e501d2044403c80df000a021e00680870631037e002800d01bd01e6002800d0542145c174831902e204540538117015e022c82391230a1207a403c4117801a1d9480490df06790456002800d0229037e06f811586060c0411b40e981ca01d400280cf15150396072807316f903965de80e51786004406740e581ca01d454740e5861e1f745de40d9812a0b9a04bc8bf012e032602080bf06b20f1c81c87d708de044c81192f70dea166205fc1610279025e04b817d027602fc0838351201237b205fc097027605f472f806b201640246dc4097811606440b08deb020e36dc01e900b207201ac0348d8905f2050c7298e31001a0a5c2b386fd0eda1ea411e8409064e09242b4813d1faa071a037c00d085d01160228964801b01d40ff800d012e04640ff8097001a079403781ff1e79025e00681ff00de022c1ec82190b520c32006c29700de07fc04b856f2012411c44d829d007e193405f82c705a207bc8db800d043102fe0ff9045012a01bc44d800b208e144c1e5856f007e402414e864d017e12e422f8f17025a15ac18e91b7001a07fc10c40bf80de1bfc16682d903de46da04bc1ff00de0ccc14b8073012a01bc0ff80c9236a192408d80bf1e42437c86a836d0ada004c406812d25ee0c4416882d301b2118c1e5851b012e1b3206cd19508da172421b8345135903260ff81e0817f07fc78b81fc816b0a4c78f40af863202aa053c515066e0322050c36d03c902660448e0519d603146ef404da36e471c365401f880e362a00dc40308123632008c04d017e190c88281ff00220dd400d85470769006e14f91050022035402680bf0c86184c38081ff03a61f9c291801a8023013405f86430c2e184c1949105002201cc14f92270e0207fc096934b003e11143f386610037006c403401f817e190c194910500ea489c14f87010bca151c2f4830701320b6c00f828305223d3405a9037045d006e1f7835a80230a7c0ff8299009a004405f80e50c2e190c0034011857607fc0b1804d236e0a7c0028fc30532) (ReplayFast.packedGroup 6 0x4bdc01dc1b1027900e6006809c802b003415e8014806f003401ac27d026100ce0018f3d10be1bd2009c073005a004c03a8035001a001404a8173076200ca01ac075032a004c12087dd05c60cb43c68823147e26d489e8078806727fc4b68a3b04821f72017c757147d00b6045802280270034008808b002500ae00686d30c86099a012c2791369007628b80be800700740018025004f0c341b98008804b000c00e81188007000c88b800880070a8428b802b056a0acc001802d004e01ac0278ff9201602d40b98024805b0a8418a80038542003421780a700560acc15a801d0006448c82386eb0a121a4490f8009001a049c0af91ce800700740068003085d00ae0458027803a008c013800385420a2414c80030012078422f90e8804f10bc0574023801a004a00ed003002600340fb801d0012008c86f801707d20cea00ec0bf05660ad437480750046145c012828f003a1c52012c0cf0089008e801800921be079200fc08100fe008a00ec28f05420fa414c401b82fe05a41a6401580f2005472d801b1cc10056101801f1cb9002e00483a900d60e941d5800b0252007400a9001021a42647fe8033004a0c243d281071b9e37146d58d4d1b6a0b141e8855b032e18b417b4015801600241d483ab074a04a41198293004e005436b828f003a0d9c083848f0dbe00b40158dcf01460b1417e82ce805703ac3fa827d228200ac06d8e9c805b2a249498bb4805700440d9811f054a0b3c34d85051132166430040279d2e39ec01987f5013635f200ac009075208cc149812906ce0eac00580151d2e00cc16287f5002200146be8e671d6606cc08f8026802b00241d4823305260a3c00e812906ce11441d283ab001206440058107002a0c246e78dc50f4a06cc16282cf1b6a36ac00282fd0ab600e40ba8dd6802b064407587f5002a39e472c8d71058a06cc08f82b31d660044013c8990a0900562968015257606042ad862d01b6398c3d28e48802b1f843f28eff0f82035c22480151d3a398c3729140802b0b147ba80051ad245046c040098056009c00a80090016025c070802d061a0a740358ff9006600bc0838d4c8067041c6e9402f805e43dc79187e1006605f473f40338aaa18dc0b78584805f05f4710402d807a226c186402b8012022c0dc8096804f00240458027037200547319009050d009e004808b002a0c0c03580851ff200fc0138e63208606b41004027802a002418180272086194c13b4027802a002418190431d4a194c31c81f6802b00ac0048027201e010404583c7010a40e4034802d037200cc00a802e806700a4004402f805e389c6e58e431b263a440198e8a805f00bc0a78d951b9e392474e8e2900670d1c7db402f9d4e365c7268e2f1ba644ec2b390ce805b032400440158082021400a807523d500ae00480e10012022c0db83c704e6009e00483d900120104042806900a2022c0c89039078e46e41e683eb004e0adc1ac8527001a033c0f9802d02b200ac0cc402d9afa3a8c6cb8e2f0122078c283402b82b2048c6bc8e431c4e3a340a580bd0eb63a3c31491f90a15009e08980098012004e0a3821b0026009c74b81651a3d009e09781251a35004e1b682a105320a2479e400980120784006800300160a04872804b02c2033c0b78109027a347c0ee8d27054243ac1a191bd0a5633cc69486eb08da041404f81390aae19645e58bcf01da17341218216801300241ae816d03c900260058013004e00247904027801a4b840f2803b01420a8414088bf0dce0124236401382123452005c0271bfe002c14d80131c0600ac6fe8f2120120024675802f25c237e2015c0271bfe002c14d802b02ba33aa015c0131c06009c6ff800b01a2046a009c0271bfe002c14d817d02b204bc6fc8dfd078e33aa005c0271bfe00b47018035001633ac1d783a91bf237f429685590026377c01c802b1c121b7c224817506ae065c2298df11bd21e94705402b804e37fc01a800b19d60ebc6fc80131bbe00e40168e03075237f42ac852d0056367c22587971dfe37c43f080331ea20d5c0cb845108a637a48138e0a8067002c675802d1c06009c6ff8035075e37e46f887970f323d741d48dfd0ab2121436e81871c16018c3d28de88057004c6ef8035004e37fc0058ceb075237f41d78df9005a380c01e803300ba37a40cb802b090a04f46f8826101c900ce0058ceb007a004c6ef8035004e37fc1d48dfd075e37e40168e03032200ac2478df102aa37a4031824e805700e42ac852d1ea2431c3f082431dfe039400c818e8027002c67580131c1202346f84013801633ac01f802d1c0600d40138dff075237f42ac83af1bf214b462d86df089200ac6cf80370f2e3c541ab8799032211442298f5d052a0a5c041932b2602382c009805122e236140c284b908123d14703402b805a380c36f8035004e37fc0058ceb075237f42ac83af1bf200ac0c881a902ea37a40198d3100ed00ae01680271bfe00d40058ceb07524cac11d825d1be1002e03d8281005a380c0138dff00f6002c6fe8059008e00d490a8e090086377c01581a300fa1fb2021c02d1c06009c6ff807b00160adc0234035805a380c0be8159025e37e46fe81cf19d500b60138dff001a00b41d9842e805b009c6ff800d085e00d4703804319d6009c6ff83ad1bf200b445f81af01c637a2021c0271bfe))) (q (q (ReplayFast.packedGroup 6 0x254380828901aa002400281330be221c48e74017800a003488b8015004e0dcc1868133248a1fda006c00503ee001c00180150a2e004a004c00d00d9000e00a80d9000607ac00f4003800a036400a87010512008c01085170006002400b817b10e200c42b48625088a0f140f280950285005e04a8289061a0514016400980460364004830d005200b2004c01501b2000c0bd802b0062005c0588f59001100c615483228057000c0bd85e3009a0c8a011c095000a036400a81df0045009e8828014804703640138118803f025401d4015800a01d40038015061e07dc00d860709ce4c7c0b3822105ba0b7c1728959045625bc4a982230bee054491d89568037289c3ee8962802b28fc00d8a5d000e005403a8971003e4be452d401f947e25c497682630ea2056c3c7801d8e8a27ba00dc095147e0704067401581b202fa009c2290495004603a8964800f025400382e7017d001e094800702020022003c073000d00368748046800f001c50181f913fe0b0400e4007800a07dc03989f50c0e139c4ed8007019e27da005c07512b9001e04a83130382280439188270ea201d44ae923313ed001600d80370026003400380150096045c029803501fe01d4192812700a20014094823301f200ac05d84a90db6007a002c0230036004400286cf001600c4737400b812a006c01b800d002a001c08b8061000a012c01a832500a2014c07f800b1f860a242a2868b0cba0f9402f8013035a0254002801b002a012c01a832500a2014c07f800b1f860a242a2868b0cba0f9400880230d9e001c01b8127001a00c47418e511d52366c8328e9e8017005400d8013006a001c025832500a2049c0698037022e018402980ff0016010401993c103664a0401f4033800e008c2918015003600dc08b8061024e0c94009800d041e05e40d6810300be00cc01c40418036004400280230d9e001c0938015064a00d40058037022e012c009819b04d6083c0bc8775047e040a01ac01b004601d401b80050026003403982b90082011405d8035038a04c487a827c808b001401180730572006c03a804b0bd60c1201ac0730082001401182b9003601d4025800d0176094401a4041800a008c15c807505620c12011c015003600dc08b8007002600340bb8127020203dc88d806103a203f400f80550c55002e0058007019a006c7eb801500a600dc08b804b0026003412380ff00460a9419f8129046600ac14991ea8047001c066801b006e004c03a8f4f23d6055a00ac07500e6008c09e8041000a005423c896c808301040398023027a011406e8014808b011409e40158036004400280151475011600d8011000a012c2e5825f140229643ab8a5c8047003400d8233006e0044025802306ce0172020c095001a05ca019c0950036012c2f5801300ae012401b8045022e00340a4843b08b5002e03a80ea800f0254003800d0532002c00d80370096045c01181150ae6496a011c01b006e00341da841d1009001e04a8515001a0a6400d800b006e001c025400b812a003400d804f08da002c33186c1046612ac0e68367036a04a401b8011000a004c025811700ba471c0638325069e4ae40f3909126f9002e011801b001a07341b38129036a00dc00984450096045c02c800b0055008e00d80370089006e00d8087001a0c6a00dc01b0066411c011401b8036018c1ec804122a60b82031c01b0276411c2b981168037006c875806300263c5c0df401b801a006a031c00d00cd0176006850480b300341344057801a087a02ac29b0c9d014e006818280a309d4009404d8c86092200bc013002d012e1678012809319940094045801a1a6a021c28f027d00f614785208067164c0094005812a024c002402f891e2592002c005000600bc00480330de61fe4186403b85ce002201bc5ab002500be2d48012805b000c37a401593ee00bc4b2401380e602540498015001a194c01e8013005a00540028037057e0af418f803b001a19547e18605046a00fc03a80bb00f2489c112824b1afa35746c081db034207d422c898a807f003412b8f7927ce195201ec013005a001401b82bf001a060c07f4037807e00f403d8013005a005419280370076003418b909f015500fe03a8013244e25ec4a9898b10a2260a01ecd01002600b400a8325006e00ec03a931303f6003432a91111cc6399c70d82f31ad100ee006923d03061a6c073403780ea094c03a80eb1b79005600a803710760a84038802d0b3a16440028013001a0a641928127026e00ec15e8fe90d8203c4108403b807e00de01680150756001403a8013001a0c941a7822d25ee03640f8802d002a004c00283ab001a0c941a7822d25ee036415e83a3006d0056016859d002600f42da80150416164421e800500860af415f833104b6032c01d4043802a00fe03a8127007d00f600a8075024e00f401fc3091fa222fa01ec015001a049c01681cd027a025414c807501b205cc009859d0b2210f40029227057a0afc76180ad007a0134112819c807b0034328401580260c941a78095001a005482680a5049a003414c802d000a00dc0d882bd042a04f200ac00d00260c941a780e9002a3cec0098325069e01d424d818a802b00340748013064a0d3c016800500ea01e400a8643041e03640e580bb21ea126c047813104e2042c04482311a9900560168005002a) (ReplayFast.packedGroup 4 0x72003c001001225b44b880f30a3e2562000c007002200140fb80030262003c2a988210e72207c39b800702221d1475f800113c6081c11580b31305000600281f7000604c4007855310421ce411487450456088c4c789c312ee00044d4400f947a001e00281f7000604c400792ed0eb220842a987510f1e08a43a2822b000e2692007c075000a07dc001813112de154c4108739001225b412c92af0456088c4ad895312ae003c1148954801300140098015000607dc36b832b026208a412580170dfe123c4f18025147e3b0c1878008802f001436b81f70452092c1158003065604c40c48553103e1cdc00f801725da01d4017401f800a07dc00181310312154c410873905ca004c00a935f13dd004e0028015000607dc09880130312154c40f8737003e278c976807512b5007e00281f7000604c400981890aa6207c39b86d70452092c111822b0656005c976801f00ea255a00fc003000201d44a94017800a000c0fb80250002260a009c005002a07dc36b848f13c60abc0094015800a0054247830b000607dc098807512ca13344468745139a1e3407a8823044e28fa00ac005000607dc098805b031100362e5803c8013273419a8010800f07544f680011311000e04a82e7003e000c00a80070656003488b801700120b5400291ce8013)) (q (ReplayFast.packedGroup 3 0x53400080dd13ed001e988800112ba010c4c980050002000c09881f7067227d2000c00500120004079800703ee27340078a3f061e50343c68823044d003e002800703ee136402180008013002451d8007800a00040fb800726220ca4164800f04522662007c009001e11ec176400f800a000c09881f712da0ce412540078032001404a8003058a0004004813103ee001c97b810100ea030400783c1038625c452d833902e640144d3806f06ce0b5a007c0010012000c0988a2f1466258c079830f066a272a003c00713c201d4185801a800f01d400281f7001e25c43038006801f00140fb92ed0e9e1d44411878f2652) (ReplayFast.packedGroup 2 0x73000227dc00080730006123c4ff400380e600040058005012a000c0988073000227dc26280070df607dc08780dd029a28040b980f3081e271485a874f0eaa27d43d684e7067203bc0068992800f01cc0008a03000a000c0988001000e28040fb807512ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26435 : (runProg 6 (evenMask 217) (s26435,get4 s26435 0) p26435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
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
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h28 h44 h64 h72 h76 h79 h80 h103 h106 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s26435 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3845,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1155 24),(R (R Z4857 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1978,Z6040,Z1978,Z1978⟩,⟨Z2785,Z7383,Z2785,Z2785⟩⟩,⟨⟨Z183,(R (R Z4046 u8 8) u72 72),Z183,Z183⟩,⟨Z1389,(R Z5141 u106 106),Z1389,Z1389⟩,⟨(R u44 Z2250 44),(R Z6520 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2976,(R (R Z7767 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z557 79),(R Z4560 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1534 93),Z5478,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2495 49),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z972,(R (R (R Z4791 u8 8) u72 72) u103 103),Z972,Z972⟩,⟨(R u44 Z1823 44),(R Z5734 u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2634,(R (R Z7035 u64 64) u128 128),Z2634,Z2634⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1206 24),(R (R Z4873 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2055 u8 8),Z6136,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2834 u103 103),(R (R Z7530 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z247,Z4278,Z247,Z247⟩,⟨Z1412,Z5336,Z1412,Z1412⟩,⟨(R u45 Z2305 45),Z6596,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3012,Z7834,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z712 80),(R Z4636 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5525 u106 106),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2518 113),Z6875,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u24 Z1002 24),(R (R Z4809 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1845,Z5777,Z1845,Z1845⟩,⟨Z2668,Z7202,Z2668,Z2668⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3994 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,(R (R Z4889 u8 8) u72 72),Z1304,Z1304⟩,⟨Z2144,Z6224,Z2144,Z2144⟩,⟨(R u24 Z2859 24),Z7597,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z300,Z4350,Z300,Z300⟩,⟨(R u29 Z1473 29),Z5380,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6692,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3041⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4702,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R Z5568 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6908,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3359⟩,⟨⟨Z1039,(R (R Z4825 u8 8) u72 72),Z1039,Z1039⟩,⟨(R u45 Z1873 45),(R Z5835 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),Z7249,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1349,Z5078,Z1349,Z1349⟩,⟨Z2231,(R (R Z6400 u64 64) u128 128),Z2231,Z2231⟩,⟨(R u113 Z2933 113),(R Z7708 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z478,Z4446,Z478,Z478⟩,⟨(R u29 Z1502 29),Z5413,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),Z6758,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z931,(R (R Z4759 u8 8) u72 72),Z931,Z931⟩,⟨Z1788,(R Z5634 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2588 49),Z6965,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3493⟩,⟨⟨(R u24 Z1111 24),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1950,Z5956,Z1950,Z1950⟩,⟨Z2769,Z7322,Z2769,Z2769⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1187,(R (R (R Z4861 u8 8) u72 72) u106 106),Z1187,Z1187⟩,⟨Z1996,Z6068,Z1996,Z1996⟩,⟨Z2796,(R (R Z7396 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R Z191 u76 76),Z4142,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1394,(R Z5158 u106 106),Z1394,Z1394⟩,⟨(R u44 Z2254 44),Z6536,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2987,Z7784,Z2987,Z2987⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4584,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1553,(R Z5485 u103 103),Z1553,Z1553⟩,⟨(R u113 Z2506 113),Z6843,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3179 u64 64)⟩,⟨⟨Z984,(R (R Z4797 u8 8) u72 72),Z984,Z984⟩,⟨(R u44 Z1827 44),Z5750,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2652,(R Z7118 u28 28),Z2652,Z2652⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1216 24),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2070,Z6160,Z2070,Z2070⟩,⟨(R Z2838 u103 103),(R (R Z7545 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z281,Z4297,Z281,Z281⟩,⟨Z1444,Z5359,Z1444,Z1444⟩,⟨(R u109 Z2315 109),Z6616,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3023,(R (R Z7842 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4654 u106 106),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5543 u103 103),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2523 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1018,(R (R Z4813 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1851,(R Z5792 u103 103),Z1851,Z1851⟩,⟨Z2672,Z7212,Z2672,Z2672⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4007 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1328 u28 28),(R (R Z4893 u8 8) u72 72),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u44 Z2150 44),(R Z6252 u28 28),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2878,(R (R Z7611 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z343 79),Z4366,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1485 93),Z5386,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2336 45),(R (R Z6708 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3045⟩,⟨⟨Z905,Z4718,Z905,Z905⟩,⟨Z1736,Z5598,Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6913,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3382⟩,⟨⟨Z1065,(R (R Z4829 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u109 Z1917 109),(R Z5840 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,Z7259,Z2731,Z2731⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4030 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1356,Z5091,Z1356,Z1356⟩,⟨(R Z2236 u108 108),Z6420,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2946,(R (R (R Z7726 u28 28) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4466,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1506 29),(R Z5423 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z6774,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3093⟩,⟨⟨Z936,(R (R Z4763 u8 8) u72 72),Z936,Z936⟩,⟨Z1800,Z5652,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3500⟩,⟨⟨Z1138,(R (R Z4845 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1962,(R Z5988 u28 28),Z1962,Z1962⟩,⟨Z2773,(R (R Z7331 u64 64) u128 128),Z2773,Z2773⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1196 u88 88),(R (R Z4865 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2031,Z6088,Z2031,Z2031⟩,⟨Z2810,Z7496,Z2810,Z2810⟩⟩,⟨⟨(R u1 Z195 1),Z4176,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1401,(R Z5171 u103 103),Z1401,Z1401⟩,⟨(R u44 Z2259 44),Z6560,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z2997 u106 106),(R (R Z7795 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z671,(R Z4594 u106 106),Z671,Z671⟩,⟨(R u29 Z1564 29),(R Z5491 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6851,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3183⟩,⟨⟨Z989,(R (R Z4801 u8 8) u72 72),Z989,Z989⟩,⟨Z1831,Z5757,Z1831,Z1831⟩,⟨Z2660,(R (R (R Z7127 u28 28) u64 64) u128 128),Z2660,Z2660⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3963,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1254,Z1254⟩,⟨(R (R Z2080 u72 72) u103 103),Z6184,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2843,(R Z7578 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z292,Z4306,Z292,Z292⟩,⟨Z1452,Z5370,Z1452,Z1452⟩,⟨(R u109 Z2320 109),Z6656,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3030⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R Z4662 u106 106),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5553,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2527 49),Z6888,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3326⟩,⟨⟨Z1025,(R (R Z4817 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1860,(R Z5796 u106 106),Z1860,Z1860⟩,⟨Z2676,Z7221,Z2676,Z2676⟩,Z3679⟩⟩,⟨⟨⟨Z88,(R (R Z4014 u8 8) u72 72),Z88,Z88⟩,⟨Z1336,(R (R Z4897 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2189,Z6280,Z2189,Z2189⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7632 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4382,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),(R Z5393 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3049⟩,⟨⟨Z920,Z4732,Z920,Z920⟩,⟨Z1754,Z5605,Z1754,Z1754⟩,⟨Z2574,Z6930,Z2574,Z2574⟩,Z3452⟩,⟨⟨(R u93 Z1082 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,(R Z5851 u106 106),Z1937,Z1937⟩,⟨Z2748,Z7278,Z2748,Z2748⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4035 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1360,(R Z5107 u103 103),Z1360,Z1360⟩,⟨(R Z2240 u108 108),Z6440,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2958,Z7733,Z2958,Z2958⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4490,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1510 29),Z5438,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6801,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R Z3102 u108 108)⟩,⟨⟨Z959,(R (R Z4767 u8 8) u72 72),Z959,Z959⟩,⟨(R Z1814 u103 103),Z5695,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3524⟩,⟨⟨(R Z1143 u88 88),(R (R Z4849 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,Z6008,Z1968,Z1968⟩,⟨Z2777,(R (R (R Z7352 u28 28) u64 64) u128 128),Z2777,Z2777⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1200,(R (R (R Z4869 u8 8) u72 72) u106 106),Z1200,Z1200⟩,⟨Z2036,Z6108,Z2036,Z2036⟩,⟨Z2820,(R Z7520 u28 28),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z232 65),Z4266,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1408,Z5190,Z1408,Z1408⟩,⟨(R u44 Z2263 44),Z6580,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3005,(R (R Z7811 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R Z695 u16 16),Z4620,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),Z5512,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),Z6858,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u24 Z995 24),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u44 Z1835 44),(R Z5770 u106 106),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2664,(R (R Z7169 u64 64) u128 128),Z2664,Z2664⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3986 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),Z6204,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2850 24),Z7588,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z296 u72 72),Z4322,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1462 u76 76),(R Z5375 u106 106),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6672 u64 64) u128 128),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3034⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4682,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z6903,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3339⟩,⟨⟨Z1035,(R (R Z4821 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1867,(R (R Z5817 u103 103) u106 106),Z1867,Z1867⟩,⟨Z2680,(R Z7242 u28 28),Z2680,Z2680⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1345,(R (R Z4901 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2206,(R (R Z6291 u64 64) u128 128),Z2206,Z2206⟩,⟨(R u49 Z2895 49),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z459,Z4422,Z459,Z459⟩,⟨(R u93 Z1497 93),(R Z5401 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),(R Z6753 u28 28),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3054⟩,⟨⟨Z926,(R (R Z4755 u8 8) u72 72),Z926,Z926⟩,⟨(R Z1762 u106 106),Z5615,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2578 49),Z6950,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3458⟩,⟨⟨(R u24 Z1096 24),(R (R Z4837 u8 8) u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1946,Z5869,Z1946,Z1946⟩,⟨Z2757,Z7307,Z2757,Z2757⟩,Z3767⟩⟩,⟨⟨⟨Z139,(R (R Z4040 u8 8) u72 72),Z139,Z139⟩,⟨(R Z1383 u28 28),Z5117,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 Z2245 44),(R Z6500 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2967,(R (R Z7747 u64 64) u128 128),Z2967,Z2967⟩⟩,⟨⟨(R u79 Z551 79),(R Z4526 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1530 93),Z5462,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2470 80),Z6813,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z968,(R (R Z4787 u8 8) u72 72),Z968,Z968⟩,⟨Z1819,(R Z5718 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3547⟩,⟨⟨(R Z1147 u88 88),(R (R Z4853 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1973,Z6024,Z1973,Z1973⟩,⟨Z2781,(R (R Z7361 u64 64) u128 128),Z2781,Z2781⟩,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1158 24),(R (R Z4858 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1983,Z6052,Z1983,Z1983⟩,⟨Z2786,(R (R Z7387 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4047 u8 8) u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1390,(R Z5150 u106 106),Z1390,Z1390⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6524 u28 28),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2979,(R (R Z7768 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R Z562 u76 76),Z4566,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),Z5479,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),Z6839,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z979,(R (R (R Z4792 u8 8) u72 72) u106 106),Z979,Z979⟩,⟨Z1824,(R Z5735 u106 106),Z1824,Z1824⟩,⟨Z2649,Z7047,Z2649,Z2649⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1210 24),(R (R Z4874 u8 8) u72 72),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R Z2056 u8 8),Z6148,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2835,Z7533,Z2835,Z2835⟩⟩,⟨⟨Z267,Z4280,Z267,Z267⟩,⟨Z1440,Z5342,Z1440,Z1440⟩,⟨(R u45 Z2312 45),(R (R Z6600 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3016,(R (R Z7836 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨Z714,(R Z4644 u103 103),Z714,Z714⟩,⟨(R u93 Z1592 93),Z5530,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1005,(R (R Z4810 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1847,Z5778,Z1847,Z1847⟩,⟨Z2669,(R Z7204 u28 28),Z2669,Z2669⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3998 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,(R (R Z4890 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2146,Z6228,Z2146,Z2146⟩,⟨Z2867,(R (R Z7604 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R Z323 u8 8),Z4354,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1477 29),Z5381,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),Z6696,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3042⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4710,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,Z5583,Z1733,Z1733⟩,⟨(R u113 Z2552 113),Z6909,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3373⟩,⟨⟨(R Z1040 u88 88),(R (R Z4826 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5836 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2714 113),Z7251,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4026 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1353,Z5079,Z1353,Z1353⟩,⟨Z2232,(R Z6408 u28 28),Z2232,Z2232⟩,⟨(R u113 Z2934 113),(R (R (R Z7711 u28 28) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z491,Z4450,Z491,Z491⟩,⟨(R u29 Z1503 29),Z5414,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6759,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3080⟩,⟨⟨Z932,(R (R (R Z4760 u8 8) u72 72) u103 103),Z932,Z932⟩,⟨Z1789,(R Z5635 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6966,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3495⟩,⟨⟨Z1114,(R (R (R Z4842 u8 8) u72 72) u106 106),Z1114,Z1114⟩,⟨Z1951,Z5960,Z1951,Z1951⟩,⟨Z2770,Z7323,Z2770,Z2770⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3855,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1190,(R (R Z4862 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1998,Z6072,Z1998,Z1998⟩,⟨Z2801,(R (R Z7397 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4146,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1395,(R (R Z5165 u103 103) u106 106),Z1395,Z1395⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6548,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R Z2993 u106 106),(R (R Z7786 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4586,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1554 29),(R Z5486 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3180 u64 64)⟩,⟨⟨Z985,(R (R Z4798 u8 8) u72 72),Z985,Z985⟩,⟨Z1828,Z5751,Z1828,Z1828⟩,⟨Z2653,(R Z7119 u28 28),Z2653,Z2653⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1219 24),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2073,Z6164,Z2073,Z2073⟩,⟨(R Z2839 u103 103),Z7552,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z282,Z4300,Z282,Z282⟩,⟨Z1446,Z5360,Z1446,Z1446⟩,⟨(R u109 Z2316 109),Z6620,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3026,(R (R Z7847 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4656 u106 106),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1606,Z5547,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6884,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z3261 u128 128)⟩,⟨⟨Z1019,(R (R Z4814 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1854,(R Z5793 u103 103),Z1854,Z1854⟩,⟨Z2673,(R (R Z7214 u64 64) u128 128),Z2673,Z2673⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4010 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1330 u28 28),(R (R Z4894 u8 8) u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u44 Z2151 44),Z6256,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2887 u128 128),Z7618,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4370,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1486 93),Z5387,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R (R Z6712 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3046⟩,⟨⟨Z906,Z4722,Z906,Z906⟩,⟨Z1737,Z5599,Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z6915,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3390⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),(R Z5847 u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,(R (R Z7264 u64 64) u128 128),Z2734,Z2734⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4031 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1357,Z5092,Z1357,Z1357⟩,⟨(R Z2237 u108 108),Z6428,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2947,(R (R (R Z7729 u28 28) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4470,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1507 29),Z5429,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),(R (R Z6778 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z941,(R (R Z4764 u8 8) u72 72),Z941,Z941⟩,⟨Z1811,(R Z5665 u106 106),Z1811,Z1811⟩,⟨(R u113 Z2603 113),Z6992,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3503⟩,⟨⟨Z1139,(R (R Z4846 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1963,Z5992,Z1963,Z1963⟩,⟨Z2774,(R Z7343 u28 28),Z2774,Z2774⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1197 u88 88),(R (R Z4866 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,Z6092,Z2032,Z2032⟩,⟨Z2815,(R (R Z7500 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z200 1),Z4182,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1402,(R Z5174 u106 106),Z1402,Z1402⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6564,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z2998 u106 106),Z7803,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4596 u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1566 29),(R Z5493 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2511 113),Z6853,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3202⟩,⟨⟨(R u24 Z990 24),(R (R Z4802 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u44 Z1832 44),(R (R Z5761 u103 103) u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2661,(R (R Z7144 u64 64) u128 128),Z2661,Z2661⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3978 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1255 29),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6192 u28 28),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u24 Z2844 24),(R Z7580 u28 28),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z293,Z4310,Z293,Z293⟩,⟨Z1454,Z5371,Z1454,Z1454⟩,⟨(R u109 Z2322 109),Z6660,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3031⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4664 u106 106),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5555,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z6892,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3328⟩,⟨⟨Z1029,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1029,Z1029⟩,⟨Z1863,(R Z5799 u106 106),Z1863,Z1863⟩,⟨Z2677,Z7224,Z2677,Z2677⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4015 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1341,(R (R Z4898 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u44 Z2197 44),Z6284,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7688 u28 28),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4406,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),(R Z5397 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),(R (R Z6747 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3050⟩,⟨⟨Z921,(R (R Z4752 u8 8) u72 72),Z921,Z921⟩,⟨(R Z1759 u106 106),Z5606,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2575,(R (R Z6931 u64 64) u128 128),Z2575,Z2575⟩,Z3454⟩,⟨⟨(R u93 Z1083 93),(R (R Z4834 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R Z5852 u106 106),Z1940,Z1940⟩,⟨Z2749,(R (R Z7282 u64 64) u128 128),Z2749,Z2749⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4036 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1380,(R Z5108 u106 106),Z1380,Z1380⟩,⟨Z2241,Z6444,Z2241,Z2241⟩,⟨Z2959,Z7735,Z2959,Z2959⟩⟩,⟨⟨Z512,Z4498,Z512,Z512⟩,⟨(R u93 Z1527 93),Z5442,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z960,(R (R Z4784 u8 8) u72 72),Z960,Z960⟩,⟨Z1815,Z5708,Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z7003,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3531⟩,⟨⟨(R Z1144 u88 88),(R (R Z4850 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨Z2778,Z7353,Z2778,Z2778⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1202 24),(R (R Z4870 u8 8) u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2038,Z6120,Z2038,Z2038⟩,⟨Z2822,(R (R (R Z7521 u28 28) u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z233 65),Z4274,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1409,Z5316,Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z6584,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3006,(R (R Z7814 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z696,(R (R Z4622 u103 103) u106 106),Z696,Z696⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5519,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2515 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u24 Z996 24),(R (R (R Z4806 u8 8) u72 72) u106 106),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u44 Z1836 44),(R Z5771 u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2665,(R (R Z7172 u64 64) u128 128),Z2665,Z2665⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3988 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z4886 u8 8) u72 72) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),Z6212,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,Z7589,Z2852,Z2852⟩⟩,⟨⟨(R Z297 u72 72),Z4326,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1463 u76 76),Z5376,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2329,Z6676,Z2329,Z2329⟩,Z3035⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4686,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5562 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6904,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3351⟩,⟨⟨(R Z1036 u88 88),(R (R Z4822 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1868 u108 108),(R (R Z5819 u103 103) u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),(R Z7245 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1346,(R (R Z4902 u8 8) u72 72),Z1346,Z1346⟩,⟨Z2209,(R (R Z6292 u64 64) u128 128),Z2209,Z2209⟩,⟨(R u113 Z2921 113),(R Z7697 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z471 12),Z4426,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5404,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2365 109),Z6754,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u44 Z3055 44)⟩,⟨⟨Z927,(R (R Z4756 u8 8) u72 72),Z927,Z927⟩,⟨(R Z1763 u106 106),Z5616,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2579 49),Z6954,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3488⟩,⟨⟨(R u24 Z1106 24),(R (R Z4838 u8 8) u72 72),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1947,Z5874,Z1947,Z1947⟩,⟨Z2762,Z7311,Z2762,Z2762⟩,Z3771⟩⟩,⟨⟨⟨Z141,(R (R Z4042 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1384 u28 28),Z5126,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6504 u28 28),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2968,(R (R Z7758 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z554,Z4530,Z554,Z554⟩,⟨(R u93 Z1531 93),Z5464,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2476 80),(R (R Z6817 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z969,(R (R Z4788 u8 8) u72 72),Z969,Z969⟩,⟨(R u44 Z1820 44),Z5723,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2617 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3550⟩,⟨⟨Z1148,(R (R Z4854 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1974,(R (R Z6028 u64 64) u128 128),Z1974,Z1974⟩,⟨Z2782,Z7362,Z2782,Z2782⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3848,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1167,(R (R Z4859 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1984,(R Z6060 u28 28),Z1984,Z1984⟩,⟨Z2787,(R (R Z7391 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4130,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1391,Z5155,Z1391,Z1391⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6528 u28 28),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2983,Z7770,Z2983,Z2983⟩⟩,⟨⟨(R u12 Z567 12),Z4576,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1536 93),Z5480,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2499 49),Z6840,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z980,(R (R Z4794 u8 8) u72 72),Z980,Z980⟩,⟨Z1825,(R Z5736 u106 106),Z1825,Z1825⟩,⟨Z2650,(R (R Z7067 u64 64) u128 128),Z2650,Z2650⟩,Z3575⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u24 Z1212 24),(R (R Z4875 u8 8) u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2067,Z6152,Z2067,Z2067⟩,⟨(R Z2836 u103 103),Z7534,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4288 u106 106),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1441,(R Z5345 u106 106),Z1441,Z1441⟩,⟨(R u109 Z2313 109),Z6608,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3017,(R (R Z7839 u64 64) u128 128),Z3017,Z3017⟩⟩,⟨⟨(R Z722 u77 77),(R Z4648 u103 103),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5531,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2521 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3237⟩,⟨⟨(R u24 Z1008 24),(R (R Z4811 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1848,Z5787,Z1848,Z1848⟩,⟨Z2670,Z7205,Z2670,Z2670⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4002 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1316,(R (R Z4891 u8 8) u72 72),Z1316,Z1316⟩,⟨(R u44 Z2147 44),(R (R Z6232 u64 64) u128 128),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2869,Z7606,Z2869,Z2869⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z4358,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨(R u29 Z1483 29),(R Z5382 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2334 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3043⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4714,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z5584,Z1734,Z1734⟩,⟨(R u113 Z2553 113),Z6911,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3375⟩,⟨⟨(R Z1041 u88 88),(R (R Z4827 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5837 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4027 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1354,(R Z5081 u106 106),Z1354,Z1354⟩,⟨Z2233,Z6412,Z2233,Z2233⟩,⟨(R u113 Z2939 113),(R Z7718 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z502,Z4458,Z502,Z502⟩,⟨(R u29 Z1504 29),Z5416,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),Z6762,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3082⟩,⟨⟨Z933,(R (R (R Z4761 u8 8) u72 72) u106 106),Z933,Z933⟩,⟨Z1791,(R Z5636 u106 106),Z1791,Z1791⟩,⟨(R u49 Z2590 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3496⟩,⟨⟨Z1120,(R (R Z4843 u8 8) u72 72),Z1120,Z1120⟩,⟨Z1956,Z5964,Z1956,Z1956⟩,⟨Z2771,Z7326,Z2771,Z2771⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3857,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1193,(R (R Z4863 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2001,Z6080,Z2001,Z2001⟩,⟨Z2803,(R Z7490 u28 28),Z2803,Z2803⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4152,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1396,(R Z5168 u103 103),Z1396,Z1396⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6552,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2994,(R (R Z7790 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4588,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1555 29),(R Z5487 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6848,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3181 u64 64)⟩,⟨⟨Z986,(R (R Z4799 u8 8) u72 72),Z986,Z986⟩,⟨(R u44 Z1829 44),Z5752,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2654,(R Z7120 u28 28),Z2654,Z2654⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6168 u64 64) u128 128),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2840,Z7554,Z2840,Z2840⟩⟩,⟨⟨Z290,Z4302,Z290,Z290⟩,⟨Z1448,Z5363,Z1448,Z1448⟩,⟨(R u109 Z2318 109),Z6624,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3028,(R (R Z7848 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4658 u106 106),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5550,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z6885,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3263⟩,⟨⟨Z1023,(R (R Z4815 u8 8) u72 72),Z1023,Z1023⟩,⟨Z1856,(R Z5794 u103 103),Z1856,Z1856⟩,⟨Z2674,Z7218,Z2674,Z2674⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4011 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1333 u28 28),(R (R Z4895 u8 8) u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u44 Z2152 44),Z6260,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7622 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4378,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z5388,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z6714,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3047⟩,⟨⟨Z907,Z4726,Z907,Z907⟩,⟨Z1750,(R Z5600 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2557 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3433⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4831 u8 8) u72 72) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R Z5848 u106 106),Z1924,Z1924⟩,⟨Z2736,Z7266,Z2736,Z2736⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4032 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1358,Z5103,Z1358,Z1358⟩,⟨(R Z2238 u108 108),Z6432,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2949,(R (R (R Z7731 u28 28) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4478,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1508 29),Z5430,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6795 u28 28),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,(R Z3100 u128 128)⟩,⟨⟨Z957,(R (R Z4765 u8 8) u72 72),Z957,Z957⟩,⟨(R Z1812 u103 103),Z5666,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z6995,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3505⟩,⟨⟨Z1140,(R (R Z4847 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1966,Z5996,Z1966,Z1966⟩,⟨Z2775,(R Z7344 u28 28),Z2775,Z2775⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1198 u88 88),(R (R Z4867 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2033,Z6096,Z2033,Z2033⟩,⟨Z2817,(R Z7516 u28 28),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z221 65),Z4254,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1406,(R Z5175 u106 106),Z1406,Z1406⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z6568 u64 64) u128 128),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2999,Z7805,Z2999,Z2999⟩⟩,⟨⟨(R Z693 u16 16),Z4616,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1568 29),Z5506,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),(R (R Z6855 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3205 u128 128)⟩,⟨⟨Z992,(R (R Z4803 u8 8) u72 72),Z992,Z992⟩,⟨(R u44 Z1833 44),(R Z5764 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2662,(R (R Z7151 u64 64) u128 128),Z2662,Z2662⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3979 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1281 93),(R (R (R Z4883 u8 8) u72 72) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z6196,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2846,(R Z7582 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R Z294 u72 72),Z4314,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1457,Z5373,Z1457,Z1457⟩,⟨(R u109 Z2323 109),Z6664,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3032⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4666 u106 106),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5556,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6896,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3333⟩,⟨⟨Z1030,(R (R (R Z4819 u8 8) u72 72) u106 106),Z1030,Z1030⟩,⟨(R Z1865 u108 108),(R Z5800 u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2678,(R (R Z7226 u64 64) u128 128),Z2678,Z2678⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4016 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1343,(R (R Z4899 u8 8) u72 72),Z1343,Z1343⟩,⟨(R u44 Z2198 44),Z6288,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7689 u28 28),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4414,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),(R Z5399 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z6750,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3051⟩,⟨⟨Z922,(R (R Z4753 u8 8) u72 72),Z922,Z922⟩,⟨(R Z1760 u106 106),(R Z5610 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2576 49),(R Z6948 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3455⟩,⟨⟨Z1091,(R (R Z4835 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1943,Z5856,Z1943,Z1943⟩,⟨Z2750,(R (R Z7286 u64 64) u128 128),Z2750,Z2750⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4038 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1381 u28 28),Z5113,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 Z2243 44),(R (R Z6448 u64 64) u128 128),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2962,(R (R Z7740 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u12 Z522 12),Z4506,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1528 93),Z5454,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,(R Z6807 u28 28),Z2435,Z2435⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨Z962,(R (R Z4785 u8 8) u72 72),Z962,Z962⟩,⟨(R Z1817 u103 103),(R Z5710 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z7004,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3545⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z4851 u8 8) u72 72) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1971,Z6016,Z1971,Z1971⟩,⟨Z2779,Z7354,Z2779,Z2779⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1203 24),(R (R Z4871 u8 8) u72 72),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2044,(R Z6128 u28 28),Z2044,Z2044⟩,⟨Z2828,Z7522,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z239 65),Z4276,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1410,Z5317,Z1410,Z1410⟩,⟨(R u45 Z2299 45),Z6588,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3009,(R (R Z7816 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4624 u103 103) u106 106),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1583 93),Z5522,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),Z6869,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3209⟩,⟨⟨Z999,(R (R Z4807 u8 8) u72 72),Z999,Z999⟩,⟨Z1837,(R Z5773 u106 106),Z1837,Z1837⟩,⟨Z2666,Z7182,Z2666,Z2666⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3990 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1293 93),(R (R (R Z4887 u8 8) u72 72) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2133 u106 106),Z6216,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u24 Z2853 24),Z7591,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z298,(R Z4338 u103 103),Z298,Z298⟩,⟨(R Z1464 u76 76),Z5378,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2330 45),Z6680,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3037⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4690,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5564 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6906 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3352⟩,⟨⟨(R Z1037 u88 88),(R (R Z4823 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1869 u108 108),(R (R Z5820 u103 103) u106 106),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2705,(R (R (R Z7247 u28 28) u64 64) u128 128),Z2705,Z2705⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1347,(R (R Z4903 u8 8) u72 72),Z1347,Z1347⟩,⟨Z2229,Z6352,Z2229,Z2229⟩,⟨(R u113 Z2927 113),(R Z7701 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4436,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1500,Z5405,Z1500,Z1500⟩,⟨Z2382,Z6755,Z2382,Z2382⟩,(R u44 Z3060 44)⟩,⟨⟨Z928,(R (R Z4757 u8 8) u72 72),Z928,Z928⟩,⟨Z1765,(R Z5617 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3489⟩,⟨⟨(R u24 Z1107 24),(R (R Z4839 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1948,Z5938,Z1948,Z1948⟩,⟨Z2763,Z7318,Z2763,Z2763⟩,Z3773⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4043 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1385 u28 28),Z5138,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u44 Z2248 44),(R Z6512 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2970,(R (R Z7762 u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u79 Z555 79),Z4538,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1532 93),(R Z5465 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6833 u28 28),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z970,(R (R Z4789 u8 8) u72 72),Z970,Z970⟩,⟨Z1821,(R Z5729 u103 103),Z1821,Z1821⟩,⟨Z2626,(R (R Z7026 u64 64) u128 128),Z2626,Z2626⟩,Z3564⟩,⟨⟨(R u24 Z1149 24),(R (R Z4855 u8 8) u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1975,Z6032,Z1975,Z1975⟩,⟨Z2783,(R (R Z7369 u64 64) u128 128),Z2783,Z2783⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3849,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1186,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1186,Z1186⟩,⟨Z1987,Z6064,Z1987,Z1987⟩,⟨Z2795,(R (R Z7394 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R Z190 u72 72),Z4138,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1393,Z5156,Z1393,Z1393⟩,⟨(R u44 Z2253 44),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2985,(R (R Z7775 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4578,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1552,(R Z5484 u103 103),Z1552,Z1552⟩,⟨(R u49 Z2505 49),Z6842,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3158⟩,⟨⟨Z983,(R (R Z4795 u8 8) u72 72),Z983,Z983⟩,⟨(R u44 Z1826 44),(R Z5737 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2651,(R (R Z7106 u64 64) u128 128),Z2651,Z2651⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1214 24),(R (R (R (R Z4876 u8 8) u72 72) u103 103) u106 106),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2068,Z6156,Z2068,Z2068⟩,⟨(R Z2837 u103 103),(R (R Z7538 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z270 u8 8),Z4294,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1443,Z5357,Z1443,Z1443⟩,⟨(R u109 Z2314 109),Z6612,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,(R (R Z7841 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4650 u106 106),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1594 93),Z5542,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,(R (R Z6882 u64 64) u128 128),Z2522,Z2522⟩,(R Z3258 u128 128)⟩,⟨⟨Z1017,(R (R Z4812 u8 8) u72 72),Z1017,Z1017⟩,⟨Z1850,Z5788,Z1850,Z1850⟩,⟨Z2671,Z7210,Z2671,Z2671⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4006 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,(R (R Z4892 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u44 Z2149 44),Z6244,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2872,Z7609,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z340 79),Z4362,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 Z1484 93),(R Z5383 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z6704,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3044⟩,⟨⟨Z894,Z4716,Z894,Z894⟩,⟨Z1735,Z5586,Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6912,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3378⟩,⟨⟨(R u29 Z1044 29),(R (R Z4828 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R Z5839 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z7257,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4028 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1355,Z5087,Z1355,Z1355⟩,⟨Z2235,Z6416,Z2235,Z2235⟩,⟨Z2942,(R (R (R Z7722 u28 28) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z506 u76 76),Z4462,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1505 29),Z5419,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2396 45),(R (R Z6763 u64 64) u128 128),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3087⟩,⟨⟨Z934,(R (R Z4762 u8 8) u72 72),Z934,Z934⟩,⟨Z1799,Z5647,Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z6987 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3498⟩,⟨⟨Z1128,(R (R Z4844 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1957,Z5980,Z1957,Z1957⟩,⟨Z2772,Z7330,Z2772,Z2772⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1195 u88 88),(R (R Z4864 u8 8) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2030,Z6084,Z2030,Z2030⟩,⟨Z2807,Z7492,Z2807,Z2807⟩⟩,⟨⟨Z194,(R Z4162 u106 106),Z194,Z194⟩,⟨Z1400,(R Z5169 u103 103),Z1400,Z1400⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6556,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R Z2995 u106 106),(R (R Z7793 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4592 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),(R Z5490 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z6850,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3182 u64 64)⟩,⟨⟨Z988,(R (R Z4800 u8 8) u72 72),Z988,Z988⟩,⟨Z1830,(R Z5753 u103 103),Z1830,Z1830⟩,⟨Z2659,(R Z7124 u28 28),Z2659,Z2659⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6172,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2841,(R (R Z7556 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z291,Z4304,Z291,Z291⟩,⟨Z1450,(R Z5366 u106 106),Z1450,Z1450⟩,⟨(R u109 Z2319 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3029⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R Z4660 u106 106),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u80 Z1644 80),(R Z5552 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2526 49),Z6887,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3318⟩,⟨⟨Z1024,(R (R Z4816 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1857,(R Z5795 u103 103),Z1857,Z1857⟩,⟨Z2675,Z7219,Z2675,Z2675⟩,Z3677⟩⟩,⟨⟨⟨Z87,(R (R Z4012 u8 8) u72 72),Z87,Z87⟩,⟨Z1335,(R (R Z4896 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2156,Z6272,Z2156,Z2156⟩,⟨(R Z2889 u88 88),(R (R Z7629 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),Z4381,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z5389,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6715,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3048⟩,⟨⟨Z908,Z4730,Z908,Z908⟩,⟨Z1751,(R Z5601 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2558 113),Z6923,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3451⟩,⟨⟨(R u93 Z1077 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,(R Z5850 u106 106),Z1936,Z1936⟩,⟨Z2742,(R (R Z7271 u64 64) u128 128),Z2742,Z2742⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4034 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1359,Z5104,Z1359,Z1359⟩,⟨(R Z2239 u108 108),Z6436,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2952,(R (R (R Z7732 u28 28) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R Z510 u106 106),(R Z4486 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1509 29),(R Z5435 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),Z6797,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z958,(R (R Z4766 u8 8) u72 72),Z958,Z958⟩,⟨(R Z1813 u103 103),(R Z5689 u106 106),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),Z6996,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3506⟩,⟨⟨(R Z1142 u88 88),(R (R Z4848 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,Z6000,Z1967,Z1967⟩,⟨Z2776,(R Z7347 u28 28),Z2776,Z2776⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1199 u88 88),(R (R (R Z4868 u8 8) u72 72) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,(R (R Z6100 u64 64) u128 128),Z2035,Z2035⟩,⟨Z2818,(R Z7517 u28 28),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z227 65),Z4262,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1407,(R Z5177 u106 106),Z1407,Z1407⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6572,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3000,(R (R Z7807 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R Z694 u16 16),Z4618,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),Z5507,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),Z6857,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3206 u128 128)⟩,⟨⟨Z993,(R (R Z4804 u8 8) u72 72),Z993,Z993⟩,⟨Z1834,(R Z5768 u106 106),Z1834,Z1834⟩,⟨Z2663,(R (R Z7162 u64 64) u128 128),Z2663,Z2663⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3980 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1286 93),(R (R (R Z4884 u8 8) u72 72) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),Z6200,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u24 Z2847 24),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z295 u72 72),Z4318,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1460 u76 76),(R Z5374 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2325 109),Z6668,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3033⟩,⟨⟨Z830,(R Z4670 u106 106),Z830,Z830⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5557,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6901,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3337⟩,⟨⟨Z1031,(R (R Z4820 u8 8) u72 72),Z1031,Z1031⟩,⟨(R Z1866 u108 108),Z5812,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2679,(R Z7238 u28 28),Z2679,Z2679⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1344,(R (R Z4900 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u44 Z2199 44),(R (R Z6289 u64 64) u128 128),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2893,(R Z7693 u28 28),Z2893,Z2893⟩⟩,⟨⟨(R Z455 u77 77),Z4418,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1495 93),(R Z5400 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),Z6751,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3052⟩,⟨⟨Z923,(R (R Z4754 u8 8) u72 72),Z923,Z923⟩,⟨Z1761,Z5611,Z1761,Z1761⟩,⟨(R u49 Z2577 49),Z6949,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3456⟩,⟨⟨Z1095,(R (R Z4836 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1945,Z5857,Z1945,Z1945⟩,⟨Z2754,(R (R Z7291 u64 64) u128 128),Z2754,Z2754⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4039 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1382 u28 28),Z5114,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u44 Z2244 44),(R Z6496 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2965,Z7742,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),Z4510,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1529 93),(R Z5457 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6812,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3105⟩,⟨⟨Z967,(R (R Z4786 u8 8) u72 72),Z967,Z967⟩,⟨Z1818,Z5715,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z7007,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3546⟩,⟨⟨Z1146,(R (R (R Z4852 u8 8) u72 72) u106 106),Z1146,Z1146⟩,⟨Z1972,Z6020,Z1972,Z1972⟩,⟨Z2780,Z7356,Z2780,Z2780⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1205 24),(R (R Z4872 u8 8) u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z2053 u8 8),Z6132,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2831,Z7525,Z2831,Z2831⟩⟩,⟨⟨(R Z244 u77 77),Z4277,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1411,Z5330,Z1411,Z1411⟩,⟨(R u45 Z2304 45),Z6592,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3011,(R (R Z7817 u64 64) u128 128),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z709 80),(R Z4628 u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1590 93),Z5523,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u24 Z1001 24),(R (R Z4808 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u44 Z1838 44),Z5776,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2667,(R (R Z7187 u64 64) u128 128),Z2667,Z2667⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3991 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1299 93),(R (R (R Z4888 u8 8) u72 72) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2138 44),Z6220,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u24 Z2856 24),(R (R Z7596 u64 64) u128 128),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4342 u106 106),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1465 u76 76),Z5379,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2331 45),(R (R Z6688 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3038⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4700,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5565 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6907,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3357⟩,⟨⟨(R Z1038 u88 88),(R (R Z4824 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1870 u108 108),(R Z5824 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2708 113),Z7248,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1348,Z5075,Z1348,Z1348⟩,⟨Z2230,Z6380,Z2230,Z2230⟩,⟨(R u113 Z2928 113),(R (R (R Z7704 u28 28) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4442 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1501 29),Z5412,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6756,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u44 Z3066 44)⟩,⟨⟨Z930,(R (R Z4758 u8 8) u72 72),Z930,Z930⟩,⟨Z1786,Z5621,Z1786,Z1786⟩,⟨(R u49 Z2587 49),Z6962,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3491⟩,⟨⟨(R u24 Z1108 24),(R (R Z4840 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1949,(R (R Z5950 u64 64) u128 128),Z1949,Z1949⟩,⟨Z2764,(R (R Z7319 u64 64) u128 128),Z2764,Z2764⟩,Z3793⟩⟩,⟨⟨⟨Z177,(R (R Z4044 u8 8) u72 72),Z177,Z177⟩,⟨Z1388,Z5139,Z1388,Z1388⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6516 u28 28),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2973,(R (R Z7765 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u79 Z556 79),Z4546,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1533 93),(R Z5473 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),(R Z6834 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z971,(R (R Z4790 u8 8) u72 72),Z971,Z971⟩,⟨Z1822,(R Z5731 u103 103),Z1822,Z1822⟩,⟨Z2628,(R (R Z7030 u64 64) u128 128),Z2628,Z2628⟩,Z3566⟩,⟨⟨(R u24 Z1154 24),(R (R Z4856 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1976,Z6036,Z1976,Z1976⟩,⟨Z2784,(R (R Z7376 u64 64) u128 128),Z2784,Z2784⟩,Z3843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26435 ok26435)
