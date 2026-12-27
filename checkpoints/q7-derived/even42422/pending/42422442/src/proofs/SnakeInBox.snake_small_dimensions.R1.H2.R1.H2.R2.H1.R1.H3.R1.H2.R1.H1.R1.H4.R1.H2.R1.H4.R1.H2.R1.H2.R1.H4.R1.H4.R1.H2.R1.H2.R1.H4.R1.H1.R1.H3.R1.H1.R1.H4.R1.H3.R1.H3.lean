import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s39367 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 1130533264412213352) (lf 57349)) (node (lf 10847144907794593103878) (lf 900827139937992756) (lf 1098979475960266808) (lf 10847144907794593103878)) (node (lf 46734412161093) (lf 7379517370382741323804) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1080962875072053300) (lf 1925351) (lf 1925351))) (node (node (lf 1140924421) (lf 3342663) (lf 6051171644292049518604) (lf 1140924421)) (node (lf 103915728511117) (lf 109959619084355) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044945627757707400) (lf 7379517371482252951582) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 138546921832512) (lf 15638241481) (lf 15638241481))) (node (node (lf 1225023080250834952) (lf 3416479) (lf 8707691943194918322190) (lf 1225023080250834952)) (node (lf 101716973740197) (lf 85767544340496) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 9297978762848117375020) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194343) (lf 138000521560072) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269907) (lf 1134996726765027356) (lf 8560181045397803286550) (lf 1269907)) (node (lf 1564861) (lf 138546787123216) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 8855337970971087274030) (lf 1827037) (lf 1827037)) (node (lf 16577880279) (lf 936838892849070116) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1335443) (lf 3178789) (lf 9076437670186895654920) (lf 1335443)) (node (lf 11879637129) (lf 963870386754863158) (lf 1108013063494090856) (lf 11879637129)) (node (lf 12027736550504451858498) (lf 8265042150715703230492) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693605) (lf 900819989488533558) (lf 7315693605) (lf 7315693605))) (node (node (lf 42332338626571) (lf 3391835) (lf 6125057699778824273932) (lf 42332338626571)) (node (lf 11142328850567594852366) (lf 112163273293900) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 7896107270340352737310) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1008916276150272072) (lf 1941613) (lf 1941613))) (node (node (lf 5704687637) (lf 94568939094032) (lf 8560027921910960783380) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 1134993975837704208) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653896) (lf 918828887621337132) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107217) (lf 1130485979237498892) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 1008895937332641822) (lf 9002758795676143108132) (lf 1302559)) (node (lf 1548349) (lf 123151745450000) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 9298122879135705120814) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 1130534359494672422) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 7674584199774221926408) (lf 11074084997)) (node (lf 1044936280432230564) (lf 5637693504) (lf 8781695115361749106744) (lf 1044936280432230564)) (node (lf 44535120453701) (lf 9298122869240100470812) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 9298167919530025418806) (lf 7449944167) (lf 7449944167))) (node (node (lf 774704907278172292) (lf 3178857) (lf 7674674273965792755724) (lf 774704907278172292)) (node (lf 7010555477762724118670) (lf 13087260756) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 9298122870339612098590) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873101) (lf 9298239989218691383372) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5838921751) (lf 123156241842192) (lf 9076734914359372414996) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 900815587817930768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 1008900882987483180) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 1130494775867523092) (lf 7986913395) (lf 7986913395))) (node (node (lf 15033680028) (lf 94568939421740) (lf 9002839860469435924516) (lf 15033680028)) (node (lf 16980091037) (lf 7379409283991684235292) (lf 16980091037) (lf 16980091037)) (node (lf 1826911) (lf 900818886352961588) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529086) (lf 1130511270958104632) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 8707745983091911983112) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 918844280247222339) (lf 9076734941847163109446) (lf 8633859947400709554314)) (node (lf 7047094345) (lf 7379481342685233922078) (lf 7047094345) (lf 7047094345)) (node (lf 16040911015) (lf 1135019264605519936) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448981879698046982) (lf 3482023) (lf 6125057700878335901710) (lf 9961448981879698046982)) (node (lf 12148170899) (lf 123156242088032) (lf 12148170899) (lf 12148170899)) (node (lf 14966907023) (lf 783720901618548780) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007368016167084) (lf 9298239994716249522262) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3825393685) (lf 89620667170844) (lf 7674593214670058078230) (lf 3825393685)) (node (lf 35737953558581) (lf 98964502642704) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272585) (lf 7896026214343152943150) (lf 6510272585) (lf 6510272585)) (node (lf 13724936101522781798452) (lf 1130512368188047382) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10773348923200854310916) (lf 900827139535339566) (lf 9076734923155465437220) (lf 10773348923200854310916)) (node (lf 105015575691422) (lf 783712101364776988) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321425) (lf 7896125296833490157620) (lf 15101321425) (lf 15101321425)) (node (lf 3482023) (lf 1130534361507938372) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 1130534364192292972) (lf 1106053)) (node (lf 15503581351) (lf 1008905283517022260) (lf 1044942877501489220) (lf 15503581351)) (node (lf 97926681079912863791333380) (lf 9297978754052024352796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 100061195796534) (lf 1990891) (lf 1990891))) (node (node (lf 13490004101) (lf 3490125) (lf 6051198665889813790732) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 112155823800387) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7181279307) (lf 9297978755151535980574) (lf 7181279307) (lf 7181279307)) (node (lf 16175145161) (lf 8855355999663247949896) (lf 16175145161) (lf 16175145161))) (node (node (lf 10134659219) (lf 3539325) (lf 9076861011850404134926) (lf 10134659219)) (node (lf 134702322573461) (lf 1134992876326060048) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396644407632368042000) (lf 94563637657644) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040911023) (lf 891797947497889800) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164980977407000588) (lf 774706001822973982) (lf 8781587010278994346006) (lf 10478164980977407000588)) (node (lf 2056381) (lf 963880277192015888) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 7896125293534955274286) (lf 1810587) (lf 1810587)) (node (lf 16577650871) (lf 1130533259848810532) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 872488965) (lf 3309861) (lf 7674512142180183867400) (lf 872488965)) (node (lf 15637733513) (lf 1080963977066709046) (lf 7674728341350577111096) (lf 15637733513)) (node (lf 12027736550504384708614) (lf 918820091528314908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 8855355989767643299894) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 3375457) (lf 7305649320498383061004) (lf 42333143965709)) (node (lf 131403519221931) (lf 123151745450019) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947084) (lf 900806795349000222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 963882476215369804) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626117) (lf 100060054863888) (lf 891809493175287828) (lf 99516339626117)) (node (lf 31339772698647) (lf 819749693805658128) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 918828890439909420) (lf 14430134419) (lf 14430134419)) (node (lf 16175194321) (lf 828739305504964620) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671546511) (lf 1080950779504255006) (lf 936845490522816548) (lf 10671546511)) (node (lf 8389140541) (lf 1008923970718318608) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 1008901982499110958) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 101166881923128) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 828759097586679816) (lf 13221601413)) (node (lf 1044936280432214152) (lf 117653516083264) (lf 7674737355146901635140) (lf 1044936280432214152)) (node (lf 5436416071) (lf 1080949680932519964) (lf 5436416071) (lf 5436416071)) (node (lf 7986864231) (lf 1135007170112225334) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828892453707908) (lf 3342697) (lf 8560226075896518934540) (lf 918828892453707908)) (node (lf 8781505959783715618958) (lf 1080981565829988387) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 9298239963929923944478) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 1080981565829988436) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145171) (lf 131954482479120) (lf 792723704437309462) (lf 118209782145171)) (node (lf 100617327796375) (lf 1008901980485435408) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 810743594733699118) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662547) (lf 1130512368053829652) (lf 16443662547) (lf 16443662547))) (node (node (lf 319523) (lf 1008913530458210348) (lf 8560172045895129923620) (lf 319523)) (node (lf 4362592303) (lf 6715389547731715719196) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 1008905279020466228) (lf 8523604055) (lf 8523604055)) (node (lf 2072817) (lf 1130531062167699512) (lf 2072817) (lf 2072817)))) (node (node (node (lf 9597689991) (lf 3522881) (lf 8707754990291166740488) (lf 9597689991)) (node (lf 59926403915789) (lf 963880277192015939) (lf 9003056057440805912656) (lf 59926403915789)) (node (lf 114912455614661) (lf 8264925058224903012382) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 131948912214080) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911367) (lf 3277173) (lf 7305649321597894688782) (lf 96217938911367)) (node (lf 16308920467) (lf 131949851967555) (lf 16308920467) (lf 16308920467)) (node (lf 1071971074081079438) (lf 7527082324569524437036) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 9298240007367613317292) (lf 1135030259856408672) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 466967) (lf 900827138327379996) (lf 936845489583292438) (lf 466967)) (node (lf 12416639157) (lf 100061195714576) (lf 12416639157) (lf 12416639157)) (node (lf 794709) (lf 900815587818078254) (lf 794709) (lf 794709)) (node (lf 16980549875) (lf 1130534358420930582) (lf 16980549875) (lf 16980549875))) (node (node (lf 11611185285) (lf 1008901984982138926) (lf 9076861023945032040484) (lf 11611185285)) (node (lf 175926223028284) (lf 7895990175650529263644) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843409) (lf 918833288486420532) (lf 1843409) (lf 1843409)) (node (lf 3211529) (lf 936857584546742342) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 792710509358055432) (lf 1597573)) (node (lf 127005875364007) (lf 1135006073083625524) (lf 1044943977013116998) (lf 127005875364007)) (node (lf 125907571875973) (lf 85767544635420) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 1135007169977516086) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3244369) (lf 6051207673089068548108) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 1008918473160097827) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925323) (lf 86867056263198) (lf 1925323) (lf 1925323)) (node (lf 109412288176133265261412394) (lf 1080973869248577608) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14161207443) (lf 3441023) (lf 7674521155976508391444) (lf 14161207443)) (node (lf 134702591025301) (lf 810734797835190288) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174948557) (lf 1135001672419377196) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946257) (lf 1044909887320186888) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10537312397) (lf 89620801388574) (lf 9076861016248450646038) (lf 10537312397)) (node (lf 2056383) (lf 109959619084304) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 918829989951537198) (lf 1826971) (lf 1826971)) (node (lf 2023657) (lf 138000521805862) (lf 2023657) (lf 2023657)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 6124994647185017716744) (lf 1409392645)) (node (lf 12416491657) (lf 100066497904694) (lf 7674737348549831868472) (lf 12416491657)) (node (lf 127008023060679) (lf 918820094346887196) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 1080963973643927606) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 9076536751577721241612) (lf 81000834017453136196747268)) (node (lf 131404458762415) (lf 131952334995540) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886871749) (lf 9298077834343338311710) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 112158642438220) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 98966046916740) (lf 109964249595920) (lf 1107982275289464852) (lf 98966046916740)) (node (lf 65424633258023) (lf 94563637493776) (lf 65424633258023) (lf 65424633258023)) (node (lf 5704818709) (lf 1135001672419541036) (lf 5704818709) (lf 5704818709)) (node (lf 132507057856721) (lf 1130531059214909452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14966579343) (lf 86869874860062) (lf 1098975077108449316) (lf 14966579343)) (node (lf 4094009373) (lf 1080987063388209168) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 7379517383576880857140) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347548) (lf 138002669371472) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 1044931879700856840) (lf 7231862348606289805445)) (node (lf 7181017131) (lf 123158389325888) (lf 8707800059272789360708) (lf 7181017131)) (node (lf 4899528713) (lf 774706001621647390) (lf 4899528713) (lf 4899528713)) (node (lf 7986798631) (lf 1008916274136809536) (lf 7986798631) (lf 7986798631))) (node (node (lf 17043571204103) (lf 3244397) (lf 9076861010750892507148) (lf 17043571204103)) (node (lf 16174686383) (lf 117656200593475) (lf 16174686383) (lf 16174686383)) (node (lf 14966988999) (lf 6715398563727063498796) (lf 14966988999) (lf 14966988999)) (node (lf 139104396091597) (lf 1135030259721961556) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782145159) (lf 8456265744) (lf 7674584207470803320854) (lf 118209782145159)) (node (lf 135801968320663) (lf 819754091852234768) (lf 135801968320663) (lf 135801968320663)) (node (lf 999917328870719638) (lf 7896017207143898185774) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16309182643) (lf 1130537656821645332) (lf 16309182643) (lf 16309182643))) (node (node (lf 1368227) (lf 94568939765804) (lf 7674737337554715590692) (lf 1368227)) (node (lf 4228309023) (lf 774704903452196892) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 7527172400960118521908) (lf 1843423) (lf 1843423)) (node (lf 16913400032) (lf 1130537659237564472) (lf 16913400032) (lf 16913400032)))) (node (node (node (lf 10134610055) (lf 3227973) (lf 8707800026287440527368) (lf 10134610055)) (node (lf 11068532865973856059404) (lf 1008916280780783688) (lf 9076870070726705397868) (lf 11068532865973856059404)) (node (lf 114912455614601) (lf 810734798640676894) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040712) (lf 1080981565829988416) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 783713206178758790) (lf 3252619) (lf 9002749776382260445198) (lf 783713206178758790)) (node (lf 64324987412517) (lf 711654505045000208) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 8855247897879028072492) (lf 1712209) (lf 1712209)) (node (lf 69826572574823) (lf 138005084799003) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 466953) (lf 85767544659996) (lf 1107982275423682582) (lf 466953)) (node (lf 516157) (lf 1135007169977434128) (lf 516157) (lf 516157)) (node (lf 778333) (lf 1008901980485582894) (lf 778333) (lf 778333)) (node (lf 16443547829) (lf 96768029392923) (lf 16443547829) (lf 16443547829))) (node (node (lf 99517413499013) (lf 1135002774548742190) (lf 8707691956389057855526) (lf 99517413499013)) (node (lf 581699) (lf 810733699129049116) (lf 581699) (lf 581699)) (node (lf 876647) (lf 98964502904884) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 1130534361642156102) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 8707493781512778776584) (lf 1597575)) (node (lf 12416508069) (lf 100066497396790) (lf 1071971072335528016) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 85770363207708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 7896107283534492270646) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3424597) (lf 7305586270103599759372) (lf 13624270987)) (node (lf 61026049777679) (lf 1080976071694614604) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 1134993975837982750) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 9298122893429356281928) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704425491) (lf 89620666875920) (lf 6789140490831622602772) (lf 5704425491)) (node (lf 134702322458773) (lf 918821190502694928) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 8265042159511796252716) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662138960) (lf 1130534357481406472) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14832345229) (lf 918823944785068062) (lf 7305658340891777351716) (lf 14832345229)) (node (lf 1400987) (lf 1080976068271767568) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1135002771931168814) (lf 2056395) (lf 2056395)) (node (lf 2007225) (lf 1130517866820010022) (lf 2007225) (lf 2007225)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 7674521149379438624776) (lf 4630683653)) (node (lf 15637881009) (lf 109964249595968) (lf 8781587028970692018232) (lf 15637881009)) (node (lf 15503777927) (lf 1134992876326518812) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 8855401025763917086774) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 3228003) (lf 936845488912203788) (lf 95118293049477)) (node (lf 131403384971407) (lf 138546787287107) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 1080950779504394270) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 963882478899740748) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691175955) (lf 5637693456) (lf 9076680871163843870740) (lf 3691175955)) (node (lf 93694038668630720082395158) (lf 1135001672419213328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 9298122878036193493036) (lf 1761367) (lf 1761367)) (node (lf 16175145137) (lf 1130504671069667342) (lf 16175145137) (lf 16175145137))) (node (node (lf 15100797085) (lf 94568939257900) (lf 7674674287159932289060) (lf 15100797085)) (node (lf 12685058205) (lf 131949851967504) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 8264961099116549947444) (lf 15101304989) (lf 15101304989)) (node (lf 114852565098911132447113276) (lf 138004682637422) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 9076626821371245559816) (lf 2617319431)) (node (lf 15772000427) (lf 138546787147840) (lf 9076843027138708570180) (lf 15772000427)) (node (lf 44535120437257) (lf 7895981169550786134046) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 112155823800384) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961376916589078724614) (lf 3285391) (lf 6051207674188580175886) (lf 9961376916589078724614)) (node (lf 3691421747) (lf 1135030262339436640) (lf 3691421747) (lf 3691421747)) (node (lf 16040681671) (lf 7895990184446622285868) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590573) (lf 138546921832532) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870385950048390) (lf 774704902311346204) (lf 9002749780780306956310) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 98961684070416) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 810743598894448686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415221) (lf 1130494776001740822) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29140078338053) (lf 819750800632234030) (lf 9076689887159191650340) (lf 29140078338053)) (node (lf 8523341855) (lf 9297933718055750565916) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 8855337974269622157364) (lf 1826975) (lf 1826975)) (node (lf 3219847) (lf 936856485035114564) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 9003056017858387312648) (lf 13355901063)) (node (lf 97318390292621) (lf 1135017068199903304) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 8855247890182446678046) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145191) (lf 1135030259721961536) (lf 16175145191) (lf 16175145191))) (node (node (lf 44531361882121) (lf 3187075) (lf 936845489046421518) (lf 44531361882121)) (node (lf 64324987297813) (lf 819740897712504848) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192781) (lf 7527091331768779194412) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834670) (lf 1130484879457419272) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 221203) (lf 1008895937198424092) (lf 7674728322658879438870) (lf 221203)) (node (lf 516147) (lf 5637668880) (lf 516147) (lf 516147)) (node (lf 778315) (lf 7527172397661583638574) (lf 778315) (lf 778315)) (node (lf 69826975260727) (lf 1130504672546062372) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1368103) (lf 98966985769012) (lf 936849889374634040) (lf 1368103)) (node (lf 1630403) (lf 8855247889082935050268) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 8855446060660679245876) (lf 1925349) (lf 1925349)) (node (lf 3326223) (lf 1130531063778312272) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 90119) (lf 3522833) (lf 1130534363923857512) (lf 90119)) (node (lf 10847144912192639614982) (lf 918833290969448500) (lf 1107986675215024184) (lf 10847144912192639614982)) (node (lf 55530505183301) (lf 7527091322972686172188) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990887) (lf 1135006070600597556) (lf 1990887) (lf 1990887))) (node (node (lf 4899086345) (lf 3375437) (lf 792711609138135052) (lf 4899086345)) (node (lf 130304007577741) (lf 109964250038344) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249747592) (lf 7527091324072197799966) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908965) (lf 918844280784126024) (lf 1908965) (lf 1908965))) (node (node (lf 1204243) (lf 3441021) (lf 9076689875064563744782) (lf 1204243)) (node (lf 101716973740181) (lf 963856087935844368) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843385361) (lf 819749698637578284) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058031) (lf 1130504670667014152) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269899) (lf 1134992876326379548) (lf 9076689879462610255894) (lf 1269899)) (node (lf 1548467) (lf 8456241168) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 9298059828740921819182) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 1130517866685792292) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1597587) (lf 3195173) (lf 5534689829625983565832) (lf 1597587)) (node (lf 15637815463) (lf 1008906383028650038) (lf 1071986465498316908) (lf 15637815463)) (node (lf 12027664485213765386246) (lf 8855337961075482624028) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564549) (lf 918834385179476022) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740152582149) (lf 3490139) (lf 792723703766220812) (lf 24740152582149)) (node (lf 11142328850567594819598) (lf 117658683621460) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947140) (lf 8265042151815214858270) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930667) (lf 9298239987019668127816) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 29139004465157) (lf 95668450738192) (lf 8781388850795878055956) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 86869874556944) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 7896125292435443646508) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 1130494775330652172) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551816850382935736334) (lf 1008893184392585246) (lf 828759099465728036) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 131948912214032) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 963865986225324078) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 1130537658029604902) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 8707601867903835865096) (lf 13221568645)) (node (lf 1044931881714614408) (lf 13086916672) (lf 9076843020541638803512) (lf 1044931881714614408)) (node (lf 4899528773) (lf 963856090620674076) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 1008906380545622070) (lf 7986815079) (lf 7986815079))) (node (node (lf 918820095354028164) (lf 3211625) (lf 8707691942095406694412) (lf 918820095354028164)) (node (lf 8781505959783715651750) (lf 1008923975214694486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 963857190132301854) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 1080976069211586636) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832447049751) (lf 123151745310736) (lf 9076843000750429503508) (lf 47832447049751)) (node (lf 105015777091735) (lf 918829986595848208) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116164807) (lf 9298239971626505338924) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896979) (lf 138000521658388) (lf 7986896979) (lf 7986896979))) (node (node (lf 1835166) (lf 963864889196724268) (lf 9076626836764408348708) (lf 1835166)) (node (lf 1135011022027194524) (lf 711654508668895260) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6510338135) (lf 918833285130879028) (lf 6510338135) (lf 6510338135)) (node (lf 14093884496544902398014) (lf 1130512370469748792) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617434119) (lf 3440961) (lf 9076680864566774104072) (lf 2617434119)) (node (lf 1417261) (lf 918844288233209928) (lf 9076843028238220197958) (lf 1417261)) (node (lf 5436416009) (lf 7527055295275178770462) (lf 5436416009) (lf 5436416009)) (node (lf 16577781959) (lf 112158642372672) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911371) (lf 3539313) (lf 792723703900438542) (lf 96217938911371)) (node (lf 16308936883) (lf 123153758814275) (lf 16308936883) (lf 16308936883)) (node (lf 16040648847) (lf 6715425585324827770924) (lf 16040648847) (lf 16040648847)) (node (lf 8855504637150434525356) (lf 1080981566769725526) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 188437) (lf 85766403784732) (lf 828759098526203926) (lf 188437)) (node (lf 3825655861) (lf 100059853537296) (lf 3825655861) (lf 3825655861)) (node (lf 794711) (lf 8264961095818015064110) (lf 794711) (lf 794711)) (node (lf 13724936101522781667380) (lf 1130517865746268182) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10773348927598900822020) (lf 918829992434565166) (lf 8781695104366632828964) (lf 10773348927598900822020)) (node (lf 1441187619047702584) (lf 7379481341585722294300) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843423) (lf 8265060178308352278580) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 1130537660042870852) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 1130537662727225452) (lf 1138821)) (node (lf 12282290311) (lf 1008905279020490804) (lf 1062957276011003972) (lf 12282290311)) (node (lf 97926681115941660810297348) (lf 819740902544556060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 963870381587300406) (lf 1925315) (lf 1925315))) (node (node (lf 109960357789828) (lf 3539277) (lf 792714907673067532) (lf 109960357789828)) (node (lf 8707655931444491223180) (lf 112163272949836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 819742002056183838) (lf 1679563) (lf 1679563)) (node (lf 1908937) (lf 9298077857433082495048) (lf 1908937) (lf 1908937))) (node (node (lf 12013707411) (lf 3359103) (lf 6051207677487115059220) (lf 12013707411)) (node (lf 103916265447573) (lf 85770362912784) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716465226405969936) (lf 963864884029161516) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1080995317913796782) (lf 1130512367248523272) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10478164998020038606868) (lf 810737553727979550) (lf 9002947939163911618582) (lf 10478164998020038606868)) (node (lf 1564851) (lf 1008916274136809488) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 8265060175009817395246) (lf 1827027) (lf 1827027)) (node (lf 1112522164304265398) (lf 1130534359360454692) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 8559955857719852957704) (lf 1409359877)) (node (lf 12416589989) (lf 1080963973643788342) (lf 8560172056890246201400) (lf 12416589989)) (node (lf 14430052551) (lf 7896125283639350624284) (lf 14430052551) (lf 14430052551)) (node (lf 16443580645) (lf 9298077847537477845046) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 3408225) (lf 7674584201973245181964) (lf 42334217707533)) (node (lf 97318524477583) (lf 123156241842260) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114897932) (lf 918821191039942686) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792478765) (lf 1008918473160163404) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 810733704834072708) (lf 10939269136) (lf 936845489449074708) (lf 810733704834072708)) (node (lf 65424767508519) (lf 94562295316496) (lf 65424767508519) (lf 65424767508519)) (node (lf 16309182611) (lf 963864884029325356) (lf 16309182611) (lf 16309182611)) (node (lf 16175194289) (lf 1130504670935449612) (lf 16175194289) (lf 16175194289))) (node (node (lf 12819095703) (lf 1134996726899245086) (lf 1044931881579905060) (lf 12819095703)) (node (lf 4094074925) (lf 1080981565829988368) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 9298239972726016966702) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 138001058758712) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 882802293115224072) (lf 11074183301)) (node (lf 1400875) (lf 123151745286179) (lf 8560181070686570725444) (lf 1400875)) (node (lf 57729796874311) (lf 1134992876461064220) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 918844280247222336) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171471) (lf 3359083) (lf 8707800028486463782924) (lf 1171471)) (node (lf 8781505959233624260750) (lf 1135024764781297750) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 1080950780444147742) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091621) (lf 1135024762163740756) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100615985488007) (lf 138549404860432) (lf 6789140491931134230550) (lf 100615985488007)) (node (lf 135801968418967) (lf 1080959575597105168) (lf 135801968418967) (lf 135801968418967)) (node (lf 122609976533143) (lf 7379508373079091216430) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662515) (lf 1130517865612050452) (lf 16443662515) (lf 16443662515))) (node (node (lf 352291) (lf 1080958479508570156) (lf 8707745998485074772004) (lf 352291)) (node (lf 4362592287) (lf 774704902110019612) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 1080962874132135988) (lf 6376054815) (lf 6376054815)) (node (lf 2072801) (lf 1130533261190987832) (lf 2072801) (lf 2072801)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 9002902895471056437256) (lf 10134560903)) (node (lf 11068316684945203691532) (lf 963880284506996808) (lf 9076843033735778336848) (lf 11068316684945203691532)) (node (lf 128106595147973) (lf 9297942726354516951070) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 138546787287104) (lf 1908841) (lf 1908841))) (node (node (lf 10671480967) (lf 3162487) (lf 7674584203072756809742) (lf 10671480967)) (node (lf 8929043885775664726162) (lf 131954482593904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978771065159822) (lf 810742496564248620) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1957999) (lf 1135039055949430896) (lf 1957999) (lf 1957999))) (node (node (lf 3825377289) (lf 918823944650850332) (lf 1044931880640380950) (lf 3825377289)) (node (lf 12416639157) (lf 963870381587218448) (lf 12416639157) (lf 12416639157)) (node (lf 696393) (lf 918829986595995694) (lf 696393) (lf 696393)) (node (lf 16443662517) (lf 1130537656955863062) (lf 16443662517) (lf 16443662517))) (node (node (lf 15369347237) (lf 1008901980485607470) (lf 9076870031144286797860) (lf 15369347237)) (node (lf 175926223028280) (lf 9297942725255005323292) (lf 175926223028280) (lf 175926223028280)) (node (lf 843877) (lf 1008905279020630068) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 1130517868967493702) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 7231754255613330292744) (lf 1138823)) (node (lf 127005338427527) (lf 1135014320561684532) (lf 1107994371796418630) (lf 127005338427527)) (node (lf 125907840311429) (lf 963856087936139292) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 100064014368822) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3293521) (lf 792716007184711692) (lf 11476770955)) (node (lf 1433647) (lf 1008918477656555596) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 963857187447767070) (lf 1663115) (lf 1663115)) (node (lf 16040960235) (lf 1135017065582329928) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161436819) (lf 3473791) (lf 9002686729286012026900) (lf 14161436819)) (node (lf 103915996881045) (lf 819741997224149008) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101206729) (lf 94566456229932) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913489) (lf 1044920334828765192) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12684861589) (lf 86865915412510) (lf 792724804888477732) (lf 12684861589)) (node (lf 1466539) (lf 112155823800336) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 963865983540953134) (lf 1728715) (lf 1728715)) (node (lf 2023609) (lf 1130504672680280102) (lf 2023609) (lf 2023609)))) (node (node (node (lf 2483134469) (lf 3309863) (lf 792716006916276232) (lf 2483134469)) (node (lf 15637880997) (lf 100064014393398) (lf 9076689898154307928120) (lf 15637880997)) (node (lf 118210990497927) (lf 963856087936303132) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 1135007169977679926) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049483) (lf 3539297) (lf 6789149493632830849036) (lf 95118293049483)) (node (lf 131403519221903) (lf 131948912214083) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 918821193858514974) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 8265105227498765598796) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810733704834072708) (lf 112161125400592) (lf 7674674278363839266836) (lf 810733704834072708)) (node (lf 65424633258007) (lf 963864884028997648) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852433429) (lf 94566456393772) (lf 7852433429) (lf 7852433429)) (node (lf 16175177937) (lf 1130493675953225742) (lf 16175177937) (lf 16175177937))) (node (node (lf 14966841503) (lf 783720904101576748) (lf 1107982276363206692) (lf 14966841503)) (node (lf 8389107757) (lf 1135030259721961488) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 7527091336166825705524) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347516) (lf 138004279984232) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1105927) (lf 3506487) (lf 1098975075229401096) (lf 1105927)) (node (lf 7181033515) (lf 131952334995520) (lf 9002947964452679057476) (lf 7181033515)) (node (lf 57729259986953) (lf 7379472335485979164702) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1080973869248479296) (lf 6912794663) (lf 6912794663))) (node (node (lf 25839664226311) (lf 3162479) (lf 6051198666989325418510) (lf 25839664226311)) (node (lf 16174686381) (lf 1080987066810892384) (lf 16174686381) (lf 16174686381)) (node (lf 16040730823) (lf 783720897457799212) (lf 16040730823) (lf 16040730823)) (node (lf 139104396091565) (lf 123153758814292) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 819742003734659206) (lf 13087260688) (lf 8560027923010472411158) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 98960341893136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 8264952088618760306734) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056519836713138) (lf 1130538756333289492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400995) (lf 94566456254508) (lf 8560181053094384680996) (lf 1400995)) (node (lf 8523341879) (lf 7895981168451274506268) (lf 8523341879) (lf 8523341879)) (node (lf 15101321375) (lf 900818887158333492) (lf 15101321375) (lf 15101321375)) (node (lf 3162371) (lf 1130538758749208632) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 9002947931467330224136) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 1080973872671359048) (lf 9076897092324469669996) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 7379508364282998194206) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621353597059760200) (lf 1135024762163740736) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9346855575561) (lf 3277175) (lf 9076536752677232869390) (lf 9346855575561)) (node (lf 31339638464533) (lf 774704900767711248) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395977) (lf 9297969755648862617644) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574767) (lf 138005219033115) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261038683465875464) (lf 107212853379100) (lf 7305739397988488773654) (lf 1261038683465875464)) (node (lf 499763) (lf 100064014286864) (lf 499763) (lf 499763)) (node (lf 761931) (lf 1080959575597252654) (lf 761931) (lf 761931)) (node (lf 1135041812513980596) (lf 96768030367780) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 125906229502117) (lf 1135002771931029550) (lf 9076861025044543668262) (lf 125906229502117)) (node (lf 614467) (lf 7379508363183486566428) (lf 614467) (lf 614467)) (node (lf 942183) (lf 8265105214304626065460) (lf 942183) (lf 942183)) (node (lf 3162383) (lf 1130537660177088582) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 9076428662987640897544) (lf 1204363)) (node (lf 11208532105) (lf 900827140072210486) (lf 1107999869354557520) (lf 11208532105)) (node (lf 1026930679425286276) (lf 7527172387765978988572) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 8265042165009354391606) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3490133) (lf 7674521151578461880332) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 1135019267223158860) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388872717) (lf 86869874835486) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 963880279876485192) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004465171) (lf 85766403489808) (lf 7231862348601457147924) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 86867055984656) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132505178579145) (lf 8855337969871575646252) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792527921232) (lf 1130537656016338952) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14832607389) (lf 918821190502998046) (lf 7674593222366639472676) (lf 14832607389)) (node (lf 2056363) (lf 1135019264605519888) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 95665968021550) (lf 1663131) (lf 1663131)) (node (lf 16443580601) (lf 1044926379994693659) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 8559964864919107715080) (lf 4630814725)) (node (lf 15637815433) (lf 112161125400640) (lf 9002947957855609290808) (lf 15637815433)) (node (lf 127008023044231) (lf 85770363371548) (lf 127008023044231) (lf 127008023044231)) (node (lf 15369543845) (lf 9298122883533751631926) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093893) (lf 3260771) (lf 1062946278478807052) (lf 112710479093893)) (node (lf 105015105872015) (lf 138551552344148) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 1134993975838146590) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623630630956) (lf 8855446073854818779212) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5838659603) (lf 13086916624) (lf 9076689878363098628116) (lf 5838659603)) (node (lf 93696104730989123407855654) (lf 94566456066064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7986667591) (lf 963864886713696300) (lf 7986667591) (lf 7986667591)) (node (lf 16174948529) (lf 1130531059349127182) (lf 16174948529) (lf 16174948529))) (node (node (lf 1294492) (lf 900814488306286627) (lf 8560118002699601379364) (lf 1294492)) (node (lf 16980091061) (lf 138546921832464) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 8855256909476329340980) (lf 16980353229) (lf 16980353229)) (node (lf 16980549869) (lf 138005085290612) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 7305793433487435923464) (lf 4764803079)) (node (lf 11745452171) (lf 10939777088) (lf 9076861041537218084932) (lf 11745452171)) (node (lf 7047028805) (lf 8855211861385427648542) (lf 7047028805) (lf 7047028805)) (node (lf 15638257831) (lf 963882476215304256) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448974183116652550) (lf 3375473) (lf 792716007318929422) (lf 9961448974183116652550)) (node (lf 3691405331) (lf 1135030259721961539) (lf 3691405331) (lf 3691405331)) (node (lf 13624729743) (lf 8264925065921484406828) (lf 13624729743) (lf 13624729743)) (node (lf 130307497500845) (lf 8855446079352376918102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870386419851398) (lf 810737553593761820) (lf 9076536757075279380502) (lf 963870386419851398)) (node (lf 9076653869361651826838) (lf 963869282075574288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272597) (lf 819750793988456494) (lf 6510272597) (lf 6510272597)) (node (lf 68727329300565) (lf 138000521674774) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 55528894341157) (lf 95668450885678) (lf 8560226089090658467876) (lf 55528894341157)) (node (lf 12819292335) (lf 774704906270769180) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 9298059832039456702516) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 1130517868833275972) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 9076842994153359736840) (lf 13356032135)) (node (lf 130304007577771) (lf 1135017065582231619) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035209) (lf 9297969747952281223198) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 123153758814272) (lf 15638257865) (lf 15638257865))) (node (node (lf 1224988445433233416) (lf 3219847) (lf 1071953477867782158) (lf 1224988445433233416)) (node (lf 93089501971846011145191444) (lf 85766202163216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53331750395921) (lf 7896026213243641315372) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995246) (lf 1130485978969063432) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 221195) (lf 1008892084880957468) (lf 8560172038198548529174) (lf 221195)) (node (lf 516139) (lf 117653516058640) (lf 516139) (lf 516139)) (node (lf 778267) (lf 900815588623450158) (lf 778267) (lf 778267)) (node (lf 69826975162455) (lf 1130511269615927332) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 30239724199943) (lf 900818886352863267) (lf 1044936280431722552) (lf 30239724199943)) (node (lf 1663171) (lf 9297969746852769595420) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9298167918430513791028) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 1130533262801600592) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 548871) (lf 3391763) (lf 1130537662458789992) (lf 548871)) (node (lf 12282355879) (lf 98966985932852) (lf 891820490170613828) (lf 12282355879)) (node (lf 97926681115943860034904130) (lf 819740899725983772) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 900819985864589366) (lf 1892547) (lf 1892547))) (node (node (lf 9740205138888510980100) (lf 3391821) (lf 6789041407241773760524) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 112155823800355) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 819741999237611550) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145161) (lf 7896125307828606435400) (lf 16175145161) (lf 16175145161))) (node (node (lf 3422740499) (lf 3473789) (lf 8560226076996030562318) (lf 3422740499)) (node (lf 99517816152213) (lf 1008892084880637968) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192721) (lf 900814488306450476) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 882790748243132424) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286173) (lf 85770363232284) (lf 8560226081394077073430) (lf 1286173)) (node (lf 1548459) (lf 918844280247222288) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 900815591442022446) (lf 1810635) (lf 1810635)) (node (lf 16577781975) (lf 1044925283906158628) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 792714907404632072) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 1008906378532118582) (lf 1108015262517346412) (lf 12416508041)) (node (lf 12027736542807803314182) (lf 9298059818845317169180) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 7896125297933001785398) (lf 7852564517) (lf 7852564517))) (node (node (lf 42332338626565) (lf 3539291) (lf 6789140486433576091660) (lf 42332338626565)) (node (lf 97318524510375) (lf 117653516222531) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344237589254090412032012) (lf 8855337962174994251806) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722712141) (lf 1080973870188331080) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46732801187861) (lf 98966985670672) (lf 828759098391986196) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 783720896249823248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933395) (lf 8855355984270085161004) (lf 5704933395) (lf 5704933395)) (node (lf 16175194345) (lf 138000521592844) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960982613777399830) (lf 1008913529518686238) (lf 882802294994272292) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 138546787287056) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 8855446057362144362542) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 1130538757541249062) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 7305658325498614562824) (lf 10000375941)) (node (lf 1044936279761125512) (lf 117653516058659) (lf 8781713129760258621496) (lf 1044936279761125512)) (node (lf 57729259987013) (lf 1008892086894460956) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 9298239977124063477814) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891447050372) (lf 3228009) (lf 8560181039900245147660) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 1008923970718318659) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 9298167906335885885470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 1135019264740130892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985488019) (lf 123158389325840) (lf 9076861015148939018260) (lf 100615985488019)) (node (lf 101717107859607) (lf 95663149137936) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1080958477025542188) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896947) (lf 1130504671472320532) (lf 7986896947) (lf 7986896947))) (node (node (lf 1835164) (lf 1008900885470511148) (lf 7305793448880598712356) (lf 1835164)) (node (lf 1564735) (lf 6420241642551826022428) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 98961684168756) (lf 8523620447) (lf 8523620447)) (node (lf 14093884496544365527102) (lf 1130517868027969592) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764917767) (lf 3473729) (lf 7674737322161552801800) (lf 4764917767)) (node (lf 24741897609229) (lf 109956800512067) (lf 9076861042636729712710) (lf 24741897609229)) (node (lf 57729796874249) (lf 783713202218582046) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 117653516222528) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480971) (lf 3178869) (lf 6789140487533087719438) (lf 10671480971)) (node (lf 12282388627) (lf 123158389571680) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159878) (lf 810742495222071340) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298240007368015970476) (lf 1135024762298269782) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3825393673) (lf 900805692213190684) (lf 882802294054748182) (lf 3825393673)) (node (lf 4362543159) (lf 900819985864507408) (lf 4362543159) (lf 4362543159)) (node (lf 712777) (lf 8855256906177794457646) (lf 712777) (lf 712777)) (node (lf 13724904574675183108148) (lf 1130531059885998102) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88255274414894044026257412) (lf 95668451049518) (lf 9076843009546522525732) (lf 88255274414894044026257412)) (node (lf 1441187619047702584) (lf 7527055294175667142684) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 8855355988668131672116) (lf 15101305041) (lf 15101305041)) (node (lf 3547567) (lf 1107993270875504708) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 1130537662861443182) (lf 1204357)) (node (lf 15503646887) (lf 1008913530995081268) (lf 1098986073030033476) (lf 15503646887)) (node (lf 125907840344261) (lf 900805692213428252) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 1008906378532094006) (lf 1925283) (lf 1925283))) (node (node (lf 1138699) (lf 3178833) (lf 7674512144379207122956) (lf 1138699)) (node (lf 8707709976289488486540) (lf 963882476215304227) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 900806791725056030) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 918844283602698312) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 3383707) (lf 792716007721582612) (lf 14161191059)) (node (lf 101716973625493) (lf 774706000279355408) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 1008900880973955116) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 936833943771676680) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020038606860) (lf 819744752982736926) (lf 9076734915458884042774) (lf 10478164998020038606860)) (node (lf 1564843) (lf 1080973869248479248) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 8855355985369596788782) (lf 1827019) (lf 1827019)) (node (lf 2023669) (lf 1130537657895387172) (lf 2023669) (lf 2023669)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 8707529810309797806088) (lf 2483101701)) (node (lf 11879620745) (lf 1135007172595253302) (lf 8707746009480191049784) (lf 11879620745)) (node (lf 15503794375) (lf 8855355975473992138780) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 918834387998048310) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 3473761) (lf 8560027917512914272268) (lf 42334217805837)) (node (lf 131403519221927) (lf 123151745450051) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323595) (lf 7896125284738862252062) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930661) (lf 1080976068271833164) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 85771907383428) (lf 4496818192) (lf 1044931880506163220) (lf 85771907383428)) (node (lf 65424767508503) (lf 900814488306286608) (lf 65424767508503) (lf 65424767508503)) (node (lf 1089988771729391762) (lf 1008900880974118956) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507191877809) (lf 936833944040112140) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14966579351) (lf 1134993975838007326) (lf 1062946280089419812) (lf 14966579351)) (node (lf 4094074909) (lf 1135024762163740688) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1080959576537169966) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 138001864065092) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 891809492369981448) (lf 13221666949)) (node (lf 3154485291) (lf 123156241842240) (lf 9076689904751377694788) (lf 3154485291)) (node (lf 44535120453641) (lf 6420241643651337650206) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 109956800512064) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204107) (lf 3178861) (lf 9076734909961325903884) (lf 17043571204107)) (node (lf 11879702701) (lf 1135024762163740739) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898083468) (lf 1134993975972691998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823949) (lf 117656200593492) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118208171532423) (lf 138546787147792) (lf 7231862349700968775702) (lf 118208171532423)) (node (lf 105015642742935) (lf 1135002771930857488) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 7527082325669036064814) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 1130531059751780372) (lf 16577880275) (lf 16577880275))) (node (node (lf 417827) (lf 1135001675037114412) (lf 8781532974780047196196) (lf 417827)) (node (lf 8523358271) (lf 7379472334386467536924) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 1135006070465888308) (lf 8523603999) (lf 8523603999)) (node (lf 16980517089) (lf 1071957873766367259) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 9076689871766028861448) (lf 11208302727)) (node (lf 11068532865973856059428) (lf 1008916278633300040) (lf 9076861048134287851600) (lf 11068532865973856059428)) (node (lf 110514274869385) (lf 783713205037154334) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 8456405056) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222791) (lf 3211639) (lf 8560027918612425900046) (lf 11745222791)) (node (lf 1482805) (lf 138549404876924) (lf 1482805) (lf 1482805)) (node (lf 1071978771065127054) (lf 7896017206044386557996) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826572574827) (lf 137997836312584) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 172041) (lf 918820090991370268) (lf 1062946279149895702) (lf 172041)) (node (lf 1515703) (lf 1008906378532012048) (lf 1515703) (lf 1515703)) (node (lf 794697) (lf 95663149285422) (lf 794697) (lf 794697)) (node (lf 16980549861) (lf 1130538756467507222) (lf 16980549861) (lf 16980549861))) (node (node (lf 12148056197) (lf 1008913530592428078) (lf 1062946280223637542) (lf 12148056197)) (node (lf 175926223011896) (lf 783712105525526556) (lf 175926223011896) (lf 175926223011896)) (node (lf 876645) (lf 1080962874132299828) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 1130531063107223622) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 7674476113383164837896) (lf 1204359)) (node (lf 8486322024707295297670) (lf 98966986276916) (lf 1044949474571255888) (lf 8486322024707295297670)) (node (lf 1026932878649893058) (lf 1080949679992602652) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 7527172402059630149686) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3375445) (lf 6789077436038792790028) (lf 13624254603)) (node (lf 61026049810471) (lf 1008918473160097859) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772246155) (lf 1008893184392560670) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 109959619182664) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 6125057704176870785044) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 86865713807376) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948553) (lf 7527172396562072010796) (lf 16174948553) (lf 16174948553)) (node (lf 62129722695761) (lf 1130531058946473992) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14832345237) (lf 900806791725080606) (lf 6789149506826970382372) (lf 14832345237)) (node (lf 1466523) (lf 963882476215304208) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 1008901980485746734) (lf 2056403) (lf 2056403)) (node (lf 16577798329) (lf 1130511269750145062) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 6789077433839769534472) (lf 4630618117)) (node (lf 15637717129) (lf 109962102112320) (lf 8560226100085774745656) (lf 15637717129)) (node (lf 15503909063) (lf 1008892084881096732) (lf 15503909063) (lf 15503909063)) (node (lf 15906676901) (lf 100064014532662) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093899) (lf 3162467) (lf 828759097855115276) (lf 112710479093899)) (node (lf 96218744414351) (lf 131954482479188) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 963857187447930910) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792429645) (lf 8855401037858544992332) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 98966516703364) (lf 112155286855696) (lf 9002839851673342902292) (lf 98966516703364)) (node (lf 65425170161703) (lf 1008900880973791248) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135043605) (lf 8265105209906579554348) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177905) (lf 1130494775464869902) (lf 16175177905) (lf 16175177905))) (node (node (lf 105014031999119) (lf 810742501865848876) (lf 7231952429390097743908) (lf 105014031999119)) (node (lf 8389107741) (lf 123153758814224) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 819754093865517108) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 138004548419692) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 7231952413996934955016) (lf 1006706695)) (node (lf 11745468587) (lf 131948912074816) (lf 9076734940747651481668) (lf 11745468587)) (node (lf 5436416069) (lf 7527046288075924013086) (lf 5436416069) (lf 5436416069)) (node (lf 16040927463) (lf 1135017065582231616) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 3211631) (lf 792714907807285262) (lf 25840603766799)) (node (lf 131953275027628) (lf 1080987063388209219) (lf 131953275027628) (lf 131953275027628)) (node (lf 14027382927) (lf 7379481350381815316524) (lf 14027382927) (lf 14027382927)) (node (lf 132507057627309) (lf 1135039055815114836) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963857191810515078) (lf 711654507528044572) (lf 8707601875600417259542) (lf 963857191810515078)) (node (lf 9076653869361651925158) (lf 900818886352863248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108003719927611542) (lf 8855247898978539700270) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 738675561106538518) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 810743593928343587) (lf 8707755005684329529380) (lf 1466531)) (node (lf 4228243487) (lf 8264916049926136627228) (lf 4228243487) (lf 4228243487)) (node (lf 1827031) (lf 7896107282434980642868) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 891820488761327684) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 9076734907762302648328) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 1080973869248479299) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035269) (lf 7527082316872943042590) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621357445551800392) (lf 117656200593472) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 44531361898509) (lf 3342711) (lf 828759097989333006) (lf 44531361898509)) (node (lf 64325255864357) (lf 783712100156669968) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418185) (lf 819749694476828716) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324271) (lf 1130480481410842632) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 237595) (lf 963856087935901724) (lf 7674674279463350894614) (lf 237595)) (node (lf 499755) (lf 109955995140112) (lf 499755) (lf 499755)) (node (lf 761883) (lf 1135002771931004974) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 138000521789476) (lf 2023543) (lf 2023543))) (node (node (lf 125906229436549) (lf 95668451393582) (lf 882806693846089784) (lf 125906229436549)) (node (lf 680003) (lf 7527082315773431414812) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 8855401024664405458996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211535) (lf 1130538759688732742) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335435) (lf 3490079) (lf 792711608869699592) (lf 1335435)) (node (lf 15637733541) (lf 918834390481076278) (lf 1062977067220303976) (lf 15637733541)) (node (lf 1026932878448541828) (lf 900805693018800156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 8855337975369133785142) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3277145) (lf 8559964867118130970636) (lf 1155085)) (node (lf 11142328850567594852390) (lf 112161125810252) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59929625501773) (lf 7527172388865490616350) (lf 59929625501773) (lf 59929625501773)) (node (lf 15772246187) (lf 8855446071655795523656) (lf 15772246187) (lf 15772246187))) (node (node (lf 3557007381) (lf 89620801110032) (lf 7305649324896429572116) (lf 3557007381)) (node (lf 9002857885867424759972) (lf 963857187447488528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353741) (lf 9298059827641410191404) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 1107970729612066824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 121506572181645) (lf 89620801552414) (lf 8560036937906308562980) (lf 121506572181645)) (node (lf 2056347) (lf 112158642372624) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 8265105211006091182126) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1908921) (lf 1130531060959739942) (lf 1908921) (lf 1908921)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 9076473698983914684424) (lf 9463472261)) (node (lf 15637880969) (lf 112155286855744) (lf 9076734934150581715000) (lf 15637880969)) (node (lf 8486466154191170060422) (lf 8265105201110486532124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 963870384271835190) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 3309923) (lf 1071953477733564428) (lf 112711552835717)) (node (lf 131404458746023) (lf 10939777108) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 86869874999326) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 9298167931624653324364) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3691241495) (lf 117653515821072) (lf 8560226080294565445652) (lf 3691241495)) (node (lf 93696104730989123407855638) (lf 810743593928343568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839052823) (lf 8855446056262632734764) (lf 5839052823) (lf 5839052823)) (node (lf 8892402629997261095088) (lf 1130485979774369812) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15033680028) (lf 900827139401121836) (lf 8707691955289546227748) (lf 15033680028)) (node (lf 12684992669) (lf 6346391615862070296604) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 9297978767246163886132) (lf 14832738461) (lf 14832738461)) (node (lf 9335178535360133824700) (lf 135251742343195) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 7674728314962298044424) (lf 1543626759)) (node (lf 15772016811) (lf 8456265792) (lf 8560226107782356140102) (lf 15772016811)) (node (lf 4899512329) (lf 9297933719155262193694) (lf 4899512329) (lf 4899512329)) (node (lf 16577847527) (lf 1008918473160097856) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961448981879765196810) (lf 3408241) (lf 7305586271203111387150) (lf 9961448981879765196810)) (node (lf 92487031301390908245950482) (lf 1135030264486920288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040681615) (lf 8855220876281263800364) (lf 16040681615) (lf 16040681615)) (node (lf 139104127393965) (lf 9298167937122211463254) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026205551422750854) (lf 810733699330375708) (lf 6789149499130388987926) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 1008905279020367888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839167561) (lf 7379517380278345973806) (lf 5839167561) (lf 5839167561)) (node (lf 68727329300533) (lf 1130504671606538262) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10773132750418740527108) (lf 95662008434734) (lf 8707800041680603316260) (lf 10773132750418740527108)) (node (lf 12819292319) (lf 6641611578635998052380) (lf 12819292319) (lf 12819292319)) (node (lf 6510321745) (lf 900818889976905780) (lf 6510321745) (lf 6510321745)) (node (lf 3326211) (lf 1130531062973005892) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3260743) (lf 9003074032256896827400) (lf 1122313)) (node (lf 97318390243469) (lf 1135017070347386952) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249747652) (lf 810734802801426462) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908967) (lf 1135039055815114816) (lf 1908967) (lf 1908967))) (node (node (lf 1225023080250851340) (lf 3375485) (lf 7231952417295469838350) (lf 1225023080250851340)) (node (lf 93091568025198314593337364) (lf 900805692213133328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843418129) (lf 8264961094718503436332) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194347) (lf 1130493675550572552) (lf 16175194347) (lf 16175194347))) (node (node (lf 1286299) (lf 1008913529384468508) (lf 9076680872263355498518) (lf 1286299)) (node (lf 417835) (lf 123151745286160) (lf 417835) (lf 417835)) (node (lf 614427) (lf 7896107279136445759534) (lf 614427) (lf 614427)) (node (lf 69826975031351) (lf 891802896575283236) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 56628540203047) (lf 900818892459933748) (lf 1062950678941237304) (lf 56628540203047)) (node (lf 1728707) (lf 810733703289798684) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 1008905281033994292) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 1130534362313244752) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 1130538761970434152) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 963869287243235380) (lf 936856486444400708) (lf 11745419399)) (node (lf 97926090784102505085681668) (lf 8855256896282189807644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 918834384642506806) (lf 1892515) (lf 1892515))) (node (node (lf 13490004103) (lf 3457357) (lf 9076437672385918910476) (lf 13490004103)) (node (lf 6936768500368374268044) (lf 112161125466188) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 8855256897381701435422) (lf 1663051) (lf 1663051)) (node (lf 1974505) (lf 8265060189303468556360) (lf 1974505) (lf 1974505))) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 9076734911060837531662) (lf 82814444134824463330082835)) (node (lf 134702322573477) (lf 1080949679992307728) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078755400) (lf 918828887084367916) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040943791) (lf 1130511267736879112) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478020865789331144716) (lf 774708756708950046) (lf 8707800033984021921814) (lf 10478020865789331144716)) (node (lf 1548443) (lf 109956800512016) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 918829987132964910) (lf 2056413) (lf 2056413)) (node (lf 16577781943) (lf 1130531060825522212) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1089541) (lf 3260709) (lf 6789068426640514777096) (lf 1089541)) (node (lf 15637880999) (lf 1008913531129298998) (lf 1108016362028974190) (lf 15637880999)) (node (lf 98531217821732469624815622) (lf 900805695837372444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 8265060179407863906358) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957921293) (lf 3318163) (lf 7231862344203410636812) (lf 24740957921293)) (node (lf 97318524510351) (lf 117660831105108) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827885064449117683724) (lf 9298059819944828796958) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722712109) (lf 1135017065716875336) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 99516339626131) (lf 100066497314832) (lf 882802293920530452) (lf 99516339626131)) (node (lf 1499191) (lf 810742494416699408) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 9298077842039919706156) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074417) (lf 828739301008433164) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777399822) (lf 1080953531370700830) (lf 891809494249029668) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 8456405008) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 9298167915131978907694) (lf 6510321693) (lf 6510321693)) (node (lf 1007723) (lf 101166881374235) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074117765) (lf 3326259) (lf 7674593206973476683784) (lf 11074117765)) (node (lf 1044936280432230536) (lf 117658683621440) (lf 9076861034940148318264) (lf 1044936280432230536)) (node (lf 40136939708425) (lf 9298239962830412316700) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1080963974583681078) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828892453707914) (lf 3309929) (lf 9076689873965052117004) (lf 918828892453707914)) (node (lf 8781505959783715651726) (lf 1008923977362178134) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 1008893186406088734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 1008923970718318676) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171532435) (lf 131952334995472) (lf 6125057705276382412822) (lf 118208171532435)) (node (lf 135802102669463) (lf 963865983540641808) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 1135001672554086444) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 1130511268542185492) (lf 16577896691) (lf 16577896691))) (node (node (lf 303139) (lf 1008900880973979692) (lf 7674728330355460833316) (lf 303139)) (node (lf 4362592311) (lf 6641602571436743295004) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 963869282075672628) (lf 6510338079) (lf 6510338079)) (node (lf 115457101795695841518534718) (lf 1044936275599491099) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4765048839) (lf 3506497) (lf 8560181037701221892104) (lf 4765048839)) (node (lf 59926403964965) (lf 109964249694280) (lf 8707908152260916215888) (lf 59926403964965)) (node (lf 7047028745) (lf 7895990176750040891422) (lf 7047028745) (lf 7047028745)) (node (lf 15503777959) (lf 123151745450048) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222795) (lf 3228021) (lf 7231862345302922264590) (lf 11745222795)) (node (lf 16308953267) (lf 131952335110256) (lf 16308953267) (lf 16308953267)) (node (lf 999913480043151502) (lf 7379508371979579588652) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9298226494919463764140) (lf 1080987064327864416) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 188425) (lf 900805692213452828) (lf 891809493309505558) (lf 188425)) (node (lf 4362543157) (lf 918834384642424848) (lf 4362543157) (lf 4362543157)) (node (lf 6510256201) (lf 819750798149206062) (lf 6510256201) (lf 6510256201)) (node (lf 13724936101521842143284) (lf 1130533258909286422) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12148121765) (lf 963865983540813870) (lf 9003074047650059616292) (lf 12148121765)) (node (lf 1441187619047702584) (lf 783712102706954268) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843421) (lf 9298077846437966217268) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 1130538759554515012) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 1130538762373087342) (lf 1335429)) (node (lf 100617059360903) (lf 1080962877555081268) (lf 936857585956028486) (lf 100617059360903)) (node (lf 112713432342661) (lf 918820090991345692) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1080963973643763766) (lf 1990851) (lf 1990851))) (node (node (lf 1006739467) (lf 3211601) (lf 8707529812508821061644) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 963882481382768716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 918821190502973470) (lf 13758980235) (lf 13758980235)) (node (lf 7449960491) (lf 1008916274136907848) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013723795) (lf 3408255) (lf 6789077440436839301140) (lf 12013723795)) (node (lf 134702591025317) (lf 783713199668314128) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 1080958476085624876) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946281) (lf 1130517864806744072) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85837127663780156267462668) (lf 86865713848350) (lf 9076843001849941131286) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 1135017065582231568) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 9298077843139431333934) (lf 2056415) (lf 2056415)) (node (lf 16577896633) (lf 1130538757407031332) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 9076464691784659927048) (lf 4630585349)) (node (lf 15637815461) (lf 1135007169977540662) (lf 9076680890955053170744) (lf 15637815461)) (node (lf 13490512007) (lf 9298077833243826683932) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 1008906378532257846) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 8781388846397831544844) (lf 81000833945388945089052676)) (node (lf 105015240155279) (lf 123158389325908) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082829) (lf 8855355976573503766558) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 1135019264605585484) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 98966516703378) (lf 109955995164688) (lf 1062946279015677972) (lf 98966516703378)) (node (lf 30239992635415) (lf 918828887084204048) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852433477) (lf 1080958476085788716) (lf 7852433477) (lf 7852433477)) (node (lf 16175177961) (lf 1130517865075179532) (lf 16175177961) (lf 16175177961))) (node (node (lf 12819095695) (lf 89620801896478) (lf 1071953479344177188) (lf 12819095695)) (node (lf 8389107765) (lf 117656200593424) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 1135002772065714222) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 138001998282822) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 936845488643768328) (lf 13221798021)) (node (lf 3020251147) (lf 123151745310784) (lf 8560226106682844512324) (lf 3020251147)) (node (lf 7047028807) (lf 6715389548831227346974) (lf 7047028807) (lf 7047028807)) (node (lf 7986798663) (lf 963880277192015936) (lf 7986798663) (lf 7986798663))) (node (node (lf 25839664226315) (lf 3195245) (lf 9076842996352382992396) (lf 25839664226315)) (node (lf 132503030849709) (lf 117658683949142) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027415751) (lf 6641611587432091074604) (lf 14027415751) (lf 14027415751)) (node (lf 132507057823917) (lf 1080987063388209236) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782210711) (lf 10939777040) (lf 7305649325995941199894) (lf 118209782210711)) (node (lf 135802505322647) (lf 95665967710224) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108007568553951430) (lf 810743596075876398) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880243) (lf 1130533258775068692) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351843) (lf 1135001672419401772) (lf 9002893903664964468772) (lf 1351843)) (node (lf 4228309039) (lf 7527046286976412385308) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 98964502741044) (lf 15101321431) (lf 15101321431)) (node (lf 1974497) (lf 1130534360702631992) (lf 1974497) (lf 1974497)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 8560226073697495678984) (lf 13355786375)) (node (lf 11068532857727317475340) (lf 1008916274136809539) (lf 9076861061328427384936) (lf 11068532857727317475340)) (node (lf 128107132035271) (lf 6715425577628246376478) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621357445551800420) (lf 1008923970718318656) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11745353871) (lf 3228023) (lf 8781388847497343172622) (lf 11745353871)) (node (lf 31339638579237) (lf 138546921832515) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978770662473870) (lf 8264952087519248678956) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856929839) (lf 138004682096667) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 466965) (lf 89620667334684) (lf 1071953478404653078) (lf 466965)) (node (lf 1515701) (lf 1080963973643681808) (lf 1515701) (lf 1515701)) (node (lf 1549291054145634376) (lf 963865983540789294) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16980549813) (lf 1130494776941264932) (lf 16980549813) (lf 16980549813))) (node (node (lf 15369412773) (lf 1080959579020197934) (lf 7674674288259443916838) (lf 15369412773)) (node (lf 565315) (lf 6715425576528734748700) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1135006070466052148) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 1130533262130511942) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 8559919828922833928200) (lf 1335431)) (node (lf 11879637157) (lf 98964502765620) (lf 1062963873080770640) (lf 11879637157)) (node (lf 918844288368394372) (lf 1134992876326354972) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 900819986669961270) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3391829) (lf 7231799293808627335180) (lf 11476787339)) (node (lf 61026049810447) (lf 1008918479804039244) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679437) (lf 1080950779504230430) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 8265105225299742343240) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3539327) (lf 792723704303091732) (lf 1220629)) (node (lf 134702859460757) (lf 900806791724777488) (lf 134702859460757) (lf 134702859460757)) (node (lf 16175079633) (lf 900814489111822380) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662171728) (lf 1130533257969762312) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12684861581) (lf 900827138461597726) (lf 7231871364596804927524) (lf 12684861581)) (node (lf 2056371) (lf 1008918473160097808) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1080959575597416494) (lf 1728667) (lf 1728667)) (node (lf 2007273) (lf 1130512369261789222) (lf 2007273) (lf 2007273)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 7305586267904576503816) (lf 2483200005)) (node (lf 12416589961) (lf 109955995164736) (lf 8707800052675719594040) (lf 12416589961)) (node (lf 14430036103) (lf 1080949679992766492) (lf 14430036103) (lf 14430036103)) (node (lf 16443547845) (lf 8265105215404137693238) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835723) (lf 3195235) (lf 891809492638416908) (lf 112711552835723)) (node (lf 131403384971431) (lf 138549404860500) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 1008893184392724510) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792429613) (lf 9298122895628379537484) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1237015) (lf 10939432976) (lf 7674728321559367811092) (lf 1237015)) (node (lf 65424633159703) (lf 1080958476085461008) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 8855401020266358947884) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175145169) (lf 138000521609230) (lf 16175145169) (lf 16175145169))) (node (node (lf 8191210140077751713934) (lf 819749701120606252) (lf 7305739405685070168100) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 1135039055815114768) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 7896026217641687826484) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 130853695766555) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 7674674271766769500168) (lf 1543577607)) (node (lf 11611234443) (lf 138549404860480) (lf 9003056050843736145988) (lf 11611234443)) (node (lf 57729796874309) (lf 774706002963824670) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 109959619084352) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750407) (lf 3244399) (lf 8707529813608332689422) (lf 25840603750407)) (node (lf 1466419) (lf 1080987068958376032) (lf 1466419) (lf 1466419)) (node (lf 16040730767) (lf 7527055302971760164908) (lf 16040730767) (lf 16040730767)) (node (lf 139104127590605) (lf 131949851967572) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870386419851410) (lf 774708756574732316) (lf 8781388851895389683734) (lf 963870386419851410)) (node (lf 9076653869361651925142) (lf 918833285130780688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553853078) (lf 9297969756748374245422) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329415253) (lf 1130493676490096662) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1351717) (lf 810743601377476654) (lf 9002902910864219226148) (lf 1351717)) (node (lf 8523341871) (lf 8855211860285916020764) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 8265042163909842763828) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 1130512371275055172) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 8707908112678497615880) (lf 11208417415)) (node (lf 97318390292645) (lf 1080973874818842696) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 8264952079822667284510) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621357445551784008) (lf 1080987063388209216) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 44531361898505) (lf 3449251) (lf 891809492772634638) (lf 44531361898505)) (node (lf 64325255864341) (lf 810733698323546128) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535388905489) (lf 7379517379178834346028) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438291503) (lf 1130481580922486792) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 253979) (lf 963856087936163868) (lf 9076626829067826954262) (lf 253979)) (node (lf 499739) (lf 112155286831120) (lf 499739) (lf 499739)) (node (lf 778323) (lf 95665967857710) (lf 778323) (lf 778323)) (node (lf 69826975260759) (lf 828752501791981604) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8412526040113556504708) (lf 819754099167117364) (lf 891813893100847160) (lf 8412526040113556504708)) (node (lf 1614019) (lf 7896017197248293535772) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 963869284760207412) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 1044949473161969744) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597579) (lf 3522847) (lf 7674485120582419595272) (lf 1597579)) (node (lf 12416589991) (lf 100066497560630) (lf 1071984266475061352) (lf 12416589991)) (node (lf 1630279) (lf 7896107269240841109532) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 9298059833138968330294) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740152582155) (lf 3359067) (lf 9076473701182937939980) (lf 24740152582155)) (node (lf 11142328842320922066958) (lf 112158642372675) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 900806792530427934) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 9298167929425630068808) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704491029) (lf 86865915133968) (lf 7674584206371291693076) (lf 5704491029)) (node (lf 9002857885867424759956) (lf 1080950779503951888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353737) (lf 900814491930394668) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194349) (lf 1130538755527983112) (lf 16175194349) (lf 16175194349))) (node (node (lf 8117414155484147122316) (lf 86867056287774) (lf 8707610890496253411364) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 117653516222480) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 8855401021365870575662) (lf 1810525) (lf 1810525)) (node (lf 135256306679992) (lf 1130533259983028262) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 10000343173) (lf 3522861) (lf 792723703497785352) (lf 10000343173)) (node (lf 828759099600830600) (lf 10939433024) (lf 8707908139066776682552) (lf 828759099600830600)) (node (lf 1646665) (lf 8855401011470265925660) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 8855446061760190873654) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 3342691) (lf 7231952416195958210572) (lf 112711552966797)) (node (lf 131403384938639) (lf 8456405059) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 8855401012569777553438) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091627) (lf 1008918475173527628) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5838725143) (lf 117653516083216) (lf 8707800032884510294036) (lf 5838725143)) (node (lf 93696104703966975552176150) (lf 95661806960656) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7986667543) (lf 9298167914032467279916) (lf 7986667543) (lf 7986667543)) (node (lf 1990771) (lf 1130493676355878932) (lf 1990771) (lf 1990771))) (node (node (lf 15033680028) (lf 918828892922937388) (lf 8781478931584518651940) (lf 15033680028)) (node (lf 16980091053) (lf 711654507326717980) (lf 16980091053) (lf 16980091053)) (node (lf 16980353181) (lf 819754096684089396) (lf 16980353181) (lf 16980353181)) (node (lf 69826975227967) (lf 138005219508342) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 8560172030501967134728) (lf 2617368583)) (node (lf 15771984011) (lf 918844286085726280) (lf 8707800060372300988486) (lf 15771984011)) (node (lf 57729259970569) (lf 783713200876404766) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1080976068271767616) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961448981879765196806) (lf 3457393) (lf 9076473702282449567758) (lf 9961448981879765196806)) (node (lf 12282405043) (lf 123153758814243) (lf 12282405043) (lf 12282405043)) (node (lf 16040845511) (lf 9297942734051098345516) (lf 16040845511) (lf 16040845511)) (node (lf 9298240007368016167116) (lf 1008923972731666518) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1543675913) (lf 819744752848519196) (lf 7305658333195195957270) (lf 1543675913)) (node (lf 1515577) (lf 1080962874132037648) (lf 1515577) (lf 1515577)) (node (lf 712789) (lf 819750795330633774) (lf 712789) (lf 712789)) (node (lf 68727329169461) (lf 1130511268676403222) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10773348927599370608674) (lf 900815587817930787) (lf 9002947946860493013028) (lf 10773348927599370608674)) (node (lf 12819226783) (lf 6715398554930970476572) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 918833285667848244) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 1130533261996294212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1140924423) (lf 3293511) (lf 9076861008551869251592) (lf 1140924423)) (node (lf 130304007577765) (lf 109962102554696) (lf 130304007577765) (lf 130304007577765)) (node (lf 936859236700815496) (lf 819741997895434270) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175145189) (lf 131949851967552) (lf 16175145189) (lf 16175145189))) (node (node (lf 1225023080250851336) (lf 3391869) (lf 7674674275065304383502) (lf 1225023080250851336)) (node (lf 93091568025198314593222676) (lf 918820090991050768) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192777) (lf 8855256905078282829868) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 1130494775062216712) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1302683) (lf 1080949679992627228) (lf 7674737329858134196246) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 131948912050192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 8265042160611307880494) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798700558169410289718) (lf 1130512369127571492) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10847144912193109418018) (lf 900818886352986164) (lf 1071957878195994680) (lf 10847144912193109418018)) (node (lf 1613893) (lf 819740898383806492) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 9298239976024551850036) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 1130537660848177232) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p39367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a40ab53f78baa16729ebd3d710694fd63258424a7e7064402280c290df23ec43793b8a76f4edc41a53f1896216729f7c05b27a54f8e9f191daa7db23ec45b85f491d723e447553e382e24f8a9f5c1c900b24d9e3289366a7d31a4c37153e78a724f961938158a7c71e748dc53e18f2247829efc25d073d4f7601793b8a7b707243298202a7b321fc9e48200a7af21744409362a7ab064402280c8a7a70fc4327853b084d09e61408279073d4f460b6911ea79f050421353cd832207129e5c009002a0c4409853c9914e20ca9e3d37f10d94f16304870aa7870a0c26080c4a783185c33953bfa77619ca9dec42527774d0c46053b987de188c297840aa76f2174440842488470fc4211455787f211b49a845558aaa162c2ab53b58e8e18dc30953b38a62102a951c3f725454db6022819126d94ec619b8324a75f00b401490aa8a83193c2a08426a75b06b49c453ab914e1faa1adc66300de10f21acc35907160d6a9d4c03d26f14ce60e39338864b072419253a783920cac10193570ce94e9641887f791e21fda9d1c00d0012054a9d0c00902a90c96323806304050c86192838306414e7e2ea842b0a9d056e1d483a3074a33ca0abc15b002a055a374c48b09cd1b9637485f90dc94e763d185af01564cc435c82712737241441dc8e110754e6627684e5013203c241fc86b107d4e5e3228672a72b093415053938c7607da9c8c351068e09029c7c6930e154e3604880c0842b0f741ef8214a7170f6c1a95389821205529c3c5f70bf21c2a9c2c63309821ba291cd23524721c3c91b491385421e94489538390ba23229c0c63325ad4dfe47c8877084907860e3803304d207829bec10902614dee04880f0a6f302440625219a42e48643879214a6ef07449bac66504294dce1fb85b50839216e48b837f10d6216a47bc33d1222214647b8850a6e30fdc31d841ca6df0a24148825701854db604880c2a6d70c0c095536983a6095c012535380b64d4a9b3c32b04054d9600b8612a6c7194c212c3f108494d8641388e991b223a29afc04d02594d760e886610c254d6e95087e6a6b317442735357a5422302449c8a711254d569a1888ca6a70fc4212808510ee23e43f34f5188ca112c78549039fa20bcc7a84899920623dc44c52978f464a5a9a8c04308354d3e30987ab0e9a16720f2c1c7006618740f2534d86fe217c4868854a6970f241f25349874e0f9a9a3c3a90f6510261f78408a68b0fc4210534391f221da9a0c1c703c11ece3d187b2a67f01ac04547b18f461ec299dc7ab26754cf61f7861b08ae102299dc7490b394ce6179861d006e078a99bc61b08b619ca99ac255012e03c2064c1090259031e063800b01914cce0bb83d1027a069298ec3c926394cc61d986b90f6d4cbe1d485a50b8615ce2ef83e9095722bc4588866894f129c2b984aa826b16bc3579296825f04bc00681348fb3013420b47d7800e1f643eb44af812a12bc062532d8bbe1f14995d28b1151201e47b8806a65318b420a53278c3a0782992c097056a03c2991c77f0bde19ca990c2e7073d4c7e16f8354a63306a498c80f0a63b0ea41f4531b809a04c298cc01b02a94c5e47c88c090e705f4439531582120562989c5e903854c461fb81cf009e0092987c633097a1072986d3090ce5234e47c88d289a3133c268930b8a8a1672984c82311854c1e31d804f08314c160d48153003603c2411c8fb10454c0e085839ea6030424025882b863204c23efc7df1055026e0c1809a913b236444e48738b3a0e240cf481590e62052913c6410c86489a97fc5b50916143c26252fb89aa4bea97ec6eb058d4bee26982c6a5f3074410a52f78212054a97ac255059a0b1a976c48b25d94bce07782c6a5e303bc12a82c6a5df4b7c2ef52ed8a1a13aa975c1d10cce0852974c1b9195d4b9e350826c8fe323c43f848d191e22342972c5b509894b8e47d886ea5c3202c4554839920220e296fc8ff115521ce48688fc905321cc4538828a5bb16ec265484b8d161212406c84b11ee203296dc0050002186c20492d98ce64a1643788fb118523362fa928511994b5e34986e09217242c38b52d5909623dc48152d384aa0b0a968c811120d242e485890d11b5237e1ec8c808fc31f8446f52b387624aca967d28b11f94b361ae92cb87260b2a964c1d303aa0e7a963c25505194b163d483bf0dba1ef2952c7a325494b0e3f087ff01f94b06430880b9202202a95fd2a907c9200643380fd0fc71f8c40052bd83ce0edc14352bb85fa4ae643088499202212295bc3fb07fa167295ac0bd03e20a3a94ad2950e354ace2d986b10f6d4ac616f92aca55f0ea41d38c24a55b09541db839ea55705d42d9818aa55323fc43052a787920f1c6ae52a58b661ed2951c63708354a8647c882c916b245c434c3e50fcb1f9443447d58faa22d42fa491392261f1294fc2a11227244c422c8e110894a7615088db10832434420529b8212009294cc1ed04894a5e38b87b7252b237447fc90111fd4a4e0bb83cb07d2069c948c85f251f243440a528d922a2076458881ca51724344855289876e0a22943c5f511824a1647c88b4a5070fa4940c90b121a217a93fc3c924fb0e9c0ba83e9014e219c0c688118fc620421f6c80b12021ff21f5c3ed06e20faa93dc1770b8e0f2c0d25279891a130a93bc365078e0faa93ac49109c9) (ReplayFast.packedGroup 6 0x22ba444c8b111352176458888885bb217416e47dd90ba1f723fcc85d0ff11fb642e87ec8fb7229c3ed487f914e21fa443c8e1110d1ffe47087fe900b240440247d392021f4a083c901020d221648088848d2324343484857921a215a426c90d1099228e46c88f2912323c444847ef91f61fba003c8f9000d1a4646586908beb22fc2fa48a1917a17d244fc8bb0be9216645c85f48aff22942bf4857913e15fa423c8a30afd2016450857e86ff21641bf47d390ae0dfa16ec84705b9041e4028106800f1f4c00347db8fb6001a3eec7dd000d4ca630486e0a64b01849fa530f80ce4f6a1adc3f906b54c1e22893ee842b074410a4621839e4e4a0f0c62103c14bae03393628fb30fdc3ec52c587ee4c3a952c3f7265147460399324822b060408a47538f561d4a130c1d304c1067e0be819e83ef073c0fb441787ee105a20ec3f708391a7e3d6869e887b0fe421e42eb83aa0baa296c3fd0a5906de0bf81b68f7b1ea43de51c7876a4a9220cc3f7083110561fb841491ab198c46a519b80f64baa8a8c3f7260d447e2dd92c4a1d7018403390e0905b12e420c430987260e341aa420384064744184806728a9108632283f1277e108220dc3f726a1080e20d943b040513b60ca80c8840713b420d945708da471c21f919b0c8e45449e99337223e230408488f9105a13b432381c908364544035842b2766055410181a900be43aaa2bd15109da466c323841b00d6022c021803f238e447c9fec45b27a51d1e3a3878aa7cf191c0e493af04054ece20d846d238e10fc21584ed0c8e0c9c20d915100d6056408493d3223d0a461768185025d0a2e1458385052147862c284eaa3531c1439e51518836454411b91a8a3731c3c3365151a2a205a48dc51df80724eca8eec1910256006c0604f838c864ebc9d84f818d261b7a1a7c1a103850c2620d91a90612447c0b7823723710c5e021847c8613106c9fe915100d646a427691d1089e51543228f831f0200fc08494570c2a186430b91df23ba04c41888309062e46e4a0393e723c223e446086750e1a0d3c1cf827b0d2e1dbc370434f869e51660d58152a8af4ff48a88109083601ac27691d1089e515498bc64527ce4c5c9cb53fd89da4744227945502d221dc2a091b90c3247843c791dea79f18cc9fe4877839219141f89397118223e44168877279e080a958c3db256151568cd943b0835514e1768130906b217441a545187be070a9f3c1c907e220b443b820327ce109aa26c03f267d510624784c8a87708848d4542989161322a13c043283301a404553f1a6ae19c29f0c69324e94ede32293b6a7a700e499b928527654f469b393afa6ae19ca991d3bb0ce142ae2c98558a083176444bc48b09c9106e82084ed08ce106a3f5c901112d106e82093d32336016427693d32336191c9e883f9083614e4820944d223e509c8a885450a9a152c03c91e126460c9c97b93af238e1fac85553af89da4cdc3f5c8c7114e1fac9d753d3a832087c8d453b387de186c9d953d1883614e482084ed0cd6474424183f10c8a016c213887f114e231c0b6911f272e4cdc30a91c726d70fdc9f050ab809a13b47c18f810ce64f0430a91dd083a4c3c9f8441ba35241042769419285242ac8f0864326d6042420d8079043e4c548cd832703920164101883510ba2324a1d441ba6d613b485591e10c8650a4a0c90410cd64744241805b27a614ec43f8a6b114e0db44639315266e19cc00491c70c2a106a9b5d3d1208142aea149419235241047c18f81068e513488f8109262a055c009800900a601e403881ab23a243aca2090ab03224daca27c279018151360b69040a8974b041f1543587e250d2a24c4910dbd511e99d859d022214b29c2c283270923d632188f488170fbc20554458392080aa07c1c90c8e503a9ecc1c927ea0a649ec53af835243ac9ea90aba1564ebca21c0f301094dd603b81d106a24dd2a20c7ed10ba2204276943f8c8a1092991c6470392080c41a885d11eb232447a93228bdb17b4338543d832204aaa1dd3370ce6471c30c91df06224c6aa1cc0e7004950de26086dea86b14f421354338c324e5a9fdc64527794e0e3f693830ce1476e9c187ec89db476c3ce84ec8a9315249fd543189c2167246ac3f900f2153421e48b78d1a1bec2fa88d511f622da276d1b909da5064037816f286200fc88f53e1809a106a996c5c52659233e47d88ce89db47449f091db08a2410411d91a889d313a42c684ec8fe723e43f948d791e2235aa18d3e1285f10fc045542d83520552a15c04301152156486885506fd50a68a8942782ce4102a10c6830c254f868ed93e10f3a5082a12c3b70645508e05f812ca84350648dc806b02d24542a0cd1b902e241029f1c32927b54f868ed93e320824f8411e84732372506404553d780ce04249eb8158a83f00fc045541d8f120d629f0d3e32082476c3ce93e0a83717bc3bf53e1a3a208a48cd91b927c2501e0339406a83300fc0b7911ea82f1e242aa541587ee106aa09c5930b1a153aa08c03d0115503e1948202a81b06a4a05c4e72813164c2a753fd87ee01249fe430b86160c0c1cf5407a7a64f249b3540583524bdaa01c48b09d54d9e0e49366a8031a3435e53ff832206ea2a0c3f1066e15049ed93c9a79221fa9ebc32727ae4f6a9fec4c1083112fe25f84b30b394fee2a1859ca7f3)) (q (ReplayFast.packedGroup 6 0x428485392eb0c364d0c4609396800f023c02f945d01b2471401a800690e310fc3fb8087011205bc43890a921424f5c844487181ea023c4389199222a01843228425271221ec0d093ee90e3017c06c8f7d1efe4d4408493ad02b20c9c9f386150c32185c8eb91d509da107425888f8906346dc8ca80d921491fde8e9919d215a036602f808f01ea4bac9d2887b064e1fdc0ab81a101b11fd611b80db010e10fc101846d11924464084938902b2068419390af0fea03d48e493b28feb21c48ce90ad00be023c01a80d90fea1fdc9718831081217aca22487190e24f248504871811e00d487788710fe222440578185038a176c2845119a63246548dd91190c8e4ff298cc16f222a42248908647263123268da816f223604249c4815903420c9c46453c980be2e22857d0af0936472602f90ad1713186c9f348c9a392465c853805f0c8e511407a808f27e9001e877886d2542001ca22810327c9036e06d88c917120894110939d82d2468a8eec6190ce543be01a939c971308848a448c99192477406d8b8921dd4476311840aa1df08f48779149223a45560b49194a23b518c8d150efa88e469a5c4c23b119323245c490e2a16351149e484269713232487680db23ba080c86c90e1171243a411b946321c92e26031806f06b64ed487990ef0e2623cc11b90e4919323248ee80db1712452412091ab234e464c9758541268646cc4608d7d8f1e22ec8d84b899192477406d8b89046e477406d820328de455401e808b002651bc02e84e91afa4f6c2ec81b70dd2139c1ef80c3018a1a640c882d30e1642c431f865d084a220441a911d116215048e153db994205040dd819121624e9488ed46d232942c688e91b69afb068409f80d5216235f28aac0f5276642a4a3190a4a1630b340e192b301892e2611b8203229e454c8a3914b25d619149d2934311822e2407a9091272e4f0430d9155279e45325c4c36516e92326037843d0c7e4ed48ee80db040617b4a388b888ff31fe44644b8980de4ed421e863f0bda01741ad83592822022c0218b8901ea4ecc85690a721624f6c8524b89971205045b25471846e01bc045803d088251be5c48141027e2d9458b91578bb20f740db45eda2a6451c8ab805f05321c4c10088312542235c46085ed0df544760b0911ca8db058488a546b808618b420c54698e0a13a2a2ec6470ca6474a982c2df06394776101930523ba08eca2e5305a60a519e021946580de022a8adc53b22b5518e19493a4a8c346d488c93fd2375517e1708114a8bb11248d3545b891613129e3c64500c200d49e3939ca3b314f429f91d8a8af454c8a5914d22b6451c30d805f11c14f6e30d88e0a60b4c14037890127b519de33b85eb0ce951563199428a88f01bc480543b891e026a9f1cf7d1efe1672966c3db25994e9e194832b22b5036e06d822904764cfc035800d02b20c9c0aa93a7120200f40218203234e4e9487093b3215e2e142ec86e8a74f01ac06d8901267e010c9828202888303d485140dba67e00f40218027001a01ac1018159064e036c22090ed21d24204873939d10da4a8498790e116ab0884871444181b6080c035933f008600f40068155034205641938441007e2d549d293b30bb21ba49d353b381ea428c11090a0a74f01ac1938441274a01845c290af044246ac322842510f61fdc06c808f214542be850849b232d2d5601391d32152471488e80f5011e126c9ce88710fe202bc08f8b8681b7080c035933f008600f4006815503420564193844107ba009c21e88d5121a4ed42ec863f09d6122c06d90ed210243bc8738713273a4a149e840db80d60c9c22080db01ea42b485090af214e017ca22871326ae4f4206dc06b064e11045c28b55274e08dc06d53a7a36a126c8524b5586be0d5416f8b5506ce2dd2220d3b327c603d404793a70882474c22b91c4a74f10f4486863f274e017ca2293f590624fbe3fb80d8a7c742b422b90a6a7b7118422a91c88063464c01893a5222e43ae1939314806343ac1f890e32326428c0e492eb274a023c0188881064e1f740818158a7b34a3c0d240dba1c6464c8d790a300be036a9e9c109275a009424984eaa7a3186c33853b58cbe10f29d9d0ed08ae439a9d3d19d08ae465a9d2d2eb27924c3a9cec49b26791106225844123914e4e3198418a6e305bc890536382de445a9a8c16f22394cc62c5859309cd4c9e3169414a633126c01a861b25b24cf206dc08f0532036c9d28200a60b115422491c491f7160447d52b38ba21ba28efc8d70df54776230844923a52436333843c9203196421e48fb8b0a139a47cd2b7288d23ce32393a6826b1e8c09a48f1808a4772470c64727a1192e32593d891b30ecc9ce48cb809e4dc245fc071260922f60389318905b0fdc41648bb889e50ca45cc3f72769150603385409163019c9f148af838e4c9a453c7a32661062e0ba818a834705dc0d141a782ee069a3dcc7a30f71077e0e381de83bb071c0ee41e3838e078a0c6c1750319063e0ba818e830f05d40c3418982ea0622202c3ef0809101e1f78406834b05dc0d2442787e2109a100c1c9040107fe0e481fe8f831e943e047c78f4a1f1a3e1c7a50f8522963d192b28f6b1e8c3da442987e210a23dbc7a30f6d1f163d287c490d7116c8ef481f90d6207a409c86b1025200e4358802908f22c4423489b9162) (q (ReplayFast.packedGroup 6 0x4484936911b044208b48f991e90c8e455492d8457228d4556034942f0c3a191c034867111822324932846d01154486034803d2242022a8a7c4d524c9451e01d861d0ce2230c971882308124d0424b82632751448626b92710c8210fc238926522422324891c22123e544864609118a23748943899271044247cc271926508964bac43f88c70c8e446611691e90c3a19ca88ac041007e00f48f4914521a243bc43a87df244a4ce411b9246a217022492d9109244a017c30d8647046e491c5c493fd0ce60ca48a288c32322208c084822d23d243ce01d945303c5434e1a290d3233513363238200898f131c2c284cca1e30afc876c66125f143ae29e915aa1cf00940a280f0a1a7081407781569f0b0f741ab4b558f1614ac3a7811481b70bb4097400780ca50d2001c00316aa001a001c0070452001c112800281b31a5c8564003a1d6000c0308203083e036c21f847d0086036422091ab0c8a10949a188c110e246b4319886d8982107206cd0eb2356000c20f80db08fa21b400386610406000c03080db087e19142129343118221f445183f721d607444389397117617bc30a80d9234646b48d8853b0d261dfc30983630ed62d6a436c41f09d11fce38991ae89db06441904003800e08948758003234d066e12e861281bf162c2c984ea8007036c044800700da11b487590a507f207441018003088246ac8d280df033646cc32193fd27aa445a06fd3d3235e445c32093fc8007199c1fc82030006136426f819b01be3e1c7c291bb26e21e7c27688f881bf037c8d291b30c864cdc46192e321de192e9ea90a28337199c26f84d906a24dd40ac82bd056e060408781110f161eac1cf859d0336179c0e240dfa1a643b432191b281bb4a1433b400383a24f4c873820321e24be40ac815705260f7c163801b034206b412a84eb091603148d2864b10da1fcc06f800301b943c61a890d321da190432191eaa1db4ff488b50d3a1a646d2875c221000d43a629f877ea1cf4dc48dd50e5868a055a2c8c5910b36139a870c6010dbd43662ec81b6a1a705bc88d50af8d3642b60498260a15347648a750a7a50a19b2852d39d229142862ed81c2a113126499e50818916130a7c1c569173d3df61f48f77a5021f12435c18503891fd6031940e8c9721ac87790888063186c7c1400781b610fc043800708e608ec11e9193234e468ca3193a522920c9c0ac810926c5001e00391ab01b6001c1208031087e1fd48c991a70a82192a3fac43f08da464c8d2861b1f06192e3c991b28063036c003803081b346cc3c691b080630904043843f01b200c487142819eaa19da018d1492326017c32391a725d6192c0189343235e230433b867327821c3430a86190c3646b48d891a50d261eeca1b40d9810e022421f846d01b2436487090e70c8e4ff48698109262a0da409840d9a3264694323805f0c364ff49f3832722924c5488b4007800e036411b816923750366003823701b610fc06c90e121ca018c323940f065220cc43f93e7087e186c873846d286a43a206cc00701b6080c06c82808bdb10943899322850308dc8aa40d9850205a411b91b50c363de47bb864700ba022421f867327ce3e0c46188c1064e470c97192a1268643bc10092eb214a0a648db91bf0fea198c26c84df01b10a0611b843f08da05a48db854125d6470c9a188c111761e348e0400781b6080c00390d921c243b411b90e5050243a421f85ed1eab2304464d34325d517b6a0390f311761e3487842818c8e11b487393fd266e434c46192e321de4f548404007846e036c1018007228e452c140843f229e4bac9a188c1274a4e9c8a988bb0f1a4562140d153228e191c02f82371eaa3d5c044843f08da515c8a6866317124ff499b83272216230c97185ed21de136426f909101b303643a382810b391d1e3a6852c8503067409640d980360434085859d033a0304140812f0e8e0c72003c0db01b2001c23e487b8c8a109430d93be9063186c339400781b2001c11b80db010e022421f88311f0e3e148e9919d23760184a0392eb0c9651749d291e51102478c193865d106a05640ab82010036044414988fb0bb21ba42ce80c50d320b4c3854831846e021c044843f040620c48db91950c8a4bac9d29343064e23040ac801b278621c48de4831887e20c48cc80610c8a10949a188c1117619dc9e091a10e1a21ec8cf4831a8ba20c2438c6170e2a19c2418c087087e20c4193887102b120c602f93e7288a20c430c8833254221fc46092eb0cee475c386887b8f764e12438c089087e006c0c0810f02224f0c41883270656055c43892eb268623049e088bb23d21e348f348719efe06ac0d68279018203140cc84b327c520c602f93e7288a185c41991d510fe4baa06cc007046e036c0438089087e11b406c9195237646d402f861b0fea04240ac832727cd1fd68dd864728c1036610180d902de4f5489040d981b205bc9ea911481b3191c02f816f01b22e243fa933681b30364875911a8fef16d426147f5864e23040ac81572542006c0c0810f021204441008f3f0532448c2ec84d90b3a06ac0cc944e81b34f9c06c8619239d036632393e7288a185430b92a12396230414186770e1a1c4c8e686930f761b82003c23701b6021c21f82030fea1fdc418887110f6001c8cc93c7232d001e0e480d9000e0fbc8e2487ba152) (ReplayFast.packedGroup 6 0x2bc33a84d726a61094936887901f2208c8689225115e078c04882b304c60bb407888f1237e4512418c0af09c619d2416c64700b21334a2282d9079e0dfe150884506fd1fbe27192648fcf14d488e42918212194c7aa907f00b202bc0d4942d25ee14e419390b0815f20b47aa907f22120154148925b005e442c04293ab118e1fbc057883124dd02be7aa907f22120154416829124b600bc8858085015e1fa497187e68fdf02bc4168f5520fe442402a829124b600bc88580850fd24b8c8ce91f30c8e49bc3f3cf5520fe00bc3cd93b924e5036e3239336815f491c06d882d1eaa41fc88480550522496c017910b010a1f9c9a187e90fde4d6c8ce91f3030a0644868808f015e126c936867509a64c8a06dc82d1eaa41fc88480550522496c017910b010a1fa4411935b233e012c8f4862701b6078a8cfcf5520fe4d6c0b280c92321442e8848f5520fe03dc93685e91eaa41fc88480f321a24f349ad482d852246da415c855106e09c2148c29121a244247aa907f221649bc416926d01ee478c415510b852243449ad919d23e63d5483f910908ce467c41580f7244a49b40c884b9018e098c13e91e9005a442c457482b90560a44868935b009a3d5483f910900aa02140b38171005a464492391eb23d1467e14890d126b6013430a861d0c3247a4939831903ee107405f812e905746748f98f5520fe442402a87e727564a8446391e524de191c233919f288a48949a8882b248d47963f39343052243449ad804d233a47cc316882d24da478c97591e524c9467e9d588c7233a47cc7aa907f0c8e119c3394291a70a49bc9ad804d264a4a8c93986191eaa41fc88480f3011e00a402a8675282a105c31d849723d20a443f4919f01090a467aa907f00521fbc41180af0522078a992d19d23e63d5483f938524de191c884843f264a1f9c9508055288a4eac463882b273a491a415d19d23e6191c9ad804d0652464433981090c3a18648f4882b24e54e768ce91f31eaa41fc884938524de191c99292252756231c9a88672a70b44247aa907f01e600a48ce91f3270a4994329845126a54e169ad862d009a47929c1c85f07d14d6e8a28f5502da41fa9a8c61d045647a2991d2eb24c943ce31390f28e971d2c17553138092105a8ced19d244949c631b841ca39b09841cf51b58d3609828cfc46508a649b42699264a33b3d5483f821f234119d633a9351221119d69899271239a49bc991867523d2467430e86410ce21c4c9368f5520fe015402d91b4a33b46748c89323233e43447aa907f118e4eac992910900e24d6c02c939d23e54d6e7aa907f233e434499188c727564c9488488c124e24734937867523d2187499e935b24d94c4e7aa907f24e24734937919f21a24c8c33a91e90c3a4cf4936919d262646429a8d1cd24de19d48f4861d2646467c86892710c823d5483f9319264b00a402a94428ceb4e143f39343264647349379271274a19d4389926d26a24e0c884932524c919d69c293ab118e4c8c93891cd24de190433a5351a70a1f9c9a191cd24de49c4389935124d94e969c293ab118e4c8c8e6926f24e23d5483f805b24ca19dc389938324d94e168ce91911eaa41fc9c2805300b201548f99109273b06a47aa907f02da05c48a29247068a4bda9c2d19d23224c8c7aa907f233e4344014808501f203cc9369109262706a49895383a706496c2349370a7074eac4639271239a49bc3209336a6e318ec0279414a6b74d0c9a8d32324e24734937864109aa1094932533d8052190407c871327060212991d1cd24de3d54233907ea6334eac4638672a33f3d5483f919d23224f548cf51bf9eaa41fc0af91bea62f0a6426651eb83220424186812a8bdb19042f6482d8c5a11d441651e7809a4a8a416c049105947962359414a3c73d54231907ea3b3136ca1851d79eaa41fc016823323d1473e17a91cea3ab189c20451cf8c4a078a8e6cf5520fe05c43ce9246a397123434f51c985be0d5a8dad1b524c9446621f9118a38b23243f351c39eaa41fc0b2816b232245148e0c1a927fd46fe0d49190a37b193402c80f7053202148ddd35b040146de92d8f5508ba41fa8dac4d5221146860b89246a33f05b48a2427784ee0e7a8cecf5502ce41fa8ccd0a70811465e01d844503c64c249cb515b85be0f6c1ab51558b02154a43ac03b0c4e455417988750fbe078a7aacf5524494556298840aa29f01a4a0851478a7a112421351238082022a890c0410515446631393411052102a7aacf552245442e323930c9eab3d548859145047608dc116926f248e47a43239339261244627aad12124da3d54884805f2216451411d926f089e191c9328237045a491c8f4933910424a84100829909a649c2890c43f047649bc225845724ca519c92d511586524f9a885c03f1eaa442488a919100d60424885926500c2022c21f823b044208b493791f323d2187498b511b8baa153a885c06b1eaa088404591f3047610fc236910b24dd445611b8169248d3d5611d926f1eaa496c88a8457088a451a88acf5524b608b48f4823b24de08dc923822123e6446c88a803f24da451499c88211192453a7aac23b24de448411091f3284e10fc23692651eaa44628a3d14f24d944863239122a23701a4045823b044249bc8f9911b0c8e434488c88c311824b8c46490ef24ca11c4936511b807a)))) (q (q (ReplayFast.packedGroup 6 0x1dd409b8552aaaf168c27c85dea94b16c4a525555a2a24f3c14355538bd21482aa8c9090fca4c72aa7c3d90f8547a61da85b3101623fc0c591e9238d55362d5811f076a062aaa5c205271543c62e490f0aa93122c28784eaaa8f0e941f15485882a16f4a4255458b5a51faaa1c5cd251e4a2c0d2832d0f8554662d89518aa830f7c07781b6a313059c8c4553f82ce45a2a9ec6630a8610f2a2ad455098954ee17091e2aa73161c0cf5537829e455aa9ad28b0f8a1f042bd833110a954ce0d3882901fd54c62e5813f0349237e1e988dea6574cac3e14f5587b63d52a97c3cd23ad54b625585deaa570e4c1c181e70511478e16182c70122478a8a2c3b7228954a61db836f03ce45168a291f2aa4f16cc0c655258916143c2645523831a548640989090f6d547e0399376aa2f545c275551d809a4c92a8dc51128515466054818caa2f4dec03a84e4aa2b0c6ca89c12726d15446023828503ed543e25884bd0b39543631894be8683191430d9397005e230c46092e32686102c2af94c2867f0d041bc833e899b0164266550b8c36429c9ee50f3904643caa84c04d083946e630b91b8aa0f18b42ab550580d64c52a81c2f903c517b603385ecaa0308ac18f54ff8bb61f429f8d3f104014ebe9d78200a9fb143437454fb84c622ba7f4c4b70dbd0576038815c9fab53ec7f484551fa953ee22184491fb153e603484e6a9ef00ec3139340871f01d41c7536580324d92a7ac4e3058153ce090811f15ed21b6319804910d94ef69de91dca9e34d5c45d54efa61222baa76c61b081153ae349871f0e1553a62fb93e8a5df4bbc3db54e7896e4542a72c36b02ad538e01f812ca9c306040c181d100f60092a6fc5cd034d537630b8670a9b716cc1da87b6a9b34a441f354d7a9aa09b299ec4650c3a4cf2a6ac83b10c9534e2f484e6a96f18cc0218477296d53461fc84e4a99f2e1457e80ad16590e3e1cc838f030605fc07884e3058553363b48752837f05f40bf81bea9970a1c37251a18b9a4682a64c45108ba3f52a48c04b2921531e0568b24a98b182437354c380b6109aa60c18102fa012c09654bf8d264d72a5ec5e9037952ee1fb83f9090152e63218672a96f12dc20c54b582fa05fc0dd4429906621fc21454b38e1e19baa58cbcf295f047c69054ad87f213baa55c18302fe03c29bfc43f26fd52a61e583e6a94f11b42358242a94b02b40c654a38d821b3430954a1968a159c5a0549f87fa0fe42a8549d8b4a49baa4dc5d70f12053c2a954698a2a10ac0779468a9330f1c19c83e7292f214443146998f5a1a642ce549583a607441605493828e05340125491863251d2a47c25b058d52361fb83fb09851afe36586bf0c25522e2d3947ea913122ca4284c2a5c3169ca3f92e10bbd521e0cf91e7098d521631b91e7282a163605d819e84eb164c2c6855284df09d41ba826ea9074a2c94783d9288e069c37580cb09dd42ae2ea90ab09dd52062889402a8ff0ec4053818ca8fb122c26553e98e424fa2991c7a3264551ee1d293f4a8f318c437094778c121dcaa3ac63903ed0b262ea843709dd0b16164838d058951ce3358248a8e308141ac546f8eea0d52991d3230f6d51b61f29463a5021f0aa30c841053551760eb826ca8af093446c54538a520452a27c6f3288f0f642e687c4a8870b6419c54378d663a2a9f7c493013547a608b91e8831f0ec40c7875f102624249f753c58c064f12a1ac5af0f6d50c60868746a5fb032c97e542f8f4a1e8c75354278de61f02a07c6390c6a1ef29fac24d04e14fbe35c85af0f714f9603e8244914f16bc45353db8ebe491a9ebc20700494f4e21c84e8a7931bac3e253c7841e4e2a9e1c7db11411b0e36786c30c254efe1e687c2a7671a4c31886dea75b0ebc3af87b4a36f242c38b8579236e23729d2c6f302694e760f382e106354e160f3831aa6b71bcc3e2535385be0c7a9a8d2a90f694c963199414a647211c48352d5a57e1ed294dc775026e0d62939c20b06a549be1f2926da5521eda932c5930991496e83f84a2a48f0ebc8c887b484f30f8413c522590a220628f9c1e7063947ae21a8612a3d31d5418f51e5822e0c828f1c0730049475e379890aa3871abc3d851bf89fa04d2485c90b0f8946de44284a8a3430f643e1919fa51a069a8cec11d0315464696a82fca2bf0c8c8a2c3930511447635084a2a2171ae46235109908e2452878c77d0f85434686884a4831f0eac2d480ad024a063a868c887101d41fe42e8906a08b241444384a8a06f18cc14382590dbd40c609b877506ad3d5610282c090531ffc40d405780ae20a40338065206120a602b904500c640da02bc05700b2016c8af47ef88e6511a33ac03b239e20a49dc429180e24a6a057d0d105223d5483f80af004e00b401791e924b618bca0a40af8cea02bc27192651eaa41fc26b926d089a1fba868c43f0fde0a447aa907f23ae4682858c65304011fbe91282910472491c057822323e619d47aa907f09ae138c93692650ca64d4c07c91c321a10a46057867505221fba418c10b05d50a467aa907f24de114c418829123d121de03990f082670ef40994291a44a02bc7aa907f0456085c92391f302ca05ac8c8914500e20a42418d26f0c3a20c493290b1015e01c48c8807323e63d5483f845300b621da858cf5520fe49bc418926508a6191402d861d005a) (q (ReplayFast.packedGroup 6 0x4dc2a3dd47b074a20e4b0953d38e120094a1c93d2ac5713f4759425d84ba56d2ad4d5a90aa158a6215847eabc35784a8c562783da0c6ab12c1d70639588e04e828eac430e34147561f874e5462b0ec42b09d1586e2de8ebf1da61ae405584f70802129aa9dc38b072654eab0cd5492c2f4a340d25031aa9240c40d256118bb21c14b0856158b06164c265561390c20fa2b08c0ef2901583e0ea95b290d30f3443452fda88e4bf4a6f560d894248a2b05c7ad04b20e7ab04c3b703e61dc418e560788022174253559d8b9a5672b02d5350539580eaeb94808fc71f8c07f486991fa2424aa18868aa570edc16981e72a5556be05f95aeac030b8c3b5831eabff07cc3b88320abfb1d548a352c3a586206aaebc0eb2bad54ae18d83212a561d5435087b2abf74a440d255f98d0e0b4c0f3824086770df414a833aabef0f540d355f591fe1edaa1cc0ed287157ae2d983b52bd6062aae3c0e92b8d57ce0f382448b1b04a42c655f1848201b412455ef83ae0c6aaf6c0d507aa50d2af5d2d1238d57a641d880eabcf0a3c39a8286a8c30f2498e824d28c2217aaf2c12702520092af1d2910345578696083e8abbf54c4aeed29107d1576e94881a6abb314b42ce55d781ca0092a60c31f063a53041cf55d58dbe508e0229422aba70274a9255d18d161e7aae7c3651c4d57361c983850732066aae5c207010e0912ae4c393070a0c72ae3c0e3004952b61fd94acab8b120c25b8480ab8703a410382caab830b8c3a955bf8b5634b2adec9c51392184aaddc36519f956e61b28e3e95a72b4c56b8612ab6f1ffc06580feab6b124434f55b385c20092ad8c3b7255a4b241718612aa430ecc2d995212b0956be2de819eab5b1d5419155ab840e03a416247e38fc6219aad4c59309c9066e964819b073d568e1e495a2ab4f5614ad2d2c107d5568e1e38d62ab430b8c1cf559f87ee0fe423e559d81aa069aacdc2e306455666ab98322a9a30feca685597a9b24cca180d2b726d109de1db830104ed565600d81588e9b1d343095593826e4362ac8c09704c1563e3b288e9113d56362d586b10f6d56262d58eaaaadb1ae4ab6558184b2472aabdc50d098d54a61e392bea86b172c0d3527f8a1a50a2622c8a3113d2b7e1de80bf051916266fe8ee915be0dbc2cf85890b0e39ec1d48c450d421edc482890910761f943e88685263a0fa46d4837b078e50d41688e431a82081413681d7048131167748adf06de167c73d83a915ca2b843e886852b0254a46a095831d7e16f428d8c452b0a029c93f880f101636a441d886107d20dec13581d7078e55ec72182df2b11560e1d488a711b224241bd95778fca0fa2a94ce7b2b0254a2ab2c3dd073d517641d947aa86b0f241e38da92562390a94ac35f07d53f3635784fd252a331a7e3c5930985331e357943495bf3ba473d83a90fa21a141b78adf0d4255dcab287b7120a242441d87e5263a0fa46d4837b078e0b4472182df040a451c120945d1a812b7e73d836f2b0254a46a086850f460ea45718adf087e560c72183c724ee0d9442f886110ca202c41c88ff0ffe56144538c451d7e0ee428d8ed30b561edc3da86ab0d6e1d5c7e38cc7063e0c740eb8fcd1b520934135809d28513f360be82d11f561cf48fc81c303220f7c85a839f01ea0ae487a4cc7909a54a46a082d7198e21541268da89f8f1c347d38fc70e5619dc7e688c30c824fb2663c2e315ca2b841688cc70e7a01f437f958b83de0922ac1c1c505be39ec1b795812a52350434283a915ca2b841dc831d03ae07bcac58861263a0fa46d4837b2b122364ac1558b82fa35043428e7b07522b94570883911fe229c75f851b2b1236a4126826b013a13240e18599091e12341ee91ccab130b441ed82050e7a0d543c186feaa530b4ca944cc785ae331cac3833c998f0b841c583b915ca2b8409b813d0282331c76f85d7036e032c07180e901f6009404e8129033d561e3ba879eab0b16cca3f55838a363afaac0c3a92ade24243f2931d07d236a41e283c71c861e34abfc2df2afb08141aa557b881a18f2abcc8a50b664b44a3f557787522b9457087710ed655bc7698907121220443f2931d07d236a41e283cb078e331c721817f05be55d43d6869725620e7c6a083b92a8a3112abac6130f0e08441aa557387260a3aab8c305051d55be3aa95650f691e1e3c187870c2555b60558270aad7075c16b831caad30b7c72155678dfa1c043094f8585be3e12ab2c5ab1da5558e0f38248aac31754275555f8856155237fc6ff0e06184aaa7c36507c5521e2de9486a3af0f5c8eb532d8f4a4cb21a0c4450681542e233950a8bdb112c2f654dd8c8e5372a4ec3a92939465e3139196aa07116c5c4487b888a21eaa42c63729094d6e1eb935aa8ab122ca2a51b98c8246e2a16c619297147ce3129502a33b0eb48ce5147876e47ca032c065228d4c5e038942c8f4f016498b46918f4e1a42083c179020d0b760e682dca94b0ec4a5255498b9a553a878c3d321e1549e2e89548aa4b0ed4a9354eb8b6a54928eac03b23a94f7632e94eaa163019c85853ad8b564eb23f3c45d27b900e601c87e6aabb01ac9c455418bb25502a88c6352a21542631b9508a9c30fe4a70546b88f251aa486c07b121918860278620aab71ea40be83c10f7a1b5c362859d0a4e184aaacc3d9251e4a2c2e6954f034a) (ReplayFast.packedGroup 6 0x40c2ae7c31b0c720c7a421c3a51086211441c88652ada573caa356db8eea1562b6cc3dd06a958961ee96c8ac373a841d487a30be235041dc83e310c220e444284ed2ada586c04e8ebf033e1444a8d951d28b513b641c83b92c4a09ac79381d709d94b9e2de83b9063a57bc0eb92e72a355b5e2ec8321063e58cc0f682e305c2559cb0156d580f2056216ec2dd0be95b4e28a96d18ad63a7aaf7c3b9013a0644af74ad78916144427586fd15ad56fe3aa8d0d1a7e0ea498e886111fe56fc3da527387ba49caab2c2df2ac95b3e4f689e90772064405d80b5063e0e2c16f8d6321e236742eb9493036d5b362f887552d99589641c96250fa55b366b88da719b636a46ca83a52d975af49a8c5ab26a15b2618e839f03ae092c136556baad609b2a74c0ab0d7209ba42ec241049201b497c4829905203ea096c10d025920f634994e90e1515f6138882b107a15f442e84a8ad8f0c74a6081ef0d2e1b8ab62c8612d795b0e00d812cad8347e48ff871323f557a6af48270ad7f1a0c122560587ae2104b0256bd879a0fa20fec1fd03f64f0ab5dc07102a50cee1e7928b109a0cec42a562585ae589413556b980924e32b5bc5d7036d5ad61f492c12d3d5aa62ec85112d520fe437456b3a552471a94fc6f307ae4a7c9ad56b189324752b57c3d70de60a82b56c50302015aa62ec94812d371dc43b59566ac6f1764a4055f1a94610d42725587879e0f5c721552f83f20a6a04cc599013212448e64ee78a2a58da56bc51109d61c0430994a30c6e130a2f8c36f076e17c412a81e7059a0a1c0e296a909d917c61b785f1076e0714b5481e7228e0c84ae481d507160b8c16f82e1025216fc3de86c70da61b64350911f02fa1ea4b4d95a303863b9c4f68ae515ae2a5c95b86f309fa17044854ee7ab461a84309867d2be254bc1f5885f25163b9cb5595871da65454aeb93ef2926157c76f55878de6561c3e056ab9ac636a487896ad1b393b9e71f8ee721e25ab476d552faa5e56e2af8c0b3050657c4012552f86ca358c7138e4309fa54bc2e495152bae5aac71b569b94a2399c6b88e5d1cee383473d85a909fa0f3c37991b72d36242c04e85c91cde5ab6a8a95d72d574fbca4956a98ede17c2b53c5290aa15a9612a82cd051146de27e83d70de646dab51c3ed02015a7e2d6969e860306b40a5814506015a862d683a72d3f047c0c5569d8bb24adab4dcd711cf63254b2c8e76ad3303cc82456978022008c09656958cc21c2ab0cc775026e58620c4c0a903115a4e059809aad230ed4a8c568f8dd6511a955c3b5255517c6b3285f0ad1b10b427445f186de17c41c6838b076e079c95e93cd06355a2e29387810ed65702b44c6c32b6a184ab34c48b2d0117c60e196690be2095435d87d0acd317c416787d0ac2f0f642e69617288d470e2d791c2acc301dcaa0565d87b25982a91c2df06a517c61b785f0a1f313f4254465b876a16cca9145f1acca17c41db8a51149a59a40f3865b05be082c18d81c5025243e232dc1c32cca59a40f3965d0cb559a6b3281e7047e070cb2ed67d0be2293452881c52caa43e60f383b721f15456aeb90d8a1f3597495e83932a29420e44c87b08cb7092432d966925f1407680e908301f243e2b34c0732cd1404680e901101ea413ab43c48b09dd5a160358152ad0705a48195681885659fe2ea84e4acab01acb2a567d83ce595e1db803f007a595ab3dd28b0f8154e62ea95a884ef0edc13b827d061a54e2b3cc55f1cdd59de1cf8599013559d6096831aace7207448a95488287172c1ec90f10286585ab38c3d52cb159be182839eacdb140c07f566b920e2044aa6566980ee4362b33c3b703e204a418d566585a61f42b2ec0b92cb9598e428833ea66b01c499a566184aa0b0496980cb0dd64a3694694deacbf00340ac565d876e064405995b30635596e21f8672a6ef0924120806d26ed43b603690ecacb31bccace928da51a511a939c14b24e558e63ba86eb0f8155deabb8908aa57140c82b52f38d421c6a901c5c926b517c62f887d0904f0b3c12a86ba8be317c416782550ec3070c35dc3df25e517ce05c82868be31c340e283b704c60bb4a958ad915ba079c169836f0d0e57e4124806d0be20d94b1c8e408be3468c8fd861d03be2094413882311a223a4461866f0be217cc31f86430c821aec3b092f9240647fc8fe92010f065432b1fc789029e0d5aa95c1c5076e0ea40f382d32cb20f341b786872bf209240e8806d2a5624243f2931d07ce27b41b28d632c730b7c106914706361dac09481270d864da4144552b83a20b4cb1c952b25f204a40938605004a4da4b1f565985a6079c0e283b705da16241b786872bf20924036808b017200fcb2bd2bd07260c6ab1cc36905be451c3aa87b50f6616bc2d586a11d5602fcb1c565580d24362b29c5cd266559462d7849f0f6d593e05f85bd285159369988550ac830b7cb0492b10f565902aa7c3c72a9d56b608b95acac974d843b2564987260c8aab4c3652ad1591e1d487b4ac8b15ec3e1564390be0faa979c70525e5581e41e84f72c0d0cee19d87c0ac830b7c95883db0f5a55d2b1fc0b3257958f62ea890cabdf57bc135563b8cba1e2aab9c3b72ae60c6ab1cc1e705a60a2ab1bc685090558d604e80ab033e16f475e56338ee207bc19056318daa0a2ab17c76b0f3d58b624584cb24fe))) (q (ReplayFast.packedGroup 6 0x27406c8191073e0c8417081d7008e5454137883710724a2c46e92030e2e39bc27e9493016a39726a0c24d013207141dc85bf0ede1ef435087c907160c740eb8d41074a535c56b4d41838a0ee41c5831d039e0c7c0c88127025202643d4817d0b7e070c0d992b7035e06ac1c687bd1cee399c3ab93ef0eb6009472e84372d0e4f742aa49ed838a070c2768099077216fc3b787bd0d4217c43e482d50f5205f44e489c51a82343469e83d70de627b416f83dd02720c7c1cf831d1a6a04a4093819124e607bc2e480251086242c04b90bd01ea43ea4f6cd411a7a1bcc3508cfd2b7649dc90091ff10be2194349870b0caa197c94587e123f647dc90187170c32140c21044ed813207141dc85bf0ede1ef435085f103861ea40be8cdb1b5235c41e683a515ae218441c84ed05be5892276c1c30be235c46d48cdb074a02643e48da50bb207140be85bf0f520f3456b88650ffe218441c82d50fc213b46c5848b0b3a217c94589ed13d20ee43b787bd0d42358c8788d9d0a52556c3c2843521fa5b241c991eb033e04a4b5551eb93da27a405d95d72d9d43f60d5855495af0e941f44a918baa5a1a421c697278a4f749ae83088eb702ac35985a9236d162624585bf09de13acaad850d121913b605586b309fa09bc080871b03ae01f4a3942db8d16022a04cc7d103865b3404c8ee905b6390416f81391da2157c76e42db8be20f5c73c8d3f074a0fa442f928b0bb21e941268add15b207141dc960506ca43c43758edd2d160b6c75e85bd0a22122caf884e52d0210d4a51948885b75a2c2f88e791a7e0e941f488650ffe218441c885f1082093456e8ad9038a02ac276826b0ee21e5c0eb8ed12da6041c065829b01f607e49f2410789d613a424891ea81335b340e282ed2b7e09341d988d9013239ec2c48ebf263a0f24430883911fe55bc1d992e72ad2586a04cc1c32d9a56fc12688d9038a17c408383b305be04e41dc83dd02fa0b6c18f831d0252049c0ca81910eb603ac072809902324c4428884c48eb717643ad94810e3e58b23adceb30abe3aaa16dc3dd05be1d543c6835706aa06a40e896a91cba4d44755413987ba58fa083c1c32d9a56fc56b810682332a4c54b8024820f093446c83b3038a0464b6b81390bb20eccb6b83d7049a23640838e0d144e288c7178e271c6e4c742d585bd0b92217c43087b7251620e435087c525ce546c37582e10176580a083c5d907ae093446c83b30f4605f416d80cb020e16f4288848b0eae4c74a30885f10c254d441c86eb25ce13941cb82e305c214b48ec4757acf2399a16dc5d9076609343d181b72dc220dc42f96bd1cba144497386e905c25b5209cc7550f1a1ed42d58e6715563aac7178ec72d520d943be8141035245da08cc24d11b20ecc0e285f12b1204645138a232be2389a08cc5d707ae0ecc12687a321fa032c083851102324c74a30885f10c254d441c86eb25ce53440ea95f08233294452695f0820f0f5c12688d907661e8c72e8a91152a3aac421931d28c20d942d582a110c213b437a88ff013e028c3da875b0eae07f408c852502720b6c08350fd8bae0f5c12688d907661e8c1dc81b72dba04dc98e885f10c2218c426960511fe201c37586f529022a4454a8eab06ca16ac27687b5013e028c3ad875721fa0b5c19c885502f207f287ec31f063a045c465817301e614bc87e55898eaa56247068e2f26a34d4498e55898f2e1e342eb83b902fa56240d485550aa6527c8cd85830b2a14a496495150252067c05d93a9008e0912ac4c7550bae1e8cb6e931d10be2184b0288ff0dd61ed4a40958895af070cb6695bf15ae0712b6fc5110dd15b5e48496df0fca5af470654d582fa4adc2de8a9695af093446c96d7035e06cc1c583b3049a2b5c7068a231c4e4c74b5494d525cd2b5e1c8838b076609343d1817d2dbe2b5cb70883710be4b9cb5e8e5cadc34a2cb0290f10dd652047594ad78eaa1dac56b87b4adbf23f4484928b0fca43c4b5e8e6e95af167c2d592b715562b5c75556d7849a23641d981af07ae1e8cb6e931d10be218494588ff2dae1bacb028a271446389cb4d95f0adaf06bc0d9838b077252b4a408a931d5616ac3da87552dad5b7672e8a51149a5aa4af855bfad9a070c0e283b90be227244e296dd05be0f74adf831f1a5a04a40939515029e157c69a56ddad9a17c46a083d7138a27240e181c519fa3434adf931d10be4a2c8788d352be25b742eb85f11a1a4c7443188072b7627144e481c502fa5b7cb7081170252049c0ca95d72a2a524c09b849327de05cc1cd80830b3a34642a2851526615b862f889c5139207141dc831f06420e4c17096e103da575ab70c5d7036e4fbc0f69492adbf175c1dc817d0332064418f8321072e0b8402395d72a2a031404a859d0a8a4cc439484eeadbb0ee41c596d7863e04a409395d7071a175c0d5819127de009421b96d70eea1f042a886eb0b260b22b6bd0ab0ab21ca499856cd838607141dc85f11b4e27a44f68cdb1b520eccb6b82df1ae25b34ac183cd07d20c7c18e8d951b16218409481270b5616f447f87b70d4249cc01280b5091e1324265851b26e15b5e0e28da70be2336c0e183b31ae2560c6c589e913da5b346d48d6307a60fa442f928b21e23674af8d68b0bae122c28896d70e3e57c2b6bc5bd0772546c0c896d6a06317341ec928f2516) (q (ReplayFast.packedGroup 6 0x91aaddc6eb059556e632c8612ab1316ec368951aaa034a2c9ad52cd840a4b32a6fc68b048d4f6e9ed8f54a9af4c7494988610ae257d2a3ad3ad1da54f6e1c9954a90870acc16a42b98572210a9ebc04128e923de426885504965504077813705821f760fc833882470f4c3be88f721e1046e08d81230fb90a96152830885474a3ca4a429f85460dec14f52fd8b6646728dac3ad0b5a04940c5480d8b6604949ed4767901621843b1c3c707cd17c61ec92fc8a375a449688cc6860b1dd49df4303ad660f8a109c80d05f906c627e93a481b31d9c2f787628133084c1dd87a9013207140be85bf03860f7c96480d905be0da4939954b073e151c0d6814504b646d206cc1c504260eec2df851b033e17c4182830305c60e4c04c87a902fa070c1ef92c9024e04a40d880d92b761ef4a6b8693055a550438493d726ca01acb5f54d7838a084c1dd85bf0a36067c2f8839301321ea40be81c307be4b2409381290362570c9eb50ffa182415c07990fea7af17649f791b5a56e00922f8c0d90132070c1ef81c502fa084c1dd87a9073e0aa496485bf0a36067c0938129036256ec3de85f12b120dbc8da94dea6a30e9413651b587be4b24aa085d9256e5a1c03c93509f535404191451b838a05f410987a9038616fcb4e8213077607142df95bb03220dbcb19809903860f7c18f83930f5205f496482e113da06c406c93d70641036610983bb038a16fcadd85f12b1205f43d4809903860f7c96495bf033e04a409381b1077616fc0cf812702521ef40be87a907be4b2406c83930bb24adc8da40d986de067c09381290d4205f41ef92c9073e537c12d851b06de0c740f783df259255042ec94d7256e5a2c9a89505040e1d6c12384f10cd6036485a969921e9036606c95b9074a1c6c7d496c8ab7f084c0e285bf2b7605f404c81c303220eec3de87a907be4b241b79633063e27b41c982e305c206c416382c12d3a52faaddc76f04255686a91965f0189146e528851b0ead56263e48212ab0f13bc2158520aadf0e94138556b8d2a13baab4c2d107be1aec13982092b99550e18f804b063906c60d892b72b8d535e96480ef0bb24adca6b819aaa47004c00480c4a9bf404418e81ef0dc5535e7d390bca9ab17341ec81a4a9830f64aa1549587b2537aa39c4a720fe229aa28c3e72522594a9f2c7052901084e04c821327bf0b443e853d785c6085c7d382caa78f10c4241539b84b602d4a1d51e58eaa479296ac42b23d71754b26427381de09ca28dd4930a35084e1b782128a370f7c2eb81b701d2038c2c6851b004a049ca2949c98dd6032c16242738e0a0b12109c099038a05f41dc821305be0f6c808827315b22b740e1901d139109ce0e28213013247ac0e1827313934b5416f89c907b60ee40be831f0252049c0ca819126a2552c0d481ad1eaa0e6c95b5351804a571c12d967684e74b541d4875504e60b7c1dc83db02fa404480e52d587b60744a4a81a92a4547ae0e282130132070c16f89c9149a29441dc83db02fa404480e831f0252049cae3802504b63d524e4c14b278d084e10987d08ec318c4370421384260e4c3b080988a370b841cb81d5092e1634a6a95c683eb04a40fa832084274d440e283b902fa02642f8821315b22b7469f8e411cf20f1c1d281c306ca3eacaa3839f10c2092c41c95ef216a3b44b1a80ab0252049c75e95c721ea03d48fc851b2da1084e9a881c5077202640e18213063e06540c8870513912a5e45a87c4939317c48f583f707f60fe452889c9144e0d94343958323ea47dc8fd8a97088a131428d8a70a3d70ee418e81cf063e049c09480992b8e523c16296610049084e0e2809907724d440be87710ed6084c38187970e5247ac557959f0ad629c28f5d0110c26066c5268a2306ca3eaa109c76b0ee21d540e185f10f1a1e5c96a83b304262944139cae52d962aba109c3b301324d4497381c5077205f4808861304260c6c0eb95ab0a8e47ac104824b04b60b143348247004a06a4045811508e2160c39e819f0d4202741394213a5ce04a410952d59a1a036467e8d2d078e0ea42d592d48427049cae3948f058a084c0125351a8a20262988c25b27dd4b9e0e981d10585489631a8fb4a403489419c519fa88e0f642e6919e84e71ecc9cd8272a3d70ee40be8d410586082430951b5a8720b049f793d6a1f718d437050bd84120b1280ec2df0ee21dacaba50118f5a4f7a7d4c83f11c53e9e38387090c25369630086e09b17052c0a2802486670f4c2e69549066606926a0c7ab2b4127b602280470641210e04b91b48eb7404480e80f301ee42e22c6c5bd0772163204cc36f01311626294859c8a8f0ee4094962681b356ec6864099813207141dc85bf0ede1ef43e485f103861ea40be80d905be0f7418e96c729824b240f786c504c2007c04b878710860d5c1aa81ad041a1622276d28115ad036627689ed049a071404c83b90b7e1dbc3de86a10be21f2416a958701b239ec72183a515ae0d9442f88611f523e9c41c956b10a9036612681c5038602641dc85bf0ede1ef435085f10f920b543d4817d0f4a350406c83a515ae217c430928b10725b2416b87d30af63e9c9ad95b881b305f41dc87a9259216fc3b787bd1cee29442ec80d9033e399c3ab8129024e1d6ca8a8e5d09161674aad85470cfa1e7a06cc6f314a205f41dc92c90d42) (ReplayFast.packedGroup 6 0xc8cb17d36d024e4da4af3514580a2451439b9782a28b176402885db29a25e0c3ce87970e5e45140f8962eaea70124a0a54898b8a177a9e6c1d305113ea62d185a11cb11b0646a879e8d1316942d08aba89c30ea4b5e405189c2176c0288511091607140e183b90b1a16f42ec80e501d61a24a68960f0d821cf42649489279a3ea2360c0eb0b1a0394b0781a9035e03bc2de83b90a221b04992959128b65d040c88595022a575c0e786d106354de64f69378ae5715a45bc54cf88c6533a028c5db037e07140e183b901de039407581af03521a1c1b780510e765d6c123824903da4de42a386050c164be4ac882df073e528678081671eb5151e1dc95e52c1e5caa028c4e106de5e2434385db038606a407580e501de17640e287c92e5a032ca68854700a21d543c6977b0b8a5d4c2ef88a9115a22cc42087ff0fca5d7404e937901fa4a64a5081f923360f5c14d855506ea0fa4bc0575d87725d740e8919b2bca16040cf575d87724a64122960f039e0c64b955753aea65d72028c1c52c5e07b409489ed00a15e2e2d185a117255e268a884150fb218dc190552d87d61714a96578789f61404bc2c5691d051a2639793270985138634484e105a65e0e0f3836f04911386344851509c2120ab17c1c301d658ba962d29115ad138627082d10d121f2496257338ad2366a962c42b085a0dbc03a83f90bb622f40e281c3035e5ccc2a3878b0f3e1d54bbe97810b4a5dfc96257818ad2158c732577f879a55dabbec5690ac63b2abbdd751258a5dc62b48e6ca58b4b141e39576aea315a476c52c59c925d446b34547838606bc0e2836f05be0d5c2a3878d2c5d2226444886689c31a2428a84830d120dbc12481ef03da5d6c28a873d296a136c270842d258958bebb881c4a58b0fe424292c511961b04a51934f2c5d5d560279754aef317640e15739a02a41c4250905c8b031604b9c57778ad22c6abbac563175d5dce09480b903e20144ab987992ea957662dd84c285c30b84aec54c58bf65312368c79906451b2e36586d1083957661cb82e32bb15dc6bb780e503855dbe1dc960f063e0c740e795e4aedb16f4261576b839e0744122576987160c8abadc1cf2eb55d9e1e583e8aecb16942d18b9aaebf002c00480f0aea713cc2809752aebb1774bae975f2ec72dd4bb0c4fb1c955d7e9539576aebb2e3c27d8e8aac1b583491b575b83a208fa8afc3b722bd5d663198414aeaf0e9c1d283a917b1576e1e595daaeab0edc024804d2b315d4e5bb8b9b16865d461e49576ac874a3cb215649887a180c296536fa6de0a2c14480452c915d3e2a191d8ae9b176c0e2574b81522f2aba4c3a507522732ba3c5a52c8d5d162d285a31cc15d0e2808e8aae830ee40be95b3a59256cc1cf573f9136177ab9ed2a907d512be1dc8249048e07b48cd84ef0b0a12bc0cf573b8daa1444b2757398b0a1392abbc3a92aee591ab9bc36529395cd647f88a6ae670ee40be86092b223502b98c81d034d5cbe28084fb1af15cb62d285a30b423abab95c19f004a160c08a57298b2613bab93d04902da4492b92c569170d5c8e1d283a916711f8e3f183eaab2b004caca5721a94a5c7e9608ad6ae375c6c9fa56ab87be5aaab8ec3d52a610d2e0bf834b036d5c6ea808836ae2716c48ce52cfa59e1edaa3bc63128ee1b7a96bc62925ad5aceb5997130c255c661b6820506123d5287bc53d21ed0d2e1a5839e82bb5c540ae5717ae2a5aeab19c36f2c651d3e46088ba8be707a42f9434b86961d3ab8ac01b002a03c23a6d2b70e9a1672b89d365003e03c226bc4e309ae11f2b88c2eb073d1d3e087874f05d55c3e3188772916b22d4878570d87520d849d6970ba5524d2aad7c3bd2b5d5c2605496a32a315c1e06a9532ab3b0f5cace412585b20492127c3a305f9027e127809f04e123de1ef88f6ae0b012c14342fb83ae0beab81c57127915c061d183a519dd5ba617296e8adff053caa056fd8c9a19443e0564585060b5219dd28b0f4a591419d56fb87460fa28c8c3a90f6d1ee68c887b8adf31e04293854eadef1e043c286c2adeb14a408a83970b394d3e331934eade713dc08056f187a20f6472156ef849a0eac3e956ed8daa2b7a3dcc3af0f715bae2fb863510b95ba61b6954aab0f1754ac39560adcf002c00d8130adcb02e40cf56e391fe331ab0cc3db040a0f642e6954b2c320d52136c8390fa60bc413656e18aea1edab6ed2d70d2657bab6bd33b0ee5525e1b395a523391d8e3b19497067d5b4e1df839eada3135ca1456cf86da0d52b66c1110b395b2e0f5828aad9307ac12056c7850e1a4c31a86de824b0eb409291b4ad67007400b80f08a370ed428d56ab8ec623dc42f56a98ea214a4175569d86c21d8aa28c3d928a15a661738354acf30b3410283db2cb947862c091e0acef0b3410283db25a52a5e1e68a96acc311c4045565f8a561d4aa4cc2d929310b6e16d823ea9330d84a4c564d8036003406145f1a51e4a2c2f852478ebe16ac0909246ac7f14842735635874e0fa2b16c42b090557861d395e0ac4f0ebc6635625a36a4b449d6561b86ce512c8ce56038eb24fb2109c1cf03a20902092c125042557d60f480bd051557c601e80c2abdf17dc38541238282048aae1c2e506ad0a8e151885eab7f0f1c1e68e42ab774a3c9459495288e032cadd480190020faa9ebc24127ae))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc9b857b7889e116c7eb57b5a96e402a11ac235045a3ecabd7c06f2f4a10fc89157a5845a08d47d997af046208b410d97a4af67198c2a6878aaf6322fc79c57ab9f86019c7c957a5a5423e447d586470fea3d6cbd588c325c65e947df832b26ce4c3c7d797b11f5a18ec2ab57b1800201049fe93b91e863eec18c937caf4b4a847d597ab11864b8c3fa8f5b26861eb42cc839d0b1e161c0e792eb1f5e0fe433188d5269e5e9c23886350c723eb47d88fb52f4a3eeabd5c1cf2f555ebe118822d043608d40e788c11f663e447d597abaf563efc32391dd1f761eb406d8fad0cee4f0445c8fb50cba52dcbd6cfb90e263ec2bd5c6470cee19cc9e0861b1f6a3eb4bd394b71f62501cbd4c7131f5e197c7dc57a78f5a1eac0e783f70c76184abd2c61f0a5e126420257a38c8a191c7cb57a19fde52dc7f544479fda3f742238f14af3f186c30c8fe2a5df13e435792ee97335e7c5db86b917315e7e35986b117355e7630d8445272d193e29d864f0efd5e6e3238672a7e3191c9f8579987920fa41ba82a0af2f1bcc996579387661ac4977415d83520572bc3c48d0991473e016808481b300ec29782f501b2473abbac2f92265518e1e685c928c61382b9fc80b255512be2e284af277d4d8669786b91d593a267448b8d09e62e62744c50109f63a220f6c5c503d913fe27f8505170903669b080d8ae6f16e40cf5599876e079cacc572985b2048a151c2a307d55c962e283a9079a177c45488ab11664a2c47f87e5277e1ed41f387750eaa5a6e1af879eaa770b8c7d3953aad1b0ea4358926d15ad5a263b7932a90b71e94126885b26b506262d88188abf30dbcafc4567874e159a8f9c03723e54c460739310acbf0ba4b2f425d8e0e0972aadc02d04054b9e2df955aa3c74b9c8f1553587a654d2991c3a92645520e2e69482a1cf01c487352ef8b4a4bbab07c56d0ad23932afbc3d31ab552ee1d394baab670f1cb9b55ab8f12153aacdc3cd07920f1c6b3558ba3ce0c6aab4c3b30f69544e1d8818c8acf0ec4b0745618ac2159c55354bba8960632a56c58f09cd523e96888a6a6df0f2ca98534987964d228afc0d52bed45162cc84eaa09b17542a8458b8b165ca2365c07908791afe333861280a3014485045c38ada347a0ebc56d2e4901460eb86bf0e561c94ab185db00a2075c35f904d0e560edc38f93cd0dfa1c0439487250bb21e643c986cb0dd24cc427385c32b820fec0f986128d97176c0eb86bf0e3e1ca48a283f90d7e1c141b587990bb6075c82687c90e560edc38f93cd0e4a170c0f995672d161b2a826c7290e4a3b9c242842f29761cac1db871f279a5a6c39491452eaa0edc465936f0512544c8af4315862a4134229845f24094136904844724211afe0eb82d30d7d1b2eb9697812efa15b41d492a72ad21714b9297870ae51afe1b781d700a2176435f956283e71dc40f946bfa95a0edc39b86790cfe1e443cb872f09d64f342c995c10871170ebaa841683e707cc31e44398c260964b444315a0a2412c222904c860f17dc21e41d780a2075c183871f0bb21ccc2758491290213a4397836f0f921b9c3b886350f3e5e4446a90d8860f1c7c2ec873309d61244a4094ad0e5e5a3424286330dce1eec1dd86cb1196003c026959b0d7d075e02885d903ae1caca40836f0bb61ce439d948f0f92562c3b58771060e0714274954100f20f7c3b8876b0bb213ac24984910b0a52b41dc976b020e4074af295a1033d0c1e2ec84eb092612442cc859309d252b40bf978f04c25dac12292990c260c6418383150872170c1cf558b8bb213ac24884e9295a1e7c3ba88d50cc643641e297912ed607bc309968b2efa5e041d483e910be4a2cab485c50f8555a6bba9787265e3a6c2b38ecca91f17642758493092213a4a56968d085e1214465948f0ed61dc4309800f0839523e0e2832102525dba995c3bb0f79075e0eb974c8b8700940d58114895f5cfc48a41eda656177a0ebc68706de562c124975b2f2e4dc40eb848b0a225db20ebc36f0d0e0924bad958b2f2e07b412387c90bb201440eb86eb0e521c14bc784e707f6124cab380c52d161d6cbc9977483af0dbc343975b0492562cbcb87c90bb20144a56873d03ae1dac18c84af0d760e6cab444af877209240f682470bb256cc1ee84ae83af1764a568249077207b40eb82470f3e523c2e154e98b8a4efaa47d5ab07be523cbb745c389e25cb42ec978f2b664dd427783c50b261544bbe978107520fa42b988610b8a170c41c97751d7253a469d57978bb205fc28a8485090652ec39e88cb09b21bf4b4d85bd269e1e7abcac49309cd5e4e2e2977d2f020ea41e68f7caf230e2c1c0831cab67436403b85d9295a05fcbc784ef0b32124424982612b655e3e8cd953712195026a0484eeaf1b17141e683a50ae55e262e29750af0717141e68572aee7006c00680c480a30dbc028872b0e4a558cbb953cd839e4f329b7c3b726dd5dee2df87bcaee7176c0e185db038a01441dc81a906de0ae43958725048e21dca509564aebb0f34996562f8b1e1664272560f876a3442ab2c17f2ac909de05e9755098d01462ed81c300a2176c13b85110daa4516b2781c484ef06a40d780eb01ca17640bf80510bb6451439d94d104ee071439a83b72ee6583cbae962f06355d760e7827d0a8d09de39a83b70f320714bb982772c1e) (q (ReplayFast.packedGroup 6 0x40a067c4470f325e7c0674447888e1e647d687e71f75111e9b884691f5d0c3630c8fba82073ec423297a90ce1033e067846508be3f6a067cfad0c8e19c402c802f29da021427e8fb0807308bc23380388143134c7f04039806208ac11784470c8e016426681c91f5a186c3cc8fbb0ce600bc1f788c3118e4b8c9d594ed0072021424b8f4300960c3409881030fae033c0508f3726da3c92223c22f006208ac3d68599073a163c2c381cf07ee18ec223862f269e3efca1687991f7518be2238faf28663eec31d87ab0f520c3e1878772888f5e9c02c88c12686111c7dc865f287e3eba223c7a71e6e23049a1863b07ee191c02c9445064e133414987ad0b320e742c78587039e22fc7ad93b102823efca61934f1f5d11164648fae84ff4eac4638676845f00c4119822b1f6500c63178031046a3c541178f0082bb1eb43d583f92b7100c62238031046a0e441cb866b048e09fc3178eff1e0e191c30d84451e16238402f8ef71eda0d5478f832b02ba19bc5c484e31e31057611a8f1f0c8e1eac3d488c1254223ac0ff829302ba14e43bf874127fa3c6c77c863914353db61fc82350f5a16641ce858f0b0e073c46a934f087e135431a92db1e1e126478b48e1846a111478586470f56036c46092a126ce511478f83272f65111630d8647046a019c22288e11e3e3db48ee878d1e353db6222806727f528ae229805b27f5286e18c877291e70fe49a7427f888e05c413f428182da3d0213fc27f046a19ac12384471dfe08d4bd3844f280e3c7c32e8f1917120a0213fd7a70c7e18ec1fb82350cd6091c22387ad0b320e742c783910b0e0e5c0e7862f1dfe3c2c0e4934f0cbe0d5478f8f1906562e244798a1b04fe391c5158f170c2e1a34a5988c327da1ddc21a8e38943708d4169949102de3be2479c66b0f3d18be0b88447806208d41c88397039e3c0c7c98059088e3f04bd3862f1f8623cc32c865f06aa091c7e48fcf21f65e9c32f8fcf0cb23f2431f805914365e9c32c8fc92f724eea317cf6d0c5e3f227b6c4471f825e9c11a8f031f2601643358453048e3db49fd93baa7d700a407c8084a77753747e5873504fd3db631f870d04fe3f2c9fd93c0888f3e4c2238fc30c5e3f2411a8f0300b221ea317c22f1f55111e3d687ab039e0fe42238fc90c5e56e2223cf93039e00c411a8f0300b223cc7e98651072e0e441aa83f90cd6117c12384470cbe3f3c7b693d121f71c34387827f1f953db602c8a1b91824a8410087a705265ec2223c61b0ca208d4781802f07de01640e487ad0f56073c30986350c723f2c7e884470e82230c46093ed25c64a84346908904023f3c7e282930e5a1c2a479c3f90f5a16643d5839d0b1e161c46a854d0cc64d3c21f878b0c2a1a0c19393e71f9100c611a80312f7e3c0a223c61b08be19ca018ca1b045e111c01893bb1436111c01888f32f923db413f864300624fac95088c12966527a7b6c0310e1a3db433b843f08ca117c9b8873b1fb53db646092a127d65f22479c447143600c47b688f30e563e82479cf6d21f60164479846502ca3da43968f629edb43ec13f8f6d0c2e527e0b28f669edb190c33788c12542527c23293eb1eda3e82a4fd7c900b2238287dd0fb2f913db622f84531eda3e5a87dc70d04fe190c02c9367254223040b28f691ece4f0438a845f08a63db47b0427f8f5a1ea413f4f6d8cbe5e9cbdd4031845e08d478a8eff1df600c47b68b891e32197c78597c70a813db69d892a11182018c323823511e619bc21f861b2f892e263d687a90e1a1c3c78b827f84fe43ea018d3b12542230432382350f5a1eac0e797a71e0e186c018979d0cde115c7858f0f07f2184c31a8f170e1e134c78c4447943608bc11a844717123c5477f8efb1e3e191c3fa866325425e9c46093371e0d2e26be48b890cc65f0a5c4c3f90f5a1eac0e797a70c26185431c8b892776191c02c91150ce63d7c7b58f6d11854eee0b28f649edb4b8c3f34b8988ce11747ee4447943608bc1cb839106a608d4a4f97a71712111c7b6845308be3f5a7b6c2352f8e3c2a5c4c0571eda4eec78a8eff1e0e0ca45c453bb82ca3db63d58f651eda3d847af97a30f1614e421393bb2f39527e11a949f1dfe5f260b28f58a93f08d4a4f865d1e3e5f0e0b28f6ca93f18fc11a8057143608bc1cb839106a619a4a4f83291df63d947b0845327f65f0aa4fc63f045e08d4a22883310fe527c29c97c91ec2059478557c9846a109c21f97c708a64dc422357c7887e08d478a84452f8b4dc4783549f8c7e511495088c10bee08bc11a87ad0f525f14be1949f059a0b4437081651e2a3c6478b94b38c2e52cabe2c63f046a3fb4be291dd0f1a3fcabe2c4671e15527e31f94452542230411782352f86527c38697c502ca113c78a57c5846a19dc0b28f14af873bec7b2845323ba1e347b5549fa93e5f0c0b28f18af875f0c29e8e3caf871bcc29e8e38a93f14f46b04a1b846a091c33e81cf072e0e441a98235048e18bca4f87ad0f565e9c50d8612af833e4c7ae8fc30a823f4a50dc3f92f5e1a2c50d57bf82ce3d7250dc58f0b2a0fe42ac839707220d4c50d8a6b15061df47e98fa506523db2bd7d7af1e0e11447eb57af88861174785549f8f5a1eac2c786570f16527c30957a5889e3f0a11ac2352f4a5ebc21f93712f6d5ef622d84611fb55eee2698fdaaf73) (ReplayFast.packedGroup 6 0x7c4be83eb10be4a3c57287d1079a27842ec85d5134a54c4563401f94a2007c56e83a714d6289c57283cd141a29c2513c1852d2d28361b28367144e283416f8a3894d729441d3835f14d60dac51383c714e30f8c430880b14e129ae5288a0d155e16b4a4b4a438782067a51cc76f07760c7a500c3af257e4eb24f0c7a902fa16fc95b49bda582062a4cbc3a92a9d25a61b781e70641203627d85de87fb15a455d43fb8eea0ff214fc5691485004614f868b00210a7e2e880110aba0fe41fd87cb0f2217a44068a83147229f41fe84e703720ea453580cb132e1724949401187f20fdc00880198a2611f2008c55d147217a42ae83f907f6174453b84e70dd6032c00881b9132e2a0c1e5928c802315741fc83fb0ba2139c4b483a7019629dc37580190022022c0dd81a92a82278478283c91012202c420886105420a7c1f1824d03f20d7c1b389bd2be62802782c55d27e5203653e801f12d1182e16c880c8ac3173c2a8455d802210fc00c808b07ee0fe42b08aeb0c161e441fe855c95d71144233845d2495254e221844f20bd15861fc856112a6110c22d879720cd2a86bc8931e8ac30fe44a9844320d6254c297860b154115762b08ac70aba2aba1fec3f907fa446a550c56d155d254e1fb83f920b6113c82f860b0f22418c29d856d07f20ff488d8ac68c170fdc1fc97af0c162a8422184511e0a254a560c45b20cd2a8630583f707f25ebc5508f0912a52a8630583f707f25ebca64895387f60ff44a949738ad225ca53bc5d129a1007e00f886b07f20fdc5508a770bd23f52550c3f907ee17a411a49538bca17862f0859c8c17182c1fc83f712a52a2eb3594da94e35a7c55749539292416c224905c9293115422190648c1711749db4605a5a24aaa2c0c2df076e4e1228fd48f2949008e2d9925b29b5007e30294070bce008c9de8011030a007c2c0860b01864fec545893b129202a428f8f2d1e5e178c95b49499276146c55a460580464fec2d986050bbe4ef42e28ac08c0b2524302858107ee22ac40588ff2a4a536c04e86a12af5252601189491156202c47f95250942536a4a4d3fb0b0216cc2ef85c527821454575851b12a518169fd85b31292008c455948d1515008e9fd949f0b0214547ec850d004618142d989491156202c53849498bbe171455046058b664bbc4a496910152203c4058887115612942bc85de8047008c00c8011003e181408c50d181524342a4fd3c10b014bbe1da85b325de331c357857924b53f662f483f71fb63f6453b460b8a32182a9fdd3fb0b0152461e683e6a80f4eecb128aaea7f713c49e0c3f707f22516345847c8c1716d49e046058c1618142fe860f128a146c56953bb928a02645064a778bc6179c95b4a71aa9a2a2a531c5630ad22a9a498c569158116061fc940714e224c49fd84f109f61414a488a6314ee243c9e085810dd61c1454189e127760f5c3e253fba80e29c42d993fb2776177aa48c4f1076a0fdc40588ff2a4a536c04e96510d42131c53152d1a5a2536aa46c80b11fe4aac29a91c6a80f501c53185b50bd24f02a19c755022e57aaa03c9310a361f3c53b53fb9156202c955811f14cd4fceb4f8a66a7830fec1fb948d098a1a8404e865aa77b14bc29895eaa777171454153b787f20fdc23184512491429e8778457214d4d9e3498697058d4c06b6180c088cb0644b6193f280ab015407b8465010919c630e8670a44b0ecc35885a50f6d477e34995ef0dbd47763c2854ea373001c7ae50fb876a4afca6d4fe98e2a1c448014f6d8bb61c343e84f51a3723fc277cc71128012e262cc858f29f128ae39d86bc943705c47e448efa7724a1499b48e18b3252b2464c6852b3d1e9e0b48fc88d7f1de49f646bd8f5218be2f487d088a71eb41569694888f1e4478f430f9ea23c3c2298fea846b08d422a84431fd508d67eb84491fb503763bf868d23be23ba01cc68d0e1e1af2018c2350062087401c87a70cce5e9c06e845b08ba3c5206ecf0708ce3f7201cc0390d7e073c01885eb0c7218d43178447061e086410b821d1f663ed47d880dd0e1e134c7dc47d789a6403206ec02f02e23f4406e93b88c5f18bc1878031043205c47e0462f861e00e40188219039e18ec2f581711f85111e18780310072073c22386390bd608647e181651ec205ac9808f48888f0c3c0188219043a111c31787a70cce5e9c0b88fc91f823f4438a950a8f4f00e435fc031042e3eba317c031042e489401c8031042e073c7d785eb8f5a1eac1fc86be888f00c410e8217043200e4187863f2f4e111c01c8031042e1eb42cc839d0b1e161c0e785eb0c863ebc7df8fb507f218d49a745eb8062085c10e8fb2888f111c38a8fb2888f111c7e08fdd1fae190c7f381651ebe153408144478bd600bc24c840925c6230c33b8fb2861f00c410b82351e0100e60188217046a00e4780430d8b4a5c9201cc031042e08747d98031042e1eb43d5864508a600e41fb863b26ba28ac9e086770e1a08bc3d687a91f6a3fa47d8422f8e263ee201cc0310432085c7d5805b10f600e47f1816b02ca3d1c9808f5e82071eac33283510f1500e6229864500b64ef2018c03104563e4411a8031045600e478040cf88c23c3a01cc22f0072033c2298059276d033e01c92a1118220cc9d5882f25c608bc323803104561eac3d48447019e18ec18797a7061a))) (q (ReplayFast.packedGroup 6 0x1e8433988c1118e4a849d584cd0dea094c7fe8f8b1dde00b40f188af00aa0eac416400580621ea47b78f991f423e440e3861d005a1c4c34786410ce2001446188c5104622443c988af1f4a098c14093ed0d1a3e7c39a86e50fa2125c2ed850685031d043cc8fa283ff07ec22b844d0f3a09fc02b803103fe3e2c7d0861d00b24f9a0ffc1fb08ae1134018828100b217b40ff87931f1d0a0622b864103f6113413f80310f5a16642c387a91ede3e647c8861d005a1c4c33888c31046078c45782ed04c60a0479181e10aba3e7a140c27f050207ea347c0311ede00b432087130ce2230c41188af04c618740f182ed267a3c8c140c8f1050117b6320803100b2511495088c1285a07fc3cc8f8c83ff18749f341fb8022150422b844d0f3a09fc02b835f00621e847808f0f1dfe3c6477e8eed0392191c389861d0ce217b446188c11e164b8c41192a111a6017c77b8075105e0274048886f000a000403181e3115e3bec1d5826311aa3c7c0fd81ff052a1a3c149937b05aa053c39a843d1e2e181cb5890e700923c1a347c7a11c4238143df86f507ca4fb442f874510a907ee1d58005039207ec19a82d90d1e1afc37c468f8d1e1a34415486f80623bf432386711186208c417807511824a8430e93f105261e4c9bd8f1f276206a477d482f80623bf43d685990b0e1ea477a803303c222bc78b82630abb1cd42ae86e08a83115c226879d04fe015c2a0823700623e447d88f751f723cdc117861d00bf0a6402f93f08a8308dc03480311f223ec47ba8647045e19c404588c3008600f49718fad21de3c9222bc79d1f66115c3ce844d1ff209fc7ce8057200600c47c3802d237a3cec2a08071154d15063ce8ff904fe015c80180311f0e3e74226802d237a3cec2a08793200e0db44178e21066e05b47b294051e9920be3ce844d1ff209fc02b900300623e1c0e38f9d0c9a016401691bd1e761e6480286250f26401c3a0886f1e620d7c1b6882f1c3a394c19b82a31eca06a4652482f80b200c47c390030c9a071c7f486ed0de6400410093cf105e3f741f793ec90df03e49f58b8d172224bc3f486ed27d915063ce827f00ae400c7d980311f0e3fe47ce844d005a46f479d836d05a222fc553444d8f3a11344378fb2889b11345c4430fadde218202bc0571f663ec423080571f6600c47ba861d1f22191c3cc87930ce63eec7df88c31182208c95091f327623d0c7ad944d0062090a02bc58f0b2a1cac3cc8793046e21dc15984e3061e153c16a88bd04c6015c2a08a63154f059c7b24a63806216642c785870b2a289c55388c31182208c9a1943f27c600b49a04a278062187430c8f8c8a833c2c78f8eff0a823bea43bc5990b1e139c01887ad0cbe1c2c149886f10ee289c78f8efd1dee3bfc321861d00be4eba513ca270c3a00b455388c114c64a842668f98954f5e6c33986431f49298e46088c725424eac26680551e69289e0188f6f1f1a3e3c2669357285921de0188f871ff23e748038f3b0ca2017c78a80f7144d21be2268ff908c6115e11b8f14889b08dc067c467019d09fe3ce844d04fe1cac229427f9f66115c13f8877044a0d14a50427f9f623cdc23080311eea0894780802d04fe015222bc01100623dd47d887ab0f5a4d7438687152d2a3ed415f950d0c663cdc7dd8fad154e115c01d8a631e02015443787e8889b1e74226821f2f5a3eca226c79d043e1132835d73510c11136b1780311eea071c7dc8fb30c8218747d8844d03a21ea42f582250ce23c04461882320d600b40f18fad0c6e18cc7dd8fb50e7a1a347518a752c0541ae0188f750c3a00ec8cc84991f6a18c4a858fba889b087c835430f861e3fe478a844d1fd941ae7d98b8988c23ec2553c031073616641c485870f521314a654a63a82201bc5c44a27a376473a509c06f2821278631b85ea92e7010c99f493b8e5a139a498c03f26f923261b38a5090d74c74948959c8eaf14142b94689a96a4ac2307c435215517f61c9838506351576372863309890ff6bc0875687f700349d043f98ad234ca1fbc1c70c4e00ec9e1429f879a2b5a008c01110d625cc1fc829f09e214144648a26853f0a7c1fb85db0bfa0fec344978312610fee1d483a314250fde1fd83f91262171414f83b907ee16fc4f087c90f7a1a84513850507fa177c2d085630baa2a9a1fec5050b8a22a445688b325161f843f293bf0e360fac3ba866b2d350fe62b4893a87ef0a7c498855d07fa1a2434583f907ee11f427897248bfb5de44f043fb8bfa1d5414f876f07fa24c434485c52c8e23f494593bf07f6298a2fec5630ad217f44f0906b154d17f62fe860f0ee541ae2ed85d7038521ae2ed886a9fb31e2451c4fd58c36429a797c3a729213cb62e2935a9e131414782c3d72f2d20362e2880c94cf0ec4b4f455d8aba299a744c3d92a612b962d2956890b70f5c42d4a7d84d2485a00fc39b14f90046008801e919315744648a678ad2299a4d2c5bf13492b7627885de958f13c4375975c95770f4c9964ab5a59e511a557c3cb15ad2a0e1e483e894fb00c41444189823e062253bc6af0e2d29c696181a694d70ea46634a51a6de4a44a544a3986da51c2513c569156913fe74484f909fd28361ea970692fb1cd43de401f803e1f244be93ba934b04c40cf497d94a22b741b383eb10c223fc9d68aae803f4eec528836714a2) (q (ReplayFast.packedGroup 6 0x1904036839109aa4becbc794b31186233c19e86170d42554c24b8039282207fa19ec51703850ca60e88f1b089e116c78589e11e0d018e016866b000a00c4031824483f7119c781406380c607ec034941f229e161c2cc85950b1e21cc100c7cf038907ee03181fb0b1e1cec395914483f70014018802d0cd60902031c02d0cd600140188241005a00140fd8063289a08047c9816f1e810806031944d0c8e08044b9833c84030e5c1c88063289a00c41c4831b0f1a0d540b7820112e6191c3d587a91e8e116ca8192db0ee6387c70e86310d5e3d3a100c32b0f1a3d4a031c0631f2605a47ac406380c608047ae832902c63d1219ecf4527fa3f02194c03f23ce3f0422d808b0f1a01bcbe042018f5205a40b78f3d007e479c7af80db08b600ec46192e329da015424b84651ec643bc790406380623dbc3238f7900c63d5ca268f3f27fa25cc7bd406380620ca403195031ef6479c0b08f3e83f700b400280310b32163c2c38595144e07ec7bc8f6f0c8e0804140944d1eae0ca403187f52a0644549508f7b08c2113c460820327c619bc26994b71f161c3c7c4420180623de4100833582d23d5a100c0311f1a0e5c1c4831d0cd616642c785870b2a513479f85331ba6113c3cf88d527c507ee002802d0cd607eca268281066a1e7c46a82011f4614cc7a04335872e5134140803107120c743358dd30d820cd2100c02d0c8e00140fd8a2700620e5c1c4831d0f421ea419a979b1bba376c6ec88c31182208c95081e303be00cc1d986b1000208049f393f5049a1bcca9a8836866b25ccbdb41fb800a00b40fd833500de289c19e8fd11f265e6c461882323e6507c7a2433d802228ac2c7833500de289c018839707120c7433587ad0b320e742c3879f067a3e8c7cc82f50cea27f46ec8f95269e1c543198f9e867b5e6c46188c110464a8499c87f5283e3cf219ac7a900aa519cbde41fb800a0e441cb8353005a289c33587ab0b1e16542a8879f0f1617dc0fd841b2f6d07eebd1867311824a849a1833503f63f0c3fa8f60866b3e5c0fdc00725d63d620c7cff305ea3f0a016c1fb031e08ec0164235846a0cd467486af19e10cd635c86b11bc908d66f38cf30d6637fa016c1fb031e00140168223046a1e5c78d42359dfe00c477e8f030f5a1eac1c48391072e1d5417a831d088e00443ba832b06aa27dc19a402d800a00c422281fb031e0014111833d08ae157432c8171005a1ce43d48fd11f26016411a87e902ce3d7402a85411f8908d600886250f5a1eac3d492e310464ee49a08fc104c618b411a86131f9629cc3588a788abb00b451581711f8a3f0c7c997ab02ce3d748e2854182da02149f58f4501ee3cac8e08f3888af1e5c0fd433d831e00143d4846302e20cf2226c04d264d11160b88f78867b01547e2418f83f6063c00287ab0f5a0044bad8334865b1eb43d486290dbd0bde1b29450850300c41408f791f1a0bdc79f428192060bd417c8f44846b18a419e41ff80623dd479282691f69063e0fd8229000a063c1c8839703fe1e441aa41ff8f2201ac2c78595267e003400781590a9e1a0c0ae418f8f2208a42ca858f0aa61fbc1cd8389006200140ff82870f5a16642c387a9050201a4045803f0086063c39b955309961a0c370418f8b2a161c2c7859910e600c41cb838906360e441ab87a9098a08d40c797c1065a4e9c7b7432d888a0ca41968fa4831f36c46008cf71c2a385c0c78e1e888b3cf443a8f5e85030e442c781b70b2a154c00281ff0b32161c1408873297a1112140c03f0502022a222c7ef11c10cf639786e08503005401f828102610cd633e9420850300140188389072e1e5c18e41ff8b32163c1c88595007a08a4045806f00d601a40db85510f2207fc0c894d3037907fe01881ff05023d747ab82f31e790a060b48faa84ff00c47c782f31ea507fe018839707120c6c1c8835303fe3f4c7c98f5d0a7e0cdc6db41ff82d205bc79e41fb800a07ec50d8f1483f700140fd8fc9267e00fc0b78f4c83f700143d38f6480ab1cec3174005800a01543ce8a2b1f65017e0458057807e067a02ac0050f3a07ec02b8f9100aa089478040558f2601547df839b0b1e0e442ca8467297223049a193071f5e24342a992fb068a466a02bc03103f2090c02b864700aa07fc33988c100be134c222405f80aa015c32381ff0ce6230c4118fb900be3ed439986bc80bf1c3c0f0805f1e4a453c79b41ff8c8e113c22d8faf1f5a01bc26994b71f723ed4a5988c310460784a088f2483f728ac0024057806228ac7ba400588ae001402ac799144d00160fd827f0f3a015c226845703fe00141af80310f420154bcd88c31182208c95084cd079e1e4c7c78ef3005a078c45782d92dde213c0b3833c80ab115c13f879d00ae11340fd800500aa230cbcd4055866a0a0422b827f0f3a015c22681fb000a191c0e4882300aa4fb219ac27f0f3a015c226845703f607fc002833106be1ea453d836f13fe491c532428184fe1e7402b844d08ae07ec0ff800506620cd4323835f0f421ea43a087790ce63a9c460879925423bc48068e57099a0a541d48251a69a0f9202ac27f0f3a015c226845703f607fc0028331066a15041af80310f421ea402a8ea70486395c1d483e510be218447f82511a3e0b341698d851d4a094c3778eef10a9094612886ab2dc2215202ac6470062) (ReplayFast.packedGroup 6 0x1e9ea25969e8f434cc49cf444b8896141c9aa943e83bf18041b582df0c0617dc0ef4787ab4a51fa3bcc11d06ce56940c3470f8d26197c01c46ff87525d9a37cc5cd0ce91b0e40488fd0d7d1af62d994bb0d7a43ea360c40f0176131235fd52529b61af604e868f8d4253aa33ac3d9251e4a2ca4a87c50ce3032c337c6eb2a4d18be95489968c2b0e5c3d4838900620c6c3b94291809221b420e86370f79004600882908c270044a9d45ed80225dba21cc0110871151e00885468abb0044ba0454180225792276c0111b1512e600896f688cb004480e445780223e9a083c011020d114e0089566888f0044a8a4445802250e2210c0112bad106e00893d286830044ae3433d802256c20cdc01103350cd600895cc85e70044b20427f8022478a0ffc011297d078600886c283bf0044aba41b580224b9a0c7c0110dfd040e008878681430044a4940638022528a029c01126d100e60088612804b0044012402d86d64c7a003c077036a0d3497b40058086105a000c0a1000a018c0e880010bd618dc016866b0f3e0014050806303a200042f5863700620e5c1c4831d0c66243401c858f0f5216543ba88d5000e376c6ee878923365504b528c7319ce55648d083b311fa032c4538dd127ca374cac68dd8800f23540e885eb0c6e01ec140804d000e014c7b582f51eb9014e0b4816701163c0a003c031066a3de2000c011014200e403181d1005a19ac00280310f5a16643d5858f0b0e165400093e30c8a040c0c781df0cca184c45c861505024e5c02688c12686001c2138f5700a601849ba835102123cccae392f683bf00c47bc879f23ce05bc79f418f80c600042ca85990062163c2c393e30206001401680a1007219ac1c48397031e1dd42a78dd52b161e7a0c7c01100c600042ca85990062163c2c393e3020600b401c81d10f5a1eac7c786650c2618542104103806214e429d853d1f1e040c7ab4001802200140168063014200e40e880310f5a1eac1c4858f072e165430e80010c6e479c309831b0c7e1994339854f1186208c0c78ddd1baa078c10680371b621df47a9418f802200b430e800500c600e43d587ad03a2028400086370c26479c332818f03be14ec21041df9f860bcc7a4418f84fe3f4a000c011005a001403180a103a219ac3d687ab000218cc30986650f3d0006002802d0c3a018c01c866b031e3f2c7f7900b0c8a4e5c17a88c31182208c9a1879f03c6001c0008f67084e14e4081418f80620e5c1c48005063a00b430e8063014200e40ef818f050219149cb804d11862304411934303c2001c0ff8f2b1eba0ca6084943c83ff0bd40b88f6b06523c6a0efc031072e0e24002831d005a187403180390cd61e7c3ba81ff03be339c411801f05a6230c22993971ea107fe01c8ddd0f52376c3588dd90f9e375c6e085c503f70f3427693be814300e4031802d000a02840fd861d03fe3f047eb8645272e230c460882326864ce400381711e8e3d7c783803f065301dc04541ff86523f0c322861d06824e5c9fe8f03118623047a281ff268646e2194c61d0cea0ca420d83411fe60cf401d861d0f561ea4971882323aa53dc0f182ed0ee618c47f790890d661ae47d78feb0e763a8a20dc61d0f56163c3d485951e163c6c8cb939705da230c971882323aa53dc3b986310f1a3c5c2a78f1f0d7214ec74c433d918652e43c68ff4865301b443a941f04423d0a0ffc109007e43ca0fdc0310b32163c2c385951ef64f8c1a08efd04423dd2050c063000a00c40508f7500623de411081711df9028603181d10bd600e401680050f52028411081fb03fe1c3422983291fc21c4c02a8fda8653185401d8675065253dc41188c3266e52e43208f19201e059446a8f6886531c3430a87a904c60ca431886e5201a125c32092d929d90ca62cc85870f520ca426a84c3067a40243898ffa867b1ac4a1b43298b32163c3d4805509d507fe0e885eb044207ec30a87a90cee230c971882303fe3a8c194803b081253dc24b86b904c61b940b88f1683ff01ec486866705a207fc97c432982e23c1a0ffc59529361f3c0e141fb8c2a3f0401d81fb03fe1cd439d872b1f963f147e784990c8246620ffc03b03f618543d48ea308a63f3c32088ef27a246647e888c30c62208c7e586b929ed07ee38684531f9e190438788ef1f9618c47e840a1800a3eac016866b000a00c4124802d00c607442f5890d007219ac00280a11f5a3eec3b888750b1e16543c6855312623d0a050c7550cea1e7c46a81691ebd00e6031802d0072119c22d8f0704423eb201cc005005a018c233844f00723c2c1108fae8073118423380390142033c1108fb0814301ec269942b1e3100e60e885eb0c6601ec233803928563c5a01cc64108c2119c0fd80a10eaa00c41cb8389063a18643d48039019e3bf417a94b31186208c0f081df1dea098c78084b90e7608d201cc22100723ec20fdd7a503f6116c037942b1f8102860e880a12f4a3f4422d85eb0c6e3f02050c46706520744227846108b602840ff833d083617acbd097b6883718dc3188fde867b3ffcbda8fe28143116c230844f03a20cf42f580a10c6e1f5c7ff40a181425ef219ec0110f5a1eacbdb8ff31fe218dc9ae41ff889e00c432081ff2f6e3fcc7bf91e71e9252cc984933883ff1184233832903a217ac01c8fff0c6e5ef201cc39b0442)))) (q (q (ReplayFast.packedGroup 6 0xd7c10081cf12d716ccbbf84e110571d54430882b06410cc6092826506be2e241db820115da27441989525102624243e788a515cd0a662d98ae72d1a0a64416c1d5039e1f1e18e943306350a661db89d084cb0494100860703a218440ea82650eea1e2c1b58b8907020edc1a9829915da25ac4e84331814e253a14cc021002e05540928b89076e08040e78331159617244e681cf0402049419883cd17120edc1c081d1001e074c00e882d018242ccaa381a910be421494587c70dd60a6416589f0905b029c4a54331879a0e9c2d9833084cb04941b7826486070f341d381d5039e16cc18195ad105909960108017024a25bc0ac8201074e073c5c483b704ca2b2c5108acf0b660f1c198c30323ca20b2132c3a703a2073c4bc8aed146227443d185b3078e05048bb914b22ba0cc41f1817510be218442a880b04ca544a4bcc3cd074e0f9c42f928b21e228b44db90fb0f9e36da4b7c1d106d62e341ac496b8b661e1c4a74957a3b210ac000491990be4a3c94589c8840308044b78978840326041008f1b123218342ff800f003a04945c483b712ae1b84060958329d625aa78dc96f12f23c661b7812492df15a44b74f0f86c21ed61d495290f690de64eb8379248d1e9e1d387a6939352544e494469e1715a449b4f038df2217a4c6c3cb078e2632780c5c50f89249e109836f024a0db4507835f124a249c0e281c305b23c044a59247126d3c0649583c712420e9455387c907be0f9c4a3894f1246217c547c7a5049a1bccb024a0f84260dbc0928a0f151e29324fcc36f13f20db450c82d906be491c51f4a8f8ad228fa507c2130f32283a50ac64327f9281e2b18a06941f084c1af836f06da04945478efd141e28545188aed05b2491c55e4a0f951e084c1b7815b141e15a455b4a0f8b8a0f34109835f07ce217c94587c50dd6219c44d836f0b4a52743ab85df0d4213c477f8a0f14022ac277fc6870e793bf65048ad92b7e275c5554a8f951e084c1b781250386071430686070bfe2a9c1e085bf0f9206cc0d783df0f7a067c38586e3096a12ec2754a8f84260dbc00780210261270e5658a8f114e270a77dc1af06153bde4fe852c9deb11fc11e847c9de70ee4b9b4ef18b4a55da777c1a902a53bb655381c49d33029c3bc4a438b7e290a71fc9b906ca26da4d2c00f004226926eac7c50e22177a6dbca2d0d6228a25c6c1d1002e00840ea81552db20562523c905121220ec3f2956f06f60f924d3c999198e269a513c6df279927de26894089397272c4538a9893170d841f5495f89c2256e43086bf901623fc35f4869830a06ea3b9c3c7079227623b3c1a103750b6e350886e842707440078017039e0b6c1094125824a281409287cb0ece1dcc0dc8ab712de1fd455e47738ece0d9c1d181250f962adc4ce893703a2074ca548abd10be21aca2889e51b6e287a3b3c125147d182e1e583cd135d04963e585ff03a2003c010861103aa1dcc098898b10d206ec305812507ba26d43b385ab12be256c5038a152d421724404882d25160d7ca3793be92bf0d9c3af836d22691d9e2af8aca824b1f2c4c588690376182c092895f07521d7c4ad89f72d422e343b3495f8f9621a40dd860b1422289c4c08a2d075a1d9cb50412592be28444c081251459257e4af95eb12b5257e51a95eb12bd28d61b38a0385b2491a305c9f912c2295c2af8a47136a28645c6860a936b07440ea83dd029e1e241ae48699316003c01081310bfe18443e58773002e06e44348a0314ae26443af89b51baa444c0aa87890ad628d46f2c36d2ba137560e88137027e291c1b6941c936b264400b802102a626d450c4a03940626ac4a58aed0b9a0f2c1b383a303a2074cb7d945111de217c51689f11b6f0f6cadd4a03940626bc6c5c3cd13ad280e1e589d797324eb24dac13d222521a60dc800f004204c43e588689317003c01081310f96362c09081b910d324944fc898b14220f2c2d58a150b9a21ac4eb8db7141e21a44da84e110be55dcac18675140521a61d481d1059e0ef49e6965d0d420f6c3db886913ed36deb46957710de26d435795af1405362e08f812112b535964ab80ab12d533c687590a899d30eb4b0d4b9992121f94b7d4b8d86c60d944fc4b89801e00840ea81cf2ce92a9e0be87a907824b2253cc85f0ae24f62539c5cd11dd298eadd885e9457576c1f54a2794220d9c52b4a0394061d7c5434a1b87020d4a092c361024905ae05580a917b505965cc8b2f166e1abc59c415f82be40e48ba816b2221057e0af902902ca44ca0afc16102be415a4ffc09917152526575894904ff254c82d40c380620e6c00f82870e3e09fa009c0130012030a4fec5d5085653f24f0d4d9034924c62d880a92975240e36e8ade91e31e8c2d5880491df0f2caee915e91c3202cb5048bd90be5bea3ebc4ab2df51efe3eb87bf0f9639123dfce311c1e06e43df88bd085615ac70e48bd8f7e178c7238c8716de28a44358d65117a17a446947bf8f7e38e2469d1eb09d2233e09b86eb2c2d22f606591a10eea15542a793a30222111243bc529028e154a43ac01b002a17b2437c3a924da0fa2427c48b078216fc36e911f017e49fca4292dc906f10ac826482f879a5bea073c2550166039c9f7482d874e26f4797482b822e5cfa3ebc7d71c7d1fd61e687e9874616ccb0d47d78ad238c23dfc55f1c61) (q (ReplayFast.packedGroup 6 0x2a7415086eb066d099e1338f0b14ae26e41d985c10e460b441ef82af0562294c4be89910386594ca9388172dc628ea391c9b91e16295c49582d513b626dca2b83e1147517062e89778866f52042ec89ca84cf0f14785826705aa26dc19b81b907ba17043938739001e005cbb5872301151c9e30686070bfe18444a08ad913d256f4a2b8a928e471454ba483e910c223fc42f928b0b8a53a43e287750dd613a421589c30f3e43c43aa97471459170619b81b304ce26dc16a83e18b7a52042ff87230e5a1c9c8408f272ed50cde13389b705aa3c2cba483c507d2218447f885f25164a3c2ff81d107c20cdc4df8987114e2664245851113961bac39187270f8a5db4bb585c11e4f155c37449cbaa4e070a4dfd28b251e173479381a4866f252c4f8959d1355099e7859749078a0fa442f928b251e1e9430685ff03a2073c16883df07b61b844df89cd135628b40bb85cd29820694aa48333066e21548ca826723e126fe15882af05a23c2cba483c507d2218447f838102323c2ca9393de8233272c08c8cc70d6226fa567c5052f2529fe53f8a9d09165a0455e855b159d3cce09b96da9e631abc2d783cd10dd08061d483e910c223fc0ea81cf0b564eb4abb89250eaa0dbc100831c9e57074c0e783bd051d3ca62d2886e9e4f4a6caa44f0b85fa1f2c78589409e4b07acb524f238d0a000278dc3a905ed03a62dd87bc81c703a4071802509da5ba2776c68705a238fe123804104810d261a68349073d36de30486e28f071e0c17383569acb160c215946911f622fc2a84c078d7251ca5c6c2cf258d2e261e0977a95c30034004815895a70eccb9e87b694f30f2c56b8a792d192b0e39487d0956f13b4aa04ab1826e585a53eca7d217111961b584648c2b1eac30a46c18b7a1b02464c3a31191254e2288952954f0d8cb944a998c8252ca543c71d25ad21de2eb887690eb003443a4329808a0ca219ac38d066929b63df8c06803f0e2400f45eb83a217aa514c6c92b01288e0188f56944300c47ba43cf878e5aaa136c3ab04d907f60e481fc86770f3c19d43998f4a5812180c39906012866aca95a088cb0f6c23241078baa041a21cc3c928f50e56229843885c30e541704a0f87465262502c6292dd5106e303841a93830eccab642f386d60bca19ac39b066926d60d090a092330954b7646d3877e1b4a3d9c7a92da504660078017004207540e7801d0f6646443aa85a50b5e0c74092811890572464a5442018f5e073c1dc882b0401093e1b082d9049d1b4e36993cc861f26d450289da85fb1f2c3d4830f077e0bf40df92c8930317148eb42fd8f96071419783df07ba06bc1e287c905fa1f2c4c089c113b50bf63e487cb14462b8404c8a09149a0e8c4f4836107c6217c94590f115860c3c1df860d0c0e1c2c17e85850b76561a4d0ca09149a2b8451089a09393168c4e2c3a30ead0c3e3e4830e936f005c00e81af01e126960288098861f003c00e830f01822694553430f8f963bb418789a5865e0f7c16a8a0e861f5624187497d878a28641ed89b4861f0c3c197c7cb03850c3e1878a0f03a2073c5148aa70782290c1ef82d50e720914197831113490cbe1e085bf12f90c3e50787cb03a2003c010807d046e29b454389b701322714504812b01562a9c1e28a4d03860d9c1ee81ab07be42548598f291e4e551c51189e9065e0c3a4dbc7cb0b4613ec4e481010ffe219445681c50f962a9c1e281c307ba26dc56b948914b526de4dc9277136d272627d85a30f9627240558aa7038626e41ee8e3f2a5a2742543c7cb152615a45434a6d948628a63e581c48f4310ac3d04a21874629ca502c3d5132127264e48d6493df0f341e489f48ef30e9c3bc49d994320f3c4ed42fd8c1a181c149870b0bfe074c30881cf0f9629345698a2315c2026437987a514120e8c16c836107d2217c43088652516581442487ff0fc2480c1268ac3138a276438b86a10f7a0a3c3aa809d05fa05b408049d989e2140c27e8a6d2cd22a4a4c0caa7078a183430382930e1627bc50289d915ce171451085d9035e2602510caa707ba28845144a0594a6296c282979693df168451f8ab113b316fc1e4850513b215c42d08abd1e5a475c48b86a10fca5a241f483a31409276628283c92f2e15a455e49c187ba0f7c4f789e913ea276449189c10b8a1414510c5df11661f9493b49c18b4227924dac9db1256294c4c8965914b52606278940309f6141454c496b81aa28aa452c1fb15b120b641689b88beb1d743ac85f4866307540e783b706350c0e1db836b17110a6610083a70532169c1818a111302586a181c3030ad22812181d6250b4e33a41e583c7133a287c2b189b515450a660fd820115b22824b128aaa83f708040fd8981074e0cc41f441fb84020c0c0fd8125039e1f3c4b58299078e182c4da8a3086070804452812506d61f3c18148a586be08044528981879a2bb2452c7a7156d0c0e2d9835f03a6073c1818ae7146226041e389d110de52ec1db86a12c450c0e1af83cd06063cbc3d383b710c223fc55888a5138120ae2d983a707d220acabb49c9814e02a44df4299839e25ac14c482d876e20b24c0d73d114925e60ea81cf284925be35883c710dd0cc6430880b2d422ada132c3692afd07ee092826506be2e241db833112f22b2c4e685c906ca28b44b7877503f525e6198812504ca) (ReplayFast.packedGroup 6 0x24ce3e78ab2925705a41d494a910be2afc33a8a88924f0ea4a544925a9aa06941e58a5c924723c452049218b5e1abc991491d885625da489c6af29b5008e357802291a710ac46948f389c22902152c20506da0f6cb8c82a5059522e60c89705026122960e881b6912f032c8ab482d81322eca128c3cd0f4a09341d28250900b09541c182e505122e3402380248ee75d0c75e474d8f6e16bc2d58eb08e4f0fcc1fa88048e47143c959470f8d8a00e203ac07512011b4e2db87bc8c27010c23c93268c230b347aa460d8b462032305c50f0dd117fe29f853b22e5178e4ff8dd68b0f05bc812454787164b2a2a0c8671136217c94583cd0b8a16946ea8f288a3b4bcc5c441b38d5e06ca276c5d10a1e225a25cd1730a7645da232c465023a048460e446597e6047c6e944578f961b7a229c6932ad5038e17c80e2888f1d0487440e3ac96078a007c00f01c511160078ab68843003c38741df801e077a008c00f00210f86007861282bb003c0ae4395801e0e521e1c00f0a8d0d06007874c8663003c2a0430f801e23ca181c00f09d90bf600784b885e7003c23242b1801e115a083c00f020d099e00784528427003c22341e1801e11120e9c00f084107460078340839f003c17941b5801e07820c7c00f03690496007818e8207003c08140a1801e0282031c00f00c5030e00788b88073003c01c4025801e0092010c16302de458a00bc16302da40ca007c00f024a0712007c125002e249c0e981cf077a0a1c05f821306de003c17e86d3128224cc4a3894f125624942d184f90561003e00b8927039e074c1de82870606084c1b680bf279a1a840078021061e07441e2826701860f82187c017024a084c1b6836f1dfa29320e8c36f03a22a6c4a58aed14ae284427d85a305630e8cbc141d19e5227e2092c7cb024a0ac400b892703a257e2181c0170c1a17fc1de80bf144d0ac600b89270c1a17fc0e98021039e049478c92890662575495e429987ae244a133c77313b107ee3f284e083ab4ccc948927683830934b5741b38b5e21ba00bc01705a2070200bcf0b29fe005a08cc3a90b4a141400ec6b1252d005e28e81c11e160754092801714ae2bb415889ab06065d241b7961905ee28b200bcf0b05320f0c305801704ce16ac55e8f0b04ce16ac2d7857107520fa443088ff10be4a2c1e181c10f8a1bac00e83db055e0464a9382f7143904661d49527134d00760e881d32b76267200bc29907523c2c1e1860b07d2218447f812503f60ee42f385e90c1a17fc00781d3002e07540e7801d0dc20dbc0d9831b023215740c8859909910a6678581250382074400781d3002e007452d8303053226e41b781b9036617b44c895bb147e1d5447e85ab2ad10c0e16681c0853307ec4b089b914a624acabc8a5683833c2c14c87d11e160a6418181c104c6178c2c3830f03722584092836f1059178e1e1898d0bc6252c4f889ab145a0354303d277027a578a2f1c3c3131a0ea413385710b56267449b88ef13c9099e0fd886f04ce55da181c2990606147678587d086070a640e0812506d60cc430686070e163c2c2ff8611060606e40c896b31e56549c36f43e182fa0ef4964429985a60702133c7550d423cac0c889790249080606f955883830a6485082991e1607044a58921125624744918941263a217c43088ff114e24cc37c894e83830b5414c8f0b001e007439582010382031413389e901322682133c6110bfe183430396b32a4d08064dc89cd04ce27420e0c2d50e761cd439582991e1608040e086110bfe183430396b30b72178c1f089db13e2560ca0189e287c30f8452b89ab15da5d2453943e1a8ae0f8428e951b15391476a2b886b2a3626621f0d403147507060e081fb132224ac52b89b913b62584ac28809251e567452d4299801e007414c858707c20b5449589b913b62934a2b81b91476258406085b50a3a5484350942887c30a642c383e113b5161e7858a5687c30a6449583e1053205fc16a89b912c21cac39d94571476161c0cb85d90916500c0d792c900025a04bc045878bb608021f0c5db001e00740c280c104010a6614c8f0b07860ac44a089e901324c74504886111fe4eb455543c3837207ea158c8a503722b6214cc5db1e160b5439c873b0e6a1cac0df81d1001e073c00e82010bb203040cc80c52902065c24b9081208227bc0d792c9000210fc215846d048a01441af836d140e0a645768acb154e28b214cca0114fe287c5538aa28403070c14c820112810a6678582d50e561cd439d81c305620a64393820185aa1cec39a872b1e160ac4ba4820112962bb414c8a9b0b460cde27d978284033c2c16a872b0e6a1cec15889ef066e080449b43378b4a3c2c16a872b0e6a1cec158974913de0fa443088ff05320cdc27d88a72f06274219bc2d513de1694abb87551e165d241f4886111fe217c94587390e762a74a7487750ada158c3cf8a5f138608dcb1642998bfe50a426390410b7a155c4d28298856317640df85ff1256295c4dc89db28ae28eca409429098e41040d785870b7a155c96489a50785099e4d9886b130d06ce7858267056206cc0d783df129e296c57689d105aa560c1f08a9c85630cdc158894e866f3c2c16883db14b62bb457389d1135e28c409e8a7885630f1478582d5136e296cba483e910be21044fa8aed13a226bcac1824d01aa))) (q (ReplayFast.packedGroup 6 0x8c1bb8555085615ac53743ef80460ddc4bd8a4f12862ab42af8ac512c22b6c57183cd0b7e1ea42b58a6f1236282c1d1836702420fbc1fa83f30f920f9c56a8861110a1fac4b18a95125e13f429b88e10945258e2eb817d0a1a122c4fe859d0d8214a40e9496180460ddc5568099141625661b383789273172454b48f38bae02840db4727973246422eed2b9049d15fe06591ea89871e94261437786ee15a44b843f1826e15fa1bbc02311e6259c49c8977038615a41bb892f0f9217742b68a6512c20fc421589fd0a1a213c90780ef05a90dde2b489630b8a1e941e687c9156625643ab85df06ee1c9a4becad7125a217a4a8c2752ac124ae21587c50f861bac3ba892a927315a449c47278e4e22aa4a6c3c112a252144a68a4292f302d405d80248c5718ac3148b8892ef15a455c496d8d622b4a479c8f312cf15a455f4927a4f605a449349638ad2290244cc3ef07ea1d7c9d688990a6d130e1fa83f302ee442426148f391e625862b1896089870f6426149618ad22a92479c56d0ad225842d285c50bbe22cc3f288f292c313c44ac893914ca2acc27d86851512122c2ea842b2d022576b7c847d081a099a4acc50512712556126829892a301348f393251711253e01187c915aa0d7c4a78a0b0ede293c1b28a2505be04e48a389a3138e1734b0c8aaf13d6540442f494f80460d9c5274291897e0a424a6c86d1711252e06589fc928f5c2c45349358a52051c093945e9267008c0e2492f804624bc55685a9152924be2d085a3151124b610289be924b0f042df829114860134a84841d0c662e22491c3dd06d6472248dc02311e302644a1481fa822507c52144a5886e022a011c0231482008c252856b146d130e2bf853f2a91008e3e788f11236130c01184a5103e267a011c023094a248c1e5850f03761f2c4968aef124a16ac55f492d8b9a59c437c81d510be2abc2708a2f13e659e44e744c38986008c252892394c215ac54444c3894a248426181b9124612941fa83f312ce29a43e58175150229eca1785c90d8616cc42b49238aca25dc4f387cb074e0f2456683e90d7a21840b7973e8987129426181a9091605fc2da85d1094a00042ce85290986074c490891b125a13b4491855527ba53aa496c48b02fe16d42e884a50002167429484c303a6149c490850f086a138c49192ff28aa519c026803914520b5400b908b204a03e4895492387de012401e80bd008a0b5400b91268987122c2da85d11242143ca93860b086a1c2c2fc869329d65d4c2614921891616d40bf85d12a8203bca93860b0e121b2c2a2891f8002167248dc9511242247c0dc891b074e0f341f4886110165a8449c4921804624d437c885f0f9613844a648f1894a23c453a491d8b9a19d449148f18ad62aca441c7d926265cda011c883004624ca441c023094a15ac3e78a74903f15ac4ca4307882e105400483068047207c01185cd02ee23c43e5888291e30fd41f989209107129453d856b1571207e441881f0f962bba470c6a10eaa2e2240fc3ef07e6207a441c4a51105008e3e58022910713d427e892e80472384441802311e123864418023094a0fbc1f986af0b5e0ea46638905110e128c27a81b912cd220e25283ef07e6265427a87cb103e26b2011c883094a247401187cb11c1247627a892e80470fbc1f9802291c3220c4a6481f875216bc4a744a58a26207c47084a50f9626b4478c1b9130512963e588e1094908e611c82370909129625283a715de0f341f4886110165a8455c488389fa220a470c8f1123a24b425288e10b6a0f342d984e110de2184350927f1016574a470c4a5079a578454484e111c22182496c91d094a207c4d88abf2c4a285cb50855f10162b44430899707d628cc1af892985be04e248ec8f1103e24b449489471296261448e87cf12fd247625283a912aa24744b6495587de0fcc27e894f8d5e496c663491d8a72247425283cd103e25542e789fd0352039407589d72d1a5dfc437855112ba25643aa86a10a5209dc012494b894a207c4a54947894a207c4a3894b837226c41e687cf13525a3443789890d421abcb27899a928f157c4bb494190c2138249fc42b209a54e48f585270a521c9426b82670822074a496c81f0b6616ac494c9710372267a478c939103e247c0dc891b0b6605d42528951079a1e8c1fa83f3023e5a843d395eb10120d943aa8857125237943c485c9127d1296496881f132629743e58a590f9e29540dc8963094a25042e48a3d11e229224a0c3ef07e613f401148f18856207c4c989fd09da06a407786eb0aaa2774361877507ae59ea252c81f132606e44b185b302ea1e8c1fa83f3094a215c3618a3c91070fbc1f9961f0b62434240fc7cb11e112961f783f507e616c405488571012220cb0f84a509fa29522bfc17707ea0fcc2bf881f034923c64788941159a157c55c49418bd223c457785cd07b224de46980cb034e468440e8775122a5a3c289842b1257504cb4048f191e217342e58ad10ae224ac4c28a5d07962afc3d3811f06ca57ac51987550f123792495c51314ba0f2c49287cf15d12496b46886f13a61a84357964f153d248e42f84e091e3248c1e583a911e2577449248f182ee1e8c49b87270b5e0fcc1fa88f1125524de1e583a92c25248e52e817707ea0fcc49183d9121e205caa481a52a621dd409b955f1491) (q (ReplayFast.packedGroup 6 0x2fa461581b118851aae62c86f91a75196e041966c8c8753ac99292fe8c171abc87c45f19dc6146c75c45259b3e146c6c444578de60dc635784fd026a1c5c1ba83712539033604087cf01990fde12689c084db020cb7940cd819a06ec73880d70102033460983f70ba605fc28d8e5b0b6a143c49080ef2a82549c305842f2af2342c136809d017a02dc32d80250d42044484084bf081a1eac15843f781ae304c7388e752af2342c6b786f307ae174c28d8e5b0b6a291424586bf121e1ff446e87c104da027405e95250cb6204c35686a31212471c3aa8e65023e58946e382e107361c5413ec3b70ba605fc1fb859d025a0c7c191879d04fa44b21fbc3b700620dbc18e439b80460de43a087190c864a1ca16437981065ab2136c51b1cb653ac35094db120e2044aa68e6481a34b0ca4a40cd81021f3c04081fd04da0334738850f06f2324c73a86f911fa03421bcc6a10d62593c68540d18a1e174473285ab275a1edc6e383b30b1a342c05f95af2c9e039c97f8331264a03b4217860a819b399404080d703fa39c41368c930bd239d472d84fd019a342c45380ab11fa241494787ff29aa059c08040cd9ce239d472d84fd19260334166967902ae54fa066c0e71ce2324c73a83d91cb61abc2e684fd12161bac1bc85d12a66032c06680d109d213ac217848709220e6c23690710c66115a1cdc02304aa324c1ec86af0b9a13f448586f10dda16bc0bb87a30736371c1d793ad1f9a23f4482866b251617c442b8887090a55243a18525094608b41fb82028737324c0be81cf0662055c705813d22f214c488843799c9e15ac732426d9ce2324c06b8d6f2ce239d20fec1b9010302040fe80d683c723fc3d1919103c64d1a0fecedd1cde02646f9836706f23b1a0f1c57504d90206bbe81c50386035cbc081e3073613ec0fe808085e30b3c48c41fdac2215a4754408181ae20ec2ec81fd04a2217c4308865107223fc3ff8967004616f42d291910d42546c04e86b70d565d1c94583a90f460f24126826b038e20142e287c50f8615a437586f70e820bc4a40889f02f205ec06588a328c203ec040877e84a34c742708da283fb008c06b850109f613c42d28d891d722a3474283c9263a1714bbf8f2910be1d542b486a10d561adc94587c50f861a1437586f70eea1d0439e889f27da1e7c47488a311860d7c10f82370eca1dfc43882d904a205e40bd8f111f36020604081fc907720ecb9d892e9077008c27d85a51b123ae454683c9263a1714bbf8f2910be187c94587c50f861bdc37a8ef90e8223321cdc3a90b4a5e0c402430187ba436418083030b320e6cb4941e381ae1f4c499411986ca2a5a051c5a52d1a25b408c92250d620dec1b3890510761f84ab793510e36028c30e81e30c8215b4986496186ce37da499d7812efa0ea42d28961126620124b3c5691b252586bc18ee2929f0f246d1494b817e58c2180c3030602250e24996929283168cbc6493d9cea35bc7848e70925f15a4695491bab0a5a4469148f18a0a13ec75a474591e2141469b42f180464a2c1eb824d10aa1f143e1826b039a1d1437b82f12b1d23c669d8cd91e0a34da476c3652b2d17c694785f12ca60f6c70548b785be47a2402c5691d991f4e2b485051d911f1e6608da12ce23b822a0c1b51009111e1db81e705be1f1a199d28b2792549a06bcf8317521f2c06b4105879a4a0c9ad40d781ae2c747c18ba911e22eb45bd8105175d0b761ef92f0820b04144a0429787521694bc141059016041208dc8f921b10416aa68b9e81af2ebc2e68541168e111c06b8bab289e245444d8105175a046c4278b952aae22da08dcbaf0a822d1c06b8bab289e245c3f283d9160658d45bd410581ae2eac5d78541168e513c48b87e5263a2dea06bc91b0046111c5d78541168e17341ec87a502ee24f45bd84e12aa20ea442f8861251e4a2ca6a94950f861f1406b8649052e1bd419987d3020a1d1408d8b032e762e542d791912c8e187c9f688ed0efd046e01191c729b6046c30f82dc888f2ebc2a08b47166609345bd83a507b205dc3d28ad710be2154199928f29aa52542e6928b0f8a1f0c32487450dea513c5d580cb0dd6111c48dc7c91759111e0118ad710c223fc49e88a7172a549c5d48ae51e52111c35b8c4486670f643d28177251e4a2c199885492070b7c1b496188a832ebc48d8541175a26d445bc7cb175117d612a82cd120515061ec8b5b16f60e8c1f4886111fe217c149893d0a822ea437c8b95198e1f3c5d54541804617341ec83a307d2217c94587c50f8619247788f290a821d643ae88b68237008c1d683e910c2202c2d9957710de5494955868d011e046c2fa491b975e26d45d4892f0b9a2dec27083a905ee217c5b583db05be246c81849338a821382497c7cb1759246e1b58b6b03aa2dea478c1b91605008e0118185126523861d3954e913318dc20a48478f0a1e0401c44c384b60c0a1fac6d90f790fce1e495e087e310ac245850d2cfd025604a802487df217c1bbd28b1255008e1bb802307de2b6c55683f11416008c1bb88f087e316ac090889887df0ddc0118aad0abe2b142b58a6f07e20fbc4d18ae3149e17344a7894b14550fc6011837715c6008c1bb83f1158a0fbc4d185cb125e130a1f8c92f06ee008c1f789a302ee2ab41fa83f315c61e942e683d9108e2454aa4877507e2) (ReplayFast.packedGroup 6 0x2e2435088050b8a0f3448586eb2d0e13ac03c850d2c9115de49785f115ae217c94585691d9a3cb46c9452591e2149469b8ee312823ad2292c577074a15cc29285a11d5115de4788d231a76168c30687452f0622a445983df07464a2c3f28ced29d249dc3ba826519f515ce1d285050b4602ac35985772aae15e4254888b0fca20fc2b94577874a22ac45988390fca15ce255837b15ad12ae05586b304e1093e0e280cd049e17d40e184ab077e0f7c0be82550d1e1ea407380ef2a8211141a480b90596249452182b1009618ac3b686d90c7912ae0be825507be1ecc0779541021e056403b82cd05810bfe36c86c70071093e0e180cd04c6035c2558e6f1db6367404c8df31dbe17c41d183672df61bcc082885f10c221942b88577251621243f587e1109e1f040d887170e321a845c487551d8e04842b5853705fe093c47a87df29ed12ae06683bf0f52035c37d885709561f1c43885f10df63b8c6fa85c5074615cc2d1884f1d6921c642788708f8f0da40f382df0f8e5592438c5f110e2368c6c48d510b8a2722438c87111425bea438cdf710e23782255c0d7019a215c2558ee31c7249dc433884f1136183475a44ab819a213c06b80cd10ae227c6d18d611b1249dc255860c913f035c06688570df6227c93b88a190be15a49458f2d1d99227e71e8e2510e3168c7824857927a168c4278e5a8f8f17f4939966704ae049c01246fb909e23c2376c6650f151ad6b3189108d5b17ec99446ab8b3a1d4429646a9a522138233acf0307d1181e2d585af1d5117c61e6894e84fb1bdc37a827d2801149647897831d710e6e3ed887084a316942ef92df114d06c6282962a819b0334739808104a206c41cd8cc107963b942e681d51c7619d442f8ad72cf234e21cdc0cd1ce602040dc8ee518820f341cd42518be203346d080d70a4a330412881b103763b942e688ef2e760e9469c45f1819a035c29287c71dc9149612880cd1b4202041e481b918820e6e1d383e910c2202cb508eca84a3033473941b1819a39cc0d88cc10796035c04082511dca17340ea8e3b073634e456b885f251e4a2ca4a885729a90e6e06685cd03aa59e471d42519dca1f3c3e341fd8796181a0d8c0cd01ae39cc75b81fd188257841e68ee4804717341e581b30b5e0ea4437957707d21ad4354885f25164efca2386490e82008a066c081019a09441cd81b10be2149456b885f0d561f3c77186f9197d1aae2928ad710be5a342d58ecd0df232d22f8cd3b09c21aac42f41b181020e6c12881b1019a035c2f881b90dda217c430928b10165614b088c43079a30fcb4697030d591bb62708c432af21f3c77146bb8b5646422f8cd3b0372257c5e9439b81ae0334128808103621aec1cd87cf0be1008e37d88d7004517c61e683a901ae0fa443088ff10be4a2c94785f10dda331c6918cad14f2525442bd4472a9220ee09b80cb0dd61dd496645f1875217c4ac18e2505ee32b22f8ccfb05ee31621cdc0d7073606e406385f110751aee75c95831a7517c6aa093110606246c40588610d76138410283691dda17c235dc3eb09c225821cdc0d70d7606e441d85b324fa348c67d83651261094604080cd036209441cd885710b306ec12a80ef0c21215e04080cd04a20e6c0dd8857010206c412885d302fe16d4287848b124203bcaa094fd2daa04442ce87ab05621b6c206908090af03340408251073606ec04081b10d5a094235dc3cd078e38f235bc76511d2215a356c0ef2a4d1a3e3d59320873706e429283a907d2217c430928f251623fc287964f07361a8437591910ae216ac3e28ecc873706e4287964f2a4e1a8406591910ae216ac0d38cb484a30334128808103621f3c1cd8525879a0f2c661439b87520e6c75c8cad05ee59e4712439b87520fa443088ff10be4a2c2d78cc710de55dc5648ee3197e1aa435a94472a920bdc32487410efe228c42b42518362095412882cf0d75094604080cd01ae06e412885f1079a1384af086ac84a330ac61f8f31188506c604087cf04a206c4066808107361adc2928d9f19b25a342d58d928a4b1adc06b931d0d1e217c29286aa8d1f035c98e885f10824a3c245850f0ba21adc69b8cbf049a03548af82a10ae21bac43795170d1d1496b4686b10b561d0c65a439b84a2035c040839b1b3e3364abc85248737094406681b101020e6c0dc83c907522f4c61f8c432d1a1a8e2b8810484a302043e7825084fb23440114251810206c406683a904fa094435b8c6707d2217c37c8da284a306e45f486bf10c2094213ec27d010206c406680d703764c7443088ff0a1e0ea4b2786a1232215c42d588ef196909f606681b1010209f41cdc95b263909f604081b1019a035c1e4848b0ba216d41d481b9263a25d461f8c4310be218443281050de64a2c47f87ff0fc215c43e0964723221d5430f86a10d4653ac04e80bd07361c5461989d717ee0b84299827c8047008c42c48718046228242bc023113d1f5601187d48fb7008c3ed41b181021f3c0d8483b9856560c5e947a384ae0c0a0d8c0cd036202023a1c3a901aa535a376ceb52b0634da35bc3cb0792319a292c1b917d106c60d880d70a4a3ad41f98d9e8a4b035c292851b263a1ab6430880b2d423aa20d8c0d703621ab465f8d9f10d63b8a356c3a904a2218447f8cc71b123ae44358cac8363035c1d481b9187e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dfe2eb81b70716514c01284370aa247ac561858a80ab096402a4733a63600fc24040578cf61a0401c40558bb6070c0d4877f0172053c1de87d100ae1f1c0cf88cd00aa1ccc3ed48cda3c2215e395871f0fb51f1e2ed81c30fa206a4a26804b0f8e015442b47c78bb61f44169875a80af175c21585151aca015c77342598bb6070c47485d7077a1f7c21b843511ea21dc2a988cd0a4e0bfc5c4876d007202e412c87c7148523d63c0878d113d23a62ed81c3028e053446688e90356053c13e85d7124a0ef40be88f52df20bacb05856d0ad23a54240867d0c5600e247ac42b11e315b42b48e94914b0f7c45247f986ca0d9c6df47df8aaa5be43c68785113d09f62ed827d109e1d66b9d87d08e6320dc00046d5817e1f4436a894b00aa131a34fc14d035202842bac05328750d7688f86dd0bae1e3443b85532636585214ad5af03861b7405f85bd028e4c6ca3e427d8b8a1e942ed81c304fa15d42d085a31f525cb46ef83cd07460d9cb7d8a9710be1bac1ae8137029e06ac0d48e2305b2283c42a81f904960a541658d8686bb1714aa08d87020a1f24756427d8bb6070c131869f06ba053c398827d0ff21d64454928b1e5a23c43ef8dca91e317141eb87452c1d215e399828a90430b4c2f9477f829a051c029877e8f0702e405047318bb6209c3e8460f8b2a153a1aec69f0bb6070c131954106ba54dc86c827d078a208430746fb8a4e154a1aec5db0386550434f80cb10ae23c43fc8759115222ac945884111fe3cb437d82d306b91bee37d8e7d275a39a21aec5db038655043ac83d70b8a1f0c3ba87c50dd606bc06585d70e621e0c05c800d0bae0ef42ac8583033e22e412583932a5e0d72398c0cb0e6210d40f485f30fb61a1c42e8393036a1e644064731817200341de85590b06164c293819f2cfe012c45c828b049606d4398952f0cd123c634f85db2cca098c2ed81c32a821a7c13e8857035e1f44a0b8783886a1f6c1b687830369215e2ed81c32a8217142eb826303a6215c3fc875911520f5c94587c30eea21da450c5012ec11f7e3ef8e7c90af14a40be904d04fa10ac26d82e5000216740ca81148eff051c1de80a1026202cc0cf858501351cfe12a82cd0be5183e2e2873f0ff222a494587c50c1e1f0a39fd04d0b162b1c998469f8f9224942ed81c30bae1cfc3fc88a925161dfca9b869f028e05340d588cd11d224645c486d90d8e211c41088f52df200e2410c42b2c1d1a7e3e485c50bb643641c5838d078a1f143e186eb0eea561c855869f099e2e2440686d9020d1dfe2df87a90bb6215c0e1473f8f9224942eb85db114254dc4788147029a06ac46688e912322e2436c86c7108e24445c486d90d8e07a401387c90b7e1ea42e2817d04c614e401c873f2df210ac26884ff2eba177c1019783115222cc1d1928b0fca0774a7483eb1042192447583650efd24663e483bd02fa1da43b6874b2c16211c01c8911886a23d633e9413090258fa478d0d907160e3444588f117121b643638847101a00e2478c7c90d3e1e3437585552eba10ac27f48e98172235e01f8a428d3f0ef43b4876d0f1a1eec2aa827510ee1a7c01c843b119a02e40f4828e919b04c401280b3148522862df87a910af05f40d488710a4e222c42b889f85fe2e22445c785086a1552438d1d92099215e1de87690eda1e343dd88770aaa074c21a80b903d200e441fc259051d0d4e1b6823e866f0b941a9427d879a171419b83a30eae09f2406c5270ea51f6e05c81e9051517ce1de85f28faf162c826411b8166046a307c7750dd642aa0f9d68b03e61e14380860e83e706d41ca867f03e5037632483a92e8e46443ab874101b91d7603796608eb35cb46ba8d491ada1f6c6b543619cc239649d68dc2866f5cb42b48def066e377a13ec3a3079a1714b9685690fae2a147118d871d5e0d847878727152e1d743ac827c8faf0f343eb880c8ff318343f5c5691cb11f7e3df87b31cd10cde1d483368fb74eb496f880c8fa710ac24047c780960a3a3d9c36314051d1628a892a8e33028402989428df7370c6e58dcd08ae3522378c515127d19ce2fd8db68c4f005400481308beb006c08591cc8be35ae48404577ab4a5a82292c6a328fd14761e0911f017e1b742f4948687375044814426f8faa2302127c7cb019901fe06687cb00fd076e3ed883283b328a401c407f80fe1f2406641b1a622009208dc0b9004903860ec81db0735027e33587970a3901fe06b824f0a4a39bc04c8df31a6a0eac03f8e99187901fe2928e6f01ae093c04c8df306ce0fac431880710be34d476d80cd1dbe01fc0e181b1091613c42818e970d8216fc0be80991be61ea42ec859d1d8e048404f8d9d2a8203bc9cd81110dd21114b6a409f908202646f983ab049a1bcc0e08399019603dc71b817307ba564a03fce6f01ae03340e180991be60eac2df817d06ce0fac43287e10ffe2184442883910be1ea40d085d900fe3acc245809f1b3a550407788f91d8e2e24350856b0e2e3a5c37592ec813f17642df817d10821ea412686f303821c5c1cc80cb0d4238dc5c483dd023501fe05586b3094e09b407e81010872027c13787170e36189c03f80e10de21fe43394525838a070c06b87d3049e5e042928d371dc65e342d08ec88a4b035c066824f2f0214942bb85bf02fa1ea42ec9541091603bc2ce811111f2) (q (ReplayFast.packedGroup 6 0x1c7c3de86e30bf618ac4e887258f26273c43b81ab2e211c7e3b4876d020d19a62ed81c5037e10dc215919b0bfa175402a86eb09a6136433487c90e3e1c9437e81d70e5627461209123048d1cae3b9972d00021cac8568199032e16744c083c5265a23c2395c75b0462583c101975d14fa0fe2334c5db038a10d48cd85fd00aa53fc385869317121e643cb93d68bfb274402a82d50e721cec39587350baa274cb458051045a088403485fd24ea139433493990072164c24996330aa200fc05045fd86de5a2c2158435011600fcb1985fd2b6a00e24e9c05505aa1f244e880cb0e761cac2ea88bf2b52200602a842b03ae1dccb07972d139a1fe4b9689cd0fc620044db80830156347a4e8c05505aa1cac39d84e9086a10dc2ea84eb092258744e8968b00a200e4045803f2c65274602a82d50f921cac39d961d1395273e3c98552939701540eb87732e5a273c4e547738bb613ec28088a12e5e1dcc6e88e832e1a38524e7d60f139b056cbc149cb936e5dc44c6c3f90ad2560c76c420f84aa083a2f6c569168901b60f395632cae090403685ed016626324e4c043083926ce08d819128a516462158591136519a63c28668938f4544aaa8288936710ac2ea961d13664cc44c449c3977213e45ce45418d26195438e870a85eb0bd4bba44dd8baa1374378420f841e1504a5a839e938305bc814454185ce08442a049bfa1b2051c479849306b9026e12b809a93731244ac349b78ad23ac24d9c42b11f526c61a589810a9d26be2ea84e909ce504c248865d0e1526b60f582429357481c22e904e9353485422d9206934f1eac1e1801e934b11f424189a3808649c24d0d68b00ad161eb9381710b0d267e2fb90e08b2f165c4c0499d8ad23a424cdd3670dbd26660508554932b060498149938d2a55824c8d4490b3926360f395c92579004e009941093131a643854987a6f601c421b8554930b5c54baf8130851b0a3431a82869307083c0a8941c93031654b54839e92ff1664b40800092f7009408d809a92ef16942d18d8e894b20dc252904c92eb119c22d905c92e33a9c03e842b1dcd25b673f851b1d01259e23e80430905258e1db92b48de316240f046638b063f1a18bc515062e1bc232bc6630cae120a4b0c42b2a71257e1e683c7191525761e395e0929f14144c0494b8d065b224a1d37105152506245851109c924fe1d483a7189524f65a98b7915f658945c049338a221754215868512ba0fc248dc91b174d1bc628a842b0baa1bc405080e52f2924be0a689109253010c9c9491b96162d84b128bba92330ea41d38b089223074c1914589830216221fac3bf0eda0fd202ac0552e9919ee2b48cb885ff0efc33d879705fe1ef2191c323016e009247ad4f3160204745ac48e9a6e24c9414747df890611fc316841c8db31b64ad7478f8b7a258a3bfc07125ed156699885588db316f405f848b03e5188e866907501e6441a29ad26b24d244f492785350c461d0407142e985d2514a186c151029200920f8c50509f6397a02ac055099601540f8830d0efe1b6485047838f0a23d236cc6d92f160f342e281d70f06217c433928b11362b7449547838f920f343c1878f09f21f7cbae46d98b7e5a243b7968b0db21b1c0eb82ff108e19ec466c36f0f3d1f7e37587c9079a1e0c37987df10e303bc1ef92f48fbf0f34b7d8b3c8f1f5bec5ab4783adf62d7a3bfc0552e550c3602a830d03ad1d661b589288db74eb4588430d80aa132c02a972b0da207c4bb285db0fa21a1418684f109c20f342e2885f10c24a2c47f87c523221bac35082d30e791b462b48ba483f707ec48b469f96f22e049d68b528aeb160c8aa44cb8ad22e9a21dc3932ae10f0e36d86c900710c8e2ba802484fb15a45d141f1909e176c3ac41b784aa0b3414340558bb6070c2eb81f1017e015449a858d0d3e56bc2de968b04fa06dc1c6878328760cc41918433087650549b286c9091a132a191c1f100aa02fc13e85db0386175c49a858d0d3e06dc3c183910b7a05f424589fd0b3a5054b0a86c9108e155213ec05503e216342ed81c3126a074a12cc76f223d07ce262951d099107c62ed81c300aa24d412c81f10332064405980b9004a074c2ed877f2d165a2436c86c705fe211c21d855483e30ef40f985db0386015412c827d126a0c8c0e186d103e2074a191c5d7077a067c2c185530aa216140db838b071a026c191843707850c8e1de81f12cce1e3c191431f8f1a1e4c18f41f38bb6070c02a89350252074c0f94719806259ba0f9c5db0386175c12c8055126a04a4452827d077a06dc1c68783083a1f7c1e181f3086e15542a8858b0f0a079c38c47df813609d424a88468f070e2c1b7960884fb16fcb4486c70db2211cb4582ff148604a43b787a9126a175c0be87df04ea10ec32c833100a61e7c77d809a84b3176c02a81c3126a05340d581a9052a09f41de8259033e16141ae81f10da11c6638591df107d1b561e683d72bed1b463e895e707261b442fe435d829a0284029809a84b304a412c429581661e0a13ec5bf2d121b1c36c88472d160bfc3b787a902fa290c094833100a6026c18594130cb21e7a02ac0552b5e02fc2ed81c304fa0d743ac427d80aa56bc05f85db0386051c14a869f2636012c36a4259829a051c38c40558bb6070c02a827d04b2176c3e886f111e11f1e0e9852910e1) (ReplayFast.packedGroup 6 0x316c35c8cc893df01541fc49ed840a09124f5c6b3095203f438b848701961bacac349e995f202ac5e4420f8062083a4f3c36b22b527961b28c6e93c715a46f649e18b1200924eecb3916522c9c3d98b3093b7333465e8c7d0f66322a4ecc6b32215275e35c8eea93a7529405695e8939b15a469049cb8ad22cc2400c5a3100107c621581f0933b1abc3598c5c924f15b42b48d7a852f15b44ce41f1a5164a3c2ea948329aa55242c98f32834f069c05480ab1789069ea638af482d705ac58580ad167501460d3897b139607c40d38559052e014427889b70b8a24ac48a8917103a1f942b48eaf124e32aa4e5c1a712f60a5c2ed83170fa126c61d283a91a4d25ee2b69784852f1f2414b472b80a625ea38cc1812de9028e28280a28c1716bc30541a7892e069a307d3c50e550c4e18987188b1f163c307443b876e10ea4c0c3b72739257e1e5895e92ef1ebc06648d780aa01fa469c46d28cd184612a861084cb0f6c13241df87b6077a3a2c5d513ed19ee31b96d68b8f0e9452343ef8796278214bc05109fe0144278842b2e9a24944a24201819608020d3c1a700a213ec27981f107de1f2402a8b8f16820a5c59643ef834e13fc02841a780a213ec0f884f107de22a40d397770b8e19ec27d84ca8cf71d14469891501965cc20d3c8a909f213c42c880cb0cf6171c0d38569103a24544958ed687df0c5c27c84fb09e201545a58b371142270c41e85c507dd1646b0e85910cba1e82454c3c9079a0f2c63648a187920f345a7485d87520e9c617455987920f346c844e5819625420f8c05103e222845bb805103e213ccbb141f1a14207c418bc42b062d0e3e2ea855883e301440f887eb09f22dfa14bc3c910b90146850838f0a72139402a829712ee22a4028832711ae26041e685c52eba12bc2ef92df01b926066c8958319c1235e5928b4311ae2d3a454c97719be5e346d7429789ca22a44c08297136d260627288a9052e0f2402a89812b060fe24c0c85d167522a62728055071e01443ac972d139a5d4234ec5691dad13961c7974509ca35ac6ba8055167e334c34e880184a2229c35c8579208913961c7974500aa13942e283d71e0a177c40088a9115622b494588ff0ffe1d144c0898d04a255a472c875f00a21d646e1498d80aa15a468449819cc22e0468889811ca9251e2b48e6a90035d14400894716fe515c73e44e589ca2e0a1c7c7a90bb6015402883dd029e54dc3c481c5071e1f24aaf82d50a4254fc827498986ca3cba4c0c0ab04d925c60568b2a928f398c7828e5e91af1714128485d8d723ca241ec3c915ad1ade3a086b69003343c7828d128faf047c6e247bd874a4d2a3b9c3a9128d1ca67628d471c920e94055836507c621943ff810104da25c2392cd450d5e351a34eccd3015635aa2fec72516711456b458771007113967408d771a26515c73143bb837e51921c7c5bf078205fc2ea81bf2752074c5218589092217d2023c1f70096011c52141bf807a235a028c5fd037e014421583bb0d0a145423e838f0dce222c465885c871f10ac18b85150d0a5a2cb8b838f2c3a07bc13343bb8bb6070c02881bf0bb60eec07580e5085617540e288bf035e0ee449a83310aa21b9caaf82130b061e344f6819e877701440df85db077610ac2ea85512abe1f5c2c1878d0fa24f7499543bb837e176c0e28051085626bc0bf85fd0baa0154a7f876f17121ef42298a050dc501462ed81c3037e17f41dd805101d6139434e951f117e1552272c05101d603941dd81bf00aa176c0e288bf29fe0ee42df83310dce1dbc9bc819e80a30eec0df85fd0baa1394028855126621ca42c5405180a217540a6869d26ea43b4a0444e58776176c290877329fd0eee0df85fd2336139421b869d0bb61f441dd876f01ca01540e285bf0662067c1b7937889cb13942ed85fd037e466c21b869d0a425a2c2ea94ff2d6e07143b783bb07162e24395958701be041c24989cf0662573a395d387084113962fe81bf233610dc34e88bf09c91a76343836f13a113962a28435086e05fc00081bf0bb61484a7f81c52d1617542df89890b3a041c24983312c650e3e2ea84e70f4219a49bb418d8ace06320dfc38f0baa01542ed81bf038a070c39587c907821394290869d117e06bc2a8955f13021e34ac886978d2e2e2234ec7c909ca14842ea869d0fae557c9c393e90f1a2e2234ec3c10f5206ac0a3814d1362200400582610d3a1a6cac34801804a04c40498a428f7b16fc3e487a90baa1e4c3cc89f7107a2e22272c3c10baa1dcc45f81af0aa2164c4c082b909c91dce3e489ae8e57176c0e1838f13961f4418bc685062e3b9a392c99716511b9e3c985548cd31e4ca09438f8bfa466c334838f0856000421b80550bb607140e181af0dce16fc1e091d91302564434b8b890f321e5c4e846e78cd2032c4004669886e10ac8cd85fd0bb619a4290873713a2176c21586690a421f240eb835f09e210ac02a972d2c1e566c0ad83e710ce226c2ef85c5131a26da334c4370856466c2fe872b0d0e27442ea866909d6124439587c900aa17f421585db03861a1c39e86e70bf61a84b96849304c2037c0df800106be1c941d087730856583cacd83e7293a219c44d97890bbd1dce3b981d68e5701542ea866909d61244249826123c2037c2ed81c3038a06fc2158001086e466c2fe87d10782))) (q (ReplayFast.packedGroup 6 0x206028808113c6140412882592b36142c2d2c5691b2d142e2d2839d0f52142a2d2d277107a33fa285c56d10be2184945880b0a163514752948b0f1e3122285c56d0b8a1f142b486eb07e23a42280c2511c8a0f1c93b885f251615b47518eeb0b8a158c3e2837780fe09ae37583f0839714440e9826b29021ba436684208103020412841c980fe1f244998dda8103158c03f856d0f9215a44998e9280a301440e580810d0a3552040c3c904a2125c3d785db263a3bc4794885f10c2219c94588391136158c0e480810eb238020e5c0510f5e176c0e583770a162cf21bbc1cb00a21a146ac8563079a17141d485a50f5e176c04088d7199e5e341f484f10a02217c1bb8d4a8d0b1ebc30fc5db0a171d6431241cb80a20f2412884970f5e176c98e8ef11e52217c4308867251620e444d8563039202043ac8a0a80a301443d794fe80a3566c0e580510a1615a46af450b8ac609443d785db0102125c2d2931d1de23ca442f886110ce1a84945880b1072226c0e4856311ae340c2858b72839701440e583c7075216943d785db04a20d944cb949d0f6a217c43086a10c3e1d54945880b0ac6020437b85c5152e53a42b4856d0c921a343ba8741119a1d9434288e513be1f5237bc56311ae33845a7850b8a16163449a851104d5072e1e385a504a20d944cb8497293a1ed442f886110ce4a2c41c889b0392072a285d47f126615b461341cb8bb61ebc2b1808103960942135c5bd0bae122c0e9951b09ce10dc4bc41cb926623c20e4c61f075216942e287c529d2177c2b486f70dea1d042b6876511ca239c3ea88d11122072c0e481c71df2142ca3080f504d501463d785db0fa2158c2ed87af010201442b4856d1266374a505c9330ada3772504c5b32d19078e0f1886092eb34fc5008d2c80e701cc274492b941225d44954a0988aa1184231905e940f41bc2279064940b013420c4a0380f20552095c10926bd005e00b910d02ce4092004c00902551a9616c86a493ff0e0c50d49f9ac721e824fbc9b7007122d609f961690ab167429382b08ddf032c1bf469186ca1a42352c36725765bea023c3c10b7e503c0234691879a22d2244c68303d60922129c4890dde1a941298690839b072c0e6885493df0ecc7e649eb8d72229ca2e8904939b1bcc55a49c38216552a03ac07509d526de1ed820506da040cb4c48f791ee20224c1c0ab0d66260cb8d498d89d613a4249842f0661260e2b891b692f7133c2a4492ba49e117483748ed89aa0b122cbc1ab0b2d09fe575827e916f144c49545c3876e170a312c5630101038e31280e29167050409f8c82915b5dcca9181548fd71fac5fa812118511fae08e811f1bbd1f762b180cc8f472d9c0538cf88ec70dac45b47578662067a3a2c141027e31fa394c35505ca05522d1c3b702fe0f741b582df26a6550c18e960b2c120c4c08185a28c1b2c04a528b308bfb49dc681883d1acd170e0f381b68b471e8c7c244c386da0b441028eed001e3d5426193da89ff1cfc007861089f34df4ae18130895f158c46b439d8ac601fa128c56300a201fa06ec1cf073a1a22028c4af2e9a05f406e805113ee15cc27c87a90b7e168c12883a5136e171402a85c30b42388c69084ff15ae0d9442f8a972a8203bc94586eb12f653a449587750e8913e606e84af13ee15cc02a89b10b465cb42e185c509f1170e2b48b930eae3ab22d1c0dd00a24284a34897a8ae70f341e38e2c85e75bfc0e141f5879a0f2c65941df8f120f6c0be83b906d6077c16f968b13ce260c808803902920bccae781f5004a0c7412d831289ff388c17b8caa89f71f7416544f99d8a2e7469480a31d8513ce1e588ec895f03743f5425180aa27320f6c6b313a5075e3598e7c82330d943b140dda142014402a81ed01ba13c427c84fb03ae270c27f8b3701de5bfc2e283a52c3a2dbc375811883af428406e84fb062e075a06ec1ed04a203744f784cb0ae61a7206ec1ed0b4617141e685df11661f9456b89f703da168c2e285df11661f94455880b04a20144279961f24ee01542e285df11661f9427985c30a720a4cbae84af115623fc06e882f115a1f843ba8a6d19c61dbc1f5809f2d3503761e685c524ee03722e1d277179113ce2e285df11661f9402a9277165109463e4825103da015485080512dfe13cc2e195831c920f1c39445c389e6428402a83170b8513ce0f685a32f1a09440f6860d11661f9445588ff0b4612bcbae83cd0b8a014485080552dfe0a4c29c831701ba265c2b68d1c81bb0374680425183da428402887c904a112a61d283a3164d094602a96ff04a22cec5dd8b730d7256ca128d7230b4617142ef88ab116623fc3f285fd2922229c1b28b7083db09440f684f909f62dfa0f6d77100a2428412884f32e9a26344fc80ab0b46176c30688ab115a22143ff87e113d616fc85087a902fe168c02885db2dfe383c55d83d30dd607b43ba954101de561c24384a893f326342d185db17062dfc2e286b30bbe22ac44296ff16c62aec1e986eb03da1dd4077958716f2121c2c984a308024e7c5ba44a989521a845c487450e3d13cea7f8251a142094427984fb062e2dd2128c7c904a120062eb80ef086a13ba128c98d10021714128894690033a045c180ab100127de85096ff00a1274e1d2972106f6274a4fac52729991c0e1688703217927ce12e803893e3) (q (ReplayFast.packedGroup 6 0x1a3c1669677040a0db44a582b0866b0954b6392c6858f1f640268642824b049419a82c6905b18a47c0474b8a262432382c0cd0286157c64846f18f561eb401c469d80a233f43be8d348d1b59cca6a44e58dd6139230fc0511bfa51d477445df911214da22cd20d1356116482945db80a225d467745d5a09247e407c90b48b8f0144b804073a33601cc97c4053877a014c08d82868b8b17540f0974f2d4d16ee2d5968c86c30d849d696271cd1169616694de8adb0f2c53183e88ad317442ce45638d7202ac2e388a68a0b0f344be450180a22df45cb89eb1669132e028882c8133014404c43f9a6c21ac43578d20873b0144713945719f90bce35886af1a0d0b3e3c4957c84a34a1406d405587ea00e2028d74d04a2014485096112142015434682510ac615a42b688d700fe2d646f88dd319d6171450587a90f1d0846102868b048a572c04483032dd20092051c48b27ed01561288055059e014202ac9b504220e8c1b382510b7a05f402880a30b8a20bc54b88610dd623fc2b4839d00aa0bcc30f85d70916550407783f109d62a4400084d085e70e74346825100a2176c17981c281470844378805511e2132c2b4869d07f2028c76c42f3adfe063a108c21100a20944167d6112141084610897710ad21714b95856311ae289c73442118422158c03f89470d1a0944028818f21410a9e1ef83c10f5205f45c487690f2e1db43cc887705d6277c1cf820904b6090412282a7037e23ca0c7c5d707be0f043d485bd02fa122c3c79541100216242ce894d029a063c3a589790a4e5854318819a842301442ed856305e601fa107c3bd02fa039c38282cf04aa0f6c3478a1d0422083c0da8288852f050c5b14051a142014414b8563124e0c5c03f40518bbe16ec14b80510a0a1692028c5df052e14048508051167e2bd44508ce88bbf428412885db0ac601fc2ef878f0f521f422efc297124d141614b85010b8a428402885050bbe22ac405894f0b8a0f344e245bbae660a5e2ed81c5145615a42b6825107ae428402882970ac601fc28686eb1e02245c3f2882f062e3932286c5110bb205fc82084370b750a5e128848b14564284028856300fe0a5c286878f2d0227f4360842b0f5a1c2c32e80e513310a5e2e2960f142e0a5a2ddc9410a2216f4245897f0b1210d42ce89790a4e16ea515ca2b214215a42b685631d2a0c5c7664a2b945615a42658e6d1dae0f2405185051a664cbc46b4a2b8bb60714ba888f18f520944850856300fe1e3c4784a298de622d2513cacf1a11289609b8a38943f1d1403f49e3ae96341a37bc6f713c5287616792d28faf1f5c50dc11d024230424a7c94f17c1285e1d1810493eb23fcb1349b7a676597a35ac77d0d6922e62fd89b690031c2440043d587960f52285c78113e902060408d5284af044c28540b7816e095a3e3c8b9025d1cce0bf87c68beb1ccc098435d830217d2071c14706b900de01b80e2942329f41014a0b9bde2b3c6f649e995e2589458849e393d2300a4efc2eb0335075e35c81d6939b14844a845dd8bba5a724e5c6b11d89262e3af977e836325e40d849538b1225e21eac3d907aa35da4a7c081236a35b2499c13707dd239e06f860f2661239629f916891a3341c3578d10919b05ac5ce489ba2d214f49074867a31a14f4930485587920f345f6483da1e24a044c546b58d6a43c200ec3b3003920162ea885505911f7674081431c211f566448ccd21e23302392c7251a511e8e0a18e088ecb257c1f44661a8261984b3f47519c6643c476c460d8c1a2e4a37bc0a90f451a3634690a08de3158c40244ef8916078421a85d5056213ba36ad291155d1b461d895e92a251b362ea848b0de109fe13f8aeb12a62b02346c68d04a11b162c192648d1b158c2ed82ed010201fc0e881c48abb16342ae468584b650ea0e8c3df126a16340e8939b11e518962fd85f70f15187e65d8cb9244a315a2fec68b049117b6962936e8b77018ca8d45a7812200922d0c6b1076627322adc84510be5e62280c5a70b422f9a12cc7ad108e163a040d0a100a3140404080511a9235dc128839d1ae6171459f850500aa5a2c3ac8cd30daa5e4c9708d7517c216ecb44858d126a1a8436b86c51216096401c450180a209442ed87c90a021892285c75105d50206028808116a6373c2858dcb1e1216846e2450b84a214042b18dc681030144040977084b31bac0e9843515210206128850b073a16ecb4486c50dae1a8412c87c90b8a175cb45803901022dfc59586f3049a475c14c84f1019610d43744081810215a4734450b84a25d342c694ff0fba5a2c49a81cb8bae072a280c9332c1d095e12b943a895f00f49c6427d8eaa25a20e4d60b02050206784894f0b3e1a84b444051839217b40e4808100a209f425783c909520fa442f928b1e5a2d8213ec25104b2132c2e28105074a272a0e4c4af03920144040827d199e14146ac978d0b42353a13ec39d04a216ecb4486a10a0a1d64acd827d10ca1f8438b86eb07e2249a13ecad724ee33420e4c4af00a202040e4827d0ad237c213ec5c51e1204142d083a519d5072612885bb2d121a844a7839d04a216ecb4486a10a0a1d642fe88650fc21c5c37583f111e102067b6805180a202040e4856300fe053c3c4955f052d07263e4861f0392156c6f741c984a215b40e4408180a2020413e87c90da1) (ReplayFast.packedGroup 6 0x105c95180e88e53397c354c6a91b1a1ca4616856d13d61f2c7608ec310d64ba2354c9eb0e5230b49748ec30d523ad446481430bc6240c71446a99d5a27ac3948c2d0d523b041d489591d86178c4158e2905ee4ba2415c729185a15b43ac81df195e21ac6c6472993d61ca43e58ec08e531ca42f196251d591ca60c281bb1056202c43087290eb22384714482bad423ab2394cec30d523b043fa85e30ada0f342d9927d1a4a0edc75a83a707d2518c430877d0ec638a2354c7cb13d515b6552856d0f962eda337c3cd28d915b62b68b1f154a19bc0dc8b068cdf2dfc337886110165a845d1469d8ada2c7c0dc8aa48cdf2ee42708b7e8adb15b45bf465b8a5204c22b6c65b176e15b44ac8ba28cb71f2c552456d8bc62dfc55287cb176e19bc16f836b0cb62ee409b813f01ae1e248ad8b4b174655442d5856d2c8e464442f87550df2451c0b2466f96de2ee455287cb176e3c6c5bf465b96fe2ee4a6a928f10be15b655287cb09c22eda254c3032b860092182ce551c96244c60642a3aeb2250a0f8c1a1079a0f6c4818205149a0c1459381f119ce032c8d082a301da23c43ba835f0e5251c2182c4a90ada0c141bc456d8b9a0f2c1d383e910be4a3c94594d5292a4efc41d87c489531c34337807f0d3a032c199865b03f612a2182c66f03be0c1406582a30cb60d9c59343058f1228e446782a483e31a7418283cb03e223c442f80990b8e0fa2182c3db0b9a0f2c481820519ce0e8c1b396fb0ada0fbc415885f055204dc945830525991a762e6807f1d1204fc40e9617122a1bac9df8775054919be1e687fb0ffe24b4432929486670f2caee943483f713ec0fd869d0f9634e42e4866f06f25d5c3548c5d1672041466f83cd2bc20fa469380ef0666217a354c69d0f9617240828cdf079a050c68082df06d60f6c81893828cdf1a743e58d390cde06e462e814312063402337c66f0d3b026451b466f8f9634e466f92030372245462e881d2e3907ee0fd83790cde1ebc0dc87d08cdf0ea427d866f18b217240828c4d28c61dd43be8265189d19be03f84e110be4a3c74441fb89f607ec03f85b3079a1384a31886f10c21a743be86af0d7e33e20fdc4fb079a07ec03f92030b924efc3ba8265155a2c94af084e112b6335a27dc4fb18b628c468781b906f235143e58d4307520f34b5a8d2e89f734dc27d83791a1e4dbc40b880b2d4234ba27dcd0f1a6e172c51883cb166e54c440e89150f9623246a28d430d52050c3e1886b0f7e1dd41328cdc86f328b41bc87cb17b10de61bc8bcb17b6362c5e84379945a1f3c5168767177a2bcc5e58bdb178e1f2c5ec9757079a2f5c0d98bcf09c2217c432928b0ffe13ec5e9875917922f441b285ab24de1a842f894eb13fa02741bc8bcc89f728b43b38bbd17b6172427d87c5035219ba478c51311e113ee5eb85c9145a55045e58bc5020a1f2cbab43f987f234c21bec24b06fa13ea1f6c10107da061a56ec4fd2e112b6e245850f0ba21c8c30784ea8be3143c2da85f129d52b66847816f2185069e0d380a717c92b562fb8da495a716d48404ad1a30a48d40b0913c93af275c0b8816f2045275e81a816d221d272e0b580a718611c9639289d70d66272a4ebc9d71d852b3e5e786b1185d26764ce8c550d6232c24f8c9f1195d27665eb89d918592b3609f8141190d2b2e1cb803106352b26379890b01ea0264b8d83ab14811ee61b182d90ebe1ee2554caa9152a1ecc0404ac7952215ac53c4ac5956e291c553897c95872a9450b86af15392b06305907f2c4d2afe2e491d685fb0bf437d81b4947f0ea493745e3947e178c3e58dfe8bc737b42f1855f1be9178e51f86a918f2178c0dc8bf88bc70ed470086a918f2372c1e685e31b7637b4b50880b10c22a0cb7f8d548bc70d943d38dec80a301442f1444b80a2112a55ec0512de12aee02895be95730144ad14ab780a22db2559c05116912ab60288cda955701446344aa980a2369a284c0510a112a960288bb09547014475e4a9f80a22df254ec051172d2a6e0288aa88adf01442b74a9580a2358a549c0511b712a460288e1a951b01447064a8980a23902542c0511c852a060288e8e94ff01445d04a7d80a23aaa53dc051196d29e60288e2e94eb01447334a7380a23652537c0511da129a60288ed294cb014474b4a6380a230f2530c0511cdd297e0288edc94bb01446514a5b80a231da52cc0511929292e0288a4a94af014473c4a5580a23972529c0511ca1293e0288e76949b01446774a4980a2378a523c05116b929160288dea948301446e44a3f80a237e251ec0511bf528ee0288dfc946f014459a4a3380a23432518c0511a7928be0288d2c945b01445ea4a2b80a23082513c051186928760288b048a0f01442834a1780a22eca505c0511ae127ae0288eba93bf014476749c580a233124dac0511d3d26ae0288e7a9333014475f497f80a23ba24bec051176925d60288da8929f014474e494b80a23a824a3c0511d0d25060288b8a926f01446eb492780a235fa48bc0511a311aa60288e0107b237e448b8df52a621f2c6ff86a91b95245e0288b5f1c0237e46e587cb1bfe0ea443582f71aaa36ec3c486a9144a5352354c6a91c0123c62e6893691af17341e58365027a0bdc9998373240122ae7b2853d1fd922262f3859c90b31b3cb65482f90b20f6c1de825502fa)))) (q (q (ReplayFast.packedGroup 6 0x34e06981290a020df40698413008a013401f8129022e071449b8a53150215ec4a78959136a16fc4a580d928b6251c27e86790bba032c07784e303521f8c49386f32311177609481c50af624dc529837d12b226d433c85a907d6218444285bf074600042eb817f2a6e436487f8a910a8a1e642ee859d171214bc243911c8cf30df42eb86790352139c33490fe8cf31b9c3b544598bae477444581a92661036606981c514a604a42bd894f07d621943f08937150225644da894b0002104c022804d0bae13c4290869d09164b74b7c86a105de1c5c40086f3124d034e209804d007e071421f800101a624ac34e827e81a7071421f837d0cf20004209803f009a1a6c34e87970f3a012c069814f283a1f4411187af01061164824903f01b2412a069c1c5087e0df433c8001082600fc34d869d0f3a034c041843f0ad62b1c4ef83652a551a6e3c88797038a175cb7c85550cfa1a0c01c87d108a706a42298b888cf3104c026803f0bae1a6cb7c827f0cf219fc01c82670e6e49d2352ca4914fa362c4cc469b838a104c01f804d06fa1a6c34e868712551a760bf84d521b20654268469b9e46020c783845b1e2919ce52b8a0b14ea29540708a328cc724dc5298a8115224a9c4da83a30ebe1a922bdc93706ce294a222c93714a62a04222894a8a0324dc5298a8112961f24222cd8b136910e62eb8550882704a4b7381c511e60654094865b26fa20dc0008732847f0b5411f43fd89fa1bcc53b43e5955229ca1d5c8bf0eb50e560a3892e872702a4055837886fb2a7c1be8a170252291c4ac8a7e86fb07140948a47153e0d9c1d1897d079a29fc1be954115660f9442f928b072a1f24aaf856d0eea509a1bec129148e04dc53f8121153e25f41e683670f525bec431880702e601f42b589410d1610ac3c78925090107461ef931111e504a60bf812907be550407781c52dfe074409b814d0772026454f8ab7153a0d9455d838f0726027414a8a37074a0eac2b683e70d66217c430884d107209c4125837d1a8258cc15843ab825202640e28a9f03a22a74b7f8ab706ca2aecaa0814d071e0e4c14a8a3707561f2450b43ab874a41ac1f3439381322a741dc819f1486167c26583a907ce218447f87b7114e1a845618b8d146d0e3e0c89311066104a604c81c502522acc54f968b071e16fc521876f2d1202743508439146e227c1428295086a1b9c190438f956604a453f8a9f126a0ee43ac8ab706ca25f4b4584cb132e0ea42d5885f0f6a1d541c7819f013a25a451b8501151e16340e5869c871f132c53f85ab153e1d6455b83650f6a1d5455985bd153a1dcc4b48a3682531d6455b8a9f06ca22844be8ab30bae05fc1c98a1d126a04a40e983ab0f5216fc3e496890ada1a8437983eb10be219494587e10f821c5c3ba84f111ce16742498025014210dc1c743ab926a04a40e98a7f07721d6455b84cb132e0ea42d5885f10c223fc3db86a1075615b456186f3151e16f44fe8399146e092ca1188e928f90eae53f8317072b15ac4a043938eb22adc54f836511421e9c53f437f8826198a1a9ce590152304217fc39505a626b2177c6d70e1d0ae624588e72bb1034e0698a4e854f10dc273426184c248a4230922a84c3116c22a923484b70e9c0bdc9bd150505e62d581210f71038605586b92c0e0fda069ca8d07fa071454f800b14661c340698a5509fa026452083630fa229d449280e102731e0c2df85d92abe10ac0a382952df2290c17f85f481c3295454f8a530a42020c200905d240e08dc91440d3909e295c53a80990f662902005c70d153e026452083ab038a002c54687d113561ea4553807f14ea034c505898314aa1e3c2b58a5281a7071454f809914821c343e8800b151a26ac553807f14ea0f4c3d28263008e0f043d482d90b820eac0bf83df2a8203bc0c7814714aa02ac35984fd0b5215f4125839f06960bac33982a680171c343e881c5153e026452083ab04c61c3402389ab0016034c1c980e105aa282c37991af1f6e0db409c91ff00fe0bbc2e4885a81c303bc12d8445037e0db4152879113d9034e00581c507821ea41ee817f073e034caa080ef0692151a069c1c507820f743d4817f073e0b5c00589ab0f4a2a7c04c8a410756098c38682d51416093437983d71f6e1bbc069400b93561e940e283c10f520f7454f809914820eac131817f0dd6002c06580ef0572282c1cf824d07ae255416b857b06fd002e54f870d04c6071404c83c10f520f742e0800b05aa0aa41b687070e120d2c4fb862b0eda1e7a005c3dd21b21bac54f8263038a026402380d30016096c15b8445037e0d4a005c69b0015034e4d5953700fe17241ee90d904c6071454f8099008e0f043d485c114820eac525817f06920e7c1a582c105ae282c42d83d712aa05e40bd8fbd1ee22b2406987770ef61a9c070400b84c642bc1308a4300164df2108c36d0421078e1e4824d03c61ef22c0c3690b0123de0ba836305b223dc8ce4a2d8abe29d2503c3cb2c8654c24f5d23913d6491438a924093d748e44f58713247d27ae38892388ed745d40b3905685c70edc171876b0639250e4a1846308c211248334943940e119c228925c8bff17fc919492d8a7614f48c748cf8702588241fd22d246e126c861483b916604f4656482b9d52388c3be8eb08da718dc36946c7877e1b1c41f40e9a64a) (q (ReplayFast.packedGroup 6 0x185c1378a98831f0b448d4416184c6272c466414d82ca44fc81694cf211d0086010910d02d244920a3d08b02c6424a09cc39313c6029c60741298fae286c5f840e3984a303460e8d8b184d03860698e4b1d16306c6bc85b3023e096a069c0d301c2395428d8c0c81c3566caf081b31849034e6118e5307e63602062d03b02c640aa050d4112241026e0b288f5225d020689b816122f101ce02a85e900aa13a40d485e92a71015602a87c900790156094803d00aa0c5caa096ff05a209cc0fc8445026e2b1c2b58a45141e29d2031c36506ce2a4a02ac03d062e034c0e2837d0252018c02a80730b0a111404080a1086e138c06290d903320e2c1c6809b28a6208401240c580aa00f418b807302520df40e28063088a020405084e30b0a0a5442b80e2814307142c1803d209a0a540d581a9137e23ec39687210fb501ce01e80550e02018c18b80d3038a0df409485d702fe111404083bd01b2067c20b829500e60284062859d0a4e099c0da867f03d618f2050c1c501a60ef40cf8295014203162c984d92099028603981c501a60ef40cf80b301b205fc01e81290bae162405096d703a600941c686cf0c7210dc49d828880e7071406983bd033e0e442cc80a080ab00f418b8055000201ca050c0d3038a175c06c82950e32084a02ac129007a0c5c22280550ad6291202ac129007a0c5c222805500c603842cf80a114fa262c4cc40a180c60714094837d007a0c5c222808101c20d9c1d180830b3e161406284f70ad629cc534926f263a1a843f1813910be032c136953723c2027453c809b05b20cec3ba857501421cec3ed40e1825200f418b84450ad629d2062c0c514160f5c4d540818ce60204062c3cd079225d2039c063007a0c5c1be81290bae05fc039859d018a051c0a784450ce62ae4040c14d147a02045228a4901c229320a6c67306ce0f8a0a3c06306fa00f418b8129031e02742228673028e09b40a6418f838a0df4031803d062e034c094819f070243640658445010619cc0a380ff09ee05363528aa2818b124c06981c5077a03640cf80a1087210dc26d89b3071623ca039c0d3038a164c2948073018a0ef406c819f03a60b2408d40c589e20df40318129007a0c5c22280830ce6051c07f80cb0b16151406241478b8e04e63ff88650ffa23fc1f483cd0c3d0316031837d038a04a401e8317088a19cc2e384f10106034c26a953721b22ae41c0819f013a04043ff886507d101ce094837d038a018c01e8317088a14a4293859301a6175c0bf80df2cfe074c21a974f0a8a031403980d9877a5b92039c5d702fe19cc77f873900e624ac33d879f06be0db455c83e280e7234c1108237283a09841f2839d00e50316350975905fa5c3c33986870f3e24ac1af823706da26a455c83e500e613dc2ed81e31491018e01e8511038a16f424583170bae05fc000850d0b12167437e87010a4e018c01c837f039501ce4da80558ad629ba01ec7d101a6071409485d702fe1ea41e08a4300aa0f7caa096ff028e0a540c7892500e610acb7c82eb073e40440498057018a00f43e9407380aa55040a6837d01a60714521941102525bfc0c78521124a0a540a380ef07be02742df83c10f52175c0bf8073281615142ce849109b21c7c5c486a10dc617ec31582eb12560e7c49b8a531502252c548894f128e245c12583a3157616a43d282d909fa15f2039c0552a82053406981c51486504409496ff031e148407783df07821ea42eb854d0f260d2c27482a90b0d015606981c5148616fc3d485d702fe0154245878f016a028c05d8589129a02844bc81d3086e0ae425d8b890f1a155202ac055086a01cc290845880e71e1430080d3038a290c1e081290272557c9cf90ad029e165a02ac0d3038a290c1e087a90252175c0bf805500e610ac09c96f9008e0b5406c814f035606a4175839f215a42bc4dc40d98856557c37394170f224dda02ac0d3038a290c2df85d7028e1c64174977309220152039c52100e614840e280d3148603644d784370776046c16a858681b3034c0e28a4301d606a4a08811b05aa005a039c0d3038a290c3cc8b892c8a01cc07581a92822005a039c0d3038a290c3cc8b892c8a04a4a88938f0f3a54dc4d780730776090a069c1c501a60e2c1ef80d903fe10d418a823f0fa21e4c3cc850b17120bbc30781af0356273211fc31506be036406983dd07be0f141c881290c4e045c0e2837d0f920fdc33183e301a60f740e28129047e0f7c0ff919b086a189c06c941f071a0b4c17f85f30f0221dc09843f78bae122c2de851112a607ca1f1c6730b8e0f8c43088390ad629bc5398a7d07ee28ba18ac23f01a60f7c1ee81ff233604a431380d9283e045c0e2824513a2012c9b88131062a1f2439d892b0cc50e761b2839c862b1f4416a878310ed08fe06983df07ba07fc8cd84350252189c06c941f0716071434387d10f2e1e74285889f008e08fa0ffc0d303fe1e4487e41ff8252189c06c941f01a60f741ef81170bae07fc3e881af2dbe1f6433189490fa21cec18a41ff81a606ac069838b0a16071406c894d07be04a42eb87c90aa2164c32d803f009601140d793310b1614849c392dd109e07fc16a824281b3034c09485d7085606ac2a885550a521e442fa40d3838a175c209803f009a034c21583170fa65be402b87970f22557c3e885d708a5) (ReplayFast.packedGroup 6 0x1734b3882fd2bc2360c04d80b702f6376c1d1836711920fbc3378a97252601fc09b87750dd6032c2f4895082f705f438681df06d6073c282817a842b0f2c0d989b503f7068419741af90d6008a0d5cc9f0b76314a0c7cb8f01c706cc5c240d3994e06cc64e40b7816e30943e58a2a816f303461380b7079a28ac0698be3263a217c94587c10de607ea069c0b704ba026c10a8bc1079a2bf43d792af1456553c42f928b0f8224843758c1b10e2560c1bc40b784ba026c317818f145609743ba821517822bf43d7829117c60b645e682d7016e034c60d40b7871a28ac43b87cf01c606ac0d78bf30aaa02dc56d843712c6009216cd31d10be28ac12e809b0f5e4abc54781fa85af063c10a8bc105222f8c98e885f0eea28ac12e809b10ee1ebc95782d718361f3c6118c1d01c61bcc2d58bf307321edc12586a112c60e5410942d784ba2bf41488a2b0f5e034e3e780d2852308545e08afd1456248460d958314d62f344138c2284bb063c3c482151782063c0a787af01c6248c5f9421595fa21ac4b28a2b09c2008c42f86f91835063e515818f03f71f3c611418f983e309c2e483cd0f5e4abc5158105031e06cc5f18bc11242306a0e8c95b1a29063e1e583a903660fa460d885f0df2309a0bac1751942063c43088ff03a2314c35891910b56327a0e8c18f10c223fc5358c9d1092202c42f928b03a231849018ca883a30b3412a83db000207441d4836725fa2f040be95af077a02fc08b839f050e0b5c17d418f80024c740c783eb18c2314c1b381d18d1231ca0c7c29f195105ee0fd8d1e82eb01fc092c3cb0752577a04dce0502ea387c5b28a91031e387471083a90a2e385c2d5817b1c2a560c67b809b1522209c0dc812482f72a4470b8517013606e44908c011aba047c0bd418f9c42093c54881b309c2385442f88610df21afc64081b9180105d63e58a90829b420405e80e8824b35741f98c008137320404d83671b62173454887cb1c3e0ea41e68e170b561f3c70e968d020a33dc6ae83b703ce0b6cb52409b9902173454883cd0f96387c1d4809b14a20f9c3378a971c32217c3ba928f09ca525204dcc810b9a24ca03bc2250136089cb168076819f1a542c44077868a089404d8227024a250c495854500ee01549d194e1019e105c02a80a30b7a06f2067c0cf1ff2118c78a4077844a089c092894301361514495834500ee4e8ca708417000207fa03bc225044e049404d892b068a01dc12e92f9043e03bc0dc892102ea1d6c0e8804d05465d648d487cb06de23d40a6417592424c4a092c25d043e0d1403b92f9044a026c0fc813706be0494b1e854505220b640dc8921031e093c0ba8b65180224c470a418f924203bc0bf8b750eb6031c16e84d9000222220bac345044a01dc97c821f0372248418a821503f204dc1af8a0f02ea0dbc5f94175941e0f4c3d280ef02fe05d41d383cf05ae063c000875b2bc2031c9568dd0862b388472b8b91184e257474642d9826e07e41a2809b05b238841b78ddd141e395a16cc29111be0d7c3e5836f05b232047028e1f05d7173419b42d986be0b6419c885310a2207443194d5194e31cc64683af2a9d0b661b982d918e60bac6e0429186be015452e894b15222af4a6a881906de2144a218936824b026c09285d70f2650320acc18508ca4aac6ed4125824a0d1403b809b03f204dc0ac8775052232043468e2085230d7c19f885310a22074431829129aa4d2472b429191c23232092c34500ee026c0fc81250f260562092c125128206e457e412580ee097404d834525f207e409b812501de19a49ac41258132049212ec09b0cce1994330424f878e0f34710418f97222d945c38afd07a61e9a0acc1530222153c2e78a5d12962a4446b8a52824b2a445298a0f126d026e14887cb068a093c8cd8291043e01dca5a818f04ba0894113890d090a049410c8667262a05640ab90d303721e4c3cc836f2cbe00e4206964d0eb60a2c04d418f849e0894113890d090a04941a2919b043e199c03b86330bd605640ab90d3022208540ff899a824b0d148cd8227031e1f3431983452336087c0ab90d32c22209ca6281248523093c11283452336087c148827300fe0dbc562815701de58444138a190eb50a46127821f068a24341128227090a01dc0fc835f0e1a52d403f831502b2055c86981110bb21d6c3e881c50f520f042df8290862b04dc4be86b5156d093e113834503f204dc1af8315044a120c18b90e5049e0c54113822509060d140fc813706be0cec1a5837d9d36157c74a434b8d6a01fa19dc33b0f96387a19dcb65037230042e9851b1c2a06a4374433787520fba127c227044a120c18a834503f204dc1af8317044e08942418315068a07e409b835f049e1f3c70e86b51d490c5e5328a910d6a252a18ac227044a250a092c3df0e06049217fc55f14fd0b8e0f382e285fb17340ea42eb8b9a0fba174d0f50352458a168c2d10f9209ca168c34f151227142658a3d05a22a9c4bf41238efa048c1b9866e85a3015452f427384e6070a154c67d03d20912139c03d04e601fa14ac3dd06b20d540d4854685130c0c19b802484e7157c4ef426d84da29d2137caa7151909b62af805514c1099e8968715225d098641d88b31c49090e3f991aa847f4874388921e83ff16d42458568839701540e141b5954e067e02a807e8333))) (q (ReplayFast.packedGroup 6 0x4d641f90bf09324302074c27f0045038604c805081a7100401140b78abe035a04dc62f14d501460e582ff01ad00f61dc87568047008c726803d0abe393a01ec03d00461f2c529403d804601446828e5500462dd4529803d016e1f3cabc8e5280a300f405b80231caa0ed40288c8d1c9a294c069969f10262424490802314a600f4182809a81a7008c72a803d016e294c0288c8d0ba6393400096251b821d641db811f0c0a57ac350875501a616d4287848b2852420413b858928464dc41ca97690425034e011803d14a62dd43e780e080a31d9c01ec023007a294c0dc8c8d0a1e1b6468287cf0f96395c7298e550df20ecc35888fd0f6e16ac726403d80a2008c01e809b8f9e394a01ec03d00a3008c529403d804600f40dc8c8c807b008c01e8d6900a259c472b405180462dd201ec02316ea05f401e87cb004606e46468051000217a406980e9026a3704958809b027a053437596171cad053601184e9086e03340a18e56826b008c7258e550b5e0ebc09a84e9086e39342af80cc826b008c3758ab51cad03a606985e90f96008c7258e5500a20ef40748dc1026a5cdca0f82cd0eb504d62e880010b72027408d8ac1090e16249ac93b509d503a60be87cb0046392c72a81b9191a01442e883bd000216e41c792b12e6e026c04e811b1cae594c38288170b122214243860a81a71f2c0118e4b0372323402880e7077a13f406580ed01a65cdc04e80d11cad034e3e580231caa01441988dc11c9a1ecc417809a80a3008c72584fd1caa341405583b3114e04d448286eb0ffe221c2e880fd0c16032c24385e909d500f63e580231c961abc72a40238046034c6c283c9007a03a40288ea7263a06cc4308e8d0d7e143c05b86d91d2a16ec68f40e98046053475240d382b2008c06980e905ae3a92074c02302ee03a475340d3807a143c0118e95172200f40bb8ea70b6e1ea41be85cf02b20f2c0698ad710c2122c40585892a8a02dc0be894d0b3a420497f85270dae02ec27782ee82ef008c0ac83cb01a60534752968d0b563a520acc023007a32a418a802300a23a9c1be8ca901a62e44ad383652dfe026a069c0231a3e00f401180d3195205640bb80b70f9e3a9412e850f0db105de0c280d3037505660118b9081a70b74069817f004602dc0ac80511d4d056601180010b66525c6ee92b10136093c1b287a71d29034e68f8023807a008c06981ab031e05ec0bb8159079a00f42d9927d039a335498e83f303a10736011815902ee05ec1e685b324fa314c0698d1b2c22578468a402382f600f40bb886b02b207344dd84e10046217c37c8d14839b05ec01e817701a60f34ac18ad710be1be43e786a882ef01440bb418f85ba02da0acc05102b205de01e80d30521056601e8159016e05dc05f818f0b1a190a0c7c03d02b202dc0bb81b90752063c0bd80d31bb231cc17885cd11de352a0bbc03d02b202dc1d4818f02f605dc4fd8dd1037231cc2e688ef004505de0ac80b7075205dc04d82f705ba00f406981aa82ef138442f803d02b202dc0be800102f6034c0dc92b102ee06ae3e78ca482ef0ea41e687a502ee173447781cd004635e20acc159013626240bd886110160b6443086bf007905660d583a9031e01441e683e910c2202c0ac41c186d2111a0d5c3b707520f343b19612831f06ac05b818f074605ec02880d303823a8c65385cd11de13cc6c1820f013507060c781ab016e256464f83a302f6034c2e688ef09e635ec04d820f1d2106ae434818f807a063c18a83cd06ce01443d38e92831f00f41e681b90fd202da0bdc0d30ada05363e7803c81d31f3401e40e38dba0efc0a6942881a7034c07180b702f6063c430880b01d206ac58b8c532a8a327a0d5c03d074e2484b4f83a7170e345c2928d7a81d302dc0c78861101605ec1d3803d01d21afc65389211b0604142b8818b023e3a4a074c03d0dba03a405e94ea81d300f42f486dd077e16d40749080831f0e9cb5e417b874e0f3433a803c81c7034c1e6803d01c614740c781ab2ce205ec66a86f905fa217c04d96fb03e106ae16e803d0a3a314c1e68ad710c220e442f884125160e94386803d02fa16d400085d10a1e07fc0d58c610382032c4a682b88357122c1e0817d00022534bb684c50d421b5c04e80bb016a09c412581ab013643c403f86cd0b1220144bc41ab87b60e7c34782e508360bba0c7c03d0a3a0b745968b1702f70f3417d803c81c700f4071817b03722c5a0bdc0e3171e247401e417590be1bfa071c3cd007a038c16e8ca705fa59c404d8d830df259e442f8ad71a39038e01e81b909c2217c01e83cd0a1e1be436c81aa81a70f3401e805101c602dc0c7817b1d160ea40ba809b05ee034a0bac4e110be4a3c1e682dd193a05d42e6886b034a1e245128d7885bb06e401e417b807a0f340bd80d38372034a0c7c3cd031d038e02883cd062e038c18b83cd03660b7416c4317879a2e3caf08e8a80a31f2c01ec1c300a2252c01e809b107a0154532403d9282026428081c300a2252c1e696fb10be4a2c139803d00fe172490187c30f8a249c3ba86eb01de0a9218ac1b9016d0bee1d2867485bb202c43082dd09c23a2a16ec7cb128d0b66b0f89470f96587c745954d1d050b5e12e8b9085231f3c751425d82f63a3210ac4a1093e44da0fdd53100fd05ee0fd8215079606cc75383cb0366) (q (ReplayFast.packedGroup 6 0x46ac138879d234509c622191a705f646ac3c891b30452464c195930f0886469c17d91ab0f2246cc29d82292326194c138444380de110c10184450a1e00148d28319235608f48d1808b007e4d8a222c4430406134c0378447087a135402a90e3088a46aca8391a500a21e5c8d8852f080603545398229058911160378444888f01bc32c91ab088b0c64a1591a488870a3c0cd91a52a0e46aa21fc2431fa910c61938351086110e61a3914888634c3c8c94429a6fe2302213c7f308951096320842389c646ba210d3430675106e9aa837c8833134c8d7434386860c2a209c3a9147e16ac3038a510801102eb6e9428881312e429e85fe880f126c2509070880b126480944039922100653d840314f6102c53d87cb197632f4202870d0802101a202cb1b14f6102404183150826101465d8cbd079a1384437885f10ca15c494587ff0f8a19c407f440b8f96102a209c405081732ac58d8cbb0366560c1e383c918ae32144178c64881329ec65e83cd0f9632ec1d484e110de217c4308571251623fc9df88b7268e1dd465a87551bca1a446424407978629ec28786a10d62593c62b44058f9629ea201c7cf1971100653d87cb197232ec1d483cd14f60fa40d9895b19550fde32f86ca87df21fc19e40c38cba030a1f2c3a715b90f8e1da8adc879f14fc84c43b7851e495a1ced0930a7a42da1ccd20905de48421cac2fb24090e36372872502c242ea042c43f01090dfe21f866c86fb10fc2844373887e10121b4c43f08150d3621f8406869710fc2044341887e15ba19fc43f084d0cf621f8424867710fc9a24339887e108a19bc43f0ced0cbe21f850680471174011431988b6008a18bc4f700450c5628180228627100c011430988c6008a182c56500450bfe228802285f7113c01142f18892008a177c44300450ba6233802283371184011416b925a066a0b0c16b02c10a261ee828885bb0f7425442cf87b60b3a151d31305450b6638e882c85af0b4c42c42bf8c1222e215cc38915950ade3e580e0856b1bc41a042998de20cf210ad13f042a423200ac62d1409002600a8008852343dc86d428f88aa008a13fce690bc639f4b128c1484ef07343b5425fa25e02bc8f6921d241619449fe425d8ad6008a11fc7810df5085e29e853b22e107768b3853f2425066e8c0853f24c5060e392868d009d00b60168109034e01e42898485009a009406496e70b7206e49c481830b9e066c3cf41a78bd205da016c109005a538a0c1c10902a61e249c4402d821200b41b68182805b0424016818383725a12016c02d0f1206e4aae402d8372042401f813100d64e242e7879f0eaa16e43e787cb021200fc012807d022e04dc17683b903be0c640cd854f2826163c2918183005a0c2412083c505aa098c059872b051e032c35085e92d0211f44d286eb271e0ffc24b863f034e0774478825d042e2e9a0eecb1b042e2c820d3c539087e069c0ee823f04ba32646668cbb18d6097c945884126b65e642b885de84bf217c44a8a830a6e0dd42b8829884bb068c478881b251e3a042ad8dae847f085c11f88f11cda1d0c6cd423f9922319465e83a90d4655da10bc5ab210614da0eec507111e223444988232686231c9a2867723a6431401981dc834f03fc3fd87fd10064a3c47f88e303461c5c64b93471991060e0c1820d0692097c28a419b8ee2060c21885450a2a1bc424a859c8107020c011407ba4420a0c867404f933a27c2008c1a70726335a003c011000e013c31d805100f6549c20e407b80f6066cb4a80070f9e01420cdc8cb000e01442e8863b009e4dcca709371002208642ab86090d323bdc086811104dd01ee00880070062013c31d819b083a538403d84c10d0a014401285d12a1e14ac21095268337001c028863b009e10742e8863b009e00c4a70937108d2087410b8011040a066c15e82b70aae01ec11f962d056207fc29596d5114a06ea11fc03115be4e6c2ae862083b314ac158419b88d210740fb827e8023004431d804f0062538400382bf03360ad446591cb0cce076401c41f7a4320a4411f41d983c214ac0ff80508337004415d88cb0062013ca70863b0cce12f407791d903c214ac08981d9033618841dc81ba80234dc42158031009e538431d821d042e4dc410c88cb002207dc8ec855700f6097400d87470a5a1d243cf425d804a043413741f788d2155c2da84bd09c61cf4139825d13d500468cd804f29c2086431d8557042e0ae40088586826715142a5950e8023013c31d80310212004404b8349062604cc0fb426f84ee09ba15cc2bb069a466a0ecc52b09c60762148d2190e261c54911427f8e7a549c1394007843218ec2ab8217000e09fc9ea858684ff09fc10c863b0aae085c824816722c509fe003863b0aae085c0b78171204a4f5412e4007a6e211a410c863b0aae085c3ad85d5009e538410b863b0aae08642c3825d0352001c9be91d1062509de0b489d682c30584694427180ce10a20d5c043035509be4eb816302ce409a12ec1712d0507360b881cc8497092c0b1816d2071093e91b816f227d092e88881672051083e4958485004507c627a802283a3127cb0641cd82d240e20d5d3930da610620c7c02f0c36117c98c8084823b047408f8cea8183565457080c082f747e485a80f505d105de2418943004505663a08036829b2904530826f1355) (ReplayFast.packedGroup 6 0x47608e8378864b020c18a80fe837b06f402a8a630abe289a18ec1812d99003e166800e8623122c287968127ba557a007c36d0c220afc102800f2bea38fc33e83c286170e6418c839484e309a412f406380c62a341b18a408487186c01a83688403038454941d982225a120cec5cf251e0804a4a41958b9e56aa0c7c8670a7e14ec8bf4133826614fc29d90dc8267440c29e90de825707840ff81d909d9032636c81ba8187066c80b4097a02a0ba48644091a0f60c64831406585f60bbc92c405ba0da0bbc831402f805e0c24147904a805f413c011920680571d6c0284003800640fc0158167229100ae001903f02da05c488b91a30056016c04b402b805e469c01591ab0a76024202dc02f234e00ac8d582272326194c001903f00b601948d28023067e21e497187e7279646c204bc003207e00bc8d3802b2356089c8c9865300b601948d2802301864c5429c8096818700bc8d3802b2356089c8c98653000640fc02d8065234a008c21c8097867e21e497187e70f3646c2017c003207e01948d28023005646ac5108f7300f211bc101816d02e2445c8d180972146126c07c802e812f04240228329004a024c185834328b100be001903f00ca4694011802b235611bc0b891a300ee464c0b69117040601e40178097262a0c9c1a3837d2366223c446865125c623ac1a6834b0abe506a04bc003207e01948d28023005646ac237962880cb00ac8d58003207e18b4032936b018501960328003207e00ac8d58475040603e407b90a321c647040614065805646ac23591a708ea000c81f805b02da05c488b91a300ee464c329809711021fb40328084812f000c81f805b067902463ca91b28057025c09580911182231c950802b0191024604b812b000640fc17480910cd628847b9965b066e186430b91b1235a571425b8133096212f410188f909be090a095c003207e0ba433586450c8e469c8c9846900ee0922015c003207e00ac014864b222d03269d580970122000c81f82e90192464c001903f02da05c488b91a302124c6c03b851901c10326001903f05d201640b684cd288a021488b8293064e0424095931b0322026428c83aa812f024424b8003207e0ba48d280c9005e186c99b928506950246001903f05d219ac04891a5090201e4064933727fa230488b92a1012e464c02c9445031e0c9c97b93d50352428c07990e2812f000c81f82e9012e01e41a2842b262903263358003041e40fc17484810c821062048c003207e0244a8480c382da445a048c003207e46c430c8091012f05c48d140918122469c03c8003207e0ba4234807723260164323965b11824a84a22816d064e445c02692f7035203249ea875b03720142048c003207e0ba402d86450852596a032c0290c9501862aa807e80070184138800308da469c23c91ab0c8a02440329117065e21f444e83410a661e648d840658006010c04b937d00c209c4001846d234e11e48d5864501221084101914900ca21fc463807f1afa155204bc06104e2000c2368091012e0adc37380cc812f018418891b104e2000c23691a708f246ac3228091084201dc8c98067067e21fc46388ba80c3000c02191a302d205bc8a4911700d604249af937d00c24bdc0dc80e080c3468c030816f222e05a48a48109000609c423c91ab08da469c322832f10fa4d7c0ca819300d6010c9be93d510fe231c45180250842080c19382df063a542424b9441084e1a4c06191b30c9e17bcb2d406182de445c0b491490212000c138846d234e4d7c0c9804300d600945108f7300ce01848c990e30352025c1a492f680074694048842104e206748518003234e0c94197887d113a0d04298911727aa3bd4852432f81220cec138432584e210848d2819d2146000c23e91a70ca608a48c94003884209c4192842b00050c9613884732356109430d827127fa4cdc88b88c323824db40c892e32292125c1b981690a5e468c223812e833b4694210820304e20674871832508e646ac87792e311860cdc26b8242864b46940ce90e304e2024421091a708fa3bd411491a32326019c329833f110220d498790b111620c9c14988bf229106762108203093602740488271019611040ce80030856469a0cec06108360ce2048c3ef084202448d1819d229201dc8c9853900060cbc19291a70c9a108a1f7c19d229209c404891a3084214e4001846d234e10e49fc4325884214e4001820304e2469419290a3065e469c23984e3087e46aa197c09123461084138841f1de90c960ce91490122468c21085390006470488b823d27fa46aa0cec2710a7a469c23991ab08da469430d8091234608948c98647084214e4101800309c6090c1bf88c1254205041924091884214e40018069040609c45108f7307de469c239846d09c646ac8d291af0486186c0b786411faa0dfc88b90a3118a00fc0488891004a04348ec832f033a125caf843ef84e214ec29e91b32292110c1a88431232620cc033865307dd110e29e9149084214e49fc8002884309c423d8471234e11148d1816f222e108429d853d088646cc9c89148884309c423d91ab08ee469423891a70c8a4cdc138847b235611c48d3864508422302221c5390a7a110a223c31123611116138847b235611dc8d28471234e08948c9806710f5110ea829148887314ec29e8439236509c622191a705f6))))) (q (q (q (ReplayFast.packedGroup 6 0x92600585d10b721cfc12a81c5078a0e44073806f004a234c3f781b902ae01fc1de817d09b21674295810d056258ecb9b95af1e4a0274350807b025645c48b28a15221904ae0a0813f0e8a104c644407ba2d614fc03d4055801606e44178157059a0ef402a8231036e02fc023405580161cfc41782cd04925064289807f0372055c204817d0c4a1a2c120847d006204ac02a4249801606e40ab8723008d091e3e7800a84270b3412342018aaa0eaa0e5c7cb0015072618b81c9016503a624080e8838b53d416141c3865e002a0d6c03b2231069e00585b902fa12b42f04199a5fe002a028c1a70017002c028414d80de01ac37340998f3a09ba031c36b0f221e5c550400b83320d3c005826d14b1002e00587d080bf020c18a81008017017c10083a30132018c0a681cb00fe070c0e28a4304e20f7c00583eb10be4a2c0e5807f04922a140d481ad12720c1437592f525da286202fc099039601fc03183eb10be4a2c100827300be480c12f405f80be20f44ba42018132018c1f5885f2516072c03f8a5b00160802031c06306ce002c52d414d8386084c04c800b00c6072c03f814d07d6217c9458201049209c641e825f8abe29a2124c00b034209cc54292032a82017a109c0990016072c570937c840308048788a3a8423035441495ec841b54fc07c81672125082e0b690d501ee44aa0f8c1b9085627f407580ef03520c440f1833d29d617c4024891081c7038c094c20b1cd1038e5bc808314ea0c540f885b50a1e06e40718c111cd6083404e864325fe0134021902902520dbc0b79056841b5a8ca9241f194ea39640f88e6b03720adc6088353025237141d683ec83e329d41f181f084171f3c53a41f1837230420f1c5290ac107260f88340837f06fc18482e924d106fe83c819b20e50696174819b209d05d682883092429052e934831924a5051e18482f1051e416a090c1211fee0ba478641218612066c78940e187a61f02059cb77173a03845ab82b717360ea402880b316320bdc5b382df06d604849459031288e0f6c5a187cf0de615b2090c0e116ae0adc5cd80b302ea2c62070c0e117361f2c02840e196ee25645c940b3973a0144070812116ee0f34059412196ee0d9c15b8b5681c301445bb83cd01c22d9c0dc8aff17361fd45ab81c1165e28243e7856c816706e40598afe81c301445bb81b915fe0d941e380b38f4e2e4a056c5cb03a9027e1e586d50349024e5cd8b09015a2ce202fcaab00162a52023c0470006144c23e89670b7205f402f955f209a54e48f5841d0b2a17143e7938680bf000c023851308fa01fc0ee80558c4a2722023c68b0007000ca358047047a0d1c0b7816900aa51348b282ef22cd015689482ef224d000e2dc817d04ba0c1403f8005061601bc1dd941f0116504406c80412e6e000c1c4804b0a2e134426786e50042051c2a4822504e20fe412f404b80960a3c18c92148097481c0cd9208808f01bc3f7941f0372022ca08823d04525cdc010838307024e8c2a683548057504402f400b833209cc07081c507ba0154049802b008e002c519402b838a06643e885bf07820db41ee817f07ea027c0df80b90166012c363803905ce00aa059c36d041a0aa2015c1990fa207142df83f50d8e040c1e087a906da0f740bf839f06ae5b3c0d4820d00721da45c4911f04f617f4290802a813f04c40e484f8808f01443e883c10f520db40708273008e0b542e380b310ca1f8404f81bf026213e44ca835d0f1a1a5a04fc2490bfa0c5404f4093833209cc07080550c4e5b9c0e287d100a20db413684ff040a171c0238289016608440df8865062a27b43f0809e80ab07141b680e100aa024c13696ff09fe08142e3807f0166217c945814b14d2048451d414b8b920f340de87c50eea1bac14a40b387d20fac1e683671475024e0cc827301c21f440e28a43013a01441b680b3008e0b540498083062a040440188e3013e0904124820b103d024e0cc81c50d161f4452183c10f520db41ee817f008e0b54049405583321f440e28a4307821ea41b683dd02fe02cc023805500fe052c16a83050d16024e2fe8241037e078c00d80930692084a0f1c3030041052e02a85d9033209cc3e881c5148616fc3d4805102fe0afcaa0814b028a14b44bc859d0926084404183150a420e6a059c1990fa2071452183c10b7e03641fa80b306060db41ee817f060203ac10982dd03930b940e441bd8b920f3494193be833f10741074199838603840cc81bd148906660e1819f145a070c0cc81bd80aa06d62af807e833306643e48a6e833306d40e1805112b2067c53487f5037a0d9c1e68a9b0746172449c84c30d0e0db433786eb0c9229cc3ba87770dea078c51782d32e7647ec53e85af03321c9a0f1c56303c629f435085bd2c6e546c07580e501760b720dac70d05a2106420d81c30e1a0b4420c8a35036a29a220dca851b1629e220cc26d03850fbe85a91f901ea43d21d5c30500fd085e3c981dd842e07721ccc5b528810c5e18a83170e510e56190843b228d0df60418a0c86c71344365434da89a41c21a5d2290046415a1a3d1f505de47da1a2c34520ba0bfc924434580460bbc83243418e520c5c2b6433d8a1e2b4a19dc54f0f2205da19cce590b5a303a197c5e9041d0746afd8764826b20fc0e88134865327641bc86b3159d0c9e1d383a506f1) (q (ReplayFast.packedGroup 6 0x97429a831924aa056489b40758b82071402a80010c521cbc0e5879d0dbe0b6434a975900ea073411d806f296a16742a2941f0041073603a82b5296a16742a281c903990b4602a81ef125201420f8c14703de08ec0f8421582de0852163d41904bd051e0a38344857f069c4bd41ef857e066c0f742bf857e0bc4147924a857f0afc92742c3858648a2162c1cb17490b0e18c9234857f0bbc92e41ef85f60c64924419f83de4a640cf41ef83de5afa15ec3272d79067694594470dd60672029cc9b00a6325a15dc22910bd052e0a5819b076d0ad61a5828f06124152157d10505d2407a0f8c1f105e20a3c90241f1a41e0bbc903400b83e2002a0f1c1e300150aa61cc800a852f2b4c00540038006002a0cac195001506760ce800a852b0c4400541ab8356002a016c02d00150a36972800a85131fdc00541ff83fe002a143c8f100150a1656d800a84f70b1c00542758d7e002a139c921001509c6441800a84db13b4005425f8e46002a12bcef30015092635e800a84671b0c00542298df2002a113d73700150876a93800a843353ac0054213a6e6002a104c5cf001506e60dc800a840f146400542018a1e002a0e2c5e70015069e2f2800a825716e400541158b6a002a074c00b0ba20ac418789b681cf002c28780e720ea066c83d40e78016143c174830924d5037e3d18e6c819f0a5c5c140578016143c2e886e9056613b2029c05718be033c02940578016174406f842b07e21c1cb7c82b100ae103400c40df8016143c58a80df0192314206fc00b062a0ecc3588083080616ac00e87b70dd62414adb9526819f002c47f870d0f5e1afc5df8403275a31c42d5850f162a0a4c37980cf062a1b6400e8c50819f002c28789fd2e2a033ca75964f12f2064416a806900e2005a067c00b13fa5c541f8842b02fa5b742a0831127ba4cd4ad7807102a6163c1a1802c80a7002c2da87af18be1bcc1eb870d121e2374901935b0f8225dc2b887750a1e014c2c883f12abe261cb68840b0a8222fc1b681bb005a56ba029c00b0a1e2c5418a801d0e2e3144350964f0375011e370801f8c5218c43cf400780161f3c0058047041208142dc817d00a6001c00f878b0c4a18242e882b4803f002c0dc8047040a001c0ab80530412081c00f811b27fe2d52018d3ff04dd007e00585990b26011c3e582cd077a09540db92c7051a087410d86950dbe12c40d3820e800f002c029804704121f2c10382cd0e7e0ef412a8781019e007c06f8007258e0a341e19448800f011c0298209019e007c3c083bd017e001c09581c510da1e44074401f8412081c16683bd00621bc40db801f134e18cc19683971366153407440df8016173c1de85b902fa16742c4865b02365cda067c2070e7e0ef4114821b011606dcb52886d0033002c215801880a7002c02382090f96081c16682050e7e0ef40dc85b902fa037c2e780e7019e0894114821b0f3e5a9402986310a521bc44c840e78016173c2dc817d2b5e269c97b865b04ea1672067c00b01be173c0238207059a1cfc12a85b902fa001c07380250a52154c2a784d107224bea03dc5130015001e02383bd019e1a2c4258177000e01ec0db40cf8016173c2dc80470f96081c166873f077a09544e38001041e087434196a500a6033c36f40df822a037c023821300aa0802109c00b022a037c02382090f960ef42dc817d0452086c3cf81b72d4a18c405f86df0de21a542b44201801606e410281570412081c16683bd04aa05f424486f103fe09bc109820f109624041004213938e5424ae84115808e0ef41128219044e06dcb5280bf022a01ec1074115801621b43a580e881bf002c0dc8047040a055c103873f077a09540be85930b2a095c1cf82bd05761cac08697372b5e01ec06f8225044e070a06fc00b04de08a406f80190115037e3ae80de80ab17a40054047808e095402a811504660b341098683058a0b043cb8791071620341584233801604542e78055008e20bc1de8255037205f4119877f047e20c4124839f055e097c08687c684bf002c2dc817d23b21582124c00b105e06e40238055022a08cc3bf85950e6108ce00585cf0b7205f413796bb0bd214a44ab833a83d7323c3578c96838b002c2dc817d12f5045602a804700fe169418240558016011c02a85e9022a1e741074115801656bc1de807b2e6d015600582cd0e7e011c1de8255037201549ff8287051a08cc0bb820f01ce4dac217811500490156005851300160b3402381cb077a09540dc93ff050e4b1ca73823301d2091c287833511d9011e005873f059a011ca0c808b00de1c8c0014047801620bc02387cf059a1cfc1af80e70396021c34580250482015408a95af11950456005803102fa04340ff88ca80ab002c0f580310a2616e416685d1077a09540dc817d08fa10ac2168157038a0e2c02a93ff021a4b1c97f899080ab002c1de9737022a0a14295812a808f002c41783bd03721cfc02a80472d0a01ac084808b2e6e56bc289842b128a01ee43688cb2d49011e02a873f094a196c00583bd2b5e5cdc02a882f059a095c4d9806f008d01560058255105e0b3439f80e703960ef40dc85b902fa055c02a806f0fde234c0e2808b004a0e442168249058a4764295810d0f165cdcad7809d078a01ec03f412b9e4a27ca03dc02104625a94350807b0256489c8b293fd2219) (ReplayFast.packedGroup 6 0x82402a836d06de1e742c9859b0b321e6412389cf00f200dc05081c3012a030c0a58022812b16642cd8593097e5dcc0248094818716642cd859303fe030a079c9dd023a020c81440c38386188412381cb039208d40b2827b040606fc04182f92051028603c823711a608c40459411283e4e8c0dc8171098e07240838a11023900de2c985990b3600dc0ff8026806f08242c98055139e01e43cc879306de1e7401b82370142022a01bc585048e072c0e180c30392454426d9313082e1f64157825d01b200da061c5990b36164c0ff4037852203dc0df80c30e82025c10180f3006e40a21a1ce13027a326a1a0c25d16f10cfe02485a6811302240438024867b073c1bc433b87b20a1a19ad71f14cd0cbe3d5852b03fd0c7609681fe84270fec0aa821306390cb68fc831182d245a2185d3432542194c1854303874e0c0a185d44502820cfa058c7f1016101160229300861301540f74307a832039e02180e6845f07dc2e0950f045e3eca181c3b51cf903e68b5871322dd03de31180f9210e03dc80d430187d64aa435d42ff84124f1c21986f113c10bee08a803907865e1a17bc3a9074e30220d2c8e5243505d60d28174854b1bc42068000818b0314125418b83720a9412385e3079a0ea40d98bf52d7a16cc430880b0fd6062a152c24705ee08040bf83a90bc60a9403f96bd0016219418a808304e600043ff80ff020207fc065809d11ce1b1217bc1b907522bdc13a96c4854b0ea42e483cd020a06cc34896bd28c6217c430877503724a2c3e286eb05ee03bc10e82a51b650bde6a6827517b90bd617a8dbd1b9a31ec17e8e0285eb091c6e68e030bc60bdc17d8bfb05e20bd217dc1b918f659c46ab8229000e217c5578cf285ef380c6e685e3079a379caf08bfb037231ecb388d57000e33cc1b6850485eb0e9c63d83cb1c065af4af0885f0452379a178cdcd03722fec1d38e032d7a218440596a11bdd051e23f814685df40dc14540858c8e133495088c12cb6186430e879922b1016632380592cb6476c04242e980aa47e2173c1f507d10b7603c817685b330ec76c8ed70a363ac2096c10d025a4d7c022819885a750c40ff42d198520e9c0de8eb085230a44580409381260b441c980a7185d0b4604983931a4d0b1e0958872857f17042ce42b5aa1e107214bcc430abe30ea148cb79174a2e9c3fa8b58851f44040b790d6847b01f410741f18b6616bc61841e592e22bea0e6c75b08da226c1ce80f5052107160e2853b079d071684f853d218d06de30e81e526120dfa0d5c13906ca1bda0d3d12b01ea43520cdc1150991030e07a80f7018503e631180f501f240820b3c49f0809058e08a942882bb00040ff40e7a8220662057c043058d01964e090568083010461d402380460bfc032402380460154032830924bd0196011805520d20bc4838402380aa0194147802320e1024608a820121010196032809101ce080410c829700924c9c05740e780aa0244073830924a1039e0488065254a02be18492668123019483090770c5a10543169753043101961749061033641c4032907d04022262032c19b20e23c5ca5a8065015e080415f830680cb066c83887410402454482187d9205a14cc01b405b860a016c04880e702c6498c0ae806482c70bec18c924d02bb010c045806b00c1039e073906d05f641ea073c2ff05d2498a048c05b012201f40ae409180b6058c073809082c7016c03788d3283e058c0b78167046e015402541718332009a0b3c05b03560c649214163a2860c6489c415d80aa0572048cf1d00b6024478f815d082a1f642fb902f02c6069c81e415d82ba49ac174907482bb066c184907a80b70c140b3805b0402122c3ce807f086e0574314862d0511016e3ce805a82bb057402dc05b05fe05c4919405b836e416402d816f089a40ba0aec901296a059c100815d036e0454051854504ee09bc147830926d6418a0dbc167036e50440458043033106de182806b00de01820b3c1b702ce196411d946b047a01bc34181ab283e057414794b5038a44c40b1816f034e45da0e2d23d02de45020b3c167254a07120b3c1b7254a059a0e2d063051e015483a41a7834e0d8a0b3c30501060c24011816701ae49547f38fe522fa069c26841b7836e071417f92a500b50716836816d004644ec00a924c836f51ac11e81ab05de48cc0b4816f2306513489d41aba45e05a40b7917d289a44e20acc327152d03160cd83090189052ea878026820f44dc18c913c80eb1abc731404198661df4602402780aa009c16892a503e1009e013803f848e0722013c0270f7618c403a81c500aa00fc020806f1252052c11b8735283e022c16186df27661b9406c816f02d218240dd91110352041a0a5c04100de009c3dd824728ee1b943cc967d0115010602a8075008100fe03a80550082009c3dd806f087a091c4cf4027848e00fc2fb807500aa18cc107806f087a052c31a81c50392022ca0f8203004e072c37280d904ba1e4c3c489690376038c16182f506ca36d201fc24700ea015401f8041aeb2083a01fc1c900aa01bc0e28001007e0d6c2a6953d094a504402081cb0dca0564ba78387036e52aa0acc6df1f02264a01fc07500aa01bc0e686df0dc60efc0d5808b004f052c0138041007e05620e6c06f0c021a54349843d2ac25064a0f88d3004e01040a581598406))) (q (ReplayFast.packedGroup 6 0x21bc05bc6a10419012602480b7174d03760e58bba8093091c2e0820101ae033c2b683cd0b9203740dc8049064e041407480ef28061bac7be40e9964a2d1419a8af48093091c06e81b901ae1724067856d03960124584800f0752041457a4049848e035c2e480cf0ada0e9c08280d700921a840078b4d15162d12007c27301de55040078ae101d1012604882190092099413980ef01d109962af8b4481bb035c17584030396091c0678265161a17241e6856d16420ea40828b0f06160f9c1b28b1305b203744f4430b848e15b42e480cf07520414587886104ea0b645784265848e17241e6856d074a2b5c0de810510c21dd43be8b0f11fe2c4c0e582650db62c82074c5c10402500c38487070916139c08a842f064652d40c080e907860bb6206809085d706ec12380cf0ada0f34114885f15ae23f406b82eb05da213c10686a1050a032c8cf86f3168a1aec5a642ed848e15b45148b2485d7035c06783cd0452217c56b82d90abe2cc216cc0bf059d0b4617282c6823f06e458040c984020322067c24703962e0416880d7170615b40678b3f0de6480c175890f162a202c0dc82d915f5033e12380cf03962e042b682ed02fe06e457d8b79127a047c0e786050d622caa176c0cf03962e0c58a822911fa240c34f42eb85a2035c45a8b8285a32e0c16882eb06762c52175c00b05a3080406794b500022de40518b83039600343c48b810b560b441768b3f05d606e43ac893c85d7091c5c1856d162a06ec2d082ea85db5bfca388ab116290b4612380cf170615b437586f304da0b4459f40cf819e2e0a175c6d91655033e1a08b63019e2c540dc800b15f6035c878890f04ea0b8e0e58b80819f0cec06780d685b355345bc42d787724c12168c54528e10b3e2e18006858f17041cb86aa85771704170831a855f284c0cc41c38f5e070a151c07b0b21019e033830a8527079c1ca429186da0b3a051c11501450a1e03d896084d301ec3d0426188fa07ba125c36f05c5090e12384fa843f01ecb0e421b80f64b5210bc2070d810836100964e84130804a2a41e5840250a20eac11524f106060c0832e81b304ac06c41d1875a23da0e1c2ed06c106be6ac89d51aae06bc6a64003800600ba0dfc1bf07b20f2c5c141bf962a0f3459141a192b22324200413982720794059416780aa432a09ac215026905960b79110829b0db40ab414b86ce279209ec055049504be1238729025e32cc65885c909c2518c1d4810510c21dd463188ff13ce04f49d68c74825f072c0564041837205fc0e58247029604bc2af80408297157c757412f839621741238729029616ac4ac812f2d1a0484430880b2d3e0cf45fa414b9d6230a416887f50eea09946ef413d8166072c20180bd1d5d02b609e8cb3015a38b209ec5c9027a0ea465881d51c5504f62e4853904c207d40e88691190504be1e680b3048e072c2b98c310e523b14abc8d29292e073c6f4412187d25bec93b83a7064e2fd40e78c02823b097461440f780aa067203cc07b00f103ce0668e5881b71704095817d02a20c349cc8493261503361ec81b5050e0972062c07b2c5902966078d6b1a0e02cc126813906721b4201dc3050d16157c0b480c509fa029484e9097066e186c46192e306d200ec848822d2125029627e80ab014a126c8b2917b045a0cdca77914c818b0c14345855f02d205bc1af80c5015646148bc8243035a4b8c10188c30436036c8b040c5a13600b484640c384da122c10085c109ce04540bb81470caa18b419f803927c2132205ec1a10396091c1e580c30752031405e8ed703665d9c758885f10c2219494787ff0fc24dbc03f8275040230ec06686eb01e627f418a86d90e2e1ac469940f38196138c0d18137282d033610e83f101960c92062c40307525d9c42f928f26de01fc10495590b264a2ca2386eb292a032c02a9560818704f41b280c31daa0bac76b40c386ca0f2c1f581d505fa21842b88ed911fe25bc8c881b31a661a84758821904ea02fc61d40bd879638d47198e31075206ccbb382bb1c4502160e581b90806037c9b7928f103a217c48a875107521d92020c0a1010a14e4020882b0efa2e9c4ae8e6c81432da46028e331c46146c7184085810a0b645d34085810a30446148c391e6230da042c0851cd239ac72c851b16f102161d381bc807b04ac01e407993f2587202cd73902ce4064203906080530db41258793041e54240bb803703960334123804b207246148c593ff0c3200a410f81a48053426c014800d22c201e4115820d00b101e68b08647001a091ca5382032ab61874042965b0526230c16a882329f5012e0668a1f04c22b3409f814112be06cc6444037801a10ac373400d8f3a003402a8177006e01fc0f78043011601ac11b8216806f1e74006805502ee07bc021814d011500361d5879d00aa003411b88d30095003601b805506de08243ce820f02420034026865b123e04ac097400d80f201543ce8121006e08241b6800d022a56bc0dd879310ee00042ce8527012f045421a843712220f0c05e84c8801b083c1048417086e0034024841505460b5c16681c9270e092c77784ea80f301543ce820f006e0db41b7807926261f64bac8023007e083c31082090396080c04b824b04d2151416380f280f3045402a879d0242082401b80010b3a15141b7820f0b124c6c3ce80c4806f) (q (ReplayFast.packedGroup 6 0xb3439f85c303ce0dbc9ff831b2c660f82011c01d048e072c64c8053036a100a00ec1bb003a091c011804b1aee0f5401581cb0d163a0473685ab00ea344cad7820d050a26141b7802d052a06d203ac00501aa1ac41d987b711fa4a3c420953106ee4e52025c0052ce200ac19d807f0abe35b2015c48b040204ac00686d9049206440f94023800a008c02596711ad6034c19d88fd001a072c6ba80270b5e1abc453962700561ec46698d4903221d54149404b800a008c7318d7701aa012c12e8e6c809700142e08d7700f610ac34581cb018a3a0404380d706e1008e00283d500fe172c0118e631aee13f406a837d141a29c403e809d015601ec3458d1302ee0ef42178227271200a413b4023800a59c47448143102e20746ad88ff122a55243ba8d6b00460c12015c5af0d5e229cb1387b119a609f46a440239bca072c3aa91c31ae9007600281bb003a13f401180f31cc5008e0028315004604ac24583f113fa085c38484dd0d160a9400c402380fe02e4002807f062a008c2458217027e585c375821d03c20b941b696188047037c03f401d837600ac011807f003a122c09f96170dd6087413680cb01da0c1410b842d036200142e0848b0b9a0f640be812b2a66034403e809d0332086410482a5056a084c086813c804701d400e817d0256008c02a804b0a52028c2aa955f086e00344bc81b1033209ec021815e81471dd42a1857f2341012e2e085530eea4684065848b0436247a011c1372c2e5354375881d122a55243ba8023009614a49cf852902fa0004051404bad760872011c13729aa207448a95490eea05440a48979067604ac0e580230d420792015c1bb00ea00740e5804b1a263a0435880e10f123f640a480e702a225e4011c02307060a42011c247001a04ac01582270046011c34a805503e5039e1238fd903be1e24103836d0d1637940169479049d038603f80b98abe39b2025c0b91a26384c3588e6d1a260ecc1e885ab0f661edc6e788fd01924a3c0fd401d80ea012c7318d13003a02e60e58e80803b001405585af114e236400e88fd120a0dec375928f0ffe54c407e805f00fe032c10f404b80ea012c4818247039602e47308dc301a623f40e140b9816e02e46888ce52c4e23f4069d28f01ee3a2403f40b9800a17341ec80ab1216034437580cb06da08142a396188097034c0e5804b1a0e381c7308dc307660bcc0bc8e58809702e40258cf519ca594c40a962681a70adc07980b9009633d40a1807f06760974684404b800a02ac45388fd120a4a3c3ff94d50096017a05cc0051c22344405580d2816f1acc468407582fa001c0e782b7017202dc03a80f30d5e1f7403f833b04ba39aa03ac0751d0102e616c80b881bf157c06f40b9800e05f40e782cf27fe015405c80dd804e003412740b981724ffc15b804b01c2055c21580dd0fbd03868c3828322d1012e12383430676012a06ed68506de260206bc6eb2731034e00281432ca601fc40d833b0ffe017a067c31301a61ada059c247000a578405940cd848e25b400240b3989206cc6254099874e1a8c12d4005800a035c066855f16f101260268098800b015406780cd000a14a4024833b08562c5499881a903a6557c039c79112cd01260668340800b039c06e80cf019a001419d842b273e2c540ca80730eea2d8c37580e0800b091c02480b30ada03340e58b810d5e039c02a81c9004e00340119237289a01ac00294110429039e0668837068103761238915103a243c47f80cf019a0124059856d026e535458a81b915f6244c17140cf970603360e58247019a033c1d4856d009202cc53589090fca0374bb3840281bb033408f82470ada012405980cf14d624243f28907102203340c288e125fa037405081c10c190376123856d009202cc0678a6b12121f940f688e1263a2c9c5a8882f1679033e5d280cd848e15b402480b3019a5a84409890914d6202c43083a72d7a2eea066c0cd048e15b402480b3161229ac48487e51232553c98e8af915ea20bc585829f06f1033606780cd079a0372066c1b9019e033459040cf9776033c06ec247009202cc0d9856c819f06e40df40c383ce233a04bc247150e4e04130404981ce091c0618097019e03741e6856d00920804074829f10be067420185bb03962c82074c0cf079a2c3459382291179039e061809701ba01241238201019e0f342b682b72e460fa442f819d08062c842dd8b0c8193170415b848b077216340be81150192095c07385290e32043c48f831f273d039e2e08201091625e40f082a68193091c245858d022a0644093838f033207940f093810591030e061809701ba012406481bb019e0cec427820d08062c8435083008193025c06440c386be091c04b8049037656bc05f820d05b20664364828504f6261414a89a10059025e2e08049022a05fc0dc848b0402002c139891f0a4e14a409680e906be092404b825f01d6074c07380c28493091c16a8587004201ac073933e81d3033c06e83cd01d21e9c12482c481d3170412381b902fe0454024800b0916247c0968273019e03741e6856d16022bd41f5885f25164d6c2b881cb16125a34bbf83790eaa25a44ac8af681bb072c06780dd009206e45d38b0b2d42246c405875910c223845b940dd974e06fc0748b3b048e15b406785bb01b903a65d381bb109e2eec06781bf0b56) (ReplayFast.packedGroup 6 0x22202bc261081a1554423904d04461b12019c07100aa0984206896702ee072c03f80330f261e34034808700ae226c0e68021011a0b640368984811b09840be808d10ea0cc43a382a9012e08ba046c1310c42261408582412a9606043764057811a56bc02b408d82ee021c02b878d0f2605f409582d904be03c4b8a8985091e0b1c8a34069a7fe02fc02b8020806701fc130817702fa04ac03081dd006607140cb93ff096608b411b82bb04921e7a019c07f02d603d40998069045a33c4019805780ae018a019c033092e061413182d9115e03c4412808d01610426345801d004606ec038879100aa09f403081090c260aba084c01d004606ec038805504fa1e7413b4061831e0182038c17d02120004100812502ae01c40f7897300a101c60be815d0b2601c4309806b28220a32038c1570396051c36c826d04be2a1c038833f02c5055e000817d02ae280c2a281fe82af0004092c11103fd0426103868b053e04240888125041e103415182072c59049614f81092b5e0444345817d04b2234c21581cb040e01fc0ab836d03fe011e2cc87ad05720a240db815b008e0a043ba829b037a049463e4259840e05f40958261081a0964151c15706da0a8c3d6861502061e7a151c17d03fd096688d8259108e123415f429f840e1a2c14e81cb02fa04ac0aa815312f21e242158261282610346f2836d049200b412b429d80d60b720dacd4d1bd206d463a424783861e7a0d7c9ed00c503de15582ad01ed00160d7800483130624002403b8076001205ec0bd0009028612380a0812b170404a429b85ea001214ac5c105690a4e12383028523091c177420b84160012142c3e50009069e0d38004835706ac00241cd839a0012108c2110009011e123804680bf017c002428387de00120c1c247030505ee0bd800484ff091c1c6427d862a001211fc5c1047d09ee123827e8107020c002427187260012008c011000909ae1238328809f091c0274265848e2b52129c3ed0009092e123828484931704b6b423d848e239a11ac2470e49075e12381d68453091c15142238b824f8210fc2470d59085e2e08718842b12ac002421387e60012102d5e1000907f6123884283f71e1c00241f3926200120f6c247270107ae123823483cf091c8ef41e1ac3e00120efc5c105c1074e3f18004839346fc00241c38b820c3a0dfc51b000906de1238760836b59c4002419faa4200120ced58300090656a8c800482f31704a8b415faaf200120a8c5c10d31052612393c48287170447c413f8b824e6209ec5c12675049e2e08872814f029c00240a98152001207ac0f50009047e27e8004821b091c7234101848e39fa07fc2471dd503f61238dac81f7091c76b40f78b8213aa079c101000903b6123870a81d3091c37240e7848e29b206fc2471c89036e1238e0e81af091c76a40d5848e30da069c2470bc503461238d0e819f091c67f40c9848e350a05cc2471a8902ae1238c148147091c6234075848e3122031c24705a9014e12387288057091c73e40238376091c002801d004600ac39480630096014c0e5807506763bacac18d4480eb072c12e8005048e02f476a406380aa001412380230796072c03a8eeb1b56173417e80d52b3a25ac47787bf233e468440d835f06ce0dd41d286eb0eea21142f1829b1a86079c16f858103f2018cb3396cf06b2067c1c880db2ab901d600282470e52560c2d783a907960fa4abb885f0eaa4a3c069936f1b5a351403f80d5077a07f40d187bf026e1e241b683592abe1e7c1388223000500ae123801d040205f4095802300561a2c03a807f00a604fc4648263017e083402585e304120a14b8a824b05f64c5c296863f085a07fc4558f21036e288a03ac2470b821a2c0e583cb06760fc44fe842b003203147758ed72df2103404385ab05624dec16d82188057091c10081cb079600ac36c80530192178cb7d836710be034c7758a011dad014e1e5807f0bda090a011c2470b8201d408a8ccb039633240dd84e110c223fc42f928b0916008c20185ab12b21aecabb85e30d421d541dc858d03ca024402993ff0eea0c7cb1987c105c209aca0a40758376091c0028ccb0e52072c66484e110ca1ffc43088ff10be4a2c1d48023080601d405583172ca202e405180ce817300141238ccb0e52072c664958318b6138443088ff075202acb2884030b52008c43783170d4255dc3aa89590bc621943ff885f25165d5420e80b9019f03ec0658079036902e634080ce815700141238729080616a40e58cc90046560c62d886f0d4255dc3aa807512b2178c66584e110ca1ffc12e80ab2eaa107434080b9019f01f406281b4817300142e08247077a040407f809d0196089c1679387131902ae00282470e52072c664958318b6100c12e80751996028c002824709c221943ff810101fe027406582cf054606d2051c07d109501d603d825c80a70dbc3cf868b264e0242011c247079a332a00ec01d048e325c73f8023067601fc2af8e688047091c12e8e68803b001412381bb003a263c64d8023191e13f4029804b18be1bcc1eb81cb193207ac2d783fd08ae4e9455f91d711b623740658375075e01fc2bc928b1082094c44288ff05460a743e084a30f625bf40674053839600146478c51015613f464c88a713de301c482866b07fe1ffc02f810100f608f2025c007077a)))) (q (q (ReplayFast.packedGroup 6 0x25a2021c27510c2238498e8d6703823562014c1cb005203fc07e931d0426218413a805280530e9c0e583cd2d7a08144308053101609d4b5080d68037000c0dc88550396006c49f8c4b01660fa46188861022a122c47f8c3b12b216ac5fe964706de077cafe401b800601fc2e481b910aa072c01480430146039c02387550b46006c0694047aefe16ac06a404380fe1724014804310be4a2c3e187750f8a1bac0e581b902fe4d6c5ef8beb07ba06cc5f28115091608740d4836d05a20d5a021c1cb03725af4b7d84e107d60dd417b8bfb01462fac1af868b253e16040168896807b557c0d482288077047c1bc8271057a1acc4308865110a1ffc3f084a700be03cc38d83ff00f601f4335820e80730f34b5e85c91eed00de0418064806b014c06480a313a65c841e6823480670ea40e44031839e380a014c3650245001e03a80070219008e1e38365036630c42bb8eb0803b3b1472483c70165006e4ac80d50fea03ea003c3c706ca07ca002c24d0de64a2c42092030f820a8403f8775019609a2001c055000606ec00d801d0046072c002835f0f261e74003803700fe281c01488d300ae0182014c03700fe072c1b68029023e02b2003c79d001a001c2088030800f1e743c9800d06be072c01a8007023e031403f94e5140e00f2003c79d0f2600d40bb813706be0fac431880710ca1ffc42f928f0f3200340e58033000e10aca7240078f3a0a7401c83bd26fa089c08d810f02da0ef4113800702fa3d2c895836d04f100e63ce829d026e072c074816d007244fc1b692f68073013ca6a823480670d7c0b980f3209e045c04e8257044e0ef41158033040500d6469814d06da076488d403381d241c483982f903d50016001801b0046001413e8083082e0066026804300c9001600e80230376006c001800500321a0423c80490839006600d80031196007401181bb000a072c01a819103265424026879f083a1dd42fd85f70bf218cc01d803300721e2c07682d713d600641b3811f036900ee465832d052207dc08f86eb03ea26c4173885f10c24a2c47f87c1046a1d34762403980661e2c16b89c3026100d6465812b02fa09bc01088d31392268c11085fb0bee17e43cf832100661e2c4ff8227006a001c9c595232ee60254163403581da021c09f403384360a1c15980ec800b072c09b868b053a00b446580310c6618dc3cf8775000a0c843128153006a012c0c18033049e47f40b78266806b5c5c114403392be060c0ad9773049e2b643b280f510be0a3c94781fd0346052c4f540058f3e1dd414e813703960b5c1a8878900fe0554122807d000a089c1d083bd0306093c56c811f01ea0ccc01e40319392107406283fa803309dc46980610f1a0cb41108019246a45d48f792312476019c3a7401986ca05a48bf918522c2462ca78930e800706ec00d801d0046000c018803304c210ac00e807f004606ec00d8033007200640188261041e01f40e58047045a088401d8a07006a015e08f812e806b0fac43287ff246a074c8ba820323de48a4079805d011e050409d81c70c8e511401a81da8077007401181bb003600cc01c80190062000c02b803b02d24ffc0b240578396047c097805702d2157c2e58713013e45ec0d691528077083c0b49179230a45842af803b0c3609441b9405786ce072c056812f06b205a4b0b878d05ae37a2023c07f00420644023831102d203e427181cb023e02b49ed816903ce45ac38a916c808f5b04271828280730064018820f03961e4c01b807f06da08dc056811f03490066018826100060064215814c803300c4107807d04c204ac0e58003005a00645018111000a089c0938381070a0ef426c84db01d207dc11082cb00c5001603f809d115a012c4c088a9007203cc08f803d11920844002403d98ea068465840398ff61ffc947886526de5bec1f483a918f500ce00e80230376006c03d800280631a2c001c27d00aa00c4041800d0396009c00180650322097402c8403017a3aba001c23b000500c61848055001a072c10782c300de284c1b3941f0116095c06c81eb01b9006e0dd8023003a0154084801b0062083c1308a1302e2131a018c01b001a015436c848b003e234c0ba806301ee4dc4122401f815e014200dc07100aa00cc0188039003e10bc258817d025600f400d846d018a10b415281ff0a5a1d1c09e879e807b12c4260840d081e11b40e5817d02560bfc01e802504921e7c32b81c3054a060436482d30f1618840d78020803f01c402a8033007200c40e5817d0256083c0378199032e4ffc05f84b512f2087c132821700fe011c0ff8113003e1e2caa5937b0479007e25a81cb0f3e007c12482bb045a008201cc35f07d6217c945928f00e200dc03f87930f3200c435081cb1bca4dbc04283010fa900c601980710396015401c805700621e643c9803706de01fc1f5885f251e01a43758163017e056c49c936f1bca276a034c12b03ee08e4206842d091607944f9817880af015c4f587990f26597c03486c52af657043a9840f02620e0c1134069885e25e202bc6090c0603b40b1842f030202ec0d8403980e2072c0be812b06be00c42fd8609047e01fc1068219032e4ffcb00815b00721e7c245813c80731dd408181bd0ff100c6019807100aa0bb4216803903aa12342368031033500ce038805502ee00cc0f18057016a) (q (ReplayFast.packedGroup 5 0x14008800d0abe04a2008c55f1a110036005807f0372011c005807f0396057c021400982023064740815f1a2500160dc80ef043a1bac139800b00fe0c9c01c80050012157c699400981de0874383827304be002caa081b9052e002c0e5848b022a05fc053815f0ef2380c1b7868b005a0ae4b198143048d00162af80fa8003000c0dc800100c60024002800d002601140084013801604540dc817f0352030412f821d028a10b40a480ed1dee0542008c017004212bc112825f049608c4a538090801b04540e58063037205fc10c8199041207b41258265081e1bc413681a9052a234c0968016800b002403d81cb0006000403181b9018e03a40068013022e001485d826b046a159c0c3880b10c25af400882f3023e3982008c05303ae0342002c1cb027209c4049801110ba014c1e48a8310be218440592ab06f20014618401380f606e406380630026008400a81a9034e422a009c35f00f600340e580e90372031c031827f002601fc2e4879d0032014c1218271217609ac0eb849d03f500660748063023e07dc37581591cc20bcc0524015804204dc0b7817a802700f4114879303520082006c1cb01d206e406380632172485c09c8271012600440b0826b00a6057ca58809880130004031800d001200fc174816f00aa020c196912b289a413a004c00d000600040318201003e00bc0ba862d26d6161a000c0030036072c02a8001037200640148027006e00240288015028d0026a0f80132caa030c0044037806e01bca0f4037807e020c00681b920ae09dc0d488d5060a097402d978f00fe411c0a7832b014100a60bf831c80330034000817f003200fc0ff801f04de06a412f821d0a8a0fda00fc01f11a60aba00fc25f01d60c1a00cc08300aa0034012802900c21e441308019003e105a014c00d006e234c509806f0332022c01381e9051608ec1618ad106320202012c00d00aa00dc04181b900d64cfca0881e9003206640139573026a0a2c11d87eb020d006e03d8003003610ac01e8229035203ac07281e300e6009200dc003037201fc00d8029008f157c608402980fe072c0708029052600ac0238053032a2024409928b121243c48e380db0eaa168c13d4047805608cc945827b21e2070406d4029839600a4021c55f1cd500a60df80291ad6480c487880b11fe4aaca9292fd29b6471c08b809d1b861a843aa9598805308cc94590f12406356c6b696250382352200dc07f00360e9c0148043079a1724b5e8105040a218440596a110c2011c13a8d86808f072c6cc4043874e072c0218daf1506218440596a11db1010e2d981bf292e010c6f485591b2255dc12d8755022e) (ReplayFast.packedGroup 4 0x6ac08e8173014e52ba003c0ef037205fc0e5800d0012002c020807f2dfe00440038ec480230f34090928100f1002e0298e611a0e303c179819e8013072c07480c704e200240058011001e034428f80aa801f03a405b800e8023344401586b3001f047c0b3400b83960f340058035040a00ea005c3cd04e2072c0ce85af03660de40c6824300162022004c27101d2031c11a800902ce047c05c819d006900360e581b902fe00340078e8118963b142d8801d292e00c2007c1cb02fe07c400381cf2dfe003c03f801101c20d9ca4b83eb00ea27d443040118082398a003c00700a6398c0118e2c800f001c60c80750136302a003c0cd037e001a007cde917fa06fc069400d84aa01ec1ef954101de06e40bf868b105e0b3497a82c10dd61c1c38481f900ee00b41058011001a003c0c580d31b8606fc5f8400faa8204dc00780130fea283c60140138f4a303c70385b30025003e3d29541026e16bc007801507a607443d98c10802b036c0df8bfe801f1fd4507803301cd00360e59541026e00341788015001e283c60440158f4a305c70885b100270f4c0e84011abfe0a62007c0a90b620a141e694bb06ca037a006c1cb2a8204dc0778e611c562174020811900fe1dd4134400ba51601e2002c003000209cc005800f00060004139800b00fe))) (q (ReplayFast.packedGroup 3 0x34077801110c2218c47f880714d6004c1b283670c22003a009c0832a8204dc0b98117004900461f5927706ce184460584e1001f302415b8bee801b02a40f0800b901e1ffc0794009800600140008007010600fc0dc800904e2002c193800d06f20784142880b04862184b7f88e1019d003607987fd0ffe202c41c886503c25af41f4807506f60852005c003037200040028007001209c40638083007e03cc3fe880b11fe002c1bc80d12e26003c15b8ce48017229ca5281cb182d0026041803f001204e46838c0f00160ec412982b70fd5002602980832a8204dc0bf804100fe5bfc2b9812110ca218c3ff880700be) (q (ReplayFast.packedGroup 2 0x219443187ff100e03cc009809d06ca0d9c2e18db2801b002c003825d1cb1002e0038083007e55040dc800d0016072c0078c170d5e0154013834d0049003e0dc8007007e0034007818901c5003e01f800b0152203c3ff805e8017020c05580a900160624094400d810606e4006800f04ba0352007c1b90106) (ReplayFast.packedGroup 0 0xc0bf81b900020014003803f01060024005800d008201fcb7f85730242)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39367 : (runProg 6 (evenMask 217) (s39367,get4 s39367 0) p39367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [12] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [12] 0 0 (by decide))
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
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h64 h72 h76 h80 h84 h96 h103 h106 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39367 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,Z6656,(R u1 Z3 1)⟩,⟨(R Z959 u20 20),Z4432,(R Z7640 u24 24),(R Z959 u20 20)⟩,⟨Z1723,Z5128,Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R Z5649 u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u12 Z152 12),Z3651,Z6887,(R u12 Z152 12)⟩,⟨Z1135,(R Z4587 u127 127),Z1135,Z1135⟩,⟨(R Z1868 u108 108),Z5248,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u124 Z2668 124),(R (R Z5752 u96 96) u127 127),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3875,Z7123,(R (R Z379 u16 16) u24 24)⟩,⟨Z1335,(R (R Z4761 u72 72) u106 106),Z1335,Z1335⟩,⟨Z2048,Z5452,Z2048,Z2048⟩,⟨(R u103 Z2819 103),(R Z5984 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4182,Z7364,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z4857 u72 72) u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z5547,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3028 124),Z6370,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z6746,(R u65 Z31 65)⟩,⟨(R u84 Z1021 84),Z4490,(R Z7676 u24 24),(R u84 Z1021 84)⟩,⟨(R Z1786 u39 39),Z5152,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2529 49),(R Z5671 u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z251,Z3735,Z6946,Z251⟩,⟨(R Z1172 u24 24),(R Z4620 u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,Z5271,Z1943,Z1943⟩,⟨Z2734,(R Z5782 u127 127),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z475 12),(R Z3990 u72 72),Z7209,(R u12 Z475 12)⟩,⟨Z1357,(R Z4782 u72 72),Z1357,Z1357⟩,⟨(R Z2082 u72 72),(R Z5474 u106 106),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2869,Z6040,Z2869,Z2869⟩⟩,⟨⟨Z724,Z4234,Z7498,Z724⟩,⟨Z1500,(R (R Z4884 u72 72) u106 106),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z5575,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,Z6436,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,Z6798,(R u65 Z64 65)⟩,⟨(R u84 Z1037 84),(R (R Z4527 u96 96) u106 106),Z7719,(R u84 Z1037 84)⟩,⟨Z1819,Z5181,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z5700,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3793,Z6984,(R Z294 u72 72)⟩,⟨Z1195,(R (R Z4672 u106 106) u127 127),Z1195,Z1195⟩,⟨Z1969,Z5301,Z1969,Z1969⟩,⟨Z2763,Z5812,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z522 12),(R Z4030 u72 72),Z7270,(R u12 Z522 12)⟩,⟨Z1385,(R Z4816 u72 72),Z1385,Z1385⟩,⟨Z2209,(R Z5502 u127 127),Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z6184,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R Z4342 u106 106),Z7519,(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u93 Z1536 93),Z5063,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2382,(R Z5598 u96 96),Z2382,Z2382⟩,⟨(R Z3233 u64 64),Z6496,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,Z6843,(R u1 Z101 1)⟩,⟨Z1091,Z4555,Z7774,Z1091⟩,⟨(R u44 Z1835 44),Z5225,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2614 113),(R Z5723 u96 96),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3830,Z7082,(R Z326 u39 39)⟩,⟨(R u93 Z1286 93),(R Z4706 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2021 103),(R Z5430 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2782,Z5858,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z568 12),(R Z4146 u96 96),Z7324,(R u12 Z568 12)⟩,⟨Z1414,(R (R Z4837 u72 72) u127 127),Z1414,Z1414⟩,⟨(R u44 Z2247 44),Z5526,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z2968 u60 60),Z6260,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z906 u20 20),Z4384,Z7544,(R Z906 u20 20)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5104 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u80 Z2470 80),Z5619,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3335,Z6556,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z6676,(R u65 Z19 65)⟩,⟨(R u84 Z969 84),Z4450,(R Z7646 u24 24),(R u84 Z969 84)⟩,⟨Z1735,Z5136,Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R (R Z5656 u96 96) u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3677,Z6903,(R u84 Z183 84)⟩,⟨Z1143,(R Z4595 u106 106),Z1143,Z1143⟩,⟨(R u45 Z1879 45),Z5256,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2673 84),Z5757,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,Z7165,(R u65 Z434 65)⟩,⟨Z1343,(R Z4766 u72 72),Z1343,Z1343⟩,⟨(R Z2052 u39 39),(R (R Z5457 u96 96) u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2832 103),Z5994,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z693 u16 16),Z4195,Z7373,(R Z693 u16 16)⟩,⟨(R u93 Z1488 93),(R Z4862 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z5553,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3035 124),Z6384,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,Z6756,(R u1 Z36 1)⟩,⟨(R u84 Z1025 84),Z4498,Z7689,(R u84 Z1025 84)⟩,⟨(R Z1791 u39 39),(R Z5158 u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),Z5676,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z3758,Z6950,Z262⟩,⟨Z1178,(R Z4653 u106 106),Z1178,Z1178⟩,⟨Z1948,(R Z5276 u127 127),Z1948,Z1948⟩,⟨Z2742,(R Z5796 u106 106),Z2742,Z2742⟩⟩,⟨⟨Z502,(R Z4003 u72 72),(R Z7229 u24 24),Z502⟩,⟨Z1368,(R Z4801 u72 72),Z1368,Z1368⟩,⟨(R u109 Z2122 109),(R Z5480 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 Z2874 128),Z6059,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4239,(R Z7504 u24 24),(R u80 Z755 80)⟩,⟨(R u29 Z1504 29),(R Z4889 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),(R Z5580 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6451 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R Z6818 u24 24),(R u65 Z68 65)⟩,⟨(R u84 Z1041 84),(R Z4531 u96 96),Z7733,(R u84 Z1041 84)⟩,⟨(R u44 Z1823 44),(R Z5189 u127 127),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2586 49),(R Z5707 u127 127),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3800,Z7010,(R Z299 u72 72)⟩,⟨Z1199,Z4677,Z1199,Z1199⟩,⟨Z1974,Z5308,Z1974,Z1974⟩,⟨Z2770,(R Z5839 u106 106),Z2770,Z2770⟩⟩,⟨⟨Z554,(R Z4036 u72 72),(R Z7308 u24 24),Z554⟩,⟨Z1400,(R Z4821 u72 72),Z1400,Z1400⟩,⟨Z2232,(R Z5510 u96 96),Z2232,Z2232⟩,⟨(R u113 Z2927 113),Z6200,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4352,Z7525,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5090,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),(R Z5603 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R u124 Z3301 124) 128),Z6512,(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,Z6851,(R u65 Z115 65)⟩,⟨Z1114,Z4567,Z7805,Z1114⟩,⟨Z1845,Z5230,Z1845,Z1845⟩,⟨Z2626,(R (R Z5734 u96 96) u106 106),Z2626,Z2626⟩⟩,⟨⟨Z343,Z3847,Z7086,Z343⟩,⟨(R u93 Z1299 93),(R Z4719 u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2026 103),Z5434,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2786,(R Z5868 u127 127),Z2786,Z2786⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4152,(R Z7335 u24 24),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u84 Z1441 84),(R (R Z4842 u72 72) u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z5532 u96 96),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u124 Z2973 124),Z6280,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u84 Z921 84),Z4402,Z7559,(R u84 Z921 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5109,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5624 u127 127),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3352,Z6570,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R Z6719 u24 24),(R u65 Z23 65)⟩,⟨Z980,Z4462,(R Z7654 u24 24),Z980⟩,⟨Z1754,(R (R Z5141 u96 96) u106 106),Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R Z5661 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3691,Z6918,(R u65 Z221 65)⟩,⟨Z1147,Z4601,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5261 u96 96) u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2705,(R Z5770 u106 106),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z447 65),Z3883,Z7180,(R u65 Z447 65)⟩,⟨Z1349,(R Z4771 u72 72),Z1349,Z1349⟩,⟨(R u103 Z2059 103),(R Z5462 u96 96),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2843,Z6005,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z708 80),(R Z4210 u96 96),Z7390,(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),(R (R Z4867 u72 72) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),(R Z5558 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6404 u24 24),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,Z6766,(R u1 Z40 1)⟩,⟨(R u84 Z1029 84),(R Z4510 u127 127),Z7697,(R u84 Z1029 84)⟩,⟨Z1799,(R Z5164 u127 127),Z1799,Z1799⟩,⟨(R u113 Z2553 113),(R Z5689 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z272,Z3763,Z6957,Z272⟩,⟨Z1183,(R Z4658 u106 106),Z1183,Z1183⟩,⟨Z1956,Z5283,Z1956,Z1956⟩,⟨Z2749,(R (R Z5801 u106 106) u127 127),Z2749,Z2749⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4012 u72 72),(R Z7236 u24 24),(R (R Z509 u76 76) u106 106)⟩,⟨Z1375,(R (R Z4806 u72 72) u106 106),Z1375,Z1375⟩,⟨(R u44 Z2151 44),(R Z5492 u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2878,Z6080,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z759 80),(R Z4251 u127 127),(R Z7509 u24 24),(R u80 Z759 80)⟩,⟨(R u29 Z1508 29),(R Z4894 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),Z5588,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3179 u64 64),(R Z6464 u24 24),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3575,(R Z6823 u24 24),Z87⟩,⟨(R u29 Z1051 29),(R Z4536 u96 96),Z7743,(R u29 Z1051 29)⟩,⟨(R u44 Z1827 44),(R Z5211 u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2590 49),(R Z5712 u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z305,Z3813,Z7029,Z305⟩,⟨(R u84 Z1234 84),(R Z4691 u127 127),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2008 103),Z5419,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2774,(R Z5845 u106 106),Z2774,Z2774⟩⟩,⟨⟨Z558,(R (R Z4047 u72 72) u127 127),Z7312,Z558⟩,⟨Z1406,(R Z4826 u72 72),Z1406,Z1406⟩,⟨(R Z2237 u108 108),Z5515,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2939 113),Z6224,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4366 u127 127),Z7531,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5095 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5608,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u128 (R (R Z3314 u96 96) u127 127) 128),Z6524,(R u128 (R (R Z3314 u96 96) u127 127) 128),(R u128 (R (R Z3314 u96 96) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,Z6858,(R u65 Z125 65)⟩,⟨(R Z1119 u24 24),Z4572,Z7844,(R Z1119 u24 24)⟩,⟨Z1851,(R Z5236 u96 96),Z1851,Z1851⟩,⟨(R Z2651 u20 20),(R Z5739 u96 96),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z347 u72 72),Z3854,Z7092,(R Z347 u72 72)⟩,⟨Z1316,(R Z4751 u72 72),Z1316,Z1316⟩,⟨Z2030,Z5439,Z2030,Z2030⟩,⟨Z2792,Z5942,Z2792,Z2792⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4163 u106 106),(R Z7341 u24 24),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1468 29),(R Z4847 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),(R Z5537 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z2987 124),(R Z6353 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z926,Z4414,Z7583,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z5637 u106 106) u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3375,Z6588,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,Z6726,(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),(R Z4470 u96 96),(R Z7663 u24 24),(R u84 Z1017 84)⟩,⟨Z1761,(R (R Z5147 u96 96) u127 127),Z1761,Z1761⟩,⟨(R u49 Z2524 49),Z5666,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3710,Z6923,(R u65 Z233 65)⟩,⟨Z1167,Z4606,Z1167,Z1167⟩,⟨Z1936,(R Z5266 u96 96),Z1936,Z1936⟩,⟨(R u113 Z2719 113),Z5777,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z463 12),(R Z3978 u72 72),Z7204,(R u12 Z463 12)⟩,⟨Z1353,(R Z4775 u72 72),Z1353,Z1353⟩,⟨Z2067,Z5468,Z2067,Z2067⟩,⟨(R (R Z2865 u24 24) u64 64),Z6016,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z712 80),Z4218,Z7492,(R u80 Z712 80)⟩,⟨(R u93 Z1496 93),(R Z4872 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),(R Z5570 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6420,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,Z6771,(R u1 Z44 1)⟩,⟨(R u84 Z1033 84),(R Z4516 u96 96),Z7708,(R u84 Z1033 84)⟩,⟨(R u103 Z1810 103),(R Z5176 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2557 113),Z5694,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z290,Z3769,(R Z6974 u24 24),Z290⟩,⟨Z1190,(R Z4667 u106 106),Z1190,Z1190⟩,⟨Z1963,(R Z5294 u106 106),Z1963,Z1963⟩,⟨Z2754,(R Z5806 u127 127),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4023 u72 72) u106 106),Z7255,(R u12 Z515 12)⟩,⟨Z1381,(R Z4811 u72 72),Z1381,Z1381⟩,⟨Z2189,Z5497,Z2189,Z2189⟩,⟨(R u128 Z2884 128),Z6128,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4326 u96 96),Z7514,(R u80 Z807 80)⟩,⟨(R u93 Z1532 93),(R (R Z4900 u72 72) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z5593,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3183,(R Z6480 u24 24),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,Z6837,(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R Z4547 u96 96),Z7757,(R u93 Z1077 93)⟩,⟨Z1831,Z5216,Z1831,Z1831⟩,⟨(R u113 Z2604 113),(R (R Z5718 u96 96) u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3823,Z7054,(R Z322 u39 39)⟩,⟨(R u29 Z1255 29),Z4702,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2015 103),Z5425,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2778,(R (R Z5852 u106 106) u127 127),Z2778,Z2778⟩⟩,⟨⟨(R Z562 u76 76),Z4131,Z7317,(R Z562 u76 76)⟩,⟨Z1410,(R (R Z4831 u72 72) u106 106),Z1410,Z1410⟩,⟨Z2241,(R Z5520 u127 127),Z2241,Z2241⟩,⟨Z2953,Z6244,Z2953,Z2953⟩⟩,⟨⟨Z900,Z4374,Z7537,Z900⟩,⟨(R u29 Z1569 29),Z5100,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5613,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3320,Z6538,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z6871,(R u65 Z129 65)⟩,⟨Z1124,Z4582,Z1124,Z1124⟩,⟨Z1860,Z5243,Z1860,Z1860⟩,⟨(R u124 Z2659 124),(R Z5745 u96 96),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z366,Z3866,(R Z7110 u24 24),Z366⟩,⟨Z1327,(R Z4756 u72 72),Z1327,Z1327⟩,⟨Z2044,Z5445,Z2044,Z2044⟩,⟨Z2809,Z5964,Z2809,Z2809⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4170,Z7354,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1473 29),(R (R (R Z4852 u72 72) u96 96) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),Z5542,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3012,Z6360,Z3012,Z3012⟩⟩,⟨⟨Z936,(R Z4426 u96 96),(R Z7635 u24 24),Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5123,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z5643,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3390,Z6608,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3399,Z6660,(R u1 Z8 1)⟩,⟨(R Z960 u20 20),Z4434,(R Z7641 u24 24),(R Z960 u20 20)⟩,⟨Z1724,Z5129,Z1724,Z1724⟩,⟨(R u113 Z2512 113),(R Z5652 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3671,(R Z6889 u24 24),(R u12 Z159 12)⟩,⟨Z1137,(R Z4588 u127 127),Z1137,Z1137⟩,⟨(R Z1869 u108 108),Z5249,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z5754 u106 106),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z406,Z3876,Z7143,Z406⟩,⟨Z1336,(R Z4762 u72 72),Z1336,Z1336⟩,⟨Z2049,(R Z5453 u127 127),Z2049,Z2049⟩,⟨Z2820,Z5988,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4183,Z7368,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R (R (R Z4858 u72 72) u96 96) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z5549,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3029 124),Z6372,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z6748,(R u65 Z32 65)⟩,⟨(R u84 Z1022 84),Z4494,(R Z7678 u24 24),(R u84 Z1022 84)⟩,⟨(R Z1787 u39 39),Z5153,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2530 49),(R Z5673 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z259,Z3739,(R Z6947 u24 24),Z259⟩,⟨(R Z1173 u24 24),(R Z4650 u106 106),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1945,Z5272,Z1945,Z1945⟩,⟨Z2736,Z5784,Z2736,Z2736⟩⟩,⟨⟨Z476,(R Z3994 u72 72),Z7211,Z476⟩,⟨Z1358,(R (R Z4783 u72 72) u127 127),Z1358,Z1358⟩,⟨Z2083,Z5475,Z2083,Z2083⟩,⟨Z2870,Z6052,Z2870,Z2870⟩⟩,⟨⟨(R Z745 u16 16),Z4235,(R Z7501 u24 24),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z4885 u72 72) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),(R Z5576 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6440,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,Z6801,(R u65 Z65 65)⟩,⟨(R u84 Z1038 84),(R (R Z4528 u96 96) u106 106),Z7721,(R u84 Z1038 84)⟩,⟨(R u44 Z1820 44),(R Z5182 u127 127),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2577 49),(R Z5701 u127 127),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3794,Z6987,(R Z295 u72 72)⟩,⟨Z1196,Z4674,Z1196,Z1196⟩,⟨Z1971,(R Z5302 u127 127),Z1971,Z1971⟩,⟨Z2764,(R Z5813 u127 127),Z2764,Z2764⟩⟩,⟨⟨Z531,(R Z4031 u72 72),Z7281,Z531⟩,⟨Z1392,(R Z4817 u72 72),Z1392,Z1392⟩,⟨Z2229,Z5504,Z2229,Z2229⟩,⟨(R u49 Z2907 49),(R Z6188 u24 24),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z4346,Z7520,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R Z1552 u96 96),(R Z5066 u106 106),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2383 45),(R Z5599 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3234 u64 64),Z6500,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3616,Z6846,(R u1 Z102 1)⟩,⟨Z1095,Z4556,Z7785,Z1095⟩,⟨(R u44 Z1836 44),Z5226,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2615 113),(R (R Z5724 u96 96) u127 127),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z340,Z3832,(R Z7083 u24 24),Z340⟩,⟨(R u93 Z1287 93),(R Z4707 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2022 103),Z5431,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2783,(R Z5859 u127 127),Z2783,Z2783⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4147 u96 96),(R Z7332 u24 24),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u12 Z1416 12),(R (R Z4838 u72 72) u96 96),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5527,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R Z2969 u60 60),Z6264,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z907 u20 20),Z4386,Z7553,(R Z907 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5105,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5620,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3337,Z6560,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z6680,(R u65 Z20 65)⟩,⟨(R u84 Z970 84),Z4451,(R Z7647 u24 24),(R u84 Z970 84)⟩,⟨Z1736,(R Z5137 u127 127),Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R Z5657 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3679,(R Z6905 u24 24),(R (R Z189 u72 72) u76 76)⟩,⟨Z1144,(R Z4596 u106 106),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5257 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z5759,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,Z7174,(R u65 Z440 65)⟩,⟨Z1345,(R (R Z4767 u72 72) u127 127),Z1345,Z1345⟩,⟨(R Z2053 u39 39),(R Z5458 u96 96),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2835 u127 127),Z5996,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z694 u16 16),Z4202,Z7374,(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),(R Z4863 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z5554,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3051 u127 127),Z6388,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,Z6758,(R u1 Z37 1)⟩,⟨(R u84 Z1026 84),Z4499,Z7691,(R u84 Z1026 84)⟩,⟨(R u103 Z1796 103),Z5159,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2550 113),Z5678,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z3759,Z6951,Z263⟩,⟨Z1180,(R Z4654 u106 106),Z1180,Z1180⟩,⟨Z1950,(R Z5278 u106 106),Z1950,Z1950⟩,⟨Z2743,(R Z5797 u106 106),Z2743,Z2743⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4006 u72 72) u96 96),(R Z7230 u24 24),(R Z506 u76 76)⟩,⟨Z1369,(R (R Z4802 u72 72) u96 96),Z1369,Z1369⟩,⟨(R u109 Z2128 109),(R Z5488 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 Z2875 128),Z6060,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4246,(R Z7506 u24 24),(R u80 Z756 80)⟩,⟨(R u29 Z1505 29),(R Z4890 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z5582,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6452 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R Z6819 u24 24),(R u65 Z69 65)⟩,⟨Z1042,(R Z4533 u96 96),Z7735,Z1042⟩,⟨Z1824,(R Z5192 u127 127),Z1824,Z1824⟩,⟨(R u49 Z2587 49),(R Z5708 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z300,Z3801,Z7011,Z300⟩,⟨Z1200,Z4686,Z1200,Z1200⟩,⟨Z1975,(R Z5309 u127 127),Z1975,Z1975⟩,⟨Z2771,(R Z5841 u106 106),Z2771,Z2771⟩⟩,⟨⟨Z555,(R Z4042 u72 72),Z7309,Z555⟩,⟨Z1402,(R Z4822 u72 72),Z1402,Z1402⟩,⟨Z2233,Z5511,Z2233,Z2233⟩,⟨(R u113 Z2928 113),Z6204,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4354,Z7526,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5091 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),(R Z5604 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6516,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,Z6853,(R u65 Z116 65)⟩,⟨(R Z1116 u24 24),Z4568,Z7806,(R Z1116 u24 24)⟩,⟨Z1847,Z5233,Z1847,Z1847⟩,⟨Z2628,(R (R Z5736 u96 96) u106 106),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z344 103),Z3850,Z7087,(R u103 Z344 103)⟩,⟨Z1304,(R Z4720 u127 127),Z1304,Z1304⟩,⟨(R u103 Z2027 103),(R Z5436 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2787,(R Z5871 u127 127),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z579 12),Z4154,(R Z7337 u24 24),(R u12 Z579 12)⟩,⟨(R u124 Z1443 124),(R Z4843 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5533 u96 96),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u124 Z2976 124),Z6284,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u84 Z922 84),Z4403,Z7562,(R u84 Z922 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5113,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),(R Z5633 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,Z6572,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z6721,(R u65 Z24 65)⟩,⟨Z981,Z4464,(R Z7658 u24 24),Z981⟩,⟨Z1757,(R Z5142 u96 96),Z1757,Z1757⟩,⟨(R u113 Z2521 113),(R (R Z5662 u96 96) u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3694,(R Z6920 u24 24),(R u65 Z226 65)⟩,⟨Z1148,Z4602,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5262 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2708 113),(R Z5772 u106 106),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3884,Z7185,(R u65 Z452 65)⟩,⟨Z1350,(R Z4772 u72 72),Z1350,Z1350⟩,⟨(R u103 Z2061 103),(R (R Z5463 u96 96) u127 127),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2846,Z6006,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z709 80),(R Z4211 u96 96),(R Z7489 u24 24),(R u80 Z709 80)⟩,⟨(R u93 Z1493 93),(R (R Z4869 u72 72) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z5566 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6408,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3505,(R Z6767 u24 24),(R u1 Z41 1)⟩,⟨(R u84 Z1030 84),(R Z4511 u127 127),Z7703,(R u84 Z1030 84)⟩,⟨Z1800,(R Z5172 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2554 113),(R Z5691 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z281,Z3764,Z6960,Z281⟩,⟨Z1184,(R Z4659 u106 106),Z1184,Z1184⟩,⟨Z1957,(R Z5284 u127 127),Z1957,Z1957⟩,⟨Z2750,Z5802,Z2750,Z2750⟩⟩,⟨⟨(R Z510 u106 106),(R Z4014 u72 72),Z7240,(R Z510 u106 106)⟩,⟨Z1376,(R Z4807 u72 72),Z1376,Z1376⟩,⟨(R u44 Z2152 44),(R (R Z5493 u106 106) u127 127),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u128 Z2880 128),Z6116,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u80 Z760 80),Z4314,(R Z7510 u24 24),(R u80 Z760 80)⟩,⟨(R u29 Z1509 29),(R Z4896 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),Z5589,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3180 u64 64),(R Z6472 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3578,(R Z6826 u24 24),Z88⟩,⟨(R u29 Z1057 29),(R Z4538 u96 96),Z7745,(R u29 Z1057 29)⟩,⟨Z1828,Z5212,Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R Z5713 u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z306,Z3818,Z7039,Z306⟩,⟨(R u84 Z1240 84),Z4694,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2009 103),(R Z5420 u96 96),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2775,(R (R Z5846 u106 106) u127 127),Z2775,Z2775⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4048 u72 72) u127 127),Z7314,(R Z559 u76 76)⟩,⟨Z1407,(R (R Z4827 u72 72) u96 96),Z1407,Z1407⟩,⟨(R Z2238 u108 108),Z5516,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2942,Z6228,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4367 u127 127),Z7533,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5096,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2412 109),(R Z5610 u106 106),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3317,Z6528,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z6860,(R u65 Z126 65)⟩,⟨Z1120,Z4574,Z7846,Z1120⟩,⟨Z1854,Z5237,Z1854,Z1854⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5741 u96 96),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z354,Z3855,Z7093,Z354⟩,⟨Z1321,(R Z4753 u72 72),Z1321,Z1321⟩,⟨Z2041,Z5441,Z2041,Z2041⟩,⟨Z2796,Z5946,Z2796,Z2796⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4164 u106 106),Z7344,(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z4848 u72 72) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),(R Z5538 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2997 u106 106),(R Z6354 u24 24),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z927,Z4415,Z7625,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5117,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),Z5638,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3382,Z6592,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,Z6729,(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),Z4476,(R Z7665 u24 24),(R u84 Z1018 84)⟩,⟨(R Z1762 u106 106),Z5148,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2525 49),Z5667,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3713,Z6924,Z244⟩,⟨(R Z1169 u24 24),Z4614,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1937,(R (R Z5267 u96 96) u127 127),Z1937,Z1937⟩,⟨(R u113 Z2720 113),(R Z5778 u127 127),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z465,(R Z3979 u72 72),Z7205,Z465⟩,⟨Z1354,(R (R Z4777 u72 72) u106 106),Z1354,Z1354⟩,⟨Z2068,Z5469,Z2068,Z2068⟩,⟨(R (R Z2866 u24 24) u64 64),Z6020,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z713 80),Z4219,Z7493,(R u80 Z713 80)⟩,⟨(R u93 Z1497 93),(R Z4874 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),(R (R Z5571 u106 106) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3093 124),Z6425,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,Z6773,(R u1 Z45 1)⟩,⟨(R u84 Z1034 84),(R Z4518 u96 96),Z7709,(R u84 Z1034 84)⟩,⟨Z1811,(R (R Z5177 u106 106) u127 127),Z1811,Z1811⟩,⟨(R u113 Z2558 113),Z5696,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z291,Z3771,(R Z6977 u24 24),Z291⟩,⟨Z1191,(R Z4668 u106 106),Z1191,Z1191⟩,⟨Z1966,(R Z5296 u106 106),Z1966,Z1966⟩,⟨Z2756,Z5807,Z2756,Z2756⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4024 u72 72) u106 106),Z7263,(R u12 Z516 12)⟩,⟨Z1382,(R (R Z4812 u72 72) u127 127),Z1382,Z1382⟩,⟨(R u44 Z2197 44),(R Z5498 u127 127),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u128 Z2886 128),Z6148,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z4329,Z7516,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1533 93),(R (R Z4903 u72 72) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2363 109),Z5594,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3195 128),(R Z6484 u24 24),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,Z6839,(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R (R Z4550 u96 96) u127 127),Z7761,(R u93 Z1082 93)⟩,⟨(R u44 Z1832 44),Z5218,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2605 113),(R Z5719 u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3826,(R Z7056 u24 24),(R Z323 u39 39)⟩,⟨(R u29 Z1266 29),Z4703,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2016 103),Z5426,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2779,Z5853,Z2779,Z2779⟩⟩,⟨⟨(R Z563 u76 76),Z4138,Z7318,(R Z563 u76 76)⟩,⟨Z1411,(R Z4832 u72 72),Z1411,Z1411⟩,⟨(R u44 Z2243 44),(R Z5521 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2963,(R Z6248 u24 24),Z2963,Z2963⟩⟩,⟨⟨Z901,(R Z4378 u96 96),Z7540,Z901⟩,⟨(R u93 Z1590 93),(R Z5101 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z5615,Z2435,Z2435⟩,⟨Z3325,Z6540,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,Z6872,(R u65 Z130 65)⟩,⟨Z1125,Z4583,Z1125,Z1125⟩,⟨Z1863,Z5245,Z1863,Z1863⟩,⟨(R u124 Z2662 124),(R (R Z5746 u96 96) u127 127),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3868,(R Z7114 u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1328,(R (R Z4757 u72 72) u96 96),Z1328,Z1328⟩,⟨Z2045,Z5448,Z2045,Z2045⟩,⟨(R Z2810 u39 39),Z5968,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4171,Z7356,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1474 29),(R (R Z4853 u72 72) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2305 45),(R Z5544 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3016,Z6364,Z3016,Z3016⟩⟩,⟨⟨Z953,Z4429,(R Z7637 u24 24),Z953⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5125,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z5645,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3392,Z6612,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3403,Z6664,(R u1 Z11 1)⟩,⟨(R u84 Z967 84),(R Z4442 u106 106),(R Z7643 u24 24),(R u84 Z967 84)⟩,⟨Z1733,(R Z5131 u106 106),Z1733,Z1733⟩,⟨(R u113 Z2513 113),(R Z5653 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3672,Z6890,(R Z164 u20 20)⟩,⟨Z1140,(R Z4593 u106 106),Z1140,Z1140⟩,⟨(R Z1870 u108 108),(R Z5251 u106 106),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2671 124),Z5755,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u1 Z420 1),Z3877,Z7146,(R u1 Z420 1)⟩,⟨Z1341,(R Z4763 u72 72),Z1341,Z1341⟩,⟨Z2050,(R Z5454 u96 96),Z2050,Z2050⟩,⟨(R u103 Z2823 103),Z5990,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z671,(R Z4187 u127 127),Z7371,Z671⟩,⟨(R u93 Z1486 93),(R Z4859 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R Z5550 u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3033 124),Z6378,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R Z6752 u24 24),(R u65 Z34 65)⟩,⟨(R u84 Z1023 84),Z4495,(R Z7680 u24 24),(R u84 Z1023 84)⟩,⟨(R Z1788 u39 39),Z5155,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),Z5674,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z260,Z3741,Z6948,Z260⟩,⟨Z1175,(R Z4651 u106 106),Z1175,Z1175⟩,⟨Z1946,Z5273,Z1946,Z1946⟩,⟨Z2737,(R Z5785 u127 127),Z2737,Z2737⟩⟩,⟨⟨Z478,(R Z3998 u72 72),(R Z7227 u24 24),Z478⟩,⟨Z1359,(R Z4799 u72 72),Z1359,Z1359⟩,⟨(R u45 Z2090 45),Z5477,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u128 Z2871 128),(R Z6056 u24 24),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4236,(R Z7502 u24 24),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4887 u72 72) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z5577,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6444,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,Z6809,(R u65 Z66 65)⟩,⟨(R u84 Z1039 84),(R Z4529 u96 96),Z7723,(R u84 Z1039 84)⟩,⟨Z1821,(R Z5186 u127 127),Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z5703,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3795,Z7003,(R Z296 u72 72)⟩,⟨Z1197,Z4675,Z1197,Z1197⟩,⟨Z1972,Z5305,Z1972,Z1972⟩,⟨Z2768,(R Z5816 u127 127),Z2768,Z2768⟩⟩,⟨⟨Z550,(R Z4032 u72 72),Z7285,Z550⟩,⟨Z1394,(R (R Z4819 u72 72) u106 106),Z1394,Z1394⟩,⟨Z2230,(R Z5505 u127 127),Z2230,Z2230⟩,⟨(R u49 Z2908 49),Z6192,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4350,Z7522,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨Z1553,Z5088,Z1553,Z1553⟩,⟨(R u45 Z2385 45),(R (R Z5601 u96 96) u106 106),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3235 u64 64),Z6504,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3617,Z6848,(R u1 Z103 1)⟩,⟨Z1101,(R Z4563 u106 106),Z7789,Z1101⟩,⟨Z1837,(R Z5228 u106 106),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R (R Z5732 u96 96) u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3842,Z7084,(R u103 Z341 103)⟩,⟨(R u93 Z1292 93),(R Z4708 u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2024 103),(R Z5432 u96 96),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2784,(R Z5862 u127 127),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z573 12),Z4149,(R Z7333 u24 24),(R u12 Z573 12)⟩,⟨(R u12 Z1419 12),(R Z4839 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5528,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R Z2970 u60 60),Z6272,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z908,(R Z4394 u106 106),Z7555,Z908⟩,⟨(R (R Z1628 u24 24) u64 64),Z5106,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u80 Z2476 80),Z5621,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3339,Z6562,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z6692,(R u65 Z21 65)⟩,⟨(R u84 Z971 84),Z4452,(R Z7649 u24 24),(R u84 Z971 84)⟩,⟨Z1750,(R Z5138 u96 96),Z1750,Z1750⟩,⟨(R u113 Z2517 113),(R Z5658 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z194,Z3689,Z6909,Z194⟩,⟨Z1145,Z4597,Z1145,Z1145⟩,⟨(R u109 Z1905 109),(R Z5258 u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R Z5760 u127 127),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R Z7176 u24 24),(R u65 Z441 65)⟩,⟨Z1347,(R Z4769 u72 72),Z1347,Z1347⟩,⟨(R u103 Z2057 103),(R Z5459 u96 96),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2840,Z5998,Z2840,Z2840⟩⟩,⟨⟨(R Z695 u16 16),Z4206,Z7375,(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),(R Z4864 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z5555,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6392,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,Z6759,(R u1 Z38 1)⟩,⟨(R u84 Z1027 84),Z4506,Z7692,(R u84 Z1027 84)⟩,⟨(R u103 Z1797 103),Z5161,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2551 113),(R Z5679 u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z267,Z3761,Z6953,Z267⟩,⟨Z1181,(R Z4655 u106 106),Z1181,Z1181⟩,⟨Z1953,Z5279,Z1953,Z1953⟩,⟨Z2745,(R Z5798 u106 106),Z2745,Z2745⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4007 u72 72) u96 96),(R Z7232 u24 24),(R (R Z507 u76 76) u106 106)⟩,⟨Z1370,(R Z4803 u72 72),Z1370,Z1370⟩,⟨(R Z2133 u106 106),(R Z5489 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2876,Z6070,Z2876,Z2876⟩⟩,⟨⟨(R u80 Z757 80),Z4247,(R Z7507 u24 24),(R u80 Z757 80)⟩,⟨(R u29 Z1506 29),(R Z4892 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),(R Z5583 u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6456 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R Z6820 u24 24),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),(R Z4534 u96 96),Z7739,(R u29 Z1044 29)⟩,⟨Z1825,Z5208,Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R (R Z5710 u96 96) u106 106),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z302,Z3810,Z7014,Z302⟩,⟨(R u84 Z1228 84),Z4687,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1976,(R Z5312 u127 127),Z1976,Z1976⟩,⟨Z2772,(R (R Z5842 u106 106) u127 127),Z2772,Z2772⟩⟩,⟨⟨Z556,(R Z4043 u72 72),Z7310,Z556⟩,⟨Z1403,(R Z4824 u72 72),Z1403,Z1403⟩,⟨Z2235,Z5512,Z2235,Z2235⟩,⟨(R u113 Z2933 113),Z6212,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4362,Z7527,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z5092,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),(R Z5606 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 Z3304 128),Z6517,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,Z6854,(R u65 Z117 65)⟩,⟨(R Z1117 u24 24),Z4570,Z7810,(R Z1117 u24 24)⟩,⟨Z1848,(R Z5234 u127 127),Z1848,Z1848⟩,⟨(R Z2649 u60 60),(R (R (R Z5737 u96 96) u106 106) u127 127),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3852,Z7089,(R u103 Z345 103)⟩,⟨Z1307,(R Z4730 u127 127),Z1307,Z1307⟩,⟨(R u103 Z2028 103),Z5437,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2789,Z5874,Z2789,Z2789⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4155,(R Z7338 u24 24),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z4844 u72 72),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R (R Z5535 u96 96) u106 106),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u124 Z2983 124),Z6288,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u84 Z923 84),Z4404,(R Z7573 u24 24),(R u84 Z923 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5114 u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2491 49),(R Z5634 u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3359,Z6580,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z6723,(R u65 Z25 65)⟩,⟨Z988,(R Z4466 u127 127),(R Z7661 u24 24),Z988⟩,⟨(R Z1759 u106 106),(R Z5144 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2522,Z5663,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3707,Z6921,(R u65 Z227 65)⟩,⟨Z1161,Z4603,Z1161,Z1161⟩,⟨(R u109 Z1917 109),(R Z5263 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),(R (R Z5773 u106 106) u127 127),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z3885,Z7202,Z455⟩,⟨Z1351,(R (R Z4773 u72 72) u96 96),Z1351,Z1351⟩,⟨(R u103 Z2062 103),Z5464,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2852,Z6008,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z710 80),Z4215,Z7490,(R u80 Z710 80)⟩,⟨(R u93 Z1494 93),(R Z4870 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R Z5567 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3087 124),Z6412,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,Z6768,(R u1 Z42 1)⟩,⟨(R u84 Z1031 84),(R Z4514 u96 96),Z7706,(R u84 Z1031 84)⟩,⟨(R u103 Z1808 103),(R Z5173 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2555 113),(R (R Z5692 u106 106) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z282,Z3765,(R Z6971 u24 24),Z282⟩,⟨Z1186,(R Z4660 u106 106),Z1186,Z1186⟩,⟨Z1960,(R Z5292 u106 106),Z1960,Z1960⟩,⟨Z2751,Z5803,Z2751,Z2751⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4015 u72 72),Z7245,(R (R Z511 u76 76) u106 106)⟩,⟨Z1378,(R Z4808 u72 72),Z1378,Z1378⟩,⟨Z2156,Z5494,Z2156,Z2156⟩,⟨(R u128 Z2881 128),Z6120,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z767,Z4318,Z7512,Z767⟩,⟨(R u29 Z1510 29),(R (R Z4897 u72 72) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),(R Z5591 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),(R Z6476 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,Z6829,(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R Z4539 u96 96),Z7746,(R u93 Z1070 93)⟩,⟨(R u44 Z1829 44),Z5213,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2602 113),(R Z5715 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,Z3820,(R Z7041 u24 24),Z308⟩,⟨(R (R Z1251 u72 72) u96 96),Z4695,(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u103 Z2010 103),Z5421,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2776,(R Z5848 u106 106),Z2776,Z2776⟩⟩,⟨⟨(R Z560 u76 76),Z4123,Z7315,(R Z560 u76 76)⟩,⟨Z1408,(R Z4828 u72 72),Z1408,Z1408⟩,⟨(R Z2239 u108 108),Z5517,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2946,Z6238,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4369,Z7534,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),Z5097,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5611,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3318,Z6534,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,Z6861,(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),Z4575,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1856,Z5238,Z1856,Z1856⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z5742 u96 96) u127 127),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z357,Z3857,(R Z7107 u24 24),Z357⟩,⟨Z1322,(R Z4754 u72 72),Z1322,Z1322⟩,⟨Z2042,(R Z5443 u96 96),Z2042,Z2042⟩,⟨Z2802,Z5956,Z2802,Z2802⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4165,Z7345,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),(R (R Z4849 u72 72) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),(R Z5540 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,(R Z6356 u24 24),Z2999,Z2999⟩⟩,⟨⟨Z929,(R Z4418 u127 127),(R Z7633 u24 24),Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5118,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z5639,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3384,Z6596,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3465,(R Z6736 u24 24),(R u65 Z29 65)⟩,⟨(R u84 Z1019 84),Z4478,(R Z7673 u24 24),(R u84 Z1019 84)⟩,⟨(R Z1763 u106 106),(R Z5150 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2526 49),Z5668,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3729,Z6926,Z247⟩,⟨(R Z1170 u24 24),(R Z4618 u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1938,Z5268,Z1938,Z1938⟩,⟨(R u113 Z2726 113),Z5779,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z471 12),(R Z3982 u72 72),Z7206,(R u12 Z471 12)⟩,⟨Z1355,(R Z4778 u72 72),Z1355,Z1355⟩,⟨Z2070,Z5471,Z2070,Z2070⟩,⟨Z2867,Z6022,Z2867,Z2867⟩⟩,⟨⟨Z715,(R Z4226 u106 106),Z7495,Z715⟩,⟨(R u93 Z1498 93),(R (R Z4875 u72 72) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z5572,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6428,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,Z6777,(R u65 Z62 65)⟩,⟨(R u84 Z1035 84),(R Z4519 u96 96),Z7710,(R u84 Z1035 84)⟩,⟨Z1815,Z5178,Z1815,Z1815⟩,⟨Z2574,(R Z5697 u127 127),Z2574,Z2574⟩⟩,⟨⟨Z292,Z3773,(R Z6978 u24 24),Z292⟩,⟨Z1192,(R (R Z4670 u106 106) u127 127),Z1192,Z1192⟩,⟨Z1967,(R (R Z5297 u106 106) u127 127),Z1967,Z1967⟩,⟨Z2757,Z5809,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z518 12),(R Z4025 u72 72),Z7266,(R u12 Z518 12)⟩,⟨Z1383,(R Z4813 u72 72),Z1383,Z1383⟩,⟨(R u44 Z2198 44),Z5499,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2889,Z6172,Z2889,Z2889⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4332,Z7517,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),Z5058,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z5596,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3209,(R Z6485 u24 24),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,Z6840,(R u1 Z99 1)⟩,⟨(R u93 Z1083 93),(R (R Z4551 u96 96) u127 127),Z7770,(R u93 Z1083 93)⟩,⟨(R u44 Z1833 44),Z5220,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2612 113),(R Z5720 u96 96),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3827,Z7059,(R Z324 u39 39)⟩,⟨Z1278,Z4704,Z1278,Z1278⟩,⟨(R u103 Z2019 103),Z5427,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2780,Z5855,Z2780,Z2780⟩⟩,⟨⟨Z564,Z4139,Z7321,Z564⟩,⟨Z1412,(R Z4833 u72 72),Z1412,Z1412⟩,⟨(R u44 Z2244 44),Z5522,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2964,Z6252,Z2964,Z2964⟩⟩,⟨⟨(R Z904 u20 20),(R Z4379 u96 96),Z7541,(R Z904 u20 20)⟩,⟨(R u93 Z1591 93),Z5102,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u44 Z2446 44),(R Z5616 u127 127),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3327,Z6548,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3647,Z6875,Z141⟩,⟨Z1133,Z4584,Z1133,Z1133⟩,⟨(R Z1865 u108 108),(R Z5246 u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z5748 u96 96),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3873,Z7118,(R (R Z377 u16 16) u24 24)⟩,⟨Z1330,(R Z4758 u72 72),Z1330,Z1330⟩,⟨Z2046,Z5449,Z2046,Z2046⟩,⟨(R u103 Z2816 103),Z5976,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4172,Z7360,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z4854 u72 72) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2310 45),Z5545,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3018,Z6366,Z3018,Z3018⟩⟩,⟨⟨Z954,Z4430,(R Z7638 u24 24),Z954⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5126 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R Z5646 u127 127),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3393,Z6616,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3434,Z6668,(R u1 Z18 1)⟩,⟨(R u84 Z968 84),Z4446,(R Z7644 u24 24),(R u84 Z968 84)⟩,⟨Z1734,Z5134,Z1734,Z1734⟩,⟨(R u113 Z2514 113),(R Z5654 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3675,Z6899,(R u84 Z177 84)⟩,⟨Z1142,(R Z4594 u106 106),Z1142,Z1142⟩,⟨Z1871,Z5254,Z1871,Z1871⟩,⟨(R u124 (R u84 Z2672 84) 124),Z5756,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z429,Z3878,Z7150,Z429⟩,⟨Z1342,(R Z4764 u72 72),Z1342,Z1342⟩,⟨(R Z2051 u39 39),(R Z5455 u96 96),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2829 103),Z5992,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z692 u16 16),Z4194,Z7372,(R Z692 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z4861 u72 72) u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),(R Z5552 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3034 124),Z6380,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨Z35,Z3493,Z6753,Z35⟩,⟨(R u84 Z1024 84),Z4496,(R Z7683 u24 24),(R u84 Z1024 84)⟩,⟨Z1789,(R Z5156 u127 127),Z1789,Z1789⟩,⟨(R u49 Z2532 49),Z5675,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z261,Z3756,Z6949,Z261⟩,⟨Z1177,(R Z4652 u106 106),Z1177,Z1177⟩,⟨Z1947,Z5275,Z1947,Z1947⟩,⟨Z2738,(R Z5788 u127 127),Z2738,Z2738⟩⟩,⟨⟨Z491,(R Z4002 u72 72),(R Z7228 u24 24),Z491⟩,⟨Z1360,(R Z4800 u72 72),Z1360,Z1360⟩,⟨(R u109 Z2121 109),Z5479,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2873,Z6057,Z2873,Z2873⟩⟩,⟨⟨(R Z748 u16 16),Z4238,(R Z7503 u24 24),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),(R (R (R Z4888 u72 72) u106 106) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),Z5579,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6449 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3561,Z6810,(R u65 Z67 65)⟩,⟨(R u84 Z1040 84),(R Z4530 u96 96),Z7725,(R u84 Z1040 84)⟩,⟨Z1822,Z5188,Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R Z5704 u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3799,Z7007,(R Z297 u72 72)⟩,⟨Z1198,Z4676,Z1198,Z1198⟩,⟨Z1973,(R Z5306 u127 127),Z1973,Z1973⟩,⟨Z2769,(R Z5838 u106 106),Z2769,Z2769⟩⟩,⟨⟨Z551,(R Z4034 u72 72),Z7307,Z551⟩,⟨Z1396,(R Z4820 u72 72),Z1396,Z1396⟩,⟨Z2231,(R Z5508 u127 127),Z2231,Z2231⟩,⟨(R u113 Z2921 113),Z6196,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4351,Z7523,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5089,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),(R Z5602 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3237,Z6509,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,Z6850,(R u1 Z104 1)⟩,⟨Z1102,(R Z4564 u106 106),Z7803,Z1102⟩,⟨(R u44 Z1838 44),Z5229,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2617 113),(R (R Z5733 u96 96) u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3845,Z7085,(R u103 Z342 103)⟩,⟨(R u93 Z1293 93),(R Z4718 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2025 103),Z5433,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2785,(R Z5865 u127 127),Z2785,Z2785⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4151,(R Z7334 u24 24),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u12 Z1425 12),(R Z4840 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 Z2253 44),(R Z5531 u127 127),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z2972 u60 60),Z6276,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u84 Z920 84),Z4399,Z7558,(R u84 Z920 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5108 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5623,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3351,Z6564,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z6696,(R u65 Z22 65)⟩,⟨Z979,Z4454,(R Z7652 u24 24),Z979⟩,⟨Z1751,(R Z5139 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2518 113),(R Z5659 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3690,Z6912,(R u1 Z195 1)⟩,⟨Z1146,Z4598,Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R Z5259 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2694 49),(R Z5769 u106 106),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7177,(R u65 Z446 65)⟩,⟨Z1348,(R Z4770 u72 72),Z1348,Z1348⟩,⟨(R u103 Z2058 103),(R Z5460 u96 96),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2841,Z6000,Z2841,Z2841⟩⟩,⟨⟨Z696,(R Z4209 u96 96),Z7386,Z696⟩,⟨(R u93 Z1491 93),(R Z4866 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z5557,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3082 124),Z6396,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,Z6762,(R u1 Z39 1)⟩,⟨(R u84 Z1028 84),Z4507,Z7695,(R u84 Z1028 84)⟩,⟨(R u103 Z1798 103),Z5163,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2552 113),(R Z5688 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z269,Z3762,Z6955,Z269⟩,⟨Z1182,(R Z4656 u106 106),Z1182,Z1182⟩,⟨Z1954,Z5281,Z1954,Z1954⟩,⟨Z2748,(R Z5800 u106 106),Z2748,Z2748⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4011 u72 72),(R Z7233 u24 24),(R (R Z508 u76 76) u106 106)⟩,⟨Z1374,(R Z4804 u72 72),Z1374,Z1374⟩,⟨(R u44 Z2150 44),(R Z5490 u106 106),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u128 Z2877 128),Z6072,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4250 u127 127),(R Z7508 u24 24),(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),(R (R Z4893 u72 72) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R Z5586 u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R Z6460 u24 24),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R Z6821 u24 24),(R u65 Z71 65)⟩,⟨(R u29 Z1050 29),(R Z4535 u96 96),Z7742,(R u29 Z1050 29)⟩,⟨(R u44 Z1826 44),Z5210,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2589 49),(R Z5711 u96 96),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z303,Z3811,Z7025,Z303⟩,⟨Z1231,(R Z4690 u127 127),Z1231,Z1231⟩,⟨(R u103 Z2004 103),Z5418,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2773,(R Z5843 u106 106),Z2773,Z2773⟩⟩,⟨⟨Z557,(R (R Z4046 u72 72) u127 127),Z7311,Z557⟩,⟨Z1405,(R (R Z4825 u72 72) u127 127),Z1405,Z1405⟩,⟨(R Z2236 u108 108),(R Z5514 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2934 113),Z6216,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4363,Z7528,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5093,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R (R Z5607 u96 96) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u128 (R u124 Z3307 124) 128),Z6520,(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,Z6857,(R u65 Z118 65)⟩,⟨(R Z1118 u24 24),Z4571,Z7835,(R Z1118 u24 24)⟩,⟨Z1850,Z5235,Z1850,Z1850⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z5738 u96 96),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3853,Z7091,(R u103 Z346 103)⟩,⟨Z1309,(R Z4731 u127 127),Z1309,Z1309⟩,⟨(R u103 Z2029 103),Z5438,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2791,Z5938,Z2791,Z2791⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4162 u106 106),(R Z7339 u24 24),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z4845 u72 72),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z5536 u96 96),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z2985 124),Z6352,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u84 Z924 84),Z4406,Z7580,(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5115,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),(R Z5636 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3373,Z6584,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z6725,(R u65 Z26 65)⟩,⟨(R u84 Z1016 84),(R Z4467 u127 127),(R Z7662 u24 24),(R u84 Z1016 84)⟩,⟨(R Z1760 u106 106),(R Z5146 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2523 49),(R Z5665 u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,Z6922,(R u65 Z232 65)⟩,⟨Z1164,Z4604,Z1164,Z1164⟩,⟨Z1924,(R Z5264 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z5774,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3886,(R Z7203 u24 24),Z459⟩,⟨Z1352,(R Z4774 u72 72),Z1352,Z1352⟩,⟨(R u103 Z2064 103),(R Z5466 u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6012,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z711 80),Z4216,Z7491,(R u80 Z711 80)⟩,⟨(R u93 Z1495 93),(R Z4871 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),(R Z5568 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6416,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,Z6770,(R u1 Z43 1)⟩,⟨(R u84 Z1032 84),(R Z4515 u96 96),Z7707,(R u84 Z1032 84)⟩,⟨(R u103 Z1809 103),(R Z5174 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2556 113),Z5693,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z283,Z3767,(R Z6973 u24 24),Z283⟩,⟨Z1187,(R Z4666 u106 106),Z1187,Z1187⟩,⟨Z1962,(R Z5293 u106 106),Z1962,Z1962⟩,⟨Z2752,Z5805,Z2752,Z2752⟩⟩,⟨⟨Z512,(R (R Z4022 u72 72) u106 106),Z7249,Z512⟩,⟨Z1380,(R Z4809 u72 72),Z1380,Z1380⟩,⟨Z2161,Z5495,Z2161,Z2161⟩,⟨(R u128 Z2883 128),(R Z6124 u24 24),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z776,Z4322,Z7513,Z776⟩,⟨(R u93 Z1531 93),(R Z4899 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z5592,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),(R Z6477 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,Z6831,(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),(R Z4546 u96 96),Z7756,(R u93 Z1076 93)⟩,⟨Z1830,(R Z5215 u106 106),Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R (R Z5716 u96 96) u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z317,Z3821,Z7048,Z317⟩,⟨Z1254,Z4696,Z1254,Z1254⟩,⟨(R u103 Z2013 103),Z5422,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2777,(R (R Z5849 u106 106) u127 127),Z2777,Z2777⟩⟩,⟨⟨(R Z561 u76 76),Z4130,Z7316,(R Z561 u76 76)⟩,⟨Z1409,(R Z4829 u72 72),Z1409,Z1409⟩,⟨(R Z2240 u108 108),Z5519,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2952,Z6240,Z2952,Z2952⟩⟩,⟨⟨Z883,Z4370,Z7536,Z883⟩,⟨(R u29 Z1568 29),Z5098,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z5612,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3319,Z6536,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,Z6869,(R u65 Z128 65)⟩,⟨Z1122,Z4576,Z1122,Z1122⟩,⟨Z1857,Z5242,Z1857,Z1857⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z5743 u96 96),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z360,Z3861,(R Z7109 u24 24),Z360⟩,⟨Z1323,(R Z4755 u72 72),Z1323,Z1323⟩,⟨Z2043,Z5444,Z2043,Z2043⟩,⟨Z2805,Z5960,Z2805,Z2805⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4167,Z7351,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1471 29),(R (R Z4850 u72 72) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),(R (R Z5541 u96 96) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3011,Z6358,Z3011,Z3011⟩⟩,⟨⟨Z934,Z4422,(R Z7634 u24 24),Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5121,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R Z5642 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3385,Z6606,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3467,Z6740,(R u65 Z30 65)⟩,⟨(R u84 Z1020 84),(R Z4486 u106 106),(R Z7674 u24 24),(R u84 Z1020 84)⟩,⟨Z1765,Z5151,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z5670,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z250,Z3733,Z6930,Z250⟩,⟨(R Z1171 u24 24),(R Z4619 u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,(R Z5270 u106 106),Z1940,Z1940⟩,⟨Z2731,Z5781,Z2731,Z2731⟩⟩,⟨⟨(R u12 Z472 12),(R Z3983 u72 72),Z7207,(R u12 Z472 12)⟩,⟨Z1356,(R Z4780 u72 72),Z1356,Z1356⟩,⟨Z2073,(R Z5472 u127 127),Z2073,Z2073⟩,⟨(R u128 Z2868 128),Z6024,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z722,(R Z4227 u106 106),Z7496,Z722⟩,⟨(R u93 Z1499 93),(R (R Z4883 u72 72) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z5573,Z2329,Z2329⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6432,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R Z6794 u24 24),(R u65 Z63 65)⟩,⟨(R u84 Z1036 84),(R (R Z4526 u96 96) u106 106),Z7718,(R u84 Z1036 84)⟩,⟨Z1818,Z5179,Z1818,Z1818⟩,⟨Z2575,Z5698,Z2575,Z2575⟩⟩,⟨⟨Z293,Z3774,Z6982,Z293⟩,⟨Z1193,(R (R Z4671 u106 106) u127 127),Z1193,Z1193⟩,⟨Z1968,Z5299,Z1968,Z1968⟩,⟨Z2762,(R Z5810 u127 127),Z2762,Z2762⟩⟩,⟨⟨(R u12 Z519 12),(R Z4027 u72 72),Z7267,(R u12 Z519 12)⟩,⟨Z1384,(R (R Z4815 u72 72) u96 96),Z1384,Z1384⟩,⟨(R u44 Z2199 44),Z5501,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2893,Z6180,Z2893,Z2893⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4334,Z7518,(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u93 Z1535 93),(R Z5062 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2365 109),(R Z5597 u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3229,(R Z6488 u24 24),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z6842,(R u1 Z100 1)⟩,⟨(R u93 Z1088 93),Z4554,Z7771,(R u93 Z1088 93)⟩,⟨Z1834,(R Z5224 u96 96),Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R Z5721 u96 96),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3829,Z7066,(R Z325 u39 39)⟩,⟨(R u93 Z1281 93),(R Z4705 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2020 103),Z5429,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2781,(R Z5856 u127 127),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z567 12),Z4142,Z7323,(R u12 Z567 12)⟩,⟨Z1413,(R Z4834 u72 72),Z1413,Z1413⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5525 u106 106),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2965,Z6256,Z2965,Z2965⟩⟩,⟨⟨(R Z905 u20 20),Z4381,Z7543,(R Z905 u20 20)⟩,⟨(R u93 Z1593 93),Z5103,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5618 u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3328,Z6552,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3649,Z6876,(R u12 Z146 12)⟩,⟨Z1134,(R Z4586 u127 127),Z1134,Z1134⟩,⟨(R Z1866 u108 108),(R Z5247 u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2665 124),(R (R Z5749 u96 96) u127 127),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3874,Z7120,(R (R Z378 u16 16) u24 24)⟩,⟨Z1333,(R Z4759 u72 72),Z1333,Z1333⟩,⟨Z2047,Z5450,Z2047,Z2047⟩,⟨Z2817,Z5980,Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4175,Z7362,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R (R Z4855 u72 72) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z5546,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3023 u60 60),Z6368,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z958 u20 20),Z4431,(R Z7639 u24 24),(R Z958 u20 20)⟩,⟨Z1712,(R Z5127 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z5648,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3395,Z6620,Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39367 ok39367)
