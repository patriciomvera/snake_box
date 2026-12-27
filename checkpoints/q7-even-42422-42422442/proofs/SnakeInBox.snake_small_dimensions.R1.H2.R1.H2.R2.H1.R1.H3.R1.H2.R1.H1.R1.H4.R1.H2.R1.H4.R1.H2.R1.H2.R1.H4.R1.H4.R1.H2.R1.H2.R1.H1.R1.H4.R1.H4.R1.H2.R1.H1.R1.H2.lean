import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s38144 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473693) (lf 90170020102166) (lf 286725)) (node (lf 1269899) (lf 13087653934) (lf 1269899) (lf 1269899)) (node (lf 499765) (lf 7822230222052832739358) (lf 499765) (lf 499765)) (node (lf 761941) (lf 1153003976569085974) (lf 761941) (lf 761941))) (node (node (lf 40134925950981) (lf 3162439) (lf 140751448047696) (lf 40134925950981)) (node (lf 1035927981061849222) (lf 6420151563962208682000) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 1008923970718318632) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 1130537660042870852) (lf 7852630117) (lf 7852630117))) (node (node (lf 96216999387271) (lf 3342709) (lf 9445777902016500924472) (lf 96216999387271)) (node (lf 1581229) (lf 8265060158517142978576) (lf 1581229) (lf 1581229)) (node (lf 8707854109071898132676) (lf 8265006135112823734324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 129751499767816) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136348821) (lf 918841536836894748) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 900805692213231644) (lf 135801968320663) (lf 135801968320663)) (node (lf 65427317907527) (lf 1130494775062216712) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007273) (lf 134149814779916) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1597579) (lf 3309863) (lf 8707745990788493377558) (lf 1597579)) (node (lf 10551960965571011592206) (lf 12214362166) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 7896125284738862252062) (lf 4228243487) (lf 4228243487)) (node (lf 778327) (lf 16846225512) (lf 778327) (lf 778327))) (node (node (lf 900803498022609028) (lf 3391829) (lf 8707610890496253411364) (lf 900803498022609028)) (node (lf 3154485291) (lf 8264843985735028801552) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 7379517379178834346028) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1130534363923857512) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389073414974177288) (lf 3383707) (lf 9445669823322025230406) (lf 10035389073414974177288)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 7896107283534492270646) (lf 5436448841) (lf 5436448841)) (node (lf 1941737) (lf 9002758780282980319240) (lf 1941737) (lf 1941737))) (node (node (lf 100615582834835) (lf 900809546275553310) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638497305) (lf 95667980976156) (lf 31339638497305) (lf 31339638497305)) (node (lf 14430150857) (lf 1130494775330652172) (lf 14430150857) (lf 14430150857)) (node (lf 8657838145) (lf 7674521152677973508110) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000343173) (lf 3457327) (lf 101166210285606) (lf 10000343173)) (node (lf 1368227) (lf 954873085252239432) (lf 1368227) (lf 1368227)) (node (lf 12953559225) (lf 918829986595848232) (lf 12953559225) (lf 12953559225)) (node (lf 141302345490641) (lf 1062939679260966939) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 8781713118765142343716) (lf 81000834017446539126980612)) (node (lf 11068532865973856010252) (lf 918813493921382416) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638012041) (lf 112161729380396) (lf 15638012041) (lf 15638012041)) (node (lf 16577781959) (lf 8707493781512778776584) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 954870333050617872) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 6641611576436974796824) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206729) (lf 112163071557696) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 8707754990291166740488) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900690) (lf 109962102112296) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 8265060165114212745244) (lf 499755) (lf 499755)) (node (lf 1843353) (lf 1130517865209397262) (lf 1843353) (lf 1843353)) (node (lf 3482023) (lf 8707601871202370748430) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 3473723) (lf 114362363281476) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 1008922871206674499) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 1008906378532012072) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 1130512370469748792) (lf 1876131) (lf 1876131))) (node (node (lf 7526974222789667537028) (lf 3309929) (lf 8707908129171172032550) (lf 7526974222789667537028)) (node (lf 11142328850567594852366) (lf 7084360451406527102992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947140) (lf 105564793733166) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742763) (lf 9002677715489687502856) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801187861) (lf 918823944382414872) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508531) (lf 112160387203096) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327135043605) (lf 8265105231896812109908) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 7231763265011608305676) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10268893333) (lf 864785690951942188) (lf 10268893333) (lf 10268893333)) (node (lf 1564827) (lf 6641602572536254922782) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 1130531059751780372) (lf 1810587) (lf 1810587)) (node (lf 3440913) (lf 82473304375316) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 127553416003606) (lf 77978150488493595035746308)) (node (lf 10478164998020038606868) (lf 918833290969448500) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 7527091324072197799966) (lf 12953559221) (lf 12953559221)) (node (lf 761885) (lf 11140382747) (lf 761885) (lf 761885))) (node (node (lf 40134926082057) (lf 3375437) (lf 140753058660456) (lf 40134926082057)) (node (lf 57727112241189) (lf 7526956208386795044880) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 7527055302971760164908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 1130531063107223622) (lf 7852564517) (lf 7852564517))) (node (node (lf 6420178585566483398790) (lf 3277175) (lf 8707755023276515573828) (lf 6420178585566483398790)) (node (lf 1466419) (lf 123154966773776) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 8265060178308352278580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1648378493627318318) (lf 140746616209416) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7822230220957885309074) (lf 1008892084880695324) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076626847213796245654) (lf 1008892084880736284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672278) (lf 1130517864806744072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248886969) (lf 8707601870102859120652) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1089541) (lf 3424553) (lf 8707800033984021921814) (lf 1089541)) (node (lf 105014031999119) (lf 918841539252813888) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292335) (lf 116558836432926) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 16375513115) (lf 15101321375) (lf 15101321375))) (node (node (lf 9597722763) (lf 3539285) (lf 7305739405685070168100) (lf 9597722763)) (node (lf 15772000427) (lf 6641539514444890226704) (lf 15772000427) (lf 15772000427)) (node (lf 13490512069) (lf 7527136367765052981292) (lf 13490512069) (lf 13490512069)) (node (lf 7986864231) (lf 1130534364192292972) (lf 7986864231) (lf 7986864231))) (node (node (lf 1225023080250834952) (lf 711647910458277904) (lf 9445804931310846591046) (lf 1225023080250834952)) (node (lf 29140480991253) (lf 810731499300388888) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 112162400469046) (lf 5436416017) (lf 5436416017)) (node (lf 17248886993) (lf 7674674271766769500168) (lf 17248886993) (lf 17248886993))) (node (node (lf 118208171548823) (lf 963859941058854942) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107974297) (lf 7379517370382741323804) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843415) (lf 1130517865075179532) (lf 1843415) (lf 1843415)) (node (lf 17248821441) (lf 108861181181966) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 130853024677926) (lf 11074117765)) (node (lf 29140078370853) (lf 954875282128011340) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 864790088797028392) (lf 565315) (lf 565315)) (node (lf 17248821457) (lf 1130504672680280102) (lf 17248821457) (lf 17248821457))) (node (node (lf 95118293049483) (lf 3490145) (lf 7674674288259443916838) (lf 95118293049483)) (node (lf 11611185293) (lf 9664004112) (lf 11611185293) (lf 11611185293)) (node (lf 5167996939) (lf 117659287601196) (lf 5167996939) (lf 5167996939)) (node (lf 1908841) (lf 6124958618387998687240) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 9664225296) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 6715425574329711493144) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 8265105220901695832128) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 8707800026287440527368) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 112163272884264) (lf 1253401) (lf 1253401)) (node (lf 516123) (lf 8265105201110486532124) (lf 516123) (lf 516123)) (node (lf 761939) (lf 1130537656418992142) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 8560036925811680657422) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 140750642741316) (lf 9597689991)) (node (lf 56628003282983) (lf 14228676692) (lf 56628003282983) (lf 56628003282983)) (node (lf 117111747322053) (lf 1008911876090232872) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 1130533261190987832) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980976582788) (lf 3260781) (lf 8781713119864653971494) (lf 7527046286980976582788)) (node (lf 12819226791) (lf 8264952072126085890064) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939107644646129676) (lf 8265060175009817395246) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 6124994647185017716744) (lf 1941613) (lf 1941613))) (node (node (lf 99516071190675) (lf 963859940656201752) (lf 99516071190675) (lf 99516071190675)) (node (lf 30239992635415) (lf 117657945423896) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726246480931749908) (lf 137998641618964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577650871) (lf 9445372553860781031436) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094446217) (lf 954857689941966892) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056371) (lf 7822194193255813709854) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 1153059503249293332) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 108861583835156) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 6789149499130388987926) (lf 1335429)) (node (lf 121506572181645) (lf 1008913530995081268) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058205) (lf 7527136360068471586846) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 13153894427) (lf 14832804045) (lf 14832804045))) (node (node (lf 84122371432583) (lf 3490125) (lf 140753327095916) (lf 84122371432583)) (node (lf 31338833158153) (lf 702640709391581200) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 95669054717996) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 1130538759688732742) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206245908614) (lf 3219847) (lf 9076734940747651481668) (lf 783713206245908614)) (node (lf 7717969971) (lf 6420169582758764707864) (lf 7717969971) (lf 7717969971)) (node (lf 7449747527) (lf 116560312827956) (lf 7449747527) (lf 7449747527)) (node (lf 16040960233) (lf 8560027915313891016712) (lf 16040960233) (lf 16040960233))) (node (node (lf 1237015) (lf 774708756708950046) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 7527046286976412385308) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038151) (lf 1130537656016338952) (lf 14967038151) (lf 14967038151)) (node (lf 2056435) (lf 8560226075896518934540) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 108862657576996) (lf 4630585349)) (node (lf 999903581552459926) (lf 963875884313002048) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 70922862583865) (lf 819749693805658152) (lf 70922862583865) (lf 70922862583865)) (node (lf 12987084341976450695248) (lf 16846340214) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 7453250302387237781643) (lf 3473751) (lf 9002839860469435924516) (lf 7453250302387237781643)) (node (lf 1417261) (lf 7526983229984559317008) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 105564659515436) (lf 13490512009) (lf 13490512009)) (node (lf 6912794663) (lf 1130538762775740532) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956873) (lf 810737552788455440) (lf 9445795929609149972560) (lf 9731956873)) (node (lf 64325255864357) (lf 918817891967893528) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 117659958689846) (lf 53331750395921) (lf 53331750395921)) (node (lf 1153052362330144976) (lf 7305793433487435923464) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 118208171532435) (lf 13087522846) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639129) (lf 7822284264148849655836) (lf 12416639129) (lf 12416639129)) (node (lf 15101239497) (lf 1130537656284774412) (lf 15101239497) (lf 15101239497)) (node (lf 3219847) (lf 130851414065166) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 108863999754296) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 963882483530252364) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 963869282075574312) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 1130531060959739942) (lf 942187) (lf 942187))) (node (node (lf 112709673787525) (lf 3195235) (lf 9076626837863919976486) (lf 112709673787525)) (node (lf 103915460010125) (lf 7379472327789397770256) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 98967723868206) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 8707502788712033533960) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1220629) (lf 711652308504789016) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 98966247473176) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 112163608428616) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 8707908112678497615880) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759285257) (lf 1335336) (lf 31337759285257) (lf 31337759285257)) (node (lf 11584834534455200006170) (lf 783713199668396062) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778315) (lf 10403086356) (lf 778315) (lf 778315)) (node (lf 3326217) (lf 9002839848374808018958) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 130855172161606) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 14362894422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 1008916274136809512) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 1130538758749208632) (lf 1990851) (lf 1990851))) (node (node (lf 25840603766799) (lf 3285391) (lf 8560172056890246201400) (lf 25840603766799)) (node (lf 131403384938639) (lf 7822239221555506102288) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 116559910174766) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693645) (lf 8559964864919107715080) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136283283) (lf 13087473688) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 6420178592157042720796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832804037) (lf 138005219033115) (lf 14832804037) (lf 14832804037)) (node (lf 2023669) (lf 91268860657676) (lf 2023669) (lf 2023669))) (node (node (lf 828746454143238280) (lf 1008900880973979692) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 6715398556030482104350) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 1130511268676403222) (lf 1663131) (lf 1663131)) (node (lf 3326231) (lf 134150351650836) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 9445561710542689075222) (lf 1335431)) (node (lf 990895282651873420) (lf 918834384642531382) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592303) (lf 105563719991326) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 13288824902) (lf 1826911) (lf 1826911))) (node (node (lf 7379382255801213173892) (lf 3457359) (lf 140753863966836) (lf 7379382255801213173892)) (node (lf 10920724715757726105608) (lf 7084252365015470014480) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120453641) (lf 7896017206044386557996) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1130537660848177232) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898509) (lf 3441021) (lf 8560226107782356140102) (lf 44531361898509)) (node (lf 16308936883) (lf 85772107743256) (lf 16308936883) (lf 16308936883)) (node (lf 7449698319) (lf 7527136373262611120182) (lf 7449698319) (lf 7449698319)) (node (lf 17248936145) (lf 6789149491433807593480) (lf 17248936145) (lf 17248936145))) (node (node (lf 47830836371475) (lf 819744752982736926) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558553) (lf 7084333436405832597532) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577650839) (lf 1130484879725854732) (lf 16577650839) (lf 16577650839)) (node (lf 1711438234930348092) (lf 9445804899425009385484) (lf 1711438234930348092) (lf 1711438234930348092)))) (node (node (node (lf 2483200005) (lf 3522861) (lf 130852890460196) (lf 2483200005)) (node (lf 319523) (lf 12885450816) (lf 319523) (lf 319523)) (node (lf 1441222253865320508) (lf 963864884028997672) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1585337444088922192) (lf 747687700647411739) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 42333143965709) (lf 3473755) (lf 8707755005684329529380) (lf 42333143965709)) (node (lf 11068316684945203691532) (lf 810727101253877776) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13490495625) (lf 109962706092076) (lf 13490495625) (lf 13490495625)) (node (lf 15638257831) (lf 7231754255613330292744) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697043081) (lf 918813493921603600) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337380) (lf 6715389545532692463640) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432137) (lf 109964048269376) (lf 14027432137) (lf 14027432137)) (node (lf 16577896691) (lf 9076680864566774104072) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782210711) (lf 95668450738216) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526425) (lf 8265042150715703230492) (lf 12953526425) (lf 12953526425)) (node (lf 14295834777) (lf 1130494775464869902) (lf 14295834777) (lf 14295834777)) (node (lf 3318163) (lf 6125057700878335901710) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 130854232637496) (lf 2617319431)) (node (lf 810742502000967812) (lf 13691543628) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 900819985864507432) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1130537658029604902) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 3178857) (lf 8707755006783841157158) (lf 95118293049477)) (node (lf 61026049777679) (lf 94567664025616) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 7527136368864564609070) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 7305577260705321746440) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004497941) (lf 864780748853870616) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 8265006119719660945432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 116561923440716) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 65428660084791) (lf 8781713103371979554824) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1261038683667218440) (lf 810742501865848876) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548443) (lf 963857187447570462) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 1130504671472320532) (lf 1827037) (lf 1827037)) (node (lf 3260685) (lf 9445669792535699652622) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 127557308317776) (lf 13355901063)) (node (lf 127005338427527) (lf 15033983072) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172895966150788) (lf 13690830888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 1130517868833275972) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154370575) (lf 3195253) (lf 9002902921859335503928) (lf 3154370575)) (node (lf 12953444497) (lf 7822284257551779889168) (lf 12953444497) (lf 12953444497)) (node (lf 114912724033677) (lf 7084369478396991160372) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 107761266884616) (lf 15906726093) (lf 15906726093))) (node (node (lf 99516071190661) (lf 819744752848519196) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091751) (lf 8264852999531353325596) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 1130485978969063432) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023609) (lf 114358605185036) (lf 2023609) (lf 2023609))) (node (node (lf 221195) (lf 13087637548) (lf 221195) (lf 221195)) (node (lf 4362575901) (lf 8264925058224903012382) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 1130533258909286422) (lf 6510321741) (lf 6510321741)) (node (lf 3473689) (lf 8560181044298291658772) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 548875) (lf 3490077) (lf 101165136543766) (lf 548875)) (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 8264952079822667284510) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 11006148635) (lf 6241820701) (lf 6241820701))) (node (node (lf 22541666230281) (lf 3408201) (lf 129757942218856) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 6641512492847125954576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 14362001448) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 1130538759554515012) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938927759) (lf 3162487) (lf 9076870042139403075640) (lf 96217938927759)) (node (lf 1417361) (lf 112159850332176) (lf 1417361) (lf 1417361)) (node (lf 8117504253868195217548) (lf 105565196386356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1067481769849749676) (lf 130851011411976) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283269) (lf 954852741669879836) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 918820090991149084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1130504670667014152) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 135249326424076) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1335443) (lf 3326247) (lf 7674737329858134196246) (lf 1335443)) (node (lf 10551960982613777399830) (lf 900825489529700416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 8265060166213724373022) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 15838961772) (lf 6376054815) (lf 6376054815))) (node (node (lf 1006739467) (lf 3424597) (lf 9002758795676143108132) (lf 1006739467)) (node (lf 90068884478223274941366282) (lf 85771570872336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 7822239236948668891180) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1130537662458789992) (lf 7986815079) (lf 7986815079))) (node (node (lf 10035389073414974177288) (lf 734170311808974864) (lf 8707908146763358076998) (lf 10035389073414974177288)) (node (lf 31339638579237) (lf 8264852997332330070040) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 109963377180726) (lf 6510223437) (lf 6510223437)) (node (lf 17248919761) (lf 9445480638052814864392) (lf 17248919761) (lf 17248919761))) (node (node (lf 118207768879251) (lf 918821190502998046) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953443865) (lf 7527082315773431414812) (lf 35737953443865) (lf 35737953443865)) (node (lf 1761493) (lf 1130504670935449612) (lf 1761493) (lf 1761493)) (node (lf 2105569) (lf 90169483231246) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11074084997) (lf 3506479) (lf 108862791794726) (lf 11074084997)) (node (lf 1400995) (lf 963880282359513160) (lf 1400995) (lf 1400995)) (node (lf 17248559289) (lf 963865983540641832) (lf 17248559289) (lf 17248559289)) (node (lf 15101305041) (lf 1130533259848810532) (lf 15101305041) (lf 15101305041))) (node (node (lf 86321394720907) (lf 3408225) (lf 9445795905419894161444) (lf 86321394720907)) (node (lf 11611234469) (lf 954842291477217296) (lf 11611234469) (lf 11611234469)) (node (lf 8560226109437932765320) (lf 7896161321232462676012) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 8781280757807751200776) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 963849490866397200) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 6715398552731947221016) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027399313) (lf 7896161332227578953792) (lf 14027399313) (lf 14027399313)) (node (lf 7852679253) (lf 9076689871766028861448) (lf 7852679253) (lf 7852679253))) (node (node (lf 7896026202252887867526) (lf 109955995164712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499739) (lf 112160655638556) (lf 499739) (lf 499739)) (node (lf 1646745) (lf 1130531059349127182) (lf 1646745) (lf 1646745)) (node (lf 3514795) (lf 9076536752677232869390) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617434119) (lf 3506491) (lf 127556503011396) (lf 2617434119)) (node (lf 1368103) (lf 1008922877850550356) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 12214255656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1130517868027969592) (lf 1925351) (lf 1925351))) (node (node (lf 7527046280383705464964) (lf 3342697) (lf 9003056034351061729318) (lf 7527046280383705464964)) (node (lf 11142328850567594819598) (lf 7379508356586416799760) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344237589254090412032012) (lf 8265042160611307880494) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 9445399573259522048008) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801122309) (lf 918817891968114712) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339772698647) (lf 8265096191712208519192) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879364) (lf 117661971955796) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880279) (lf 7305550241306580729868) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462601) (lf 878307491996762156) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 6715389548831227346974) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 1130533258775068692) (lf 1827027) (lf 1827027)) (node (lf 3457297) (lf 7674521155976508391444) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 129752439291926) (lf 1106053)) (node (lf 10478164998020038606860) (lf 918833285130903604) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 7822239229252087496734) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 16845684774) (lf 15101305045) (lf 15101305045))) (node (node (lf 79790579942186610048679940) (lf 3391821) (lf 130857722298476) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 7822104113566684741648) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 7822203208151649861676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 1130533262130511942) (lf 6778560549) (lf 6778560549))) (node (node (lf 711647915559436422) (lf 3342711) (lf 9076689904751377694788) (lf 711647915559436422)) (node (lf 3691421747) (lf 5829873772398985314328) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 112162266251316) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 6125057697579801018376) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822230218758660702340) (lf 10940022812) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 10469310492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 1130531058946473992) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105529) (lf 6789149493632830849036) (lf 2105529) (lf 2105529)))) (node (node (node (lf 872488965) (lf 3457321) (lf 8707908120375079010326) (lf 872488965)) (node (lf 122606218043535) (lf 954868685058244672) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 8265105202209998159902) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 16846323828) (lf 14967038111) (lf 14967038111))) (node (node (lf 11476770955) (lf 3359063) (lf 8560118002699601379364) (lf 11476770955)) (node (lf 11745452171) (lf 6715326490739862650896) (lf 11745452171) (lf 11745452171)) (node (lf 110514274869385) (lf 7822284272944942678060) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 1130537662727225452) (lf 7449927719) (lf 7449927719))) (node (node (lf 79724190736521) (lf 107212047712272) (lf 8707908152260916215888) (lf 79724190736521)) (node (lf 64324987412517) (lf 819738698689347608) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223377) (lf 8265096208204882935862) (lf 6510223377) (lf 6510223377)) (node (lf 2105577) (lf 8560117987306438590472) (lf 2105577) (lf 2105577))) (node (node (lf 100615582834823) (lf 1008893184392585246) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 8264961085922410414108) (lf 12416639157) (lf 12416639157)) (node (lf 15101255833) (lf 1130531059214909452) (lf 15101255833) (lf 15101255833)) (node (lf 3162371) (lf 114358739402766) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 135251071254566) (lf 13221601413)) (node (lf 55528894341157) (lf 954875276826345539) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 900818886352863272) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 1130511269750145062) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112710479093899) (lf 3514795) (lf 8560118003799113007142) (lf 112710479093899)) (node (lf 15906218149) (lf 6420241635954756255760) (lf 15906218149) (lf 15906218149)) (node (lf 15772262603) (lf 123156845821996) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 6789041405042750504968) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013723795) (lf 13087408144) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 7084360455804573614104) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718215763) (lf 117660629778496) (lf 7718215763) (lf 7718215763)) (node (lf 64328208916533) (lf 9002947931467330224136) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 13745439023113) (lf 116561319460904) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 117658213859356) (lf 417835) (lf 417835)) (node (lf 761931) (lf 1130538755930636302) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 8707610878401625505806) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 114362497499206) (lf 10134560903)) (node (lf 30239724199943) (lf 1008923977362178134) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907840344261) (lf 12885426216) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1130534360702631992) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3309933) (lf 9445804913718660546598) (lf 1171471)) (node (lf 11745419407) (lf 98965710602256) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114897932) (lf 112161863598126) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742797) (lf 7231799291609604079624) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108257235091) (lf 1008913529116033048) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258007) (lf 123155503644696) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295916741) (lf 137998775836694) (lf 14295916741) (lf 14295916741)) (node (lf 1112522164304265398) (lf 81373255860236) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10268876937) (lf 954857684640227372) (lf 10268876937) (lf 10268876937)) (node (lf 1400987) (lf 7895981169550786134046) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 10403102742) (lf 1728715) (lf 1728715)) (node (lf 3326229) (lf 114359142055956) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 7305739397988488773654) (lf 1597573)) (node (lf 846763051944411276) (lf 12080930868) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 7822284265248361283614) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 13154607172) (lf 14832803997) (lf 14832803997))) (node (node (lf 110510650499207) (lf 3539277) (lf 135255903092846) (lf 110510650499207)) (node (lf 57728185999397) (lf 6420169578360718196752) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 7084360466799689891884) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 1130531063778312272) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 3375485) (lf 9445669822222513602628) (lf 783713206178758790)) (node (lf 92487031301390908245950482) (lf 6641530511643681980440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436399631) (lf 8265105214304626065460) (lf 5436399631) (lf 5436399631)) (node (lf 1958125) (lf 8707601867903835865096) (lf 1958125) (lf 1958125))) (node (node (lf 30238650343447) (lf 774706001822973982) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813353) (lf 7822194192156302082076) (lf 31339772813353) (lf 31339772813353)) (node (lf 14967038103) (lf 1130538755527983112) (lf 14967038103) (lf 14967038103)) (node (lf 2056427) (lf 8707800028486463782924) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1409392645) (lf 3440941) (lf 114360215797796) (lf 1409392645)) (node (lf 999903581552459918) (lf 963877535526600768) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187619047702584) (lf 900814488306286632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 17180917787) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1155085) (lf 3359067) (lf 9445561718239270469668) (lf 1155085)) (node (lf 59926403964965) (lf 7822131135164449013776) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595147913) (lf 7822320301741961707564) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 5239505895649074839560) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059465) (lf 810727102260609040) (lf 9445804936808404729936) (lf 114908697059465)) (node (lf 64325255864341) (lf 1008889885857480728) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750363153) (lf 123157516910646) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986913395) (lf 7674728314962298044424) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 94560953106467) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703129) (lf 7896071240443822080028) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843413) (lf 1130538755796418572) (lf 1843413) (lf 1843413)) (node (lf 3227907) (lf 134149948997646) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3408183) (lf 114361557975096) (lf 1105927)) (node (lf 99517413499013) (lf 1008918477656555596) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 1008905279020367912) (lf 1630403) (lf 1630403)) (node (lf 876611) (lf 1062940778772611099) (lf 876611) (lf 876611))) (node (node (lf 95118293082253) (lf 3228003) (lf 9445561719338782097446) (lf 95118293082253)) (node (lf 130303739076749) (lf 7527046280379342618640) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 7527091332868290822190) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621353597059530792) (lf 9002650693891923230728) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 15944596496403) (lf 89620398538776) (lf 15944596496403) (lf 15944596496403)) (node (lf 6936804533563976614036) (lf 7084369463003828371480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 116561655005256) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 9003056017858387312648) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428896601853558792) (lf 548904) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564861) (lf 819741997224230942) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 16845537300) (lf 680011) (lf 680011)) (node (lf 3358987) (lf 8560181040999756775438) (lf 3358987) (lf 3358987)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 134153707094086) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 15033172003) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 13422362664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1153059505665212472) (lf 1990819) (lf 1990819))) (node (node (lf 2080514063) (lf 3482023) (lf 8707746009480191049784) (lf 2080514063)) (node (lf 8781505959233624260750) (lf 8264961079325340647440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 8265105211006091182126) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693613) (lf 90169080578056) (lf 7315693613) (lf 7315693613))) (node (node (lf 86321931657349) (lf 734173611149213724) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 7084261378811794538524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803989) (lf 1130480481410842632) (lf 14832803989) (lf 14832803989)) (node (lf 2105591) (lf 101164465455116) (lf 2105591) (lf 2105591))) (node (node (lf 237595) (lf 1008913530458210348) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 7379481342685233922078) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1130512368188047382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375385) (lf 135249863294996) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 7305793441184017317910) (lf 1597575)) (node (lf 8117414155484147122316) (lf 1008906378532012067) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592287) (lf 7896107270340352737310) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 16845946950) (lf 6510338135) (lf 6510338135))) (node (node (lf 900799099506311300) (lf 3244369) (lf 140753998184566) (lf 900799099506311300)) (node (lf 10920940896786378440740) (lf 7379400270195359711248) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259986953) (lf 8264952087519248678956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1130538760359821392) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898505) (lf 3473789) (lf 8707800060372300988486) (lf 44531361898505)) (node (lf 12282388627) (lf 711652306692849688) (lf 12282388627) (lf 12282388627)) (node (lf 7449665551) (lf 8265006136212335362102) (lf 7449665551) (lf 7449665551)) (node (lf 2105583) (lf 7674593206973476683784) (lf 2105583) (lf 2105583))) (node (node (lf 47832447049751) (lf 864780749256523806) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772715033) (lf 7527055294175667142684) (lf 31339772715033) (lf 31339772715033)) (node (lf 135804116164759) (lf 1130485979237498892) (lf 135804116164759) (lf 135804116164759)) (node (lf 1711438234393477180) (lf 81373390077966) (lf 1711438234393477180) (lf 1711438234393477180)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 134151425392676) (lf 4630683653)) (node (lf 352291) (lf 13087801408) (lf 352291) (lf 352291)) (node (lf 1441222253865320504) (lf 1008900880973791272) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1585337444088905808) (lf 828752495148040219) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 42334217707533) (lf 3490139) (lf 8707908128071660404772) (lf 42334217707533)) (node (lf 11068532865973856059428) (lf 819734300642836496) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595131529) (lf 7822338316140471222316) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 7305541231908302716936) (lf 16577847527) (lf 16577847527))) (node (node (lf 14026940557) (lf 918841536031588368) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 7822194189957278826520) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206733) (lf 7822338327135587500096) (lf 15101206733) (lf 15101206733)) (node (lf 16443662547) (lf 9445615746041636225032) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782145159) (lf 98966985670696) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992472) (lf 109961632350236) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1745049) (lf 1130504671069667342) (lf 1745049) (lf 1745049)) (node (lf 3326211) (lf 6789140487533087719438) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 135252279214136) (lf 4764803079)) (node (lf 1026919682631049378) (lf 13690830915) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 918834384642424872) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1130538757541249062) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093893) (lf 3211625) (lf 8560226090190170095654) (lf 112710479093893)) (node (lf 11142112669538808283150) (lf 7379481334988652527632) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388872717) (lf 7822284274044454305838) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908965) (lf 7674512142180183867400) (lf 1908965) (lf 1908965))) (node (node (lf 46731190542357) (lf 878307490654584856) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 105563317338136) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 8265105227498765598796) (lf 1744981) (lf 1744981)) (node (lf 65427854778423) (lf 9445804897225986129928) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1261038683667202056) (lf 810742495423397932) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 2056381) (lf 1008893184392364062) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1130511268542185492) (lf 1810643) (lf 1810643)) (node (lf 3293453) (lf 8707908115977032499214) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 129756331606096) (lf 13356032135)) (node (lf 819750800901554310) (lf 5756068777307456864272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 963886874261880872) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1130531062973005892) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365067) (lf 3228021) (lf 8560226100085774745656) (lf 87420906365067)) (node (lf 1581231) (lf 105562780467216) (lf 1581231) (lf 1581231)) (node (lf 130306960629957) (lf 8264961099116549947444) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726061) (lf 108860778528776) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136316053) (lf 864780749122306076) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 86871887822876) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 10402988040) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985321) (lf 127552744914956) (lf 17248985321) (lf 17248985321))) (node (node (lf 1286299) (lf 1008901980485607470) (lf 1286299) (lf 1286299)) (node (lf 532541) (lf 95668115193886) (lf 532541) (lf 532541)) (node (lf 794717) (lf 1130534358420930582) (lf 794717) (lf 794717)) (node (lf 3375389) (lf 8560226080294565445652) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286739) (lf 3522845) (lf 108861718052886) (lf 286739)) (node (lf 10478020865789331144716) (lf 864790088998453300) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499757) (lf 98966650126366) (lf 499757) (lf 499757)) (node (lf 761933) (lf 11007123492) (lf 761933) (lf 761933))) (node (node (lf 40133852274697) (lf 3424585) (lf 130857453863016) (lf 40133852274697)) (node (lf 31338833174565) (lf 6715299469142098378768) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 15033172008) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 1153059506470518852) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911371) (lf 3211639) (lf 7674737355146901635140) (lf 96217938911371)) (node (lf 1581201) (lf 116557896908816) (lf 1581201) (lf 1581201)) (node (lf 8707800064226900869260) (lf 109963242962996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 134149546344456) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 954870333855924252) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925158) (lf 954848888546983964) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 1130511267736879112) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007225) (lf 140746884644876) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1597587) (lf 3375401) (lf 8560181045397803286550) (lf 1597587)) (node (lf 10551960982613777399822) (lf 900827140743299136) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 112160789856286) (lf 12953575599) (lf 12953575599)) (node (lf 778271) (lf 16846258284) (lf 778271) (lf 778271))) (node (node (lf 2885787659) (lf 3473749) (lf 9445480653445977653284) (lf 2885787659)) (node (lf 11745468587) (lf 711647908646338576) (lf 11745468587) (lf 11745468587)) (node (lf 12101424440460528091144) (lf 8264961094718503436332) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7047274567) (lf 1130538761970434152) (lf 7047274567) (lf 7047274567))) (node (node (lf 1225023080250851340) (lf 684626312694005776) (lf 9076843028238220197958) (lf 1225023080250851340)) (node (lf 31339638579221) (lf 86871619387416) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436448785) (lf 7896125297933001785398) (lf 5436448785) (lf 5436448785)) (node (lf 2105581) (lf 7231952413996934955016) (lf 2105581) (lf 2105581))) (node (node (lf 87421443301511) (lf 918841536971112478) (lf 87421443301511) (lf 87421443301511)) (node (lf 11511025036863824265240) (lf 8264952078723155656732) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14430150809) (lf 1130511268005314572) (lf 14430150809) (lf 14430150809)) (node (lf 2105537) (lf 91268994875406) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 114360350015526) (lf 13221568645)) (node (lf 1466531) (lf 13422362691) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 1008901980485435432) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17248821469) (lf 1130537657895387172) (lf 17248821469) (lf 17248821469))) (node (node (lf 95117487743115) (lf 3440993) (lf 9445804912619148918820) (lf 95117487743115)) (node (lf 11611234445) (lf 963849490866176016) (lf 11611234445) (lf 11611234445)) (node (lf 1663051) (lf 116559775957036) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 78074452492296) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 8264925054926368129048) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206673) (lf 8265096213702441074752) (lf 15101206673) (lf 15101206673)) (node (lf 7852679221) (lf 9445624753240890982408) (lf 7852679221) (lf 7852679221))) (node (node (lf 7896026205551489900678) (lf 109964249595944) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 8265096193911231774748) (lf 516147) (lf 516147)) (node (lf 1008923978503880856) (lf 1130533258372415502) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3547567) (lf 9445471634152094990350) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 129755526299716) (lf 4764917767)) (node (lf 30239724216359) (lf 14228414548) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 900825483422728232) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 1130531062167699512) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980976582794) (lf 3195245) (lf 9076843010646034153510) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 7527082309176361648144) (lf 11745452199) (lf 11745452199)) (node (lf 100344827885064449117683724) (lf 109962840309806) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 82472499068936) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840614172431630340) (lf 918841536568459288) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 116558433779736) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544200348022960848916) (lf 123159530176596) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880247) (lf 7674485122781442850828) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893321) (lf 900827139401121836) (lf 10268893321) (lf 10268893321)) (node (lf 1466539) (lf 7084324430306089467934) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 1130534358286712852) (lf 1827019) (lf 1827019)) (node (lf 3490065) (lf 90169885884436) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 135249997512726) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 954862087988478004) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 8264961087021922041886) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 12349300792) (lf 15101305037) (lf 15101305037))) (node (node (lf 79791760605864921497911300) (lf 3440973) (lf 134156257230956) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 83572547584016) (lf 57728185999399) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 7895990184446622285868) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 1130534361642156102) (lf 16443580645) (lf 16443580645))) (node (node (lf 783705509597364358) (lf 3449251) (lf 8560226106682844512324) (lf 783705509597364358)) (node (lf 7717953587) (lf 702645107438092312) (lf 7717953587) (lf 7717953587)) (node (lf 5436432455) (lf 7896161325630509187124) (lf 5436432455) (lf 5436432455)) (node (lf 16040911023) (lf 6789140484234552836104) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957683957892) (lf 10469531676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653868811560468630) (lf 6420241642551826022428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134471) (lf 1130533257969762312) (lf 14430134471) (lf 14430134471)) (node (lf 1908921) (lf 8707610877302113878028) (lf 1908921) (lf 1908921)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 91270471270436) (lf 1409359877)) (node (lf 855771350710796430) (lf 954868679756505152) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 117658348077086) (lf 12819226783) (lf 12819226783)) (node (lf 123160269340830) (lf 16509747227) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 13624254603) (lf 3408215) (lf 8707691955289546227748) (lf 13624254603)) (node (lf 15772016811) (lf 7084261372214724771856) (lf 15772016811) (lf 15772016811)) (node (lf 14027399367) (lf 7896071249239915102252) (lf 14027399367) (lf 14027399367)) (node (lf 7986798663) (lf 1130537662861443182) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731956877) (lf 774698305241579536) (lf 9076843033735778336848) (lf 9731956877)) (node (lf 64324987412501) (lf 864774695634141208) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395977) (lf 116560447045686) (lf 53331750395977) (lf 53331750395977)) (node (lf 1908945) (lf 8707691939896383438856) (lf 1908945) (lf 1908945))) (node (node (lf 118209782161559) (lf 10940039198) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 100066027552796) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761481) (lf 1130533258238197772) (lf 1761481) (lf 1761481)) (node (lf 3187075) (lf 127552879132686) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3506485) (lf 140748629475366) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 954875284275494988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 918833285130780712) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1130512369261789222) (lf 843877) (lf 843877))) (node (node (lf 86321394720901) (lf 3539297) (lf 8707691956389057855526) (lf 86321394720901)) (node (lf 12684992653) (lf 6715389541134645952528) (lf 12684992653) (lf 12684992653)) (node (lf 13758980235) (lf 7896017207143898185774) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059760168) (lf 7305550239107557474312) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 14161207443) (lf 702645109250031640) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025317) (lf 7896017195049270280216) (lf 134702591025317) (lf 134702591025317)) (node (lf 102158438002440724053245970) (lf 123158187999296) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724904574675183108148) (lf 9076734907762302648328) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31337759301653) (lf 117660831105064) (lf 31337759301653) (lf 31337759301653)) (node (lf 417819) (lf 123155772080156) (lf 417819) (lf 417819)) (node (lf 761883) (lf 1130485979774369812) (lf 761883) (lf 761883)) (node (lf 3227913) (lf 8560117990604973473806) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 127556637229126) (lf 11208302727)) (node (lf 88859811120685952419553314) (lf 14362632278) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 112713432342661) (lf 918844280247222312) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1098979471933243419) (lf 1925315) (lf 1925315))) (node (node (lf 25839664226315) (lf 3342701) (lf 7305793459875714990136) (lf 25839664226315)) (node (lf 16040452263) (lf 7084369458605781860368) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082885) (lf 7896161322331974303790) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 7305586267904576503816) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516339626131) (lf 10939990040) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 711654505716105244) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916693) (lf 137999849668635) (lf 14295916693) (lf 14295916693)) (node (lf 17249001717) (lf 7305577262904345001996) (lf 17249001717) (lf 17249001717))) (node (node (lf 12416393365) (lf 963864889196724268) (lf 12416393365) (lf 12416393365)) (node (lf 2056363) (lf 8264916051025648255006) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 16845553686) (lf 2056403) (lf 2056403)) (node (lf 3162391) (lf 127553281785876) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 7674674279463350894614) (lf 1138823)) (node (lf 990878240020267148) (lf 12080144436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564735) (lf 7896071241543333707806) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 16845930564) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432581) (lf 3359055) (lf 140753461313646) (lf 84122371432581)) (node (lf 57727112224777) (lf 6641530507245635469328) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 7527082324569524437036) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1130533262801600592) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 3391869) (lf 8707908145663846449220) (lf 1187857)) (node (lf 12282405043) (lf 6715317487938654404632) (lf 12282405043) (lf 12282405043)) (node (lf 7449747471) (lf 117659824472116) (lf 7449747471) (lf 7449747471)) (node (lf 16040927441) (lf 9002749773083725561864) (lf 16040927441) (lf 16040927441))) (node (node (lf 47830836387863) (lf 783715955963707422) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 7895981168451274506268) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577650887) (lf 1153059502443986952) (lf 16577650887) (lf 16577650887)) (node (lf 8658002029) (lf 9445669791436188024844) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 127554355527716) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 1008911876090257472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705601592) (lf 918828887084204072) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1585337444088922204) (lf 17181139072) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 15944059559947) (lf 3391835) (lf 8560172045895129923620) (lf 15944059559947)) (node (lf 59927477723173) (lf 86871082516496) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027399365) (lf 7896107278036934131756) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 76974940848136) (lf 16577798375) (lf 16577798375))) (node (node (lf 14026940559) (lf 864770297789153296) (lf 8781713156148537688168) (lf 14026940559)) (node (lf 64324987297813) (lf 10200875032) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396644407632368042000) (lf 7896107289032050409536) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852679251) (lf 8560172030501967134728) (lf 7852679251) (lf 7852679251))) (node (node (lf 100615985488007) (lf 94568939094056) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526453) (lf 8265006121918684200988) (lf 12953526453) (lf 12953526453)) (node (lf 15101239449) (lf 10403037198) (lf 15101239449) (lf 15101239449)) (node (lf 3260675) (lf 135249460641806) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 127555697705016) (lf 1006706695)) (node (lf 125906229502117) (lf 1008918473160097859) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 12080021544) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 1130533259983028262) (lf 942147) (lf 942147))) (node (node (lf 112710479126669) (lf 3309923) (lf 8707745999584586399782) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 7822194185559232315408) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 8264961095818015064110) (lf 59928551710789) (lf 59928551710789)) (node (lf 1621353596925313064) (lf 9445372551661757775880) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 29139004465171) (lf 774708756306296856) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 8264961083723387158552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 117661166649416) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 9076842994153359736840) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1261021641035644936) (lf 1597480) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1548467) (lf 864777994169024542) (lf 1548467) (lf 1548467)) (node (lf 679963) (lf 1130493676355878932) (lf 679963) (lf 679963)) (node (lf 3178765) (lf 9445624756539425865742) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 135253218738246) (lf 13355835527)) (node (lf 100617059360903) (lf 15033720928) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 954875276826345512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8929278100447367282850) (lf 1130512371275055172) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154255887) (lf 3391859) (lf 7674737348549831868472) (lf 3154255887)) (node (lf 11745468561) (lf 100065222246416) (lf 11745468561) (lf 11745468561)) (node (lf 121510062301381) (lf 117659421818926) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 91268592222216) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516339658901) (lf 89620666974236) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957927) (lf 7526983236581629083676) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416773) (lf 1130481580922486792) (lf 16443416773) (lf 16443416773)) (node (lf 17249001657) (lf 107761535320076) (lf 17249001657) (lf 17249001657))) (node (node (lf 253979) (lf 11544059948) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 7527055295275178770462) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 1130517865746268182) (lf 1810525) (lf 1810525)) (node (lf 3408153) (lf 7674674278363839266836) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 7674728322658879438870) (lf 1204363)) (node (lf 1302559) (lf 1008906378532118582) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 109961766567966) (lf 4228309039) (lf 4228309039)) (node (lf 794719) (lf 13959913552) (lf 794719) (lf 794719))) (node (node (lf 900803497552822404) (lf 3162451) (lf 6789149506826970382372) (lf 900803497552822404)) (node (lf 10920940896786378440712) (lf 7526974222785304559632) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874309) (lf 98967589650476) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 1153059507275825232) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 3506557) (lf 9002947965552190685254) (lf 44531361882121)) (node (lf 16308953267) (lf 6346391613663047041048) (lf 16308953267) (lf 16308953267)) (node (lf 12322848423588385046542) (lf 105565330604086) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1958097) (lf 8560036922513145774088) (lf 1958097) (lf 1958097))) (node (node (lf 84023517546404981246148614) (lf 864777994370547742) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542185) (lf 7895990175650529263644) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116066455) (lf 10403020812) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711431637323710524) (lf 82472901722126) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 4630814725) (lf 3408175) (lf 135250937036836) (lf 4630814725)) (node (lf 417827) (lf 918844288233209928) (lf 417827) (lf 417827)) (node (lf 1441222253865304120) (lf 11543085096) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 15101321425) (lf 1130504672546062372) (lf 15101321425) (lf 15101321425))) (node (node (lf 24740957888517) (lf 3539291) (lf 9003056033251550101540) (lf 24740957888517)) (node (lf 11068532857727317475340) (lf 864770297587630096) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027399305) (lf 7896125292435443646508) (lf 14027399305) (lf 14027399305)) (node (lf 16040911047) (lf 7674476113383164837896) (lf 16040911047) (lf 16040911047))) (node (node (lf 14026940553) (lf 954852740864573456) (lf 14026940553) (lf 14026940553)) (node (lf 93091568025196665124454420) (lf 8264916047727113371672) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556881) (lf 7896125303430559924288) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880275) (lf 7674737322161552801800) (lf 16577880275) (lf 16577880275))) (node (node (lf 6715326495144419672198) (lf 100066497314856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 7822338307344378200092) (lf 516157) (lf 516157)) (node (lf 1843401) (lf 1130511268139532302) (lf 1843401) (lf 1843401)) (node (lf 3350935) (lf 7305649321597894688782) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 140749837434936) (lf 1543626759)) (node (lf 1026915284114751620) (lf 13691805772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042086981) (lf 954863182198259752) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 1153059504457252902) (lf 1990885) (lf 1990885))) (node (node (lf 112711552966797) (lf 3228009) (lf 8707800042780114944038) (lf 112711552966797)) (node (lf 11142328850567594852390) (lf 8264925050528321617936) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162573) (lf 7896071250339426730030) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908937) (lf 8559955857719852957704) (lf 1908937) (lf 1908937))) (node (node (lf 46732801155093) (lf 900809545872900120) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 7822320290746845429784) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158341) (lf 117661435084876) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684411689229664342) (lf 78074720927756) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 84122774184073) (lf 819749701120606252) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 10603528222) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1130512368053829652) (lf 1810635) (lf 1810635)) (node (lf 3375377) (lf 9445795893325266255886) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3293509) (lf 130855843250256) (lf 1122313)) (node (lf 1035927981531652258) (lf 684626310882066448) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5839069255) (lf 1008922871206674472) (lf 5839069255) (lf 5839069255)) (node (lf 7047258181) (lf 1130533261996294212) (lf 7047258181) (lf 7047258181))) (node (node (lf 96216999387275) (lf 3277173) (lf 9002947957855609290808) (lf 96216999387275)) (node (lf 1433745) (lf 7822320286348798918672) (lf 1433745) (lf 1433745)) (node (lf 121509793800333) (lf 100067638165556) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 114358336749576) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516339626117) (lf 878307490923020316) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 774704900767809564) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 16845438984) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 129751768203276) (lf 2105589) (lf 2105589))) (node (node (lf 1302683) (lf 11678277678) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 7084360459103108497438) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 1130537656955863062) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 8707800032884510294036) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548883) (lf 3359007) (lf 114359276273686) (lf 548883)) (node (lf 10478164980977407000588) (lf 900818892459933748) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499741) (lf 7379517371482252951582) (lf 499741) (lf 499741)) (node (lf 6241755165) (lf 16845668388) (lf 6241755165) (lf 6241755165))) (node (node (lf 40134926016521) (lf 3457353) (lf 135255500439656) (lf 40134926016521)) (node (lf 22542605918217) (lf 7084234350616960499728) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 7084333445201925619756) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 1130517868967493702) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911367) (lf 3252619) (lf 8560181070686570725444) (lf 96217938911367)) (node (lf 105564794618000) (lf 117657408552976) (lf 105564794618000) (lf 105564794618000)) (node (lf 8707854109071898132620) (lf 7822338320538517733428) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960495) (lf 135249057988616) (lf 7449960495) (lf 7449960495))) (node (node (lf 7822122132367603810436) (lf 963877533110681628) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925142) (lf 963856087935942684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12617996332616565440534) (lf 1130512367248523272) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105577) (lf 6789140486433576091660) (lf 2105577) (lf 2105577)))) (node (node (node (lf 7158066364012550996100) (lf 3408169) (lf 8560226081394077073430) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 918839882200670272) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 8265096195010743402526) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 16846274670) (lf 15101321431) (lf 15101321431))) (node (node (lf 80396297311661228071944203) (lf 3490133) (lf 7231952429390097743908) (lf 80396297311661228071944203)) (node (lf 11611234443) (lf 6346391609265000529936) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 100067101294636) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 1153059508886437992) (lf 7047274535) (lf 7047274535))) (node (node (lf 1225023080250851336) (lf 878287698908119056) (lf 9445777909713082318918) (lf 1225023080250851336)) (node (lf 64325255864371) (lf 783709901133512728) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223433) (lf 8265060179407863906358) (lf 6510223433) (lf 6510223433)) (node (lf 1941713) (lf 7305739390291907379208) (lf 1941713) (lf 1941713))) (node (node (lf 100615985504407) (lf 954849988058832926) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719541) (lf 98966515908636) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101255881) (lf 1130512367516958732) (lf 15101255881) (lf 15101255881)) (node (lf 17248821441) (lf 101164599672846) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 127554489745446) (lf 10000375941)) (node (lf 1351717) (lf 13423370312) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 11677319208) (lf 1597507) (lf 1597507)) (node (lf 141302345474257) (lf 1153059504323035172) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112709673787531) (lf 3473761) (lf 7231952430489609371686) (lf 112709673787531)) (node (lf 12684992677) (lf 1008885487810969616) (lf 12684992677) (lf 12684992677)) (node (lf 630859) (lf 8265105209906579554348) (lf 630859) (lf 630859)) (node (lf 9076870068535266164902) (lf 6051171642093026263048) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013707411) (lf 10939924496) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 95667712540696) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008921229187940496) (lf 116561118134336) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 64329148440629) (lf 8560226073697495678984) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7896026205551422750854) (lf 112155286634531) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 116558702215196) (lf 516139) (lf 516139)) (node (lf 778333) (lf 1130534357884059662) (lf 778333) (lf 778333)) (node (lf 3383707) (lf 6789149494732342476814) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 135253084520516) (lf 4765048839)) (node (lf 25841275035655) (lf 14227767363) (lf 25841275035655) (lf 25841275035655)) (node (lf 97926681115943859833552900) (lf 918839882200645672) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 1062950674377408539) (lf 1892547) (lf 1892547))) (node (node (lf 7527046286980775231620) (lf 3244397) (lf 9445777892120896274470) (lf 7527046286980775231620)) (node (lf 11745452175) (lf 7822230214356251344912) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 7896125293534955274286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 6051207670890045292552) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321931657363) (lf 954846689523949592) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508503) (lf 8265105198911463276568) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509879316) (lf 123159664394326) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781943) (lf 8559928838321111941132) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393367) (lf 918828892922937388) (lf 12416393367) (lf 12416393367)) (node (lf 1466523) (lf 7527046288075924013086) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1130537656821645332) (lf 2056415) (lf 2056415)) (node (lf 3522833) (lf 101165002326036) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 140747555733526) (lf 1204357)) (node (lf 103914386137229) (lf 1008905279020490804) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058221) (lf 100066161770526) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 16845832248) (lf 15101304989) (lf 15101304989))) (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 135255768875116) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 5829873768000938803216) (lf 57727112241161) (lf 57727112241161)) (node (lf 1646665) (lf 8264925065921484406828) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1130537660177088582) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206245908618) (lf 3187075) (lf 8707800059272789360708) (lf 783713206245908618)) (node (lf 3691405331) (lf 6346382606463792283672) (lf 3691405331) (lf 3691405331)) (node (lf 7449747531) (lf 8265096207105371308084) (lf 7449747531) (lf 7449747531)) (node (lf 131407344877742) (lf 7305649318299359805448) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957885309060) (lf 13087506460) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1515577) (lf 6641602571436743295004) (lf 1515577) (lf 1515577)) (node (lf 14430134423) (lf 1130534357481406472) (lf 14430134423) (lf 14430134423)) (node (lf 1153056760913526968) (lf 7674737324360576057356) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 101166076067876) (lf 2483101701)) (node (lf 999886538786652302) (lf 954870336271843392) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 123155906297886) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 16510050422) (lf 1843297) (lf 1843297))) (node (node (lf 13624270987) (lf 3424599) (lf 8781478931584518651940) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 7379409277394614468624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 8265006130714777223212) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798631) (lf 1130538762373087342) (lf 7986798631) (lf 7986798631))) (node (node (lf 114908697059469) (lf 878296495001272336) (lf 9445777915210640457808) (lf 114908697059469)) (node (lf 31339638464533) (lf 900803493189976088) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 8265105215404137693238) (lf 44535388905489) (lf 44535388905489)) (node (lf 2105553) (lf 9445561702846107680776) (lf 2105553) (lf 2105553))) (node (node (lf 100615985488019) (lf 10603749406) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 7527136358968959959068) (lf 12953526455) (lf 12953526455)) (node (lf 1761433) (lf 1130534357749841932) (lf 1761433) (lf 1761433)) (node (lf 3195139) (lf 129751902421006) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3522869) (lf 107764488110136) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 963882476215304259) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 954862082686615592) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1130517866820010022) (lf 942183) (lf 942183))) (node (node (lf 95117487743109) (lf 3162467) (lf 8781478932684030279718) (lf 95117487743109)) (node (lf 15906218125) (lf 7084324422609508073488) (lf 15906218125) (lf 15906218125)) (node (lf 1053954476615417994) (lf 8264952088618760306734) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13282128667113555558440) (lf 8559928836122088685576) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7748434236364146507923) (lf 734173610880778264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 8264952076524132401176) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 8265060189303468556360) (lf 14430150867) (lf 14430150867)) (node (lf 16443662517) (lf 9445669789237164769288) (lf 16443662517) (lf 16443662517))) (node (node (lf 31337759301641) (lf 327715) (lf 31337759301641) (lf 31337759301641)) (node (lf 352283) (lf 774706000279437342) (lf 352283) (lf 352283)) (node (lf 778323) (lf 9932333076) (lf 778323) (lf 778323)) (node (lf 3293449) (lf 8707691943194918322190) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 129755660517446) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 14362001475) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 954873077803057192) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 1130537659237564472) (lf 1925283) (lf 1925283))) (node (node (lf 25839664226311) (lf 3162479) (lf 7674728341350577111096) (lf 25839664226311)) (node (lf 16040452239) (lf 7379517363785671557136) (lf 16040452239) (lf 16040452239)) (node (lf 114912724082829) (lf 8265096203806836424750) (lf 114912724082829) (lf 114912724082829)) (node (lf 59930564993069) (lf 7674521149379438624776) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117108525670547) (lf 10201096216) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 6346391615862070296604) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117112149942421) (lf 138005084799003) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896681) (lf 90169349013516) (lf 16577896681) (lf 16577896681))) (node (node (lf 12416393353) (lf 1008900885470511148) (lf 12416393353) (lf 12416393353)) (node (lf 2056347) (lf 94568603549726) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 1130504671606538262) (lf 2056395) (lf 2056395)) (node (lf 3277079) (lf 129752305074196) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 8781478923887937257494) (lf 1204359)) (node (lf 990895282651873428) (lf 13087703092) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592311) (lf 8265006123018195828766) (lf 4362592311) (lf 4362592311)) (node (lf 1008927826794610844) (lf 13288128539) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 684626317392527492) (lf 3408207) (lf 135256305746036) (lf 684626317392527492)) (node (lf 57728185999369) (lf 6715317483540607893520) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 7822230229749414133804) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 1130534362313244752) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 3416479) (lf 9445777908613570691140) (lf 9346855575561)) (node (lf 12148170899) (lf 8264843990133075312664) (lf 12148170899) (lf 12148170899)) (node (lf 7449698375) (lf 123157382692916) (lf 7449698375) (lf 7449698375)) (node (lf 1958121) (lf 9445471630853560107016) (lf 1958121) (lf 1958121))) (node (node (lf 47832447000599) (lf 810734798842003486) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558569) (lf 94568469331996) (lf 35737953558569) (lf 35737953558569)) (node (lf 14430036119) (lf 1130481581190922252) (lf 14430036119) (lf 14430036119)) (node (lf 8657936477) (lf 8707908114877520871436) (lf 8657936477) (lf 8657936477)))) (node (node (node (lf 4630618117) (lf 3506477) (lf 129753378816036) (lf 4630618117)) (node (lf 303139) (lf 12886237248) (lf 303139) (lf 303139)) (node (lf 11806492703664705601592) (lf 954857684640038952) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12987084341976450695248) (lf 17181925504) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 24740957921293) (lf 3440987) (lf 8707745998485074772004) (lf 24740957921293)) (node (lf 59926403915789) (lf 774698303698042896) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 8265042159511796252716) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 6124949611188743929864) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731940489) (lf 900827137522073616) (lf 9731940489) (lf 9731940489)) (node (lf 93089501971846011145191444) (lf 6641602569237720039448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556937) (lf 8265042170506912530496) (lf 123709085556937) (lf 123709085556937)) (node (lf 13651122103080490516530) (lf 8707745983091911983112) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118208171532423) (lf 107213926793256) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622745) (lf 105563585773596) (lf 12416622745) (lf 12416622745)) (node (lf 1745097) (lf 16845488142) (lf 1745097) (lf 1745097)) (node (lf 3293443) (lf 140747018862606) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3178809) (lf 129754720993336) (lf 1543577607)) (node (lf 125906229436549) (lf 1008918479804039244) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 864791188308672552) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1130534359494672422) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 112711552868493) (lf 3342691) (lf 7674737338654227218470) (lf 112711552868493)) (node (lf 1433647) (lf 8264916043329066860560) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 100067235512366) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908967) (lf 81372987424776) (lf 1908967) (lf 1908967))) (node (node (lf 46732801122323) (lf 783709902542848024) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 100065759117336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 123158724870216) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 9445777875628221857800) (lf 2023543) (lf 2023543))) (node (node (lf 1261038683667218452) (lf 783720904101576748) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1548459) (lf 954849988058611742) (lf 1548459) (lf 1548459)) (node (lf 12765570287955020955674) (lf 1130494775867523092) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3244301) (lf 8560226076996030562318) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 140750776959046) (lf 11208417415)) (node (lf 127005875364007) (lf 15033172035) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 1008918473160097832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 936856480001851419) (lf 1876069) (lf 1876069))) (node (node (lf 25840603750411) (lf 3178869) (lf 8560181064089500958776) (lf 25840603750411)) (node (lf 1433773) (lf 7379562399781945344016) (lf 1433773) (lf 1433773)) (node (lf 130306155323589) (lf 123156980039726) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 101164197019656) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117108525703317) (lf 783715955829489692) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957911) (lf 7895918118056491204636) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295802005) (lf 1130484879457419272) (lf 14295802005) (lf 14295802005)) (node (lf 2023657) (lf 108861046964236) (lf 2023657) (lf 2023657))) (node (node (lf 221203) (lf 11543273516) (lf 221203) (lf 221203)) (node (lf 4362575917) (lf 7895990176750040891422) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 1130531059885998102) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 7674737328758622568468) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335435) (lf 3260711) (lf 8560172038198548529174) (lf 1335435)) (node (lf 10551816850382935736334) (lf 12215148598) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 7822338308443889827870) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 16846028880) (lf 6510338079) (lf 6510338079))) (node (node (lf 900803498022609030) (lf 3375445) (lf 8560036937906308562980) (lf 900803498022609030)) (node (lf 10920940896786378424328) (lf 7822122127965194256400) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535120437257) (lf 7084369473998944649260) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1130533264412213352) (lf 1892455) (lf 1892455))) (node (node (lf 1224988445433233416) (lf 3539325) (lf 9076734941847163109446) (lf 1224988445433233416)) (node (lf 8929043885775664726162) (lf 6420178589958019465240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 7527172402059630149686) (lf 1712209) (lf 1712209)) (node (lf 15906709713) (lf 8707610875103090622472) (lf 15906709713) (lf 15906709713))) (node (node (lf 87421443301523) (lf 878307491057238046) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 8264925057125391384604) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101255893) (lf 16845471756) (lf 15101255893) (lf 15101255893)) (node (lf 2105473) (lf 6789077437138304417806) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 140748495257636) (lf 9463472261)) (node (lf 1351843) (lf 954873083104755784) (lf 1351843) (lf 1351843)) (node (lf 12953575609) (lf 864786790262095912) (lf 12953575609) (lf 12953575609)) (node (lf 17248821471) (lf 1130512369127571492) (lf 17248821471) (lf 17248821471))) (node (node (lf 42334217805837) (lf 3318163) (lf 9445777891021384646692) (lf 42334217805837)) (node (lf 11068532865973856059404) (lf 900799095143464976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035209) (lf 8265060173910305767468) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 8559919828922833928200) (lf 16040911015) (lf 16040911015))) (node (node (lf 936828446616682632) (lf 954842291477438480) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93091568025198314593222676) (lf 94568200896536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432081) (lf 8265060184905422045248) (lf 14027432081) (lf 14027432081)) (node (lf 9224480056519836713138) (lf 8560181037701221892104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7895918115861830975622) (lf 107214597963816) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 7896125283639350624284) (lf 499763) (lf 499763)) (node (lf 15101141145) (lf 1130512367651176462) (lf 15101141145) (lf 15101141145)) (node (lf 3449251) (lf 8560027918612425900046) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 3440955) (lf 108864805060676) (lf 2617368583)) (node (lf 1026919682161262724) (lf 963886874261880899) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412128261) (lf 963870381587218472) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 1130511270958104632) (lf 1876163) (lf 1876163))) (node (node (lf 6346382602072256233604) (lf 3260777) (lf 9445669805729839185958) (lf 6346382602072256233604)) (node (lf 11142328842320922066958) (lf 95667175669776) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928551661581) (lf 8265006131814288850990) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 8707529810309797806088) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465157) (lf 900827138058944536) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 109961363914776) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 123158993305676) (lf 64327135158293) (lf 64327135158293)) (node (lf 1684411689229664310) (lf 6051171644292049518604) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 101715094462613) (lf 819749694678155308) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 6420241643651337650206) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 1130517865612050452) (lf 2056413) (lf 2056413)) (node (lf 3408145) (lf 9445804900524521013262) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13745036271623) (lf 3342661) (lf 135253889826896) (lf 13745036271623)) (node (lf 1035923583015338118) (lf 6346364587667236257808) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839052807) (lf 14227767336) (lf 5839052807) (lf 5839052807)) (node (lf 7047258149) (lf 1130534361507938372) (lf 7047258149) (lf 7047258149))) (node (node (lf 87420906365063) (lf 3309941) (lf 8707908139066776682552) (lf 87420906365063)) (node (lf 12953428113) (lf 109960827043856) (lf 12953428113) (lf 12953428113)) (node (lf 130305886822541) (lf 7527136372163099492404) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 127552476479496) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108525670533) (lf 900827138327379996) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 810733698323644444) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 747672307484549128) (lf 65426781003847) (lf 65426781003847)) (node (lf 17248985273) (lf 130851279847436) (lf 17248985273) (lf 17248985273))) (node (node (lf 1269907) (lf 11677491246) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 7527082316872943042590) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 1130538756467507222) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 8707908119275567382548) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p38144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c37b528582860672941c2d7021913f627e84f30be54a0648888d10cad49fe12082808f731ee443e4903921e240a93ec0a9025a043293dc23900b248563579214a4f30df41405277889200c4232526d88a249b293ac7fd101149ce15683f0a4e308e4357836d04e149b6027926ca4df08e43588270a4db12dc23b526b83de027a471c8e3104549461b1833310364942934c00b00361a642ba8476a4cf15dc0c35265a4ca1b2a335c5e50a0113fe16784ff01c5164e35d876b0cd61c3a2c7c5930b1e17ca932c8bf11c1498e166820f2469469603d91a4a4c31a642ba91faa2af11448ab525f86da4942471c86511c61b3292ec6ad0b06120292dd23900b6238404787cf917e1f3a92cc1e500d602721c5c6c100de122a1c4c38907ba0e2a92bc03f0256488a42bc23710ad494611c9250a4ab003c00581bca4a7002c0df52518d4e018c138448588a61212927c239028607341b18271033a207c3f7c8f10fdd0d7603a848886b30d741ea8358a33301ec8cc524d8b2a12123aec6570eba23444888904a4970fec2028c92a4931e8464241c5807e025c00a80e28383071400b81c0a48f491c924903505224152924c295052e40ba923ceff1dee0a4c779475f8d4619ec39986cb11b2243c481875ea48b3b5c78283351de5490e11f804904b1490620d861f23d12d4e1d08393073a2d4a91fc01d0196457a91ec6050176478c37a82bf2477246c41ac8f3106920e64398838a4731a9436852378d3a098291ac0a901bd08ce1ec83d30c5208ca919c0bb1f2548c62148382a45f05140df522d90ca238a126c237006a0adc126522b828a062a914c18106ad489e054810ca44b02a408452238152038a90ec1fd0bb24872910c10d054e02a416a4855921a215290fc4510d3211e43098579087948760868232843307ec10c521b8152038247cc91111f14866054810aa42f090c1538026a42b0d941385213803219d2908c44b00ce120247ec8f111f9483e18a83f0a3b707948ed520d809e061a905d1550f9148260a6858f0ab1205640a89110f95481e8aa88d8a40b005c00e810aa407128c24b8d86a40339bc1978de6a3ff158c8fec9191147243445151fb88a212e40228476a3f319d43c8873d0be5094611b80350cfe09428fbc0091026243c3d551f5883210d2231c44908c522064878880a3e70d9462c51f1846e09328f7c06b01311cee3c8873aa3db112433e849d08c51cee39d85f290af0cbc33f8039049d206e1d2881b121e215a074c145030d0396072800d01d147ae2988124a2b310ac8ac51e98b9618d28f3c1f5083e064c11151e583ea108407c8224a38710648e151e3880a1bd43cd51e187f617ec30d91df8c6e172e21c84eb9192232c437423183fa08c2272c4e50b9613aa8eec62303ea0654110818f8b1206263df880a81430624007818e813f0284005809ea3b701ac04f47b1809e11ca3d7c0090f621eba277c0ad09de038a246c0790919476646287f7921a1fda246c4530b3a1b0424651d78d1e11c28eac24106f60a028e9c67f04994746120827ea36b114c8da51cf84821b1413f51cd895a46aa8e5c2410d7209fa8e4c6110a0d471e18a8384a38b013c0c551c387f610e242cc8f110b109ee120827aa373114c8dc51c188a208fc028802689f71a5427d847091ff46fc36848ef921e23ba3dcc7b911fd46fe8dd88daa37b1a740288474a377244440a51b98b2e12b424351b78d6e46aa8dac597095a122a3f5c14707e11ef63de87eaa367009c058c201016146c617482e507e146be2298486a357114c24451a588a646aa3e2c8110c6e1f144664807a34a201a8d6c51d0f8220328d5c6c5091146a636182808507090414151498c1e45228d3c413042d469649088c0a34705fc0b78026842f184c10b51a188a612328c7c1fb231d467e12086c5050514de30685370a0546762a7857a8faf241c3eb518d83f6463244ac921112921ee0b2887b0fd323c43f448e7920e239a8cdc60d0a05213e3e2884e90ef244443b51998d8a0a028cbc8e7120e21e28cac8c11157248445548998ffa230a3e0c7c1113120c648b8830a327245446151919156248448947bf8f7e22ba8c7c615231b103410c514b8c2a452a8c5c84b121a1ffa8c4c6d1230f21dc48888daa30b212c4868918a30709248175181a28a24728bfc38d07ca0bca8bec0db043145ee121824507e145e6144903c8f8f1f1c4288372a2bb105c8ae51778f821f8c092517590d21ff648b87fc8fcb459c21a47c38f861f928b9c107046545c619d88691093245c424516f88aa115c2f9516d8a9216228b5c315054b0a9420783f0a2d307cc3048208a2cf245443451658822458e0ba843ca2c303e4557515f84320854208818aa2bb0c2c1b9515b8c121e628acc1fd034e08c28abc69908ed4556487881a822302cc092410f821e005408848cf886a21c63e288708f5b1eb44678656908323cc420483b924220ea8a9c145004d45460fe8232922b245c48a514f90ce45364908806901f232c407514b83f603748a4c4130431451e20c83f903e610e405b886f041645163e18802a28707cc05b820b2283049489fc7fd122e1f7a89ec61d0c6d085e0fd8177042d10f60fd8216887710f41de843aa27707cc2fe83f9041144e60fa861f0836088a31dc4cb0a0118e631d85c70c7144de1cc84170875) (ReplayFast.packedGroup 6 0x93a994c06f0966026a993d1bb11b61b32992c0450976026a991c1752643104498fc615087947c601e867f0d9e236c43b91bb08c647c426882b124ad4c7633f86d0a6370bbc93e450b8d4e0a3c13745058a0a177428552838d62019c8aa928304dd0bc6178915ca57f4afc92d531988560e1a2b9c8db10ee14948f6456d8ae615b297ec67d25f94c5e2a49312a62b20d43e953138c6a4c4642288c2a61f05148e2530d862a0d4a985c6c323a10ab61568674a613170c04b53078af211e2982c6e50156090a981c4d923d93f0e3b78fc2a06340c47d153018ffa44ea97fc3d704314bee33c86caa06340c497d8fa2a5fb21f492d437786ee070a1a4c06306914bee03790330a2a468435e9038a5f3236c3654425884a111297bc6bd23414bd643b88db0c994bce3068500a5e3238432652ef82e2053a976c67b0da1496e01b925a9a431a1c2324c07980e306c0c98d20980f065c0ca8c06a5d715dc23b52e98bca192a973c40d08794b96213822ca5c70c5c0a752e18636053a96fc61504294b762f58502a5b701b48af489b913621e28d9c8110bad1b561d883888da708bc2f191b28c9b1b5432686d2a5b318a41175031a06240ca96bc06d01354b562bc9156a5a701bc8d752d180de243a967c527158d46ce116822f07ba0f7c2f2814f23654b2626680b0a2ff10a48bf52c79f4604647b752bfa30e498a954d2630cfa00ec46d887708c94a7628990a8a4c719f4367525d8d7a122a92dc4db23d940c62899030a47b030c01351e18c5245428e9c60f082208628bec35f0ed545ce3078214a2bf0bb48aec6bf23a1450e33e9238924319e436647e98fd2002248bc6c50915243e35b848a921b17f431a473ba2de1cea483c49b24b523d63d091e091e707ec8af48f18806450a46bc6a72551235602c929c91a7101491e48cb88a24b3a464c073259122fe01f92c6917b01a495f48bb825a498a45cc44b24b908de11b91d2841307cc104421f83ea087a112c1f5044922de30a917c849f08dc127420b83e6082a106c1f3041908160f98204840f07cc103446188921182233c44908cd22d61c8915c844f07d4113422383ea088a110c1f5044109ce11c82728903112c240426f847209ba136c23904d921ce2169172902321cc408480590e620123f3c8730fcd2176465885c914f232c46448919196229a432c8cb11210a8e43282a28f7721943dd47d190ca1f423dbc8bf0f6d1f6e45f87da911f23cc447488791e6221a415c8f310551f8e47987e2910b2434442484b921a212a414c90d10511cde48b8736908b245c42247b5922e1ed2445c9171115217e490885e814f2484053485192422142189c8f10625226e483889a8a9b243c2a647ab921e1eaa39bc8f50e6d195e46b86569167235432b489d91a6195a2ebc8bd0bad218e45b85d690c322e42eb485f9166175a42ec8bb0bad211645a85d68a9b22742a643d190c60f42416c85f07a11f4e43083d08f6b21741e84313908a0c4a151c82d0545029e3e980a680131ed400447b38f6600223d5c7ab00111ede3db80088f771eec004528983f64a22937c6bd090948de033926e86bb114c1ae5209847e48da126c6850499479622b9208a3af18948f248578526215a3d8c4510f6146e603c91b889f7114427d51b588a2475a8a4c07923691cfe0fd9148829f07fc0a742af8f221cfa121c243055d09f6120827c899f1154267421383f6084a10ac1fb0429086e0fd821a84c308fc130425f847e097a12dc23f04b5097611f825c88e71144239447988a211e2373c7930dcd122e229848a863f091418f455988ae156212cc23f04b108be0fe822e846b07f411a422d83fa08b28adc40722b511d6228847488e3114423851a980ee46a22cec6c10b39467e03d919ea37b11448de52cf89f211d2966c3e507be0e1213fc0270cce09fa965c19f004d4b26098809aa58f04dc04b52c58c26062a138c6a704724a9c13852c3896246aa960c4ab23554afe0988096a567175c1e892b31175121e229857d090d4af6098926aa577061495cc01d01bd4ade03792b58d7a46aa1c5c4b108a616541c5516b885245aa401c80307a24ace4658862a45b01b4916482390ca208a1a4c28d06914ac60f5804125550dd61ba83f0a55f1c9416a5265808a12e492c487da4ca21f2956c1c3003a0432928c28d24a14aae036809c915f175c4578588a5530a3490a92a7a40e1b42952c097001a04328d4c241070246a2140c241050209fc1ba91b0a47f185491f522d848248b2484c7330ec2242447888df0d994936360924ca547230c450c91711414a868ba84328e771cec2f9814d0ab111962248464a53308e4138434984721a9c1a45279822e02328ccc241233122be457890d116d46661bd9198815b02b42f9524f8cf648e2916c6c324f124463e8922d0d9d242e91687d091a307a494c456d8ada17ca2cec45300f2167424547f180c6493a244c6b708a601bc24440058d521b7c3b089051216244443288d10fe2195c002819c91cb2444472529f8d0e15843a6529d85160d9440d9214a53707ac94cc041013949b6347857724d9216e490885b07a14a5e207835aa52b07ac949c04101314a461209198a51f1da41c4528d83ba0272945c041012d11de2288476a513184c10a47ed921e1fb21a4c36304e10d0e1a4834307e1485611c9214a50f)) (q (ReplayFast.packedGroup 6 0x226c23154db8cf20a3c36754d9851240caa6bd24918d1535630484070f35534e8eb94d1a29e10da8e7c07b239d533e4348432a6df128c33f829526dd533641a886ca4cf07fc0fd9266a9971e8471a47e98fd20592a64c493228551a60ae9468a98f056c6e854c583fe08042288045004d530e3528497257d530670984951c3152fe1d5835684c3013413054bd910215f42404acb817e2b2aa5dc4b509ee15d4238448180b61202a5cc351031952c634a94b0a96f07fc0fe8597037d52d635186d0a72b4e5404654b38d2a12d4a58c4f708e952be24e92bea95b198c38154ab895a4ad2045c0570396022aa54c4df0942118aa53c61f078152962be835f250b015c0e59284a94716541c3490b9216498aa50c41b086d527e0ca8220a6771b1403d933aa93b0d3412d549b817e082aa4cc6f90dfa19d29dcc5230bf202fc10593b92921525e42a886a815f184c05780a90be60f6c10c54958bfa4f3a0dbc1b1036e009a130c35104c1524e22884550a0152462fc940ca91f020c094548d885618ac0dc8230a917186c6a548b18856069c11641a98c5606a411747c18a3a1f0445854898c5606a41185487885606d411654858bfa51caa41c5fd28e6520644c8634a8ff14ac30e947d8bfa51cc44c8636a8f71f9c4665479810e04a2a3bc21b25aa1412a3ac0db04350f0611282c1900e18d215ec2c107820af2a39c403016e082aa38c61f183144368868f47092a4462a37c491093e3c9a88bc49f093a3d5a79dd1131e76128c88b546d882202cc9d1546b8bca141c281804f27ed51a630087490f3a47f4a33c5490acd519630293b12829518e0ba8358a8c30fdca2d545f9e2642ec14790a084c31a6c130545d82ee4a22a16c4112859478e2fc93d923c5516e15082bea8b3152442f5457804e19bc26754558c1e4592a29c0d504295146390926d0a01513e417944d90760b6aa25c3530ea24e32a24c7a50889511e361827ca88b02cc10954438542234aa20c749067550fe41d882ea87b0ee4a0d543b88120ecc222543980e609eaa1bc0bf057d16762ce89170709501ea038918a86b0c8c42d543382ea0d4aa18c84b067150be05982b8a85b05d4109542b8d2e09729efc15127bd4f0e20193c30e92201448f9414a853216c41782ba9087210c1705427876a1112a12c0f905b5508e03b827aa8431a5c12d4843901e210aa0fc26505b550763d293d4a30b461419c541b881a1112a0cc837228a0832a0bc0d5231d175619d8847109a216c44885d50acd505637a86050f39504e30291e2a8230f1419d540f82a21592a06c4c709cd502e2a2864aa813173c2b354079146159aa02c2752461500e3db88b2a8031bfc37d8674a7ff10043a48798819f04c405840c5819e031401353fd862a0d5a9fdc5e50a0d4fe68b38798a7ef1a5423b485d90ba24729fac3fb0fca1e629f9c43527e3459c3cd53ef898e13829e6c401279a1e629f6c85510154fae35f827ca7c7104c9f153e98aa6053a9f3c8a9109e0cfa9f2c80511514f8e30793ae844f189411353e182ea0d5a9efc74106ad4f760698212a7b705ec1ab53d9923a229c318422781f2089a9ebd23b05751f4e3e9884105b94f5621183af08894efe21693bea7a71b0424253d18c4a066c23e91ad044d4f3e0ac8208a79b461419d53cb830210f29e4c8a30ac54f1e0a8860f25cd4f16185885aa7870ff42ff80bf2783058410653bf820647829dec6b904f94eee9d681d2a773223c40053b790ca24729dac69b04b54ece26785f2a763246c44784e6a75f034c10c53ad8ffa1fd29d5c04d04b14ea6348825aa74f183c8c653a584b6096432c800b23a14e8e3078218a74301e48d7539f88460eb422251eb817603c411291eb273b1f8c406539b8d224b46021825c896712cc9685399808e06340fd82110be5454e0389152a72f1ac413753958f9e238497647cb8cfe00bc3e587c92376455411b824f0a160ff415093938d4e01642859299061610743da883d05c14e4603a92b49a43158469042f180e60bc29c7c6a70da14e36024825ca71712a423b53718d3a4dc29c4c7cf01194e1e3159150a6771a74028933aa70b002c12e51d580ee47529c1c04d0d360d4412f5381915a16129bfc04b08e54bae25492eaa6fb1a740288478a6f7090c1f853798062023a978c7cf25e149e6015805524f14dde0a2834b03154dd62cb84a9122d4dce1a6825ea6e3014423b536f80561a8408e8911011916462c8858d0be54db6175927ca6d70b6428553698aee1ec296ac04f25a9232e02588caa6cf139c9b2c88f10c14d8e1a5825ea6c30cc4344824ea6bf0c0c55f535d89961b9a9adc315070d4d66355826ea6af01ec140520b8d56016408d82d9011a482c1374135826a04329aad3530502196412f825d06820b0c8d883f106f209ea9a9c2c7068e09629a8c2c307e10b461a382d0a3df07948f7534fa312118a941c069025602a4941534d80c60d8c94c534b8b2e4b4a9a4c8a310c54d1e34d825ea37f093c8df864ca67b00f4249933d049d4d1699588daa6134c2404d5343862a10a41c353418cb246aa06bc0d70a09068e0d1814ea67f1a4412e533da376236c91c42d185a2096299dd27f23a2097c8b5825ca6731a7412f53378d3a097299ac2c904b94cce03581e3012d4cc60218258a65f215c33f88fea65b01b404b532ba376) (q (ReplayFast.packedGroup 6 0x8d40758105020e047c01380b302fa086aaa5cd4d16d60e8c21d886b0fee21b44158083081e555c699954b0532091caa98358aaaf0c541ab955382a2076aaa8c60928e5552e13282f719ed1db636e83fb0e821d443a7848d123e21c421d91c3087233dc20a841b082e553c6178d330eda0c541c381a7190a550e1d18b6aaa8303d467b553d8b6e3592a9dc3a3087509de33a91dd04ee0e12a00c7432501399e9ef8bcc891b1d043a9954b0f3110c66a683fb14f229d43cf86dd29b6123437485b70b8635945b58e67078e105421884171a660c54a9d878f0eca1d9ca948d5f190a020ca008ccb01760afc41988370fee45140ed952b02a22f342088356aa770c542e18b6b0dd21dc4aa683871232064464287f701060762733c5b71aca16b46b385490b862dac37486dd1cce332ca9d878f06e73f443ab83fb0866219c434886b10a21ff441887f72a562f34208953d1a66065c0eb955906e554f63748a7914ea0c54a9483551abe091c05d82bcaa7718041fd87412a9a246448d891d123e228c41a914510e2159ca95843302a22f341cc84111a66086c18a80b306a6091c15e4e6787f629e453a86fb0dfe399c3c791dd21fb34cc1cc843310d61fdc87e51dd8eca1d9c33a50fd832e54ec0ec4e67881e152430086e907f61d04aa68919123a228c8a285672a5605445e682cf04351f1e05d82be8dc72dac1cc8d32891b1e7ca6d86dd1a9a5544aa985c316d61b8c20c8431082e33dc699831505ee332c246879520ad1b8e3cf94db2aa616b46b385c316d616dc6b28d4d2aa21d5c1fd955519961b8c3b28d33032e0e642198e6710ce0f2c3e346e39a9a0fec3cf86dd29b6554c2e18b6b0b5a359caaa8ccb2aa21b8c32c876b060e0c546a68b6b0f3e123487cc79520ae3f461d18c84891b0fecaa0954305de0bb464292310746123487e8fd10a2643e2371c3fb0f3e1b742e18b6b0b5a359caaa8ccb0b6e35942a486012aa21d5c53c8a752aae33dc1508e67073234cc3b386750dc61e5471186e50e62147c29c8d5f0176131c15f84e71cdb219441b46e58f260c542a487050dca03d417091dd107a30bc3fe842b2a5654f41f846e3aa821b8c3984e678c020fec21988690ffa20c4a958bcd082239b43ca8e6705761ed4123830906a939b64508e6d28ce1ed4aacc15106120d5aaabc79f07f629e453a870b2a9e1cc43ca84bd190a020c1d18f2caaab103c6428083074610cc43587f703b607640a8819706ae0c5469955539a9a536c3b895518dba0fec3c787410ea21d3c2e185ad16d6359caa78cf708320fecaa88c848dc70a8430087050dc603d4170883d114224542b1941508b2357c29c8500aaa3020c1d1843310ce21ac8a687f72a2e07646178191032e34cc98cc3152631553e53c8a750e16550aa6dcd4d07f60e3c1db83ab190a2dac6998083082e536c43587f703b2065c2d68d66aa9b1d043a9879d2a9718046b255418a3e14e4aa05549a3ae30baaa3c0b3023d5516208843caa871cc417b851f0a72332caa0cd5f01761bd42639464aa7f03d416d553d88222f32a9dc0831909543e1328c848e1b02eca47470b8e161c3433a54db871e10caa3bc61528ed51463969450a7a3107c9e851eb884247aaa2bc6a729b502be0fd80aea7731154a2b535788064ee299ec6c526ad1a2e345933ca47f003491f54bf8ea652faa81c61b22d952d635092faa93f19eca5a46898d12540aa34c40128d152462919490a7c3188ca4f408b805a022a9e7c41127c14dae1ff93ce86ef01649b5414b82960dda27fc04b09fd1536227854c814f07e40534313847a0c4a151c23b054549460e69250a937100ca4d5397880e543a9b6c07326d9019e0339396a96f01e4a5b549d8d3652729ffc60127fd348601d8d20a82b1014a0a53af88264eba9e5c61327954bae02792ea85a30124168537580f24dd2926c453249922ee02388ba9173019445c5539884e478245bc1fb116d21ce0fe8872aa6f103410b53078d324c1a99bc051266d245e03d8916a41301449045535884e5222a4dc607293554ce30392a1293554c6303843722ea526aa97c43d043202a48d154bf862a0604a5f552d90e2470a9efc4070c121ff448a820927be456aa95c60102b6101c10455298eca1d9ca4c552787ee10caa92c60328e5542e303950aaa47034ca16552181aa517289cc1932271547e30d890c831f063c111551d872e10eaa8dc2252a334e7409347e9814600cc3f455178c46065411155158c521ea43255513898e17fc2eb5511834e10ac1c1550f8c12082aa86c6150431542e05c820aaa131b7c38447c18c4215243e08586aa0f00bc33f89068a1701642855307809e4c1a244c4bb09115416035814503ba070aa81c335049d52ee34a94baaa034a9c13754ff86c609c28b0d16115b5484e00d9212950753fc541815b152953fe0b0815d14f553f640987ed033953ee33e938ea9f319f423154b1894e52c2a7bc4a709ee46f2169c04905a553d602694eaa9e70144a7554f191fa1d3294fc113027d499e02792668f731ee494f54ef83ba025a169c69705a60972a76c04329d70b2ca1553738d364dcaa5cc579297153a63c6835692ef25dc05b89d68f9b1f5c3e64815902a215aa73c03f01355396177810ea9c70a1c04652bf8d56127414492bea9c301dc1bd827aa9bf16fc2d58484a9bb) (ReplayFast.packedGroup 6 0x20dc22d886509c9029e6658a7714e6029c5e65589822a0c1aabfcccb2aa22f32052c321022a103c05283731a66355cabf8bcd02ea0374ae78d5f1aae469c6b2847108b6413c1cb9248aaff1e7c9248cf71a6655641fd80f528c70e5c13280870866219c434886d10761ff43f1882b05c6542c093829d0e0a357c28f86c92b694b2e08a83732ba90a8e0d292ca814b029467b840f22c617d4a1683fb238621a448a87990e820b24a3140a5aab20fecabf8b9f0872182420782b110d2563c3fe8915272e542c8ad879b014a1a04151557f87f6470c43487fd2afe05448b48bccaaff470c436882b10d224541fd957f2b120d6412395d4abaf01a404d55d59a66355c642839704ca021c14c557f864204541b940dd81ba55faae9cb7901e22e7aae8d5a922d14ede05993b6ab9f09543a88358a85f0d4c30a8247285e086a8bbd1771019573609295cb8f8620daae4c52911e1571e5f6955116f1323e6479551173d57160cf93e8ab8714a423e851c91db453c11142a38dc20a8c47686f6ab1f21a443381f327be0c2442d547588420892a01c9150f354ede20881752afd0a960ff831705491c1e083958e8623504c9db8736861f05f4a3a426b8f3e504a053c0f5083a0a8420281f30c1202dc47895510ff6200441d885b0fc620d416d82e1061e0c4408f82bf05721aac13587070a1e1bcc01780a728051b9607884210dc957061329040ab7f46048ad55bd816e5544addd4612b7320d4400557390ce4534ab955b78a7256d63808730ab6748940059222ab6301dc8e85197a32e1bdaad7c16d02fa009aab9cc0d0c4a3034ab98224ab5b18948f355aba66e0d4aad4d1750871569e8a78438ab4b1c9428355a388d21412914c411245156868a782248e6f181437a8736ab3f1524a89559d8ac24aa2acdc41908362fe2accc1b70461565e266954cab2b470c4339593a29a475a1f5c3e507ae0fac156559187ca0f5c1aa558f820a009aac6c169004d562e18c82ae8f731ee46904907805a074414b890693e70d541ab804d04b927be4f789f30ce956263a087530f32456c3008bc4a35346a41795587862e009aac2d089052640faac1c7510f1d210e8eb84211085560615084050c0a1bd405d86e7106e219437f436985b60da410f557f8c2a086a9e5c61508224f2c45b843d10e648fcabec16d004d55ee3e1886eaaf3132c2668242aaef41e48198289208955d67d28fa305123eb2ab4c43d2ad20862156d17b055a0fc2ab9c0f3181955c620d8417181955be024933eaadb020c3e3556b81ea3352aacc4192ab155a602380e2aacf086421e80472445558e8ba843aaac31b74398555b84ca3e92aacc41719a9555e18c83f0aaab066c10f416591ce205a003c00702c9553e07a80f317f15536118915100e20432aa5c097098554bea6c90dca9b723644779508a6a3103c1a09350a86700740e1542b80da09eaa06c4690a0143f60798625044943e61a083f09fa323dc3a648d38302086a3e3c0f50a4a049a3b6c6132a5d1cde05d86ff8a4a5032373c6f50f8d1b9631182248a9703c40c9821e88634534433843286e7345c21883730bea35341fd854b0dd2556a2a5c43106e6536c6a6854b1996185c6af8615179a55443fe88692ab1185e1fd941311a6247c1e388710871152e6a6876d190a170caa54373886217842ef8d4d0f3e1b74a6d854b0dca332c373878f0b6e170c2d68d6516d6359c30b83728df710ac1f846178dba16dc3c78a7914ea105c69983152a52185c208835706aa05f4a1546e78bbe17843728ccb0dd20fecaa6891b123a247c41a914510e255445e686150822357c05d82bf057a0f1c1239527190a0e8c1cb8b6b286634ca372c6dd07f629e453a86fb0dfe558c372878f0b8616b48ee8b6b21fa359a372c6e907f6553448f88710dcd152e218879f1a9a536c2fa854b179a1b9466595510ffe228c2db85c30b5a35945b58d6702b643e4a3346e59a9a0fec21885df0bc2558c3cf94db0a962f3437286e79fa210ca372c8690ffa542c6af86111aca54acaab454b8c2a10446af854b19961bd405d86e50b862dac82b83991a660c541ab82111ef91b9636e83fb0e821d443a7954d2a9e246c67b883528c1152e36e85e10bbe0fec24795631fa210cc433886910da21ac428882b0fee170c5b586e50e821d443a7954f19ee245430a8d5f2a9a152cab38d33190a104404182650532091cab083528dcb16b4aaa8d668a97177c2f0916b19ee0c5430a8d5f0c26359420885dd2a9a1bac378956706a6091c6428a7714e6020c14c829f04c61a9c36588db2502152c1c4819103b1152e2a587510e8229e453a87570ed2477439b8d6705520f2c37286e6aacf185498382111ee6137c8274fd19fa2555aab2c8112a25558e20c841719ee45ac69955618bb20c241ee836f0322064c1188c2ea66b012499a555f88224f2aaaec19b2aa7188c1115433862a50caa9ec5eb0a0110c66a683fb0862554c374953d2ab71e6c48f88712ab3321421d83a32aaf170c5b5553d8c0254f2aa9cd4d29b61db453c8a75190a170c5b583a3010610ec434886d10d61ff448a87e30fee552c66594132aa2357c5e685390822555c69983072aa60d5c1aa815102fa05b499b81d30a0a14040c980cb0bca30bc4398026aaa7076418b83dd082229e453a81910326065c6178d670c56)))) (q (q (ReplayFast.packedGroup 6 0x3c2e20480ab084603bc3a095d301e2571c402891f2c02456a1b4cf191e160a4c78e40ab822a043c05580ef2a9e33dc699836904f6511c7d3961d2c0d0da67ae8fa504ca59a2055c409015605ee2139448815704540778351081205ec1b4831506a605e491a80df040202ac1f8954f1b6d0da620483512a9e045407780e50166072467b8d332cce049408f8fc3001a004c005801102f2042413d835307ca0c641b44fc3816603bc67b8d332cce047c092811501ca48d406f8015003e0084055827b0e9e0da603e80ef06421d443a98fc3005e59ac1b48fcd1f8e0a54353867f09464d14368566b8e421b5c38b935d0ce93f0e3a9807d01de0c847dd8fb906d223547e156678fbe1ff4abf417b822a03bc1a881c908120f74211835302f205ec91a80df002a09ecb33954f19ee03bc2118d3306423e9c7628fa506d223543b78fb4accf108c08a80ef06a210241ee835302f2037c00a827b246a0774aa78fa31f4e3e947ce8363050a31821a8c0ef08121a6c12e8351001e002c0219667289159a661d80b717110da620e966918762e245ed8c7d080e549415083690ff559a61328fc9052e3b22b33c423084e5992b06d60d1dee41041479054accb07c42d781c6acc706440eb56619142159ab2fc5252cb15976361878eacb745d421b418f8a92188c0c7565981ea0492b2bd13f02514eb69d681daaca7180cb295519aa3231f2afcd62d007e57e246ec8e711b9595630183f92ca7056c104565185124102b27c27905e5587e6348b592c3e346ab26c1ab2809592e0ad9466ac93004c0128186ac8f109c222564587ba1112b21c01504f55906203950aac7f043c7ce563d832a3b923b1c40722d115562aa87630e9e562aaadc0f12ab558ee2ef9544ac73124c79e4ed5862a0e0a769ced31da958de118807122a158d6207817d01b2084ab19c0972c5a010410956318bc608c2b17d227045958b601f8096ac570c243da5629807e0262b13cec71d960a4c7674e479ce63a9c1498e46ac4b39cc75382971b29588e361962180e64742b0fc08307363bdab0ec3671f6958660349619012d586e034809b2c330034084561780d2489ab0ac39b0326584e8018ef724aa01ac04b5611a72e44fc08f560fac1e0a44145902cac1f3bd41428ef2ac1b5834146828b1dfd583682382971de903be18080eea777101c9dd9168868b0d141f84ed39da61e5476852a580d24a92b05c72b248d03be0778d4cac130a4c816560780e601dc7ce5605810a34dab01c06b038558063cf8444abff22843fa55fd801e070aafdc06d24fd57e600a80e081df10bc077554390a21fca077c2f701dd4b2e3b481b9070d234e30988d281df321407780a5064204541b9809f014a550c05283ab25962daaafbc60509ba1e6aaf5c00b04f503be1fd80a501de0c8408a8373013e452caaf8b6b2bd6020c67b8d331aae357c6b2826508b63bd477c827d0cb211c2af5d5590dc610cc43687e3188a31c404295d581ea518e2948126a2d70c5412a916b0f2257aa246c417073210da14ec2db07960dba128c679022a4bec366848f010e027c77b40ef85ee57d41c7848d0f3e0ac40528321022a29cc53b8b6b06e62f3467b95f107f6355c20c843310d221b41d587fd1056492469995d5272e45a4a318265014600d40a980ef053a1eac4098250a597020c77b448d85ee1232957c317028a0d4a246c115014a103c1908373179a33dcaf883fb238621a443687fd122a20ac8b49397091a57d40a880b30756027c9658f09048e4abc1f2835aabeb0294190811516d60dcc64295f1013e0e8c77b55f382364202af8c11516d60dccaf7c0851aad57b61fd8798abd70c548b584290f2609daaf4d33706b1579e87e95e581e645daa3cc52f28f1578e93a950aabc3091c1aa551999de0994695458b87be0b52088c3f92a1502961db80a4814f06442c540a5aa32029c0528321022a0dcc088516392365052088d16302ea10446ab8ccb185e14a420d80f321fa2024406888b0fc65784088821aabc318543098d5f1aca1bd405d95df8a5e116c27255dd8872576e43395d9a29a43f28b1c411085a4c8c8b1955f291217648a8823101d606446ab8d5f1aca359c29795cf898e11f43e0558f883643f2a9fc24706b1546608a832106e6029c6ab8bcd190a55fc6658087100202dc3f18529025150be1229586a7f7105c95042a5881e10b4a169163019203642ec85df10e60a940134e67a3024e5a129c5d927f5029e17b80a587f6029418a80a719ee332c20c82a104a61fec417957f0dce10440ba942f1abd094e67b914d1076563c617951104c654fa053c0a5062a0c8408a840f014e05d49e780dd06a61d0434d823f04a649241b98a7919ee355c6af80870a5e399c61780f12a32563a129c40f02ea037412953f98bea4592129c3fb19ee357c8e1860527f1029e67b840f014a0c541fd8321022a029c1b98a7514f2355c5e682551cce30bc078958f101220343fe87e322d24e5ca8581510166357c1a983570e02094c3a9924908ee021c28295b58a3e049aac7c6e50b5e359a733c1fd0856069c1c391dd05531e4c15483f084ab103c12a875106a9029e20c840f062a0fec21c8e6710d102961fd8321022a02941b98cf71a66355c66582a12b1e029a1b4c1f5229a20ec1b4885aab1f4c8c6af955f0dea02ec373852f1aca) (q (ReplayFast.packedGroup 6 0x1040c2555d883e5572b3bc7fd041159d614a9100a673014499c56738082005c0c2565181661412b0fc0690219584eb098cfb073a346ab09c393072e3402b02d18b067557f60078017012d576eb289054a7f7056c76b53cb87ee0aea7e3c0ef2bfa038a42ac2792425203e005818686e703a4b0e425186ae01341aa40ef802a002c07140a590aa0eac4078fc72ce6029412881fd06420454077955f27f629d453c8373190a59b46af93cb2aff18ac2e253fb901e2daa077c0ef2ce621547e38405071e353469993fb2afd55c62169570ab7b184428485eb0af556d6aea80972ae701142825571ac66041c035822ca9b7576c21954d7ac3a010c1a9425184a20eac42ad67310a9415e0ba938d2859094682b8251071e03bca6b8ca51a3655c4ab99526a9af09441c7905729b630bc1c7841f1a9a535ca9354db81de32bc5f683fb2ae210cca6bd60510cd41668ba9526a0af0ed4128cc2f01de59cc40795bd04a2104469986e3080a045420f94d720ba1c6c397905920a657d40798511229a3e9c828886700ea10dcb19961e84a303bc40795bd01e609445d595b506a1094640796730dc602940798fa705de416417590410d560b5ca6b905d0e4a1cac82b905529b60942a6bc6e3022a2daca6b81930106584a371c6e31a362d641cd8c68ac2b0e6c801477b8ef6491aadecca5022a2cf461d95bd2c29203e407967385f60292791c28d1e4559c66c887951b1959be15580cb259159b605d87370a4a224c3f3948eacd7105c2195669a66e1412b33c7f7101559760da940484af05f412b8358ac8b1b5cb2e56238822234c0c0938ca7db4fb41b7561d86a651dc12e5611862a1d443a78276a4e71e4c9395605a29a57d2b00c1b5035e009aafac41f21f9555e3c89556abe3011c0248358abdf3bfc77a82891de55786005810c814b029408a80ef060d5756b16803f002a037aadecb3d010630eaadacb5501063182052c3b501490c3e30a8411061d55f61fb8438aaf3098c1c15561901654663fb81d6991f557c20881fb0c2a4c8c45b923f2afa5512055c15128cd029667b80ab0f3e0c8408a95191a9a0dcc05291c31aae57c464752cb88564b2a529ca5314ae009a914c75324514e36a3b938d06a555063a095e0aa331e94055547786a61a6c1ab544b88560e1291dc07903853e7e91d879c8df70c5437d4855abea3532407c0a51a99152e3a087570f1d02ae07780ab2b110b861cd8f9e853b203c1e840ab81560b843498b6b053a02ac208964701de11145ed8bf907ba108c4f98c0d0cb209941cd827d20810a760558411088a33dc07880ab0822591c78c8fc705420b843498b6b07ba108c1aa854b048e2024406880b080a20c44208855228e0ae414e80b3231d451e05d86f505791ce640587f703a51a4e9e783dd28750b8605584112c8e30bc05584112c8e1d0467b82e10dd23f1c077914716d6512c05988d3017603c41508f190d2651dc18a842323ae203442082db04c60e1476a87390ed21d9c6af86150df2086c909922ea8ef03c41508f190a9620244068405122a21043ce82db0c025462a25c0f105423c6420282bf105e20d48a6891b044a171c3ce476faaf20fc2170c0ab0822591c617944b1f8e02ec67b82a10156550405980f10822591c78c9477062a108c8eb880d0fc6210416d82e104c61c141c2876f0e62147c09380832bde14e463b547781e2152c406880b0fc6210442a82e10e0a0a74a3b86dd0a721cc214ecc77053a349a2a5c54b1a6551deaf795b528ed0a760c9826507360a72aa0c0ef228e2daaa25c0ef0156451c67b84112c8e03bc78c8b6b19960a8461780f123ae20343f18841023e049417095ef0a3e1c14ab0539d854256fa8a3c41102ea50b4a1d83dd28953ece9ce811e9f0356e415f4c8f90da1f8caea48bb84c60e12055cbcd0c12323c67b841907f207cc0558fc7016e0a84aa895bd228e584442d88010f2a0c2441a8f812c0a0ae41238359117603d47d94c8f81de0c84b008c8f19be32bc05b955101ea20043f18115023e0dccaa041bd80e206f2b08c4030ff620bc102953faa7e0ae2b02c40306aa0d5c12381512c09323eb008c8eac0f02dcab5c2a10571323e6478409015655ac18a835506ae091c0a88fc7080602dc150960582f60812ab5c409191e02ac0f984071f8e02dc15095510ff6200441a82b9048e0d54184885b083a31845aa80832ad65842a9fc1512a7d323e20487a52c8a1e940778c8f0ffe1fdc5a2840901560d5c0a8844527aa109c66a8bf9188a064c1cd808303a558066a68409015603bc3d2939f088a0f741aa89f30cba196434895830b5e1daa055c0ab179957268b38438aa8358145ac52259ee63e9c912800b246902ae05595c901de332caa080b7064257c4b0855c981de0c8408a80a519be32bc30483731a6e03d4ae455d3884e4542ae3c6110a0102ae0558bccab7f1014a0a923b0dcd02ae0558fc7084e10243a096011e15553e31581b9046951260c882631da902ae5e680ab1f8e02dc0779667190a553c08f808316d53f1e0778cca9f8710746994f0bab7e55420bdd5b9057102ae204817b01550d4605b961081570d4420480ab062a108c1a98f0b1f860774222872b248e32127e1c3151daa3c76b1183869e1702ac2118351081233dc7858c85088a3e8c7d3872b05263eb278cc421185d) (ReplayFast.packedGroup 6 0x8fc228869d0ce95e6e7448e7b092a362aa6ec4d90d06537429a56fb80da5beabccc6430b2106360c3943b03195e5e3d283b508495e562068212af271b7c15b86f6a5bb184496e857aaf230d2c92155018d4e5402bc7d5ef052a0a3c816578d82b65464b29578b8836187c8ef578981e614acb77578790de229c48657858c52109c11857838326479c1ca9560af030124164825d0cb256c2946c06b00824a32bbfc3e707c20e0a4ebc2b705b2275a40dc81b246d5df606a8504aef701a404c54e3805e538abbcc2c9266d5dde164956ea4231ac49085775a05e41041438ef6aee70adc7805771ab5244eabb7cf1b050a3ca2b51c40d2d455db69ea876aa9cf5cfca7350a1a1423c4c79682851e3d4286bb6829105164282bb6d0ad050e4332407c017101d1c2644c86328d531aa438452a3a54618caaccc4272b315dae0c9841f05815da63b1927504455d9e9b592752a2d4f6e18a83a927b55d962758638aec7092481956278d6e121254bd48d152d501e9ff8749280d3f36b138fcc8d270ecc3495507852a541a91fc1fb247d555620f9554ab8b1034b23416b82d65712a5fc411297d1a2601c8688a92b0ffca4a5761805e40ca9c9c28f27251f2e14787ca8b3b01e42ce563b83f60d2cb1d909caeab0fe4baa575f8832105c66b575d86aa4b541a9575b880a1e62bacc4030415500e1fd9402aeaf170c2d7848a84ff090413f5755acb6082a0d1c16903455d4e30f861b1859571e2bb95c6aea315d41ab574f81e25baaba6c61f15695d2e8c09412ae93106ca8b574780ee48baa3ac0f128e95d16b208b96ae87230c31b574180f2122ab9fc0150016037ab9ec6c50ce9436e14a828721b55cee79284931e4d43de878849521ed5ce61fc91deae6f1bd47c9573587ba0f4c1aa573389d610eab98c01d001e038ab97c4df1ef15cb60a4818691a7104446943178aa60c5a37dc1fd0df554c62019530ae57061c1ac5729ab5e10f2b93c3f9041534ee2fc85f71a755c9634b8702a40f481c2855723960614b457f5721abe2488a0d1c55703455c7e8de84710f621a641ac468d8d1a1a441aa571dae2611cab8dc68f08ed5c668a7957cae2f2edc6a080b915f55c562108cd6aa67100ca995713882205f40258212ae23061cb0e570f882250bc1ab8355047e56bab86c6150a015c2e1fd94a0ae1306441605707882e47a2b82c0b916dd4bbe23a80110ce903460688026862f0c5c9774c3f884230fa968c69725a1068e18b81a2a95b1964a5655dbabb640ba084c00d00160422ac6c0472b195c0e34a8470ae030f741e9835aadff3e9c82981191ee55bdeb7b96ff1ef2045c77e56ff8232046c75a56fd80de5bee021809aadf3201c11156f79f563d7408e8ec48583187c1608222adeb02ec05b8b74a1f3106cad0509f8086575a84ec34721f10da684f96f3213a0a2414a8368ade7427c14b828d06d14276786828f2139427e84f96f3050a0a441b456f3a1960a1c795509fa156427c1458f10ade319942ac5587a2f6561c1f855c987f65724af6550d81aa5432b77c61f08365bb631b880704495bae21094a68783187c20d83c0add30e8c1cc8abaadcf186c2c25433802a50caa32c6f5080a5192b72c613275d5b8e00b800b031945d6a4d91752af95b8620d8c2eadbf1084a8b56dd90620aeab6dc2a105b95b6699b94212daf490c282543fa87e0aeab6ac30b2d5d5b4e92193ab04255a8e3098218acff5a8cb3f8674ada301c40df41bdad8e06f2b09d61318c2314c1c88c68ad9f03640b98212abc30034af056cd83c608c2b65d5fd2c055b260218096ad8f007400b8108acff484c0108108ac4f589c14b967e9f9b3eec7e682952c4d5b16210951aa7830ffc9e056c3849231a29e0c60327815b0613d942b00ee07c2b5bc61502e65adab5fc3fb07224ffcb5ed16723e95a063a993daab3318acacc5315807e07c210fc1f32d024c5410640dd882603720e9c1d32cce087ab5dc2891e8d5a760ac969cab830e4cae056b9a76a50849219209275656f239cc73904450cee1fa833aad6f036c10a56b587f61e6a8fcc6c123f1565e2f29596ad6714bc09456b182ba519ab49c6592d255abe15083fd0f695ab625e9294ad5710043ce56a986160a72a4bc00d003a062a195c8310f6a0cac15d48bb901220343da8841061222ec16d43718616105cb3d949706e1578eaf190fcad4f0e44218560587fe5814b3e56a5a4ea1b92b51c01f00320422abcc3cb061255e416d5441803a005c08653c5883a4f128c5c3ff2cfa462ca2056a1863a0e1219cc30b06713dfe7bf8f770a223de29e6c7490c0205749e6569f8dd21d043ce569d82ba2f12b4dd67d23024ffab4cc39f2cb64daab4bc8dd0ded5a568b488cead27196c387560582c25812b48c4171a6550c60ca81d6905b50c4416568f81e64f82b46c6231acd5a2e30386fead13043c7ae56878d6e19d2aa7c42b2a9d4c561978325262a0ae2b40c3fd2d015a16425882c86530ca415c5519aa321ffab41c3911a654aee02392baa2d3101c8b456818ff6200442d883506470f2c19182b88f7705540af87ba9e3b22c40d38f1d2a214eee348825ea59b0b9496642e382b24eea16fc2e3078e0b7aad1c5392b4559fe1488fbeac0f0924b0351698ffa24548b4833322b551060b09440acfb0ffc3018161041159ee20b8436acf3))) (q (ReplayFast.packedGroup 6 0x123c2f383e307d239ec7258dbd1be249ac1b18e5e8d5303140348007091e1d743548901019e1c5c55d84911b82146c74b4abb9b7a146c73f49018f7a46f2067d7a1019d1aa63ae80070d521a4434e97a11d111aa600394ed1d1603140368e4d00d236fc3ae8e870086123c2f785df04ba0ac416485071b4e46f426e811901465e8473a8e89006e1ddc38b80c11d223a343ea82d90dbe23bc35448fb9d0e36fc28a8e8c91ab14446e3475d891e1d7440dc13d013d1d76003875d1036208e3968e889037031403580071be601b43ebce4d00d236fc04885e707c60fa41b181ef1cc10d8e11a838f051a0d8c1c18abb01e62f4a3aec0c503920c84035806d0eba124c411838f11aa206c1ed83e90fae37c246ac3db07d2392c3ebc1eb0fad206e1b1828d1035208e1ed83e903de07ac72f87d7a4c20d5a3aec0c500d21cb438e8dc30a363a82062c043000e123c04e809b018a114432f825f027a123c1ed83e92f4223543c084879d12033e73d84911d25031624780430136121c00e809d07b60fa411f929b03de033c062938d04b1033e021848f0bde0fb404d80cf090f010c24783e90bda08fc2434007891e0fb42f783e90bda08fc22980070eba010cb7e806f026e04c40588487804e496494d814e800f121c357848f104639ec8de937129e61ef474f80070d0215d475147bd8bde177ca7997790a0d001e41186af090e39ec34e848f119636ac015979d0d7a3a84a7b8e9f0dbe4cdc11f973d1ca208e42f384530bbe1e4c2f783ef23f23a949b8855b237a134434f933906420ac4bd285751bc23a8c399874d11ee240400187ad0f7a0214003400391ee23ec3d687d700060302411c487091e128c4118909052e0a3c47491a51c9523a6229847b0f2617bc1f785e70bbe08fc02893370d3a4ce4bce91bd26e20ac4b9e91f906421af4268855b2f56392472d8e5726e64a1c72c88e90e6653c2595c07b29552426229847b0f2617bc1f785e70bbe08fc48493370d3a4ce4bce91bd26e20ac4b9e91f906421a7c35e84d10ab62cac9a38e971d5e15d475687330e9a23dc8aa925f237237ea9a3d79d0d3e1b348de84d1266e0ac446d88d911ca4554943934729e63a529a3c5e708a608fc2ef87930bde0fbc34e91f929ee423c92f91b91bf12caebd58e570dbe5a5c49049099cf22cac74093471c964a4403d891706be4ad42be85951cfe3a0c3508908a68f1a9c02c86cd11b2455494c835f23725ea46f8836d1d052cae229847b0f261e4411f869b0f0a5cf433a97b31cbe392c34f927a9047121c23d848f0cf2208c73c89058e4e39f2411d33926e21d4c747475d890e1abc2478d8b1b0a4ce49b8875d0cf61d4c6c8475d890e361424793710ab646f4268933906424cdc15888230ca619542ba8d910e9a23ec47386f70eb9208e11f84871b0a1a74b9e8d812f3a1af46c785e708a6177c3c985ef07de47e46c98239091e4dc42ad979d0d3e4ce419085751b221ccc3a688f70f5a1b7c3aed4f31b19121e229879307da17bc3c883ef0bce0f8c2ef83e9047e121c25088232e7a47e433a86bd0eba01e403a806f1af20e341798d751b02364c6c7836d16551d7624384a1047e208cb9e848f093a1d746c082390f221e4c22986750d7a363c2f385df0bde0fbc8fc8d931b121a7c33e844907c60fa48dc91af1af20e342be836d18c60a346c187851b221ccc3b0890525021b7c9a0c7271b1931763978d9491ab4a6c0f783569047121c24e84a1091e0f8c1f4869b1046362474c804300de027492c929b03de37d46ef94a31cc6494472748238d361a5c32c867d08920f8c1f4835d2682014c03c807b00de35e46c08d8d1b2235d4353871d1b1e1b7c16c88231b261de41c197a8904708e4399836d0cae208c13944878d5e123c2438d8b00de4d0435784871b16123c037875d80865bf422983ed0bde0fa42f6823f04ba496494d814f004e031406746af847e1a44b434487893e123c74984870ef23a948dc8df711aa4a44728823906da1abc38e8ea118ba01d48d7857d0f0a3a8c34384490e661c9c74f86df0eb931766e18e5107da0f8c75082f316570b6466b48d58ef20f8c1f491a50719121e24791b91cca0f8c1f48df7039e528c728838305160d8cbd48ea50d5e121c1458b2b11aa16ec1908c5d268e1d2475157a98f221b04bd454a3a522528c48b57cb80ae073c9bc57c9a30e3482be3ce651cbe39bcace8dd8af7f00c4981573d8f261e44229973c8b331664bdf57c58dd600049405751a6e215dcba857c3a9925f068c397baaf7f1e4436183810ed54dde0269376af7b124c69057bb8cfa128493b4e8f8cf219ec7558e9929ee3a3abcfc7932f3d5a1e3c9879108a65a1abdcc4d12f6f012416497b5825a488a6b6c1f703f235b411c87b6af671e4c2f783ef0bce177c7418e7508a647e2a5cc051297149ee471927aaf6300ac08e808caf5f1a9c97654a9805619e4a5447f189be118a243c00b009a378424387f0af5b16ec9b857ab9c9e392c72694f71ca9235e02c88d6a6f312849bc4dff80b2114c3c98791047e5e7433a86772f565eb4bd494ff1bfd5eb63c897acaf571e44bd597adaf523a92bd5c79109423a0cbd4c5950ed55e9e24d84a11ce95e9634e92eaaf47165c9d057a1af42125c24e8e74af433a1c2498e78af3f1af4387534b89624d2abcec7930f22) (q (ReplayFast.packedGroup 6 0x137ca758e949ad34e0c74c804d29d623bc74a4c5d93920312625c1e705a61fc474a48ef8f2a1e1c74e47f183ce1f5c23d8007266a0b2434884c318da1bd461944658126160402681e70fae11946d482c9026e09640e2847f82ea0392232c09303ce1f5c2c094f51d2a4e0c74c8687000e137c22f8c6d10ee236c26094c91d25117e01b87f08127160447784d909b6024c22ec691266a36b438885111b5d024e26d84d9000e11940498c6f08ba117c032847f1b5635cc02d94c911c215cc9c44065800e4a34032847f85a63892032cda31b5601946cd409389b2136c2329383009a079c3eb847b000e130c0f5847f012603a40c395fd18ba368c6d88dab1b361a1c032c06529fe14446258da105e236ba62ec2d30256144c6e2409389b60134049809700d2312c16481c49897144c6cb4093a70601342ef80930cbe4ebc12e447f809a177c9d580a103164ebcafe4465a706079c23d80071d220d2c34b93ab1d5636b423f84c303da119406980a091df079c457c7d718f1024e1ed85df01265c3c06182188ebb15249a494668d6b39bc4e487930f220f8c1f4823f0d2219d435c86b5070a3964758836518b516060f387d71bbe1ab43ae858118ea001c63687851bce1d24626878b0b7a0ed45ae8de88ebb079c6ef85df0bda15ec34d875c8d5b136426d8de305a636622c0c1e70fae377c2c086ad0ebb1e046f094c3266a3662356c1e71bbe11ec00387930f220f6c1f4823f1bce0d5c23f825f0026010c33a84c30a221acc6f2458187b6177c1f485ed0d2e1a6ca3b8de31bce15ec26c8c750e9231322bfd67118b907e6705828d1c1d079e47788af097a16040fc857f0e5a079cb1287270f2a1d720f3c72d11de15fc2c087410f1e07e433d81e718961ab473987270f2a39a2625c8af0b7a23bc25e857f07b60f8c6ca844516bb492463546ad8d4a001c36888d91102236c43b88e11c2a016c3e7844b2f961ab40188d6b0b3235b2477c8af097a16040fc867b0afe079c00387731ae23a0c73888ef1b265324482c8db11b2238443b88810f9e1ab2457c1f90afe079c00388af18e61dcc477ce71052e0a346c993631cb522be45781f90afe001c1ed83e3088a383c48288ef1c6d241614b828d1afa4d8c70548efa4923192457c57f03f2170440d8e0f000e35f438cc29718e516062c08e2a8d5b1a9401892772f96120423185490c42131c2ff88ae8b03079c2c0402d80b600b40e8808e8b031dc4718457f83ce1de4718447f98de1d24625446580860d2c0f481f7abfa062a0f3c1e703ee1ab4396844b000e1e1425e847f0afe362c6c8867d0d96236c46c887711025ef445c8d771af23a440f693770ab611922bfc1f708fe1ab439680070afe3a441a581ed275619dc34b8e21139e236c46c8877110249dc45c855b26ee37e4a5482c91b3515fe0fb81e708fe1e142a0872d0afe3a8c3c58ea70f2a1c9c74f457f8062016c3c2838f0d5a147c003867d139e236c46c88e110ee22043e7927708c622e424085ff098e16042bf871926f2023447797bd1ad2217c3f981d691df35bc6f3885f02ba230431980a518a51c66003828f11de34846fe8e5923aa0dec03b86bf0e4e196413d8ead0e323aaa477c28f1b9a375c8ea837b00ee1afc393865904f637946f18719a66a0bac28d94a91b2d11fe3c28e810f163a143ca890483cf07dc70a87850e5a11fc0f387190ab64ddc4778e2a939f001c36548ef8ac2374a38cc7190cfa1cb423f81e724be1e14356844b000e177c2f684651d2215ec4778d911aee21f469048efa4ee2d74a5e887488cb19f400386590d2e47542328d911d56396493b918728ad119633e87330d96236c43b97bb08ca1184be28d8c8e331cb423f81e724be1e14356844b000e177c2f68ea31b161a1c39988ef10ea2204240857d139e2d742bd8e910cb21a5c8ea8e9f1ca208e43d686df1d421c646f7c7951d4d2d766378b5d0b8a020c2a28afc939f156c2b093771bc123be34380071a4249dc6f0855b26ed11fe71080070d5a19f436588d9110222e46f641f783ee07e63968e2083ef4d1c35680070cfa07dc0fc86cb11b6236443b888111de22e46f7925f1b0600c414787270e3a53e47248e691cd6137ca848da305ae5e020fcc6ad000e0a5c36588d9110222e4a748d7c83ef1ab4003926311b2147c2258c73139e14e42a085ad0b6e31e46428c8318fe17fc22f84c70c3a15fc23f86331182217c0fb81f90f5553a692f8deca68f1d5c396872f1cf6397ca748007268e1e3c9c18ddaa9d30a5c1468d851c964d8e25e813d2df54d1e63984bd0b8636140e88b34a4bf010c25e9258a40707bc40d4e91809a4d8a3aece69052e363236ccaff01062d7a1b1ce270a3636da062c6d90ce9001e062848f0eba46f4003836315772aec24c84951cf12aee6c484911b090d8e3968362800f0314247875d237a001c1b18d871cea127c3968e868ebb0d8c55d9339091e4dc4936875c95772aec1b14dc79c3635f424a8e1495771f5c2f785df0e4e5ddc28447d78bde177c28182d30a011d761ed83e90ea653a21b1c3631c411aa6bd38d87092636121b1c007018a386c24d8d7c819f480c6c4849b1d0d0316003848f0086031435493bb2672033c74497a1103601b403587d71be5033e00386a92672010c9dd80cf018a01a4035806d027a0d8c2498e2086c7) (ReplayFast.packedGroup 6 0x1d842be89168dd70a3c02c95008d8315fc0f386b50cf21c7425686c9000e0f8c1f48e6b052e1b048a494a3070637ec72b8c5906ce37fa360c6c50d82395c46b8eae8aff079c37587750ebe1a84003857f095a1c64707457f8d6a19e400392f91b0a1ad433c86e9000e21dc22f8d73266a1a6c2bf46eb8eea1d7c35086b50cf2001c3dc88db11b221dc8aa87850dd61fc46c28d9108be34846b988591aed1fc63c288770d6a19e400387f106ee392c72c845f1a4236846eb885985925e423f8c6b50e0a21dc45c87850cf2001c42c88df04720a3c3f8850a91bf392c6dc845f00ea49f46d048b98cf2001c1f683e305ae0bcc2858e4b08be00c46d097b929f1216633c8e5910b20b5c28548599d02372422f807524fa36c23f8c2d70d421b7c3bc88770cf21fc43999281095a270a3f8ce831b96117c03a927d1b651ee635a8679139d1dd60268e1a8ebf0134232813d097a010c382800707da179c1f196fb2bae026c7268dbf05e601ac16c8adb046a03cc5f946eb8d8a01ec8e646b58e4e3892232c4af027a5bf21f7d7cb1bf1079e3eb81e708ba3a520f3c4651cf2013474386af1d2619f400383ef1d2e079ca5a43ef88ca013474386af1d260fbc73187b91cf219f400381e70c990fbe0268e870d5e3a4c1f78e99000e1ad4727929106be0df43af8e9a8d6b013474384651cf21abc749867d000e1ad40f3c8db10ee117c0f346b58d4e1b2a1f7c04d1d0e1abc74984531cf2001c3c985ef0f220fbc2f385df047e1a6cb9e91f90cea1a7c3c28e9b1c9e19f41f183e91cc60e14146836524f631642588d8888cb39e40268e870d5e3a4c33e87d7000e0f6c1f4823f08ca36a43ba8e9508be21dc46d86b51d321a6c9c1949d276a5cf4a6b8e4f28ae362235ace790cfa117c43b88db08921bac73194b51d2e1ad43dcc297051a362496d8e4e8eeb1e4cb9246eb9cf219f422f887711b61e5474e87751d361aee35186ca88cb013474386af1d2639e4003804924860974190869b1d3211941a5847f1bbd11960268e870d5e3a4c024825d0d363a641698e951cf219f422487d7000e119435ac7951d3a1ad43b98e9a8d6b527c39986a311b2193e3278c3513661bac3d6464f8dda1bd44e387ac88ff19f469087b910ee193c97c44658092097492183db07d2398ca3b82971b12312c09b847e874b21f422f41e7859236a2026c04d03ce387a062c51b1b81024e8cb845e809b031438b8093018a01340f387d70f261d6423285130d6a5edc6d0828f051a35cc1d28da28d6b0fb41f18db91b2e0a3c14682c91aea36ec92181372c760392232cdab00920b24bda85131b85024e0628093009a001c3c985130d6a1c6c3ac84651d3e3a9c6e18e510d06117c1778875110248442be870f0d763a9445c8df70fe21e143ca8ea28fe339441f183e91cca0e141458d8b02620794b6544658126001c232475985da1afc38746b583ce16063eb845c88cb1a9497e40c58a22389a049c1e71cf2031404987171cf511763c9845c874b010c0f788bc8127079c73c804d0bce0f8c28885131cfe36f41788e4b051a0a3c72f8d85008622f409896cd29c901963878e7e809b01940498ddb27063a0402681e71cf253ac73e87951d0a1c6c062409383ce01943eb87930126117473e409383ce019473c87d7000e024c63686f509ba30cc1648da4812701940498e7b0cf21a9400381e70d9e23648aa847b0f22130c23286590d36160474183a51c9648dc2d6917c874b3a0473d86790d9e237c42c8151245a1664afd97c71be20d7c19981cd0749160603280931cf619e4352800703ce39e436788d90fae17b42c08e4b05e2144c6de44658126079c23d84c300ca39ec33c86a5000e1b3c46c87d708ca3a0c2c085ed25b6392a2f6c88122aa112c11c923724221d643d686eb18f116060628e7888cb01940f38e790f261e4411f84650cea1aec062446583ce019473c87d71392137499a8da4818b144473f40938d22001c11f80c480cb079c3eb80070f261e4411f809300ca1a4423284d918ba31b2232c0650126079c3c088ef1d3101960498065007605440f387d7000e177c2f684650d3615ec2c086a50d6a567474c46b5a606461c8a145819d263a8c26c856118e9119604980650076079c3eb8007266a119474984d918f1119634186a50d9e236c43b930308be36a2049c1e70fae1e4c0498e9508bb1a5c23240c58f261e4436b86dd138a19d2049c06503ce1f5c00380930b021fc435a8d710ac231bc4e580c508ba3a7a062c7930f2208fc1698697018a36aa35ac15107b6177c05984db043631d45c1856102c2056c7518c4d16620edc35a47f180ca079c3eb8581000e530ca6497c91ae1160634d87810b02530c3f893351b591fc63c984648b031e4c74f846585961c0a049c1e70fae001c6b480070a4616dc2d98c7080cb079c3eb800701261fc403284db1ad101963f885810126079c3eb80071ad60194748834b0d2e4eac1648dac80cb4e0c6b88d6d1ade156c23285b700c911962328d8d2f863a7a232c00705a635cc2328daa9ae33aac1698db09adf19f43438ea29adb11740038d6b89b235a23f8c58103ce024c3eb800729ea3a546b58da90fe207ac6254d6b89be35a62db8c6c98970b2409b81c488cb5f0492740938b0201340f387d708f6001c0498465189636a46b484c318da))))) (q (q (q (ReplayFast.packedGroup 6 0x16b42de85c30b6e29ac4b58a630a921a4231fc6450c7e45ba348d65302b617b63ff88a30ac911ee304847b0bda1a4223dc60908f61a46461869a88f7147c22887fd272e02cc48a94d50dd214143568463aa56170c4b240d7948e118c28f80d70d2211ec304869b11862454a6a84510ffa4e5c05986e90a0a1ab62db8a4c8d23147c2d88691149911ee5318a570c2211ea06bc463148e147c20386090406197c012801308a2156cb4d8581118616f42e1869b030e295c328896b022a594c0ad8805123e535437480d729ba00f412e8fe48d37187431a46918c1a11ea328c945014a2842327c4dd20c917b620387fd122a57dc9cb446389b613642314599a30253522c0c7fd122a1d8c2b0915a8aff367c8b7447f8c9238d4324863d0c8638dc8b7447b88aa1144a4985030dd202cc231ce6729a91186228906888bf484c086445d894219f44824379a4b6127443e437586f20dd21f7c1392c590e2e0ae815917090df66278b7f02b62ca21bbc06d11a1015602a811b094602320f1c1e32c050d36206876c81271a0c22f40658a263ed2026c14323ed001e99c875326e10006000933907b60fa40038093096a5d42003c04d00025e7434f9339000e0d341be838b1d3219ec365838b009a000499c834d1d320df4bce83770d863a6c33d87330642236c47c874d0ab601921c5c00700024ce41a6837700a252cc25a878b26c60e2c8de937118e616ec29f86d8871759c46ca437d80025e741bb86b91c410dde3bc800126720d343c68e2106ee12d43c5837d240636549a087951b210df60009339069a1de43c68e2106ee12d41c7804d2f3a11641be86c708f63a3c484828f11d10df60009339069a1de43c68e210e3a0dde00094f3009a5e7434f93390642001c74c8e4f12021ef474a8e9b0cf61ccc25c84a926fa3624743855b051e1d342f688f68127024c00041e78a262352049c7bd26fa16dc48040658f7a4df2026c001009a147c3de85b726f9013628f890100031dd400086c500f646942d691a0800301343ba86af0002079c00380651cf63944018868309b208e402c846310ea21fc3e88093011a0a2c73287851d460e2c750837d0d560dda1c5c71b1bdd0df66e185151d410dde73d868308920ddc75086df0f5a1ccc3bc8ea486ef0bbcbcf40938eea1abc00081e70a3e1f5c08d811d1b865edc6d54065809a00040f3851f0fae001c3c986790126392c14794570dd6236416b915506fa13746d293352f6e19646de837700c90df60f3851f115d024e0f3804d0002001cbdf887711b6515c04982971c921e1497d86a108c2395a049c007000201340f392f52f7d01363ba86af08a600040f3851f0fae001c3c98791047e01342c08e7d1d3e00c426d8dad01263aa435e86750d363aac1be8e550d4e0a3c02c97b71b8a046c9ca437d8b021dd404984af1d51024e2c08e7d03ce1dd43578e9f047e024c72a973d0d363aac03d92910d8a473c02684db1b5a012400382c904b2468419085970b2a4d0c1a5838a812716040f3804d1cfa136c6d687750d5e3a7c00080310a3e1f5c003828f24165edc6e2404d83ce147c3eb857f0eea1abc0f3851f0fae024c000803103ce47b443f88770fa2236c2c0867d009a001c1be938f1ca90df633e804d0eea0004003823f2e7a1a6c755949f211e1de42cc83ef1cd1013600081e70a3e1f5c003829708ba39a43bc86bb211d0006000804d0d5e361c9cd82b11cea1a440f3851f0fae001c22e93351d16369c34184d908be21e447392870e2e3a32000c04d1c36079c28f87d70002193c1be845d1b190e2e23f86ac86fb0df41c586508b03079c28f85808ca3114c3c98791047e39f473f86970d7a19d21bec1e70a3e1f5c1be857f88ba39f21bec0070d42079c33e86cb11b621dc92d806f0086114c28f87d7047e11741ed85df1b5a0df428a8dc48717010c0f3851f0fae001c1f183e909620e2c2bf865124b24a4426d8ded1a3e382c1b68e308ca338941698d9e8c9f00040f3851f0fae024e22e8e9e800300047108e1500860f8c1f48093252215fe03784b10716027492c81ef070d024e0f384d90cf2024c70544619cb21c6c3ca8e5c81271a9c0f38007012621f48f64093807600dc03784b125365bf409b8d988003024c22981e70a3e1f5c00387930f2208fc6c58d8f1b0a19e435e844909b219d434d8d910d8235cc2bf92fb11b6236443b89032606348423080011aee500432887191b020b24921834b1b060a3432747198d7a4a4403d835f234215f42ca87611b2515fe2bf8d8a8d8319e492d887711b61b2c2bfc6a71b0212be03d915e8127079c00380931b163614350857f1ae612bc92d457f83ce147c3eb97b70a2a35d21bec12b0152486c04b802702ce10f2049c37d012512be43b84ae8127024c021825d0592010c12e82b10cf2079c003857f1b4a1374a5a88dd250d15fe021825d05621a8433c81e7000e136494388e5095f236c97d40938086079c36f80071cf61a0c26c837d04ba4cd415880931b550df603786592585079e1be81e7009a208c1be86af1c410df62bf81e706fa12ba35ac06b29dd12be02686b5095e1c746c744af895e4adc713437d8afe079c1be804d0d6b1c74746437d8afe079c35a80070d821e1438e8ead0cf20df472b828f095a31ca1bed29106be0df475786a30e661b2c46c8903095a) (ReplayFast.packedGroup 6 0x19b4381802101ce1144493892f12561bd44e4497f88a611442de85a90b6625fc4c3898508b611f42909104904729745388a6912e2208c4d84a25944a3482528ca5d0a42291a394d64908a626045288a3d0e5211f47f44d6f826240c24e4c9c91ade0a2485b84db1f1135be88a84db1f2d272686a84db1f1926de4e486f5136d34863418a79002600840708d210afe29744c780b912953486690852514b935b634185c114f134863418a79127614842de89368aff3de4321863d1b3a15fa493c9270042004c070893b0cda197c4978703017e5cda512c66d0cce34822d8c5b1144931662918c589ad7114c00d801308a21b7498484c298b3149c51e468398b21a0a6b4c4312e91348617e870e8d071c6c3418a5d0a461c748404a17942e4ffc534475f8ebe5252341c68318b3269433686670eb30bec38746838e3a1c6c690871308a21414268866d0cbe114c889913122421a0c38b912f18b21a946b4934f0eb24cd4a6c90de9ad300f499a90329a431154228851f0e265c34690803688cf040c2334d218e26348422a851f08a25c3400980210a0a037c3d08301147534863d083051475347e3ca8ee0934b1e8451d496589b613647be48af88aa114445744df804a006c0df89a50e52259426f8a5098db106421c4c5da0c25cbc83d4c5988a611448899121092644ba627d1171e7526ce229845113651aa6354979a989710845f9d177044922be30a88ae920717f44814b85ae92453ca5045998b32114c228906120d6124c83c4b7f82b63f82598c66d00420fc417f8242965317f41fc978a95b717ec1fd978a94d71c24b3e4a63862a587252bca5714650016228800520d1295e23e8a249423114c2288a11221a124c529c49b1e652936229845120d6418424a8efc9423114c22891050a9a4462388c45508a21c54388970c93df4c4431949cfaca6056c9d649cb911e231a4e3c5fb0f4257b2275c4eb086d26fe2918636936753046bd496b8c662264b2949459202475a478c5fd11e12506143903292130bdcaa6490582ba5e0a481c63311325252480c8070c6523e60fd861522dd23de210976691df1b74b1684c291d310ac0d3935a91cb106421948dfacfa4f942b348dd8112076a3f2c7e521ee3caa46bcefb1df2124c77f48d58e923fc2468c5090e4e140a45cc2a1108703e442148af81aa140a43fc749207521f6374850890f7116c8304879ad0a0cda43ac6410385216620487a50ec1208e31281f50a925594ba447f18c2a514a3f2d73b0936128487647d7a0a23bdc24d90548fa3125477f47bd88120ecca1d83dd05fe58723dcc4010fca4ffa3d6c315074e108c1c147758c3a148c8f14761884e509a002c45320ee001424990888ebf226431c473592fe28f405f89e48e5329340ad89648e473c24143904c8e3f14ac4784719ac1e5dd236cc0f12d891b0637a9356806f00dc4c746bb91861abe48a93fe8d5b0e7421d46918a3e5c321b2c28506c91a1e07a8f5c8ca326c40788a008c8f03cc7ce46458036004c04e4641884e4e1a1b2c365137d18fe21694888b6328a422d8a2e8b03176421e44df832a3f8223dc61d10bd119e216915088af035c223c5bd148d0d9e3069492827307ec2de897e81af114c09c403788a6035c01b81398272111c1b38e19092211ea223c4531c36124c24880051c410d9e31f855f08f504e62288e1520d2384c31f403781ae123c229801b002611442d88005006e417c830906309360d9c77c403781ae16c4002848f0036111c24a849320f23bfc3209055006e02cc09c9397252a1ff44028fed1186247c31c915b0666194201bc0d7088e124c2d88005091e41e424a8eff0c82415484480250036004c0108f7b006e137c322929523de02647f690090392050c23388c30c7219444a28a532d36115c53144678b0245a443d84668c8b035c2d88005088e124c24a8eff027a41e2233c9150b02456c343846689bf137c39190828c83006c00981ef027a0262223c0d7091e114c2d8906b000a41b42508efb0036004c1b3c13d01350016229800520d61ca483b40058c82123c223801b002612543c390811e121ddc3c0878d2136426482e86870e661c5438f809b013a496484a9091026607248078fb700ba0d9c2c180048c831144834872920c116c606b855f0f0e166622984510b32417c24b90628b33124424e906c8abf114c2289069092241da2a6c4a12c71115e308866d0cce197c22a867108a2115c28487411e161c044f7445788aa114422b86110af614240a886e90b321d8a26bd74b293511fe39a854d1fa1118e11d823d0f691186204979681af118c230847f01ae291c10184d70abe3fac2e196488abf298c0ad85c312d5135e230847f08c6298cb4d86510a86291a23fc0d708f711fc70e8e1f0c7e4202231ca470b6229e4230c0d70c1244f42308a5d148e114446187fd122a4e5ca6a80b30dd214e4282446188c2118c46187fd122a4e5c26f94d488c7035c304913c88c3291c2db847b08c61a4406b8461148e101c3048a63149a187431b88c30a861ff4a85894088f71a4429c8a4688c71a44523853901ae291c30481f308f6187431b88c111861ff448a8763272e456ca6a855f10be135c231447b948e101c304864488c311ec23084510c82191c70a8e1322dd1a4606b847b88a2418206bca47080e182406b847b0c8b)) (q (ReplayFast.packedGroup 6 0x114a1b3c5b30b520314012801b037e0d9c4ad8a33145e267c0ca845106862dfc4be4451818a0d9c4ad86710b5228cc4cf8195004a006c0df85b3091e19b432f801308a2183c9f188f313c6035451485b10e061bd481043678ce216a42d9868301ae18f42cc88230e420d9a06bc0d70f3e502a341c60d104519c6333844714f1199e0628a3b05fa03144d28667119a21c48e18a008ccf03144d2861d0abf17ec31a40058abe0012229c45308a21c52328c51120fd19162ef85e70c9518b604181268297108c0a541ed874e471a0f3d04b21260b647da40c586020312089d47b0c6503160898a79060a252c0f68971018a079c28f85fb131e27e4a3980b710021f8ca4789d488ab100cb29414b874e4d6a062c1ed03ce147c062811314f217ec4b8814b282e185447c85391296186452380850c66231c3f1872708aa114428480b30251052e3d2811314f2052c0f6801300420c144a580e30c8a187417d862c8c8b103401280130ec2062cbca414b83ce052c309813b2319052e0a58613081a0084ab4462d94ba26c44fc91eb1401137e041951a82971e940a5445f8e4640fa0a5c613231a505c0fd80c522de07b4089866d0036008417d824308be10340fd84270c565714b17814b07e1117e2d1862c8817006c00984bd01310d9614b82931e2d09fe3d295c483db07b4009865f04ba0c140f3827f01d622c4333801b24fe54d41dc836484ff0c14009865f04ba07b417d827e86cb006c0098365205e40b44ea828d2c1e102c81a43658cce19c43b5845306ca41d482d904b050a27342e1847d13890d9600d801313aa0d94aed9775081712fc04d436586ca0a4c396904684ff54d433380250036004c338802104fe04344588fa51f461dac7da836507723e9a0f6c0130cbe097418281e70cda199c012801b0ce2008417d872d04fe59fc0f6957513a907b617d83050ca2252a0f3c1e70b8607b20f3c30508a2079c229840b0a0a07b400d80130e42552a205c1ed0816114c00d845111dd102e0f686830816117c4d9907d0a363eaa22fc683125626ca205c45308a204ac20541ed860a079c22881ed0026008406f8505148e006c4a5809b08bd07b652381e708aa114430a840d115e5c340f6845f129507b600d81ec88bf044c53c85330e42284218fc5fb0a5618da0f3c11314f2117c62c845f08a6006c009845103ce137c88d910f060a026c18f84951e91137e390866d0cbe1c0c0f3845f08a6114488d910f2256124c18f84532236114488784930cbe009400d801300420be413f825d2a5e271218fca3d13ca004c01080e3246624da0f3c31f08be006c00981e7060a026c508431f8026197c12e90330036009401082fb04fe117c182809b063e26dc52380870f1a5dba22fc3051ad5102e36e84c286c70d8c70d431f92761bd449741eda52a10f2062c1ed0189079e51e86f513c90316336865f03ce1c0c06280010cce006c17d872d063e47447218e9f1caa0a244ea431f83ce031400081130cce006c18282fb0e5a26dc8e88547097a5e3c71041e788aa114c06280010bbe199c00d801308a20c7c71f81e70a1204ec29c82fb0e5a27548e8809b1d120a2414a8d80863f031418f84511b7a006c009853f0a72291c24a93091ae90c7e28d86831c4d079e39380c58d06114c0f38e971d0e03140f6c3050cda197c3338671004207b20f3c66d0cbe199c338802103ce0c140f6c2fb08bd079e34181e70eb1044e3d381ed0b8216f432285a90c86183c306860b0bc2177c33380250036004c338802102260ed43c683af063e070c93f97850816042c07087292dee0c04493440b887e110417c8b30822707b40898305084e006c01082fb2439044e0f687350b8216f4322860f068616a4321860d0c16006c00984510042102c18082fb0e420c14073811309be5bdc62e8521126d1cd6321860f0c1a25fc4c0440b8b521cd40f686430c1a1a0c33686670cbe19c43c7976d08161c0c398473583da183c1a1860b0cbe004c3388755081211141ee83012c3915fe24b84a31e6107b64c2863d0a8a07b401080130a76038418085410a3e1704322857f0e221cd24c2c98511f723ec4d9c68308a641ac7d4851520e12616a8a801b00420c1408548fb8d0623ec495c5130a223ec247dcfab0d06146c83e47598d06114c47d471595763a1c6c3849f1ce91c4622984511b8e26cc8b74343804a004c2e085b3030d07b6182830103f61c448b7863d274e004c01080e306ce19b417d82430036103421e802508aa53aca28827f03da10fc00d80130b7a4c241b4892b138a14a450841ed802607ec012941b03da0d0c2d9818a8e234e9c00980210bce0c04325813b0a76038a341c66d0cce1d643418a79130a183c0fd871122de0f6c1f1801b0e2a478498d82188e2b1a0c53c89850c1e07ec388916f1ada114c012801b08a227244d885bd0b52291c0df8a710e2a06546fa8df1092237ca512c7a30c95115e22b8a78939335b44b8471193921a0c53c86271ada009400d8629037e18f44c2845308a216f42d98a47144a267c4ad8a57032a406c811849d0b621c448124a258d0629e42de8a470b6618a431e86271ada261441187110b3127263418a790c4e29c24c3c6010a920574a0347158d0629e4229801b0026114438a854501321aa24c2ca250d0629e429d871306cd249e009865f04ba) (q (ReplayFast.packedGroup 6 0x21ca4cfc62923c20014118498f88362616ab0822291bf180c0b088de930306540c7497f9146202a39ac32f0e6925f6352867d09261b2a4b8c0a9008e00124afd15112b70f4c10c42778cc60eac18a86650cb209da4a5d33725a21412488c359266e56f247ec0390d9e4aa446d815d265523ae03a91ae91c741fc7da811b1e0d22be28292092065208e2fb86348fd31d8c3f493968fb7152430d85868fb3183429e864a8fab187cb7c86328d7f1afc176837504f900160029152869b00141a647ab800a56623b6c00525dd1d6600297288e9b0014b874733800a50ba388c0052b0d1c2e002958c8e0f0014ad746df800a5802151c00505451b4e00296108d73001464746b7800a1c1a156c00505590fae00283ea854b001415246b3800a45aa33ac0050ed91956002952884ef001413b4653800a1c2a2f5c00523b906de00281b689e70014a4c44f1800a468a265c0050da5121e00292168907001433a4027800a009a22bc6a700b219fc148802f08ae4a64241808f072a4d149c744838cfe244222bc6a70cfe0a4495342cf859e5ed2223d1ab0cc6133a174c0590f961ca2001d1bd099a13b427884f309a24cdc1589371267215d42bb800324ca0c5c8e0805300da01bc034904320d63ddc83790731fd240147d482390d0200cc0a180a3023203043ea87db0f5623ac32986f68007000c8de84ed09e64cdc22397ad05d241ac7bb8efb20da0474251935e85d300149b88575237a132c26684ed09e617942f593390d3a08fc92697a32b160c5c33a91c1090601d4117813f2dee29f455f8aa5158a06548038ee509464022001d1bd099a13b427884f309a24dc42ad933705624ce419085750aee000c93283172382014c036806f00d2410c8358f7720de41cc7f490051f5208e434080330286028c08c80c10faa1f643d588fd0caa1d32001c00526e215dc2ba91bd0996133427684f109e617c42f285eb09a2156c99b82b126720c84028869d000208fc22382e9249a4cecbd1958b062e19d48e0869f0d7a01d4b7b84571dfe3ad47808ed71e0a3c1c77a8f030cf200cc399800288af115c14790851f5a145483c4457a092411428a8fa485d300048358f771df641b414b811d051e128c828904326aa4d44039807705d208bc7d4813f22c1111e00293710aea46f426584ed09e213cc2f584d10ab64cdc158933906421a7411f84470eee41ac7bb906f1df641cc83a958b0056047434087330cea1a7c35986b920e2410c001c6df0472000c3a64447800a46f426593390d3a08fc35b86750aaa12121b1c06f258101e60a281e10b2e48ec03c922f08564dd40fc82838756471a0fcc57703c24c3a067c5772389017e02f82830e2222bc0678e370e5e382c3be8e0f1c56252c70f8075094635f4098934b252a37b49288dd280bf1c4445780cf1c6e1df4243877303f2382c7078db71c621a9c02f88e324290a0e38888af019e07e471b8e0b1c1e111c3b98e30819f1c4414180cf1c6e1df400083e907b60d4c3ac8d04850738dc388800107b60fa495882830efa0d52141ce370e2222bc1b182830efa46943648001248e386c7038e1510461a2a141d1a507c60fa4027857708ee196422b91c5002e05141418773070d115e00081c91c36381ca838d7c819f0d8c71b8711115e469436484570e5e033a22bc3e307d201b449581e524ca206c22b494b9c36125c70f4363a34a0bb417583629277152449bc601280d24be022847292574c2c1c3827a924f21c4abe48fb8002381a47cc3912cf523be17a809a915f38dc3958e209047383c1988e2a8eb300043ac8e3d1c8a0ccc6ea4759a4020cc419a8dd88e6b07345a48b2103362d32394c05929c51c8e16c805f2a011c5609b926a8e231e2c71b4599ad5e21a2243c0010cfe19ec7224457af42121a223c3e307d21d5c1c291f288170f4c21e438b8a5644f21bec41b07f217f415ed5a90415081e0ad820681a3092415e40c7800a031c0684367800a033491e4343a0063bdc0e58fe681af0e2c1be40c5801e494a00dd0650ac24232009c3a92685001600d8a79018a269439180051362006c53c83671296004c53485f72f11004e06b85b90025035e1a180d7148d0d0e00289b1148e006c53c8723129614cc56d4005800a16ec00941398a56477a097c3f523bd00de21581a707524d6a002c005003629e406289a5006d001600d8a790bf6004c2e180c5134a1a6c4618915148e00143c5877d0f0e166450b801b00264c8c8b2942d279e17641ee9151025e151a012c10311610086451888c80371704009c0c508ae004c4d28a788027009400d80130042177c2f385bd01321c445234021804a006c00980210272182c30686430c1e16f42d4844701321ca42908a4c8043009400d80210c7a18a408588fa8273115c3cf802522de192c0fd840b0b661c442de8343148204e4a63895e88af1c5422b4723818a28ea38ac0c5147625c42fd869b119a21c421d83a313a91a0e3ab95028ce344dc29897648cdb17f434d466781723daa32fc3f90bfa47a22d8d3011185114e1fa839f086d11461fd9240804b00943338a7886cf19c406bc0050ce21e1c3978598804b19c42d980250686035c30686430e6a0d9c2478a511fd50d9e4b8815b14d1035e33883670c52035a012c3670c5207f433885b3004a004c30788f322de0f8c8f0812f0256) (ReplayFast.packedGroup 6 0xfdcaee44eb89d618d261fc41b187d363eac988c09b17500c4344d8988365a9caae433b87220c2c19d4d87a2f2412a6bbc7fd11860e2a6b5c52b082e2ca630e91de82330fe420d861f165210e408c95a0991f0fe40b0977098b314acb2c4b2181ea23c24bcc979016e2772536c3ff2a1529962ac93b294b315ac8f24a51887e3e9a50fc0f3164127d646a80f122ed27b6120823f209240e41449084935b090411f87899aea1e2438c4335880e17ecbb883352b9125b63d08407087221bc453951f13d91dc620387a1072e10da00dc5a9003512fe1cc953287071c9c16a4245848a08fc94b435b86b61e141a9424b8ef21dc41ac401b803617044b683a313a1006e2e0842f0036262c3348241002200640118673048a007c4d6876b075612fc1e9840f070606fc4fa824b016e02fc4a38c5914b1092e12584bf081e004400f8c5901ce3dca4d6c42f0036323c4c589ad081e10bc00d896d14da287c0cb8a51048a08fc0a8815b06b61d4c53249ad885e006c647898b07f229b46c38d771ad625b46b489ac9b0f287c4fa89471b0b105c82c95509aef10bc00d898b18b24efcbaf89f52a662962647c241075628fc1c44c598022008c11f8a410f1616cc3be972a949317ec1c54a0d926210e2504c41713d30e443dc49d98bf624c24e0cc8f078a4f324dac30b2799260e30f91e692c30fe4b2d965492ab02dc102493d8bf65722498c86f114e0e2a491c41923d1235630f94748e0714e4a064185893a4d3a00dc5c10cde198400880230ce608fc0c2860f003616cc3aa818b087a104c46a87f10e06248c498893d0dea25540ae89e8927b25840ae8a48926340dc19a908c92473fbc7f88749136a1bd44f448d58022008c2e085b303161984339875500362354491893d02ba316200dc18511aa170449893e30b66276433786610022008c3398755031628343f88a0908f21c0c37a801b1fdd06162e086610022008c33981850b661d546bb8983138228324c1cd8502ba05644c14d859fe21d245324a3f848200640118245037e512c0e14a078dea51a246ac5bd0cc200442e085b308ee008c0c586730eaa045400c809911aa281c0428d76940f08fc77c8ed7248a3c142b08a0c91ab0044011818b0cc219cc3aa895d140e28fc0ae88d49b0318a400c801f25b235e6118842d0219038e20980e29aef17044b64d75af1e57bc8238287206935ce120823f207e4134144872d211135c620084329adb19a400c8541235535ae20d89ac9a430c2c8c54c598e923162647d3ff22ce114a62cc1c9002200644a389d10106025c77049c192da262c509874913812dfe20d8432938328dcb3e87fd10d20ffc1cf9605078a10ca4ddc623032a263a4a9c08503b51e0e1ff9698897f00440118245047e0d541a98753030d0ab607a80f31329092e06f8f728217004400f80df263e038a03fc9f513a201fc25f811504820044122823f003e07a406f80e303f618540858423081a4b9c1c1917b0d6a583c707410b8022007c07182410032091411f83072462092c817960f117e026ca8881ad0a72042c818424b8022090400c823f0496583c142829301361b74823424b8482006411f977503ca22fa0f4c241047e3dbc7b882851ee501fe25f81150482004411f81e91ede3dc403f8289050e3dec75a93290e5a1c5c7bf407f8756090425f81e91ee208fc7b78115002200641af89bb04960ec404b89531d6a021403f89c104e21b747bd41e993a2006411f81e90f060ab47794783847e0904816828f206a1c843958783206e40fc3ca903a83d30454008801f01be07a4208824914250ab61d888be83d30454008801f01be0ebc071861503f619a43308241003219cc122823f087a27441838429055a381c70582871afa07a445f4b4d81ea3e9a25fc4bf13a12d260ca8f9c96633e8c15b8fae964343e421d4abb81e23e9a4daca090e92292225fc4bf13ea04544da8abb07622cc255dc24100220064122823f157526d64fa89b5048208fc59881ef164204745a4872d0e4e5e3c84182b720692d26120823f128325048224b31822a004400c80970176090411f8b21023a021c041895d12c214e436e95769643090411f95ef1de61c84bb94ac5888245ea55dd7752a22025a25fc1150482004400c8245047e0e3cb0780972a2204540088019047e0904b07809b0166007c55d81150022006411f82412c1e026c00f82850526411c25f90450232042c7d24abba05a0a3481a84bf2066042c96349b5816604541208011003208fc00f95db2eea026c25f810b2dfd25d64da80b712e929e61ce843294e302ec05c8b9694d329a4777901503a23f8a534ca691db6073c7fa4a69839a072c7944a5d8a462ac252bc0a5158d038600a800b01c12946a8c8762844753441114a4d862a50124f2c01500162792523c31507520d5a2e9c6011089081e303815b040e116c40087ff111e228c27185d30ac9290631487d8947b10648ba4a3b885a4782519d5930ff528be87e852b2bc928a62998638942f06541604a11885a040c1164a018dea26c24fcc42d133d279631482a301fe08ba4f1d47b024d27561249000936f103430793a3136e10f24e6d1512c6e19d24e4c61b1045271600e80170e9926debc289712a710cae19596aa936702dc7c0948493630fec9f8843892ff519c4bf9516934b1ff43b148738c52)))) (q (q (ReplayFast.packedGroup 6 0x123cbd88052805f01ec0174053896a41fa026c04d22be424a026c02f20ea00b425a8650805f00b42478e2f094e41fc8af90930d4236e481e8295005e4c7447087cf00aa3ed417591ce805b000c02792d5212e19ec016804d00a601e478380c1207a00bc9b091bb11b604cc9fb908f1242424c09a923920ea01ec95a41358936128c83a8b2b20fd04ce2bb80028183000c2bb937080f3014c958800280a7000c96a9097009a19ec825857726e240f403c8dab08ae403478381dd00a501e6001857726e240f4825804d005a4b5484b80c11e0e126c017907526c201e4409900d22aa0d22060d04b000615dc9b8903d009e4fdc847804d005a07ac029900d069220748dd824d1f0604dc04f4053809e11dc330814500d6014c013404d809a416a029c04f0f6248fc074404d80064b5484b804f0aee4fdc847878b056900b6001802d20b6001c81e829505123c1c1bb904a800f1a7474840038956421c001905b0182001c016c29705260a34783903d2096011493086850d3a4dc412e825f00da0b1c47793db2855001e02690750182014c80680070006416c25590871fe600b484b890724a23c1c825804525b64b5c0999092805b030402690750006416c25590871fe649842ba8f0726e2126c01688152079030602690750006416c25590871fe6123c25c8ddf1e0d014e02980078956421c33f867b207a001c84b4053809a41d4001905b0956421c7f9890724ca3c1a026c00320b612ac8438ff31c5e12a4026903d1b724dc48258575212e4944028d7a320190136026800320b612ac8438ff30cfe215c1499326809b000c82d84ab210e3fcc71786a50d4e1a8483a904b212612a46dc9375122e4b6c176903d201a15f4783919f10ae015c0e5814306be53f2001c4ab210e000c019c6a5095e41d2001ce2f1c62000c8258033207a014434e93531b72368c12e907500e60b0c7da80398d7e13fa019c003209600e478384ab210e0a540194039808a12e40f792aa806700cc3c290968067000c82584ab210e3fcc34488130fda00cc060848f093641d48cc9291122e529480640339fe61a248dd88db09564c7484340038956421c7f98239000640f4144803300723c1c02c804d001a002c0258f830f0a425c3448813103245543e7826f0e5249e416b8115021a3ed2026c239000640f42559087051200cc01c8f0700b238b40268f8300a6425c34c857508ee12a425a907520fe144428987cb2f61014e2559087051219fc0298ff2809b000c81e84ab210e0a24019867f1fe6013484b805391fe1a22026c4ab210e1a642ba847908ee13e4254907f20ea026c03240399fe600e402284b924c24af40f79265013a1c544e190971f6a40340298f830d12028c0264033800640f42559087006603067838045045100ce24784ab210e0a2413180590936128c83a907f00660034005804b29563e0c060881322aa09bc16b813503cd03067f98689049a425ca5d908e806738bc71894b1211e00cc15882b71f06232c27c813b0cb24dfc07784ef0ae216442454033a962423c255908705123fcc01c8263046e204c40b915511ce09bc38e909303ce19e41ae84d10cb211d2001c4ab210e3fcc7178e3100a21a7499a825d1f060ac401981bd091e4dc48de857109a208a4783828f093641d4001859111d63ed4bd181170146403404587cd018108a624781ef013a206c037907f092e41d20dec0510956421c0de828f1e0e12e495e81ef013a206c7da806f05d106f6028869d04ba38bc12f8da7266a3e0c9b990970956421c7f981bd1e0e12e4181926a837b19ec02c80330da209c446c88e106be45543e7826f011e023493c82d70392072c08a8fb5201a08a40de44af8d4e1a8482584af2125377e14b92f100593766032907e9baf0a4c99746eba34a412a1aec4a706b912ae3c3909b0e421e048478795212d12267da8489095513fe28d909289571cb4174d0750a2641fa15ac79521350ace03481312649026e1748f83009604b41598f0700d20ad4247809a856b01a4096804b05121a9c33f86cf11b24a0c255907485670ba47c1812d015213fc84782890cfe03ac716802f0946515c37588db11b20b5c8dd9155046e093c15a82b32726144483a8075244d0ba60758e2d1bae3c1c02c84a3023a4dbc1744dd780d204c425c8045013512ae255809a8267144428d907f02663ed26eac2971e0d373696d8dcba12612c425e865120e9372628a8fb49b8f25c47f9431d8eca0c741c34dc58c0a131c2eb4dc3801646ba4adc22f045a17644ad44f588ea11dc27a84ed0ad617ca6e0c00f0016070a342c0432555059626e8685049a0594bc94dbf98aa2e2c6428c83166a36f6a4a88992a3d36ee29f977c86e30fd41b84dab80c636aa369c3ab0da52c862958b208e0718443814db980024cea3b0c4090ec136ce14b97ca8cf319e4943454d893a1532490c6a1124136c60008e469b5f187c8f546b580821ad24e2c00f138907b621181ec87d70f7c1f5421f8806087a3e5c0590f9536b61e2957886e30e441b84dab851a53fa3acd4331f8d1b4e21486d2877f10443ac4323877e0c8a6d4c6212b851b9e20286e69b4f00049a84da5817651e2359c3ab0d65368e00093549b43557cb8e4d9b800242726ccc38f2de5365e1db968087d70fb41f54d95863a0aba06ec17701b9364e20d957c9b23) (q (ReplayFast.packedGroup 6 0x1562e0894712f625640088019004616f404c8a230b6602140c393fb1455014e3078011003e10f4071917280a3004400c8023003e14ec9dc404d9b3e2b140f4403da3ca17ca01dcdb51b6e45ea019c41102ea042ca164031848208fc4d6845e805f18a429d8a24805b17ec3d089b080531e8451b40038006419c25590870052123c249849d094241d483f8f07005a46942328d86805b12ac843800320ce00a42508f07093a41fc2499075005a119481e402d805a416c014848f0006419c2559087093a41fc249907501361284783806f234a04f482592951fe6215c4099155269a0142016c4ab210e000c833802909423c1c24e907f091e480a014c4ab210e00b497884ab000600a4026803b098641fc8338f07006200b484380551f6a01d4019805920961b1401740338956013400180290076130c783803320b6419c8438db3201a165c018802d20fe01547da808f2f6207240e88f83147e371a019c4ab009a000c014803b098641fc8338f07006200b4843803300ca00f446d88e110ee1f3ca7c97bf24b60234268908f1f060774471403d8956000c0199067005a498c843403b8006419c01684ab210e19f401d90750d4a46240148f07007641d402d802d0006419c018803d011e023425590870d4a013428f867d1c5a5eeca7c85ff0da22364263888109021524310885f10c623043df86330b12072c3ae85bd014a1d24629403d8956421c01d90750d4a000c833802d121500ee256804c80731604118402f80ae46842cb900c805300b400190670956421c33e8053211e00e483f84d9005e1b3c0c294af11b200a401d803d1f0645547f9903d026e0b2499886b50696403482d834903d64cb4825402f8956421c35386a1005e412a029c0530e26424a029c00320ce53b481e802d0956421c350803920fe52bc7c191f11b9100e625e804c805b00b4847805300723c1a029c053209612ac8438e2f1c620a5c14a905b018240f201cc02d211e013401c8dca80a712ac0299086807312ac84380392096014e147828900ce3c1a01cc4ab210e38bc718805301824b6c81e82951e0d00b602684ab210e00e4825828f05120a34783903d20b6010c0f784b1097a22f40164039809a000c83384ab210e19f40298039006640f414a8f0700da07bc45f84bd1f060de483f4039809a014c00190670956421c33e8e2f0072457c84986a11b4601241d28f8280a712ac843905b1b9a375201cc4ab210e38bc7188015001601cc036807b1f6a3c1c83a829720b64d4c02982c30071014e9a9825904ba0d0432c865b236209f41218374809b000c83384ab210e19f47178e3100a63c1c018804d052e0a3c14a905b209640f4019807920fe030484786cb11b621dca7c809309a23e0c02482c9027603bc6d140c18d2e0b2ca75825b001a002c1a38341050246c4331824306ea09ea03cc0c120ea12ac84380330006419c018867d06f225f47c188db00f221dc981908e818312ac843829720b600cc14a903d051e412c00190670cfa38bc718933d05a20de47c1404d818204d483a81330006419c0298f07006212ac84388db11c221dc3e794f909a206f47c1804d20fe4c0c02a908f1f6a4e4484986a103bb000c83384ab210e19f403297b7059e4de481e804711fa3fca026c0531e0e04d483a84ab210e000c833803111b621dca7c84d1037a3e0c09d813300ca077446c91550e3a469402641dd9c5e38c403a80a9235e151c2239798837b12ac843800320ce236c43b809324b6423c393907e826b04cc001906700a63c1c01884ab210e016ca6488e10f9e02342b9907f0f161e1484d90970f2a1c9c8474133a0b6014c783800320ce12ac84380c111c21f3c6d9900d1c5a1174bd190748183000c83384ab210e19f491c86d120ea026e25590870d4e1baa03cc4ab210e0a54169903c80cb016402b904b23324032019c4ab0066421a029c4ab210e014c825806520ea01e481e86a500da4a6c7f9809b1bae416a04dc065013641d203cd6fb0086232403c40658dd6014e255908700a640f40218065051a416c060907500de07bc04e40c18956421c032828d20b6026e93592bd00f304f46ec406580ca423c0298067a9da40f2032c053207a12ac84386a70006419c33e86cf11b621dc0498f8300ca41d409b96fc80cb000c83384ab210e1a9c33e86cf11b621dc0498f8311b2455403392831f6a03d409b8abe80a712ac843828900ca236c02940658956421c144800320ce00f48dd823710ee53e403286f5211d0196255908705121a9c00190670cfa1c4c393909320fe4afc3918f8323e23ed2029c00329f6419a026d04b2126079c9ac402fa5b6424a016d07f00ca41d2001c02d210e000c78382b3091100b6016800309723c1a001c003005e49b4843402f80a6412c017907500f241fc2898fb500e6013203cc4b50059014e016809b08d6014c00180791d2240f203cc0790f9e238414786a7005a123c98e409b80f21f3c470828f005a123c00193072f5e425a03cc02d091e01f403c903d0e5212d483f809b11c501e602980070005014e147802d091e000c82d8457207a08fc03c80531f060b249048261212e19ec6d5900d12e2030427c813b26fa557c07240c19f6a41fc28984a920e901e6353802d091e000c3e487cf22aa23841a492ed201a425c0a2930704c2452ca5c405380b2) (ReplayFast.packedGroup 6 0x12c8ab456d8ada299a23ac485235e19640058474895f26bc20d84ae859f104c39f80c9087a036416745898892113c9ff874923fd12be07984ae8ae716a45378573135e06242c045738b66299c2b9898d0c1e16f452285a90c5217043d1896f0c9616242a289488b1317fc2688449089e113429785cf0b12220c44588a109c21e542b145738b6615ca2f3c7570b090e961d293808b9f11242258085094916463d184ca8907120c4d345898892112c83b857520d1120e24185c112cd120e0c485a914bd0626311848303125d222c0c5c112dd15d66e184728ae7299c2e0856d12dd15c61fc839f25424daa2b6c449089e13fe301815b0bda595227bc315259513ce1d288ad0b0d13c64d782b3131913be306802e899718a4307864a897b1614455889e895f112c2268625235a0892256c88b09c112ae9b284e2894f188c0fa844f089a174c456848289134f244314483889e112c0ca85868903020c1d081da88f3464c4e34465847e08d222ec63928f6523a22bd1011eae0a2c87344479aca2f34b4d8d16877f1074a0f43a5889a113c4224379a7fe24dc48e85cf114e208a1bbd04f20aa124c828409b855a4bfc058407b80f6026a1b3c16705590d8e314835d849a08c21a6c4f72e050d2620c91de868f02ec15095cd0dcd0d0609b82ab01610cd6209821885d304c4aeb412b825658b2008c01112e10b4600889e4859f00444fc42cb8022267a13bc01104ed0ad600889cc856700444db42ad80220d9a063c011018d00160088004854b00441a642a380221eaa140c0112d0d09c600883be84c30044385425f80221c1a126c0110dbd091600882a284870044369424180221ae211fc0110d6d08de00882a48453004435941ef802219d20f4c0110ca9079e008865283bb00442f541bd802253120dbc011036d061e00884f2830b004427841358022132a099c0110905009e008802680ff018c9384079898e36a200fc213042a0f4c00dc5d90461006629391de80232744008801b003e04c438987210e4e01e2008c13300fe004400d82fd0cde19a4120870f003243a2099c011003604f43968134803301fc008801b0cd2090400c90dd0a2a14447e590d9026246ac36e813480ff00440c2801b01d604cc09e82fd0cde19a4387807e830b0044120823f030a42843c68134830b004400d823f02623f0414282891f9e1e347ed4133802204d438b872d026606141438ed10a2a3d620c2c23f1f8214548604135848208fc0714133848208fc86e9033050e3d22071d45f01c643841438f5081c70a541448f1e80ff41ec28a908a80db01b4abb4079848208fc03c403184ca5132008c0110e561cbc38d879f048208fc0188079aaee27b4036c5152ae90046008801f848208fc38c878d1ae9004600d806d0dd20bf433786690e1e006c09e873100360c1400880190dba02742e0801e80db038c036871700f101b6374801b060608fc862806d027a04c409b91331fbe3e6415b84dd13ce144c282807f2251038e00d830305fa0904099813d026204dc09a80e31fb23e544eb90de81c7006c09e8131026e1ba4181823f0a2a3da407184dd13ce1444282807f1fa904d611f90330a2a3f12099c23f0482117a085c4112a19038e7ee82b71f8903061fa8d88813725947ba4099849205ea049c0bf2b76526a047cf3b189e44bc2508f4e811b4b14109407f8cd20d8a03dcc5d12ca193a03cc241047e40fc8448289209901b6120823f21d643141438f5a80cb1014a0986f527ad00c600d8131006101363c4845e80771e8456d402981063b2200fc02914e9006e00d87a500360c0417d89470cde19a43308241002219cc00f806d2cfe274403f803b01be019402689792ab625da026cd9d009a10fc0f4406580fe09044c8899512e601944cc403b928e006c03686730cc219bc17d86692cfe274420682ad048208fc7d28fa300760a14528406d8036109c0fe824100222744036840d2b8a45ec2f388fb1c1608c414393331af901b64a3801b05f60c042138011003e037c03f81fd009a25dc4bc826500da1104204824120820e4c509406d848245ec4fe82651c15019605b82651ee100ce2fd93d927fd008e18587b4803728dc00d85fb0046251c11f83fb0f4240fc01982f700ca262c03689b90832572419a97710e82284c0a8824480db008c00d87a1128e35cc033c52b210101963d08e3729960fec2fd841322f61054506403380361e841fd85fb0046251c03f830700ca35ac11f903f0482004400c89bd13ba092422f8a030066025a032c07f0f4209040088019047e007c4c580df1f0a04644ba8979016e264422f841712da10b4a44809680ab17ec029c9310875006e00d8a748047006c0118a7480a3453446a40238e5e1cac120823f004655dc4e840238a56251a00dc5a90b82006c31489470032008c00f8d81038601fc21589088037014400d860f0b82251c33480110032008c2de85a90b6602640df848b11e64864029805513522684042805b88fa3bea02ac055148602140798ec480ab06543234053803219a4245894f12ba25a423e80f31f5101462e0894700a2266c4ac80110032008c2de85a90132288c51881bf010a58f2028c0550c1e17043148a250c52183c0fd866f0cd219840088019004619cc29d872d1ada15040288d8100a61db404c8a230d5217cc2c7856d0ab1))) (q (ReplayFast.packedGroup 6 0x109c2b9915083bf186cbca80b30892113c225844d0a62138c444888d111622ac42f88a311861f6c0fa85630c6206443a087490f3e1604349899682ef186c0598449089e112c226893f149614c427188891156217c2c381f50322157a010c15102e605dc0ba83a51292077c059821114ce008430d842f0d0900860178a6114aa149401043a5805e29dc0bb8175095205cc0a8826b0892113c225844d0c36162451687a1262638441d28e168b13186c224844f0aca228446186790b1218c42988932895300bc52a8a2714961adc50541df9292296c0ba817702a209ac0178449089e077c5308a0f0aca1d244518919282a0c044f841dfa31a1764135844f089a186c29881df135e12260fa89ee83bf109c0f08230835719f415281df2a6e469c10b945d07aa0f4c06680c302d606ac135c02f0bf6181452a41ab816600bc224844f089a1a9452a89ab13e207d431186f510be222427441a1834206ac156416b82d61a9c122822c83bf0a9433e826b03be17d42e385cd0bf6459424441df8952059c0b981510892113c2268a670aca227c45288a91156223c42781df0166034c33789a30cc2264a337c0d3018602cc01786a7048a4b9435286970d6629520efc17502ce05cc0a8802f0d7e26ac50786a9095e19bc3a48a1d03be1e7c19d95c514691afe0b3817308961f6c0c889af095f1a9c4ad44a9805e113c22584af14c2269c525861b09525e54109801f145a104c0c887a113d6161c8c894128953033406184a90d4912be01784af14aa26ac35f80cd01861acc2548a348d7f00bc224844f285a084c50784130e9227c435cc56323fa5052359c02f0892113405980cd0186034c12289f114221bd44fd84e91cda5182257c4af0c36113c22586a5285a084c20986b3115a161c0c8801f133a265c35bc7a10cdd1ace224844f114224542b18749141628144ed87a128251a9605980d314b627dc224844d0dea13a4447891b282619e63d08a38895f5e5406680c3135e12a6122858084d719f413582a4874b12a4239426b8c4607d40178449089e113433c916502ea50b4a9185f50166033442f83a5095e222448987570322066c13586970ada27c43308a548d2f112422689e10cc2289a135c14b0f7a286413589de8cf3188c0fa8489060a19e2244c02f14c21224507467d854a00bc30a867d2a42505c06a91650fe25adc0b386470d2e26ac3108a61141e07d4244469782a21a5c4ce87a10d49191e10c83d30d4e08b44af81a50c8e0912353c0ff0d4d1aa645886530d4f03ec01346a5889e269c49b89968d2f186c33cc1f50bf615b433c467d8cfa0a922b6c7a10ad919f62dd89490cfa299a1e4c7a126260f248f4467d8ca2186c30a914b26465adc33e86858bf61124225868509121d247088e171c521a649c546858892113c50292e702a2159429592a28cfb17ec227844d0f4219542c49313119a276c1e489268cf757644604679945a1224502467588363642339c42d047e08b2337c6010b111226224844f089a18043a48488854b0a944b746698ca610ac309822d22a206bc2f282ad0136193a329c0ff290d15b6227844d03ea4c4a253c40d28390a96152898c878717ec1fd8652854b15f4328861b0786129c1528a390892113c22685fb0f420fec98986530ada38440e685771b9d194e227844d09d60f24989455f8b02269a152c191032a112422589af084e08b411885d925ce299c15280750aee417a1e1c651094e157c334898d0f3e194c4d795c5071e112c227861b0b0e22b44248a670bf6184caaf84af25ce28541e183cd0602054419b89d3049227da334c6510896113c30d85870f7e231432a8a388cc31bd4274455f8ca2112c227861b0b0e1efc462855e8cab17ec3d086348ca7186c0fa85fb095d19460178a768c9f061494446478bca026a0c4c0ff031117b615083be856b103421382b48bd70934a82456d805e11242258e170ada38422c0c42700364b9a278c8a1281d129e253898d005e11343008a77135e186c278879f0f4228e420687610602274c50a89f72da609240ae87491c061d72278c02f14ee186c300844f0896162427889c9142a1d5c46088ab0b0e06440cb8a2108560eac9ad456d89521712278c44f08965b9c8ca89c8805f16a453785eb0bda1604017856d0b7a112c2268a45131a13c430793a725ce103405981510042296ca86894901e64f443e08a21032a4e7c4b740218892113c22680208bd716a453786470c46193c2f5819512dd17ae01786470c46193c0cd8a21084606442b6860303e617b41d6939f07aa17ac1c3464f8ada180c0f984ae8c8f26bc2c0802f0ada112c22695390ae65e122f6c7a7005d160601787a70b7a291428f856d0b5217b4325862914de16044d745ed8c1a148452d45eb8eae0e922c0c4a70b0115ce0c880eb0f8100be0178a38874b113c22583a48adb16cc53340218bfe138c010856489e714ec32544af889e112c279418981f606143f8402f8b8212bc0c4802f0b6615b44c644838f7e1612017c4af0ae6258c3068189129a07cc227844d0f4600bc3ec85b312a218642418603108a20248eb82fd12ad06264b785b30b5215cc2f585ed149e06244d145ed8c1e15142de80d50fe21e8ca3587d88bd715142c844af8ae6296c306802f0b5217042578925125206244a144af8b7a291429484ae8b9f) (q (ReplayFast.packedGroup 6 0x3552368cb070a761b443cf84cb19922f2c07a85bd0da51b468e188690ffa14ec3d185b309961b445e5476d8dbe171c3b6837c8f570e8c641476d8eda33d238ac6f711ce1c523b6d14b160e2f2c07a85b30b7a358c6aa9655227e1d7604294628dbf0df436f85c6804300843f4472980421eea391c0210f65002601080088e2b008444e470b804222ca32bc0210cad1c1e01087b68dd700843d746df8dbe2c1c6ae8cf52b02332236fc6df160e357408880b910021f8cb2f8cf4854f0a9c12646df9aba1b7c67a8b07185a149431284df19051b7e6ae8b0719ea2f2c30784130dbe0d8c2de843d0fc235540a887f71a620e644a946df8e7e02ccb2f46cb883610645fb45c796d2171c6a582fb0d951b3e95c81be8d970df42de837d17961b3c36546d386a202146aa46cf889e2c1c18086d30d9e20243fe95512a5616cc66146d397ee306c5f580f5010a0d42368d5512a56330a367d1d719e91b2e1be8bcb05f62c1c3688ce70d9630848eb88090ffa0c042b646cb960e1b2c18086ce8da32c1cb208801106a0c0466486b719e91b2e3d48761060216cc07280a10d963daa367c0b7197901ee03d8c5c8d9705640ad8d0c8d8b18043a496aa8d7f475c66e46b785421b9a103c0b90a5e081a359c0852d651aa607a80b90a4a1a5a352c15b2ed11a5e8a093968b8f0df458385c71a96103417d810f185a03cc3d493d503823e740c98d308d274dfc3d891728b8f171c1be467988220d8a2e3c2b31a95157e304936a86fb359c5b485c706fa2c1c2af852b0cf11a168e18cf48cf31e8458385fb0d0a185c33c838b1aba230c466891510e2271c89b843b0e8234c41cf86611a291a1633c82f7199119e63d083fb0bf619e467a467d87460e7c62846798c3a0d22337c41919e9157e2af8d4a8cc30c3c208831507564ff4b2e89c504be194611f966e8baf226452445c78abe2c1c2eb85c68c8f10643c145d785ee155c2fd8d4b19ea173649891c28b8f155c5e58589a8fe33222b9c52b11e1157e6b382fb0abd15b6aa896411979157e1be8b6906022c1c42c87a50abe10349ea96d319ea332468a8c831a62020c12482651de650ac816455f960e13c667a8bcb164233221becb0709e20df46a48b67014a344c1cf83fb1856106ca6d437d86fa17ec2788557160e5e24616437d89e2352a08cc11906f9155e3d08d4a89e3359c17d84f08a9f0c549ef451d96ee2fdc5908bea89e32da45838c2d09e20c0467a8c83199223540788daf010620346ae87e32a8e463a278cb69060230b467a8bcb19063324078808306a1137e078842109bd13a6a1c827b00ee4b92270d66f004d12a61248393216507b60a5974703d90d8e30793a3087a011c054c42b06c602a48f044898dea024a23dc0f91f39113e306853b2a29113620d971923ad112e2fc89be87871e9c9ea40218ca218741e180210ca217f40f9844f089a4c4a224c26521ad0f0e1e18449060227da224c3c308920c144a444498ca200842fe81f3089e1134aa8847b0ff50f0e1e18a3887931e3c36d8d9502650f0e3d08650874b03c42f64011884e18ac008864084d718ac0db82348423362c22941df8196036c013416b842e51741ea83d3019a030c0b541ab8fe2035430a96b702ce191a056c62b0a9e184c0fd822f22a2257c0db83e3015905de20993dc805f249c4664011802208c2010c021131a29bc0ef8a5b005e29dc0bb89490a6217ec224844f089a06ac05984e3111a222c44788a31186246c1358a39081a084453385650ac605443a08749142a0ed41ac835707ba11143cf82c9282627da135c7a10c7106ae0bb8949005e29dc0d5815104265e542098a3913ee1e8430b41ab805e29dc0bb89490a6217ec224844f089a06ac270888d111e228c48d856514ce084451c87a12d6906ae0178a770bf6112422786f513ee0cd417b861313fe299c2b288a910e20c0451c87a1238505de0178a770bf61124227844d035628e40bb89af03ea187c4308863111e228c135918d2f2a184c0a8856514cd09ae0178a770bf6112422680b301a613a437a89f682ef00bc53b8449089e18ac2138641056a08c4b1b80eb14ce06c4156852302ee5e542788896835700bc53b81ab135e523451085af12de0e64017826b14ed0a96b5e941283bf008453781df131909ae3d0826a83bf168c0ef426b8c3a0f0a108c40d2a6e25bc10889af0c560ad2108c02f14ee17ec227844d03ea187c2eb931310221e7c46a91e713fe28841d7842483bf299c0ef8749142a09ac51c87a5005e29dc2fd821084d70c3c208802f14ee06ac4d7932312de0a8c135950d12910a8e2ab81b102da4b8a135c02f14ee06ac4d787a113b200bc53b87a1238644dc4ff8a21047e553a108c02f14ee113c2269417076a11844a495c513fe26bc0fa861f236623520efca67005e29dc2fd8449089e158c44f88a3229a24644e38a39081a505c4a482fb13fe23544d79535247e22dc15141ab8c3e17ec2b641778896113430e851c80432634152867d035609ac01081770ca2186c0ef893512721e842918449089a18c48f188c3042224b20efc61b04d6112422681df144e14c433c863123c6230c4f082119116104ca2284e283bf186c227844d07f60f220bbc65100425e54a9b826b02ee252413581df0a56186c227844d042212244d14211a5ce1764225844d0b02) (ReplayFast.packedGroup 6 0x16b45ad89271a7124ce44c9640926303e41bc48d785ee168c10b8afb0b5a235a483c823113254aa46bc2171a721e2c3c3890718d658349238087239e4dc446b492d81f2529a009c3150ed210a41d5801326b60d5c12880e89253176ca9e4217842e16b42d78929013e2b245468aff01123c22494c2170b4616b43c58787120e2b24923960d26e246943e88afe920f16bc2d6809e80cf18bc2a38066842f0bdc10b475f882e303a10bc75f042e04641fc890718da2fea483c2170bfa24c23afc2170a5617f41c588c70fc6233443888c30ffa44ec483842d0c560fe43af84f70b5e454407584390876049c20b81d116ad241e10b85fd0716233443883f90ebe13dcbaf8438842f085c17b85fb071623344388906921354b44664907a3862e823ddc0f92ddd1d7e2d682170ebe17ec3dd8af715c22a64293861d0c6e230c3fe967d292a2be42d28a8691fb149c55747bb8ebe1eec10b85270b4623f23ddc2170ebe1eec2fd861f0c6e230c3fe890707ea5e2a483c90715291eee10b875f0f7617ec30e863711861ff4483d13b0b4616bc47d47bb8bf62a54547861d0c6e233443887bb152d1d7e2d1875e910317f42fb8bb08ebf14ac10b88810b5e1d7c2d785fb2f12241a440c5a30a56085c4408908924f021404f8f0891030bdc31c88cd10e252342d78880924b0fec59447c58a621f123afcb5b1a061d7c5db491d87f610da485c809229a219c3e549099a8e340cb4d8bb691ff23fc5824907985230143f48b2491ff2a8cb4d8aea91fb2a6c57e969b15c51f4647e88ff09261f4247fd06d09423bea47ed05f20c6126c77c47d7872234821bbc7d7008a0dda47dca83153e2a2c0ac8ae691f303e41e043798c3e5bb210bc21711f2168c2d7837891f316b410b914b0bf62bec5818aff07f614b431c88cd10e223e49208ab491f313dc2d78af5226e2a3227bc3ab09ed23be2918a8886f32a345828aeb02ba2c141bc8aea91c70bdc08742c7858e115a470c0f519c1232e4f18638868b00041a248c9a21a15345299104917f21ec459cb5707222d42440d75f1102114c8e18cd0914b14cc2988d50910322045a84465885a119243dc399073e33f23f4c15d06f106b62ee80b0802706b400947bb87ea23e2338c0c90fd1085e33882170f76187c8a581fb16b6350429885f90c6e2304461914d122a23548f38ce11a3a08a42d18d0327fe351a10bc6710f76104c10b86710c3e452c69d8d410a6218dc460914d11aa0bdc67047bb8bf65e2233dc61f0cf618da338c7bb0b5e19c48a581fb164a3094298887b0b4630a243dc6391186233448a887127fe44dc8e18c05181e08a45fd47bb8b5e3064338c87b291a452c45287bb2c6a342c5a8867119f91eeea4681b12ebe1eea452c5a3291a0bdc2fd975f110224c42294881968e2d94b5f8b5690f7168ca46914b0c5e2d6c6a38d411a3a14c44408d030b5a368469c854710f506c6315842d22a208c40d8823e913b1d2460f48978e9224f21b7c26506dd22362918b0291071874291803291030e544da48778f422bea430c3ff2bc51f1630f87c511a9215e00b800b031507de46a80f11f65051e02081f6803b00740a3937a9037476424048198a4a579a40bc705117120562fc845b0c66272c2724813883628ba15ec3f905791fb63939080865320c41fa841905420ca4b5747e981b2009a39ec2ab2cba1d320a6c73d029a15623f3c3ab26851f6604187cd874207623e5c3fb22d252823dec88b0e6d00e60cf816700711ece3d2943c8d0b0ffc10545898a76094a11bc2370b821b42278c45b09c508de6b384f107f62c1c2fd87a1046e5d4c36f8138846f13c43d08b070d0a1b4411b8bcb05ee162211bc7a1046e1ef43b687b3034e4564b5b84798ce6178c0b392e0846f1e842fd8237234e0e2c23c8d150e92358a342cd6709e22c1c3d089d90d091f2620996ce8f7b1e843ddc3fb13b210e23d9ccc906223572385c1df231d09fe1dc827e89e313c417d8d4a8e0f1c1c385471f8c2a463cb5b92e70196059c12286728a3b0e2c40395f489e314746a58d670da22c1c2fd84f106021eec3de8c8d0f661c7a3dec52b185a332405b89f48f7733d418087a517961034a1e93d5264630b46648d31082a34540fa88d5080a0a84b54475584fa199432c87552c8913c63d283b9160e0c04ae284f08f6703cc07a8bf68f6351d41f8d27529090b1e14b8f2285870b0c16383f08a3b1b4428e8d4a8adb1764ab3451d960e1ecc3dd83010a3a33cc6ad8bc9198e15b4adc86b68a3b1ec428e80f30a5627d434b8b9c8f771e941dc9537081a50f41ee830120ae1eec6798d5b1a26331c6b0874927391eee6168cf51aba36bc66447b38f4a0ee4583842706021d84b2395c507aa039478e87b11ee613c46898c81072634ba3d8c7b1017602e45ca47b1997a02dc5df47af896e1cc2369c09f06d11b465b485c706fa2c1c36886d30f661eec36f8c2d0f6203cc3d747bb8f3e332429d84cb0b7a2f2c6aa9551016e021429496568f671b442e387bb19922c1c36f957d0f66219a3ddc37d09de1b4e3688b0706fa357466480bb0e6e224c3f386b30da51ede0e18759028a45ca3d9d14d0f6343f4616476d882e34c236fc41b18591b4617b86d0859f183c16746d18b8e0df436f876d19ea2c1c20c86d101ea30b487e87af901a1f8c3ae86d38b7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c17d83df05f624d465843df95f602ec1ef403ba91a00ea409c03b0c56119c033455d8c3a112c2ae88cd082e0e64467403b80762c9401d86c1151a24d459f80bb1342204c5ad41018a62478a01dc101007626844ac41018d8226844d3803b139a24d4298862f16ba1c343ef87e310da040420d83a32a4d27463d08bb6939b24d44e1c7a1196126d640d8c3c934f00ec360887713430bec033403b8d8217e401d89a7134244f24d3c03b0d8224d44618915135900ee30f844b0d8224d403388c3122a0bec4d98531282600ec65849a18a6229724cac429241d15768f18ca68203131c30f81f5122a222c2fc8cb10dea505442293ef0aba265207ec0fd0202009a4acc7a118311b0617e8066868f148c3ea4153a6d6526c64e4113883a0994b6d40318062244a033c06719d6019c0a989a7126a0d1c5d086c100ce2d1c4d38adf126a324405d888d0c3e17e408985ad19c90d1e0338935068d1b064da8bfa868f1b0464842b581761c34ae580d080cf17ec4d3893502a6019c5b0888d056a30941a389b517850d1e4d38067160624d45908cc0856b2c0c30f84df18f1019e4d3893502a6270c4468067164a2cfc546862b13420d1a033c15300ce1e7c4d389c3111a273415a9581126a054c55189b515690ad649a8ad917de2e5c31582b50ec2331464e8c3d02ba1d244ac8480939b269c49a8203133a4e5c3fe88c3111a24724e5c6f528b5270e4d3893513862cfc6d78a8c9387269c49a888d02a610844e189cb03261f524e5caf51b5e329a4e1c3af0ed2108c49a84210c3e07d40c587d50c662b640c888c305421014b15838693832e5c6d78aa2937f526c05f8f808e13148c38449bd8a56062a359c597251d044e08986b2937314c4477461784920ae2033c06719d617ec30b49b7a6d6325230bc617134e24d40338153184a26d45818cc116422f0a30bc9a7111a185a033c52300cd0f7e2fc83de936b1034213862b056a574caf097b510b208c4915821280cf054c4d389350c72230c48a89b30f4a16b403349b3a8262b624d7c0bb2e0926b6a098bee9357187444c844a9353504c64849a7860a054a4d1cb5f08b62d924d0c0eb2ba5267e4cf80b901762e324cfcacb152526765388aa3017e2b624cdcb4723ae2c924ccc61d089516c60e685b092bb115c4ae48a5914a5c8a058c487016124f63d0893c869f0e7c4e04345869e0d123afc41b0ebd265e49a8236825701a40954277885209da111c41b04451dc620b87709327100c4d940d78392035a4c6c5fd0c6525ee20c841b17f51eee20c8ade82a71eec0a985ad0a4e35424b6c5fb12c52236295888c928b1064675493182b25da228ac2dd0a2a0b6a3ddc52302a71eec3d08ce10f761e840a94925873e35c248ec61d0c65054e0a99471183217ec4a247bb82a61eec48e8b4717f617ec30f8637119a21c4b8583a3188d24763dd815328e233648f1898d190d1eee2fd891d02a61eec612802d131a2fba48ec91d0bf2350248ec91d02a651c46c78636923b054c60c402d883200b230bc4211261174637a8405293602fc400883528b511fe675861719210f7e8f194130dea17449d8415392da1e844b6815316c218742fd8637042f2334438953b18f1054e4b68153042e0f7c30e91e319210f7e20c847f07bd1bc61fb848c805b1bd4016421792da054c10b948d2ebe11fea4689750bf218744df88bf119a21c448e4153924a2d1c5d085f90c3a26fc46189150ffa2304263857d03e644ecb2a936b02a65ad4af6885f0de211fa492c4190bf224921efc4190bf218744df88c7119a1f8c438897b08a6264464e84f707bd264620c957c92f72a344c98b3e92db35044bd861d132225b443b8ce12b0232c24b6c96d23c62b3a4c8c97b132217ec5ad8975291a340c6708cb11a3a0a8420e830b072a17544cac5a31a8d1756200815d0e9217524bdc99116b6085c0698ce112ea17ec681948d0c5625ec68e49938176597a4c8c98d1a822edc3608cb0931b0c0c10b41b7836e08c24c5c3f723e90a961fd82a492fb184c31580ad019a257a4bdc97b1a8e184c944895f02fe05bc353497b880210744bb82a112f30c0c65849758c560a8c4ba80cd01861a9c0db822e92ef1d241ca830b02ba17524bac62b054625c425781b70d4e06b24b9c8931072516a4b8c41102fa084a4b7c5f90fbe1f8c44588c709ce174431943df967e44dc65341ada2a20f7c0d6895e92db33844b4ccb1288635024b3c40124952596203820a92c70fec275495d95be03e455a4905ae9a2a3455a8b0515d6241457a494fa872253a4adcadf23ae2ad24a7d54f2c86253a4acc7f50fee228446294090c6511b623684c29283250477e495786ca3d5a335c5d90cd5254e5b08c252ed634a24a8d3df1715253eaa795eb04d525366ac8d0b0fd22d8222bc0f301ea2fea142d5db050a0a34b044285a06a0a1482342c788ae0b1c797828f21a525260e78ed6921b4534460890c8fd707fc3f5494381c258a249ac301042d062e30f894282135b1c084818a837709d40dd928e8163009c33880b0842f24d443b8216928f17f453549439202235249fd1852d5524e663588e10c5924d649a821705ee16bc2fd852b0c5e2d6c470861d0c66231c3f1862d16b9206e0ae881b0c6524d63d08216924f1fdcb3148d7976e5c5c9cb4217842e2bec46b82170b5e) (ReplayFast.packedGroup 6 0x249c18286f10a6222942db89048de317e4319879f0e121bc41c784248f7717e45f78ad90f76329a493c40d0f3e0ebc21283050e1214c45758ac915be2b643de83fd04920a8437a96dd10111c262fc86331182231c8a687e30e121ef438680bb17ba27d462347bd956a5b7c56f470997de2b6464880f127c10f7e182823682a71f9c016806702a6522c384415380ce0c1411b861b02a50ad629883df0c65054e4ce815308c20ad49cb8aa3172e2e2c37a85310f790ad62fc88010ffa20d446186330a622b6456f84051395054e0a98aa3172e2e9c37a8531056a2e2a0a9c5f902a61ff446186330a62229456c8aeb278616dc58247098bf2270c5db870929351f9e01680670602522c3f348238e925ac23f3c2f7060621dc2fc85310c66231c3f1862f19c255b45ae42a7881e07f421583ab062a4ff41288355055209541a281dd054d1eee0ca841f0a621f523b6c2fd10ed1bc646287f70de2303c55a89b717b91bc646287f7118245340ca91e703b22bd40418c628dbf479cb8a95168cdf186c31a4581898e4c5a225c3a726190ef61de950a886f0bf4643436f832e065455542f5883a0dba138c0f92dd500b61388581005a019c08a82370a6218e446688712a76186c4f0427185ee160401685310c722334438953b2386311a114c97b08a500b611485810bf2019c13882f5089600b430d863511822314466914d0fee21c4ba484370aba19bc56c86f115e919be2168103045a45440c885d92a8a05440eb83a30732318a2aecbef0de2303a21bc61b0c6a2334438975f0dbe329c4c88cd6805b2c1c6988cc907320fdc21b802c8897121c291855c886f1db4698843710ce21bc8a688a7227230b423386190895121e1fb83f519390bd62fc848705ea19bc11b8af50dbf186c1cc89628cdf104c069866f0c36285c31a88c5119a1fdc43887e72c6a084c0a8816d095e06440eb91370746318a337c0d3082634c44a683992c6a084c89b815102da21ac49384ae890f0bd443d85f9090e186c4b14487960e3454b72834f1ac509c611485810bf2019c243866f0f7609c430d86351186245417e89b284e32c1c664861d04e21b7c43788a7297e208c6b142718206119c3298a110bb217940d7809b04e11b7e36f957c8f77121c2fc87bb0c3618d446188cd122a21c48e189a88f7700b4664466f80ce160411484870bf219bc30d8635119a21c43dd8aeb12a31ab456447bb85fa1eec6688923873e10ea3ddc4191322114c64e46fb97de26445fd466f890e2c1c66482fd005b00b467a44878bf219bc30d8635118223348a688712e921eec243953b1591121e3f380d3082658d419a82130ca6177c0b684870df51f9ea9d8bdc8f770bdc33785f90c3618d4466887106062bac3dd84528cdf2c1c069861d0cde1f9c68a88d31ac6208c466887113d919be17e866e8fcf277422942298b0208a42988639118623343fe8871022254ec5c5422980ce160411485f90fce186c31a88c3122a248ca098b969247160403382290fce17e430d863511861ff4a4d8ad90b0217e430d863511861ff4a4d890905fa3242484c61b121218d23f3c7e7179508a62fc822913ca186c491895107f247a417ac4172ebe0bd457a49238c3618d446688712a76248c1fc8b8a845326ac11489ee92a32a8c17a8ba0845317e430d863511824534ba4895113d62f740fe8229188d254618a8635119a21c4a9d8419171618d4461840f07f213ac1c7895093df2f2c18a840f07564f7c43489edaa76320a4d5c9ab0c5e36fc4f5c3a30bf2279e30d97330c6926ae2fc8d15179626ac9b542a7854e4c624f2c303160d277643788a7089527661fa8249279624e61e583368b03019c4ec858115f6522c29891e319620bdca4585f90a6218cc46387e3127126b63168c6a86470c8cb57454f8756153a2c0c9d90b011f3629885f90e1a206c66245818bf2019c4ee82370c361f342988633118a1fdc180840d0f4a26b43b093d50b0227824d6c5f900ce08dc30d87cd0a6218cc461891506020bec4d649e1a3c630f24efc19503b11f361808067046e186c2fc8635118624544d94581810626dc3e68581074233f23e6c083136e303c67e81950f990dbe1cd836e936f065c4db49dd860203944ce87a51f0916060ed81d902a206442c049d780ce08da4d6c5f913ae26b24edc2fd173127662fc8067060a522c31a88c3122a0c0ca098cb093af095c4d449d38dae56c24e6cce104ae30624a6cd312ed630b23f3c4d71991095e2108a1680cf019c3d089cc80cf00ec4e683fb00ce17ec12b86c18c3a47a212bc4171a5106ee3a089c680cf168c01d80670d8225340d9c769085207ec20883ab04ee0c542aa87e7037649cc09981b3048651dc12b802706aa0aac1a248cb8106232a360c03b0d822f0a4d3c867229a563a360c9cd0f4200ec3608935134e2c0a4e6c9a1007635022d8c3f90bfa187c20d863509d616c416049b9a6d633fa4dbc083073607624d3d47f198125be54e936b15c9204e4db8b90807700ec409888c8f7b25bc386403b80761ef44d088cf8f422d6a3dec9a1102624d401d862f10ee270c5ae870d0f7a1f7a1efc7bd118500ee4678813137200ec46785f907be27341fb861d134e2d5a4e6c813126a233c59f436186c21ed24d3c41723bd233e29188cf102624d401d83fb0ab9233e29183df9026)) (q (ReplayFast.packedGroup 6 0x8324b1cc53061631824a9ccf72a1e34ca4a6c39323050a7e415829e924f005c00597108b9317242c3492384922f6a482d1f519ed237e67b85991a652296282850708de13340134895854233ba194c7fd06520812449c39f22e22492444c47d1aad21ce41d811290a7131c27844af849231820d6c42b1e39034e0d691d68163034c35384af034a02c241cc17304290af630382bc8e7b0fe439e47b9873a1ee240ccbdb072e3032409c091004d174615085d082d305a40bc80268fe75a0c68b423d995e02fc5da423b847608f442d47e781ea03cc58f47c79616066c58a43139e6a0a4485a40098626002236fc4c70c0a1bd405d873726ce224c1e788390dcd17460329435122513c63109458836f17fc263852109e101e631581b680b7016c180805b16d60bec5b085d1060a1ea420693d500f21f1a256c403137d01e603c86df095a4e5c3fd914d23ae2d0cafa8a80895b2c3c2568b108ba32cfc5a385d116311f1e1598b2480f308749d3895d01662d1c54685250c4a312a02dc05b05ee01e45b046f18832024a03cc07916b51aa63a488de80f32dac3f38b470de22a3459286a90a822cd45af80f5010e1f1c3ee889500f216a411b46a98f46132c3548b188de32d1c54687f30a3e150431286d90de22cd23f9ca8d07f603c420d821d021e1494312958f0db245344338433166a021c14b8b5f0dba3f5a3f3c30300b51f364088dc481270e5c219405b96d6024c5b08b5b167e0bf45468b350f9a16f42d4887316be027c11b91af010e016a3e6c0bb164a106c40c47bd882255140b687bb855a0862049c09316c22d1c59f9581151912b6ac08a7a81272d845b58b47167e12b42a287a309962d6c37a8093163112b659f86f50c0a16f44cd85b316be268c26388090a4212b239ed67d073a4a82386c0bf02f6526a246c6050919166620c83910616166405547099466526a378c08716bd0b569be82d48dbf1b7c05d80b9161d1b7e53d80bf14fd008e20080228043050c010448d883228020c7c195031e4daa1a3c197032a30221a2c9710d4d0ad62fd96b4842f085c5d1815d1779085e0ac815b1a0d014693a8454805b17ec01682b50f4235040338d5d042e0c14028830110b2129c17d8cc11a1634a41a38ceb080a0a8420e89771ab101465818c25032a0144685846119d622340c54051960631e417d87d919d601443f942b5842e07ec0168067056a357433783fb1182230c466914d122a21c4ba489c7091a30943a08d2908561b7c20883ab062a0a9c9fe825106aa33041a289910e7a33aa36fc02d1246342a15ac02d1a821b7c685885905691b7e033802d1aba261c6ac821700ce0ad418084a7060a0d1a15ac7a5042e1034033802d1aba30944a98257075e109467542178bf60ad43d082b5005a019c6ae82170cdd19a61d18c78856b17ec36f8669005a0ad46a0879f0ec10ad615a802d1a8200b45e1861b1a16240c182888c8dbf19a401686df10b2350236fc2b50cde230c3fe802d0dbe2f0c182830112de554440946df93722eba334c5fb005a309437882b50cd21e7c0339753005a350423081850dbe20243fe8bc306020c14660955116051bc60168c25056a00b46a08bc31a1623dc17d8cea8cd30ad401685fb0cde2f0c46187fd26d6342c61282571a82118467542b580ce00b469e830513ad06b68a780ab87ee2392016c02d0f4202aa0c7c1592a31061620493d482a70c2c17a40ab805a019c3f38153031e1bc4a4582b505fa1f9c0a9818f0de23384033802d0fce054c0c786f1030a155c0558d1d13861bd4aaf8d47291618bc33480b3035919a6aaf8411079b25c4109816d095e1a9ca82813f0a8617120d6c523098e065c2a485f90c5e52449b38889079a214417a8b5c815700b43f38153031e1bc40c2955f1a8e019c2ab89c3082217e418a83ab0ca6131c29181ad0e825054a3289190166228c0558212835b104412889c50e9a0ab435382190bb206b20c2c0670fce054c0c786f1291600b40c282b58bf2270c15a8876830b06143f38153031e1bc401680671a060bf44e185571a3a065c37a862f19c22d740f7c2a106160ff412482f52dba214a0c2c067005a1f9c0a9818f0de2522c2fc862f1386340c0c288770a6218cc46387e30e1a2d720c2c02d0fce054c0c786f11386019c2ab80fb140e351a07dc6530cd203ec0f7864f030a0f5406682ad049a4fa2378c02d0f3e019c20683050ec24f5411b83470de214c45758ad9140e2c12378c61b0bf218cc46188c711421f8c378870910462bac3868c548e13344458287cd18fd1bc664e8ad9136a33122a5c24909a709948164347881a109c30996a32ace1d64116418f82a61f9c0168067031e134c2ab8959032a270c2fc83470aae256420894bf0756351c29181952ea617e431987d51182230c20a842111562454670916d282a1d5c3a0935b238e4ff413a922e868f347420f834689a7019c01687e702a6063c6a589c312b2340c37a94691a8e0ff4ba985f918d60924269852d0b6e34e2269c1950c661f5446183c72db9063e033802d07be1034ba9879f120a11841da84d3060a1eec3788531114a2ad457a87bd0dba16dc0ca841f10122c1448a818f0a965052269c461297e0c143848531156a2b6458287bd15be07d420286f50a92202415085d31062134c15f490580ce00b41ef840d2ea6) (q (ReplayFast.packedGroup 6 0x2cc37488af0a7e141412982fd1aca472423784cd0a2a254c055c42b06b9001617e8cf708322d74124839d07f60a6c032853f01560a7c215813d0f2e0c9c5b58571179a035407d977d0fe2094c91f804f046200148a84327a2b222c40968252853f019429f8303015626ac17e8cf7054210645ae8249073a0fec14d8d33061621243ca882d03e638ec5e681ab077502ae17e8cf705422d74124839d01550a6e6a68c85053e0c4caca8c2e84d309a416e86a105350c4e17e8cf6853f0c0c665824905fa1e7c1ce80650a7e33dc6178313053e205c398429f80ca14fc18182fd11be0c4c4d590330d921b7436b829f1aae2dac2d783b1135242b478689ed0f2a127c24590b124d2429a189c30319960bf467b82a101570fec37480aa84b727ec78a90bd051e428a09ec2a101570aec41880aa80cb0c0c642806527521cb468b8ccb1abe1b7412489cb1aad019618180651996345c181830505fa357c1fe8a05073a24144348915282501961828d1700ca0e746a640659abe0c0c66582fd027a0194a109331274a1bd44df40659abe0c0c66586f5027a0c146af83031996345c124806505fa42b439394ad064e096c02d85111a99096e03282fd060a0c0c4588131140d04f61828d5f1a2e0c0c665806505fa04f4904942104b6096499893a50cb2196c00586f51a2e332c12485d1062635322e8c79f0762016c38787310a86355c8d580891e823d442498f368627345c4a996911ca60c4a09ecd5f0606332c37a85d106060c14665824905fa25bc3598543027a1f946ab46b38ba20c0c665824905fa1acc098948d206125be6a6884984923904b4883128fcb3c4c85d80e30936473c85c46b384921e7c81987310d66038c8e782f12172144c7e046b38dea357a2e8c303060a332c1fe824905fa1ba4a5683270762016c2e88d3f19be0a8415d8837106a451448d94150e92351407d8bb502b225ba2e8cd5f0a23144420c8cf68a2318142b88bcd01f652346b294691acd0c9e13e8d4d04925a444a98e3906270ff467b89f71a65019617e830506060194395872127520c4c61d8b5d18a631dc5ed8c45187e27fc20094130dea07d41508913286a430a189c30300ca4ea450082fd060a345c6658249064e40ba032c2fd060a0c0c35980651876314c63b8bdb188a30fc18989fe80cb0c1418180650a22326c1ce8cae8a230c1403282fd064e345a032c06506064cc43598a0105fa0c144ee89d9205d01963598a0105fa0c1418185111346016c0328c3b18a631dc5ed8c45187e0c4e200941303ea1742032c065048e0a4c1488d991eae473c39289f90e5e0a441498f3f1eae091c7a385c313e21244189877d0b763d4c9bf83311d7e0adc64d406593ca0e7464d8d0900ca333a288c6b314020bf4182830313ba27fc4ec85110e5e0b1c9d290b28a23280418182fd0d660c144ee89ff13b21444904825b04b24eac9d28659109227fc163800b0fca016c4f589f101123ca4795849d1e4927ae3b985ad13dd1f962d785c309161f944f848498016003cb32805b24aa0d0a288c2fd06d2473c859903321521c6c28890ae8d67280417e830506062d7468b8ccb0492237c1938849266204c409e903120663eec94e91cf0d650c9e12483fd073a34fc66f8c171e320a8437a81f528520aec1938895906a458a424c3051a2e2d741818ccb0492280417e88490a861c9c44a920904b609649d28659001626fc8d58a0a912b0da48558f0d13f2473c4f589fc90930c0c18282fd11be2d743cf8a0110924824a1093b504b24e9444a87310f1e002c4df876914192126182830305fa2804503805b1a2e2d74665824906d240cc13191cf253a21247e694ad2c41281e68b8b5d199609243cf85af140e4824a108259274a170c398800b137e283692e8a0b8fca27f2503d0ab1e1a40cc25185c31aad0a7e68b96e107f6332c6ab82490866022414f886c940b32bc12489e490930c1468b8b5d05fa0c0c42485431996355c12480891de5212668b879f0e621c144248caf1a7e337c1fe82491e320a84b6d86f5287d212668b8ccb140a09242db884893cb32bc4f28d3e93b3092466548958f3e0bf418185430e622764b49825a9093332c6af86f507f65b8421988691062332c44a884893b30c144ec48df9a2e35346658c2f03ea237a500c2fd060a0e3c5004a059996355c124808920663c4424b8f0e93b335d45ae4849adc20fec665843310d220c442489d894033534b7083fb0866219c8a68a00912b0aec0ae889494070f540a74a01aa9233da4ffcc3b18d231dc1528c4493fb32dc37a8d4e93f727ec14482951e4127ee87182871ea526fe4df89fb051a0a5c78f49fba1c20a2c7a849f993f227ec14882931ea127ee796829521fd27e685690bb052e3c4a4fbc2a1061650a24dfd0ff1e5a0a3c86649a3937e268c634492392462fb24f8ccb719c6353c2468d3693df03141c449ed9e1a126485449eb893642a24f2ccdf00cb0a8403249e1801a002c94f49dd9936342466782a51a01275e5f689231805272e2909032937f0e841d18d009373051490649b7a87250ac09f42d5ae060b520dbc88b036d068e0d481a30d4d098612285db0bb208c411783dd01fe1a9c130814e936b535c0f849b387623c724d5d2092dad26a69988d6e815721a405549a3873e314a4b8c0c7114925be5da823d0c0e) (ReplayFast.packedGroup 6 0x2e82278c4f10a331e8467044f180622fec2fd845119c111a623495a32d3e4b72154c8070b990a3649587ac82df17ec22840ff91325212018c03101fe216466840ff806203fc670403180620c1427840fb81f606240b7822d2c0604fa03cc04f00f100c6146803101fe0c04681428d80622bac154803105190aa6154827f09e300c407f8d0289075784bbd44498bd60c5eb0b92e4855303fc0188d03060203fc0188d0305520ebc274831715d614ac62a8449090609646ba4483801e002caf0887525c9112662a93a90e5a250218bd2a52bfa4b9432081e2855303fc0188d030f4a571415442df80e6521a154caeb051b32745908ba683bb1cccb0e40c981061612018c0ff05520324182881703ba3474018879f051a149c2e5428d8b5e352c18185bb1a8e32c4150841d0bfa07cca458631118220ec2788c6b04ca044c28c82da806316bc0ee881712f2100c6a585bb1a8e15242fe81f3291600c428f853f1a8202fc26386f526cd00c62dd8d47076e170c69c8527051a1d041508d4b0a92347420e948b1a72112423e8317006231ac089883f090620f441f87b50f7e0b7a018c41d0e0a146439886e90f3a00c4635428d9a96170c69c847d08921e3c9e990f5223231aca23828d21ad11266a58d3908fa347436b848504fa112463543178a92218c95987bf2dce0b7e1b5858683bb09845db40c990b203fc15480c9062e077468e85ef0f3e2bec2fe820311c2173446088c310761ff446b8c6b04ca161416f80870e0a34e436e95b68bdf2bec2fe88e10a560e2c46387e3024e31ac04385cb8b8634e218bc0c915f62c8465840c990b20c5c5db83b72646032443b8d412b02270a18bc317176d13aeb348358862f0edc99180c912d22bea154c0ff05520c5c42c8b5b005a042c5db431781fe0c5c3cf876109d5161629580f513c61732275c0ff16b603fc18b88770bf6238429585cd118e1f8c4d6431790b20c5c5ad437d8f1e4cfcb9a431790b22bec470852b119631aa15ec9a100231854973801104310aa607f82a9057a1e7c3b08b5b0f3e1d8401683031386101c3cf87610a7e17f40f983170a4e34e436e85b71a8e056cb2987fb0ffe228c1be85ad0aad0df6455861d0a92519c27887410a1a1f6c2c281970eae34741d5878e862f18742fe83170aae168c4b58d46862f18742fe86331186231c3fe88872a565d641048d47016605443a985b71a7211f496e8459094a022463542bd855203fc15e885916b50bd62f7876e857b00b442c861d120e351c3a98303056b32c429f84070c3a17f431a88c30ffa24549cb87630f3616dc05981510dd20adc69c95bd0a4e4cdc81942a981fe0ad4154885910ed0aa659082a901ea14ac590861d131a231c3f189ad060218b461e42b5856a00b417a802d0bfa0e2c4998b60856b0ad415e42f590b22a1a15ec61d0bfa2a3457d890708122c141da8ac90c6a230446188510a9e168c9ef8af5046e0c240cb82f4856b18742fe8b210a5603d41c588c3118e1ff448a87e305520ad418089ac856b17f46588407120e4e5c3b1879b0f320ed466280b302a21ba43a0891085532cfc12ac30116b508d637a837c836b1a0438a41778a6651f207fc17701fe33420bbc7a1046a06d407f82a904aa18745d38d0b0162148c8f18c9c816305dc9d787c902ce1774058425581fe08d430e85fd08325ce42918d0a846b1e8415481b5035603fc3598ba68417106432f41b58f4203fc20c81b504aa34520dac4190bf60fec30e948d117e13aa07fc797055203fc0da820b04c22e843d088172ebe33d430d82bd19d5082e0168b46836b16bc03340ff8f2e0aa407f81b5102e172a07fc2a90f2e03fc0dac10b174103fe3cb82a90a7e1e842e580ff0cda230c3fe913b19e2056c5a340ff8f420fe42fe866d11861ff448a820b01660c5c07f83170c2210ac3d082b50dd2094c4b881b5046903fe2fe83f90f4219b446187fd041602cc48a861101fe229437482b48b975d7c3d083f90b9619b240bc42b062a0ea478e4317835e0c5a3f2c3f72ad50af61fc85fd057a26c426e91de8f2f1e8436046c990e6219a130d165285a033406182608d830fec20c85fb0d811ace1fd85fd08321b0223fc03f24690df6150899285531b241be8cd10f4211fc0ee89972ebe09561fd85fb0d65077620783b703fa10ac18a88e904aa0aa40ee447f8f422b7c2d782370c3611fc648932329062e82064c175285a551406c80c90bb20914117961f03e11b263d0837d0b5e08dc2fd89088d67186c8f446a1a6465c84a1645cd8a5624721bec37d0b9a2d1a1bec6b30d4233443d085fb0c5e13dc1be866f119a21c4a9d8c468d671a843d085fb0c5e470c43788a70cde52341be46a18d42335c3d085fb238621bc453838b15e91a8635086b30d92105c1fd87a10b951b2654087a114911ace3d085fb226e21bc453838b15bd1a8635085cd8f4217ec2e68a8c8d431e8420b83990c3a25b22e8d01727d640422b8c41b1ad114463048570844f108411344cd83d21e3a245c30b083a21e21aec53f2db10cae7cf82ba800b0c14002432781123c32189c28f1f710a7e0cd93ed2aa90a6e200891506550196262845910f9001668b8d4d0606332c002829b00ca321209ec18912f9019618183fb05fa019429f839d049224144338869107620c448a93ff06261064150956b0576)))) (q (q (ReplayFast.packedGroup 6 0x57a20f1c61108de060c0f1857b0aa2061a163d3370aee0d62151d67711850a5e4f983df07a2560a0f1c46f030657c4ade40358642060417e8035005a1874190818106fa0bdc0eec02d167e00b48f18b60806b0c840c082fd0642060401a83ab03ba027cafe829704ae0c3c0f1932d012e119403785e30a721b743c287790972562c33587130d8e061a14bc09f05ee16b413541dd86420604317829703ba095c2e241dd852e18bcabf83a5064206042308f09052e00d421681fd22a208c417582e703ba366c22f4297806a0e3c1d283210302118436e85ad046e11b413cc42d03fa3c24844828f052a413481f82e51b35077615190810c7246e4461878d20ee1ff41b09088806b0e94190818105ee00d420895710642060417b83a5006a095c31785c50642060417b83a5006a0c3c0ee966f0cc2095c208842d03fa1b7429c826f0ea21d3c0f38731052e061c1638db105ca09e438842978642060417b83a5006a0c3c0ee853915923edcaf98f0884df10443c7874d07a209744f995910632079cb27876a806b4174137809f2baa123c36e85391f0a252c844903f052619fc01a91be84df41742fd862f1e1209bc11b861b0b8a0b5c24786dd0a72422484082970c9a236431a91551186142c3fe904d0d1a0bac08d8fb684df3c2482e842d05ae18ac8a882eb05de413484a828b00b21aac137915511b216b415190810fda1cb4848892121110e963c583a488db186c235c5fb0c6a2334438843b18d50e961908181074a1044ab8832103020e9417b87250e361cac397862f061e0774b37866104ae10443be85c5138a1d3423584c30cd648ec232446b885a07f499b846b2b220bccaab935d10a90e963958321030213ac27b83150756597413b91a105ee10b439787252b6a1b041d2846d01d21c52360c62f0b891a3655b8ac31522115453e44eb8642060417b868d085a1cbc39286c10e2a1e2c3be84ea8e2b08b4118923504a513aea1980e901be13aa360cdc10462094c025866a84d710b404f95fd2baa5b2c29c82310ce617642f2826a8d1b0c840c0842d03fa0b5c31581b122a21cbc395871b0e4a0bac17386c10d1a58346cd8d748d8304acab9468d8b5a0a8c77e907920fa41ec82292071241198618a842d03fa10443308503a4e6090a268c78106b107762088105020e097c0ee447b87ca0f5c1efc68d13e50dce0e6894884a309441b943a589861e2c3be95e886fb14ac477436189362cbc6328c6f2caa2e02151c62f0a564b3c55f426b808a140a12bc42d05460c3c11f966f04d5089e3e6822683030bfc2b9803107be10240c083610f3e4f541828b2516ae095c406884106022cd454683a5167d0d860c083df05fe15cc01883050f4a0ed4204857d27aa1114180836107ba1d4c12889f306fa0f4632e86590ed50d865b289c9118245345928257aaba2354542418187be10240c0879f27aa0f7c18280310ae60bfc12b81950afa0704087847a84af17ec3608ab483030bfc2b9825707be1024a0e83df006215cc17f83b5081215f40e087a506020d840c08c0f0bf619bc45388c3083a065c5f78b7b1c020a8420293df06120f420c0c7530f4a0ed4469818124520d6418c93352ade19643b5878e86c315f40e08c0f0bf619bc46088ab1186186c20e819718522fbc8b68e0120320a84202836087bf13443d084d102de0f7c0188b2489a32d6c1efc2ff0ae600c41ef87a109a11436a8b880b0fee2024450871489a3134428685fb0b6e201c69c450d89a210840ca85fb0faa351ca8b880b0f7e20240ca81f50c3615243ed850d0ba51c564c087098eae15f4317943128ce0e3c3a086318f1e1b742e244d192b20f7e2fd866f119a21c48e18c1904af17ec12b42ff8c6200ec1ef4235a82e08da01dc6310e2a0c140188573007624d43e4823515b224d430f947510121ff44ce9397138108d601d8daf0e122a8a01dc4d100760c1417f862d16f62ad411a8bee8f9324d4268862d00750bfe17f89348f632f0c30f8b030f62330238ac7150c620c143e448078c3e475c29389008f9315cc01887970bf6187c4ad914d118218cc29385ad15fd1e5e2fd89bc8e2b18c42b980310f2e1c523d6c6d70e2e1c843cdd35d02651e5e18289350f362ac45f3862d0f2d1e6e991893517de2dec5908ab48f2f2c845ba47158c6215cc01883050e291dbe36b81868e2b2ad459285fb0d8303245ee45eb846e548ca168cad01661bd42f585c31a6919b64b984e68c6315cc318866d1a961e84aca8d4a8d6724348eb466d8c6215cc33687a123ae453446085fb0c3e18cc29385ad1a7119b62b986310bf609c2318c03112b200c42c7c5730d8230622b9ccd109e3163c01884f1060232442b986308cbf14cc3194573860a2b7c4ae85728c632e84316c409076e05d43d9979507ba4e320d0c315082205d4a1681a1136917be67085fb2f122b7a2f5c52d10290b0e8b285df02ea07ec1d9840908460c54161930c8043017401082088b1f33445a3858f09e200c4182879f17f610249ea8adf0bf6335c15489828b970aa4b47458f968e00c42788bfb0b96163c5fd802d0f4a0ed4204842f282e171c2fd8a17082a11122c7cbfb0b1e172e2fd861f0c6a172c2f5458f8afa00b40fd94170c2a265c2fd858f0bd75dac66b458f8812108c18a85ad0ed20bd402f858f0295172e46184090a9e) (q (ReplayFast.packedGroup 6 0x868a681f5044a08ec010401b802616ec17e8013003601740d98223020209bc01785fb07162ad2017c75f005d09be00d81b317dd040600d81b3002601743168be5155a09bc60a861b02024c8c60841b3802601740ba841103660be4a1691650fe2030c06685f503420edc2d7828308360a2c048873329ad0a2eb8481f08507187c14880131a7a17ac6a141b380ba004c9fc8283051606ca141c28300b90a4668e841f04f10a2e1fb92408507004c316822315f6187c31a88c1229a57d468e41b380ba004c1378237044606cc20d85fb194e09e60cd82c083670174009862d044617ec0d9426f8b5e004a0d9c1b3159d0976bc48ad8844705d420881fb062a10a42818a4683430ea40d0405d85fa088c56c82fd04ba088c00d8ab48013187c31a88c3118207d416094a708c6216c02e800884bb097411182fd1545097611182fd0c3e5e1c2308d9315f5088e111825d172e04642308cb084bb51fc1118461049717ecbc48bb68447088c00d947f16f5088e00d8bee838f547c4e48b92838726bcb7a8be68367147464f41698a5619ea06fc19b0445010e02189571e5d010e02196752165010e1488365217d00dea1693232e6203bc0e3401b85fa006a01aca1108ce179408180950682091200dc42d0642004c01a9323285a4594a4485d900364544911925700925c4c1db97210efa1e042e19069207e422492393a10d1641da01ac013006a0c540d38037075259348ac88b10bc604140b481f1029e19cc021824a806b06cc009842d29120bec30e85c303ca4b4c2fd822d0c6a041c466887111861ff400981eb0b860edc984909f006a0d6406f877d0f0256141bb41b380260bec1db861d0bf6170c31a88c3119a00d43fe887101be06cc3c3905d1e120a2c14886d70db6413481f938524fd06ce923960d266e4a443e840df8366037c9cb8bba83672a6c57b877115dd037e06f951d1a71037e65080b7175100d646187fd159230f4a428b8a8027004c19082f70301004e01a8013005a0c8406f8180806b004c016803480270c840c084610026233c0098035864206042308035164a05bc5ad41838f42351a009c1c300261e8419081810c5e00d4230955f264205443cf89590366187c0fa8d470aae17ec2a4850d083e060c68e88ad0f7e174c1d581711142231426286310aca18cc0f484590d2106ce0d987a10c3e11843178d1d083e064c4c2839b16b9004e190818108c2070c12e861f002627444e185b703ce1db429980fe8027070c3d083210302070c12e801308c209bc0ca85fb0c3e1e7c4e889c31a8e056c22a87fb0ffe22ac3fb88a30e1245b2137c321030211842ab401388c2270c3d0879f08c227442aa8d4708aa1fec8a689831a3a0eac0b8876900261e3c1eb825f8db61eb212ec03506420604230895903870c840c0825d0c3e070c2d8841b0bf619544b6976b07820b04466838f074603ac0c8887117164c84b37825f149a364c653426b87462e120e1c25d0c3e070c19081810bf65dac31a88c1115609acaaf9321030710440fd8d1d1a8e0eac0d981710852060c6a582ab032a097ca8182750eae0a0a135c25d0c3e17ecbb581c3064206041358cb11a3a2edc0b89483056a2bea135cbb7120e351a12ec03503863064135932102da557c18785fb18521a6c01a8bef082207ec2fd83210302230446188cd11562454438975b0aba1d042148315075606cc0c18c2d05560974013426b806a0c840c08b7b17de1874a4182fd1569097613a940505060644341425796f62ad4a398bee84a30adc14c4243818a5872120d2052da108fe175827509c100d6190818105ee0c840c082fd0069079e3d08d3881bf11844674035806a037c190818108c221dc4e1861d0a5603fcaaf89d081ff03fc4c640df8642060417e80de83070c544ca800106a9037e01a879f03060c840c080df020e090401a80df01d6070c4e188770a5623c44e841c3864211840c040df806a1e7c06f81838ec2060a06fc0350f3e0c840c0862f01be104430a8257046e186c3b0887716ba14ac0e1838f119e020c0f380b3043605440ed87f7118a078a0f3c61b291e1f8c46381e38bf618ca0e1d66f061e095c3308411085a070c13782970db61b5c390871708f60c643cd41c3861e095c3308411085a1d443a7825d045a079cb6592af038601dc17983690dae0faa06fc03506420604216862f08c221dc5ae822d22a218ac0f183ab04d63704a1980df2dee14e42e241e3885a454411681e3062a05c422f825107ae0e94335933713720d620f1c42d22a218ac2ec822d04d63704a1980df06c25bdc99b872d248d060e01688ce82e309dc3a8874f04860fac0c381e726b900d6190818105ee00d4190818105fa019c368861b005a0df40ee4035806a0c840c084610ea610b40fe8171071e0eac0c1861d03c622f417582e71b3608fa0f1c321030210b40f1822c847f013423541e3806a0c840c0842d0ea6118417e81710756060c999861d071e1e2c3c6827908d505c63a9842d02e20b1c18a82772cba078c013823f045a454415583a505ca117e392872109990e96397872d0e3a46a43c742c78ea605c421681830b4608fc1d241718c22154c0b882c70af50e96216822d0ea60b1ca19842d05fa060c308955f06c3037c8a885e511a1060e308846f030646742bd8dc12c610b962f2866b2b8e) (ReplayFast.packedGroup 6 0x17e40fa85bb0b02325a112c00901fa006464a8cbd036616ec65d419981fa06620b7c939057103f63ba80fd0b4a006401a8c2504ae08946ac40fd8b7605bc01a8019001203f413c8999184109e64e48c2881fb230c48a9413138e22745ff40198032002407e8afb1492230c48a8d0327fe092e2dd8d46829714e48194019803229240a54019918245340a58019006a563c5f7414b803203f456c4019829619d407e8019046e092c2d28b048497002407e8aeb0296089620d8749127900660a580fd0012106c30f83f715d617ec0d98b050b72006457f414b81fa052c2958009006a301430e85fb006a18dc46688710d5a2f720a5c0350012187455485fb044a2acc2dc88fd0c6e052c4664225a7fe247c0a5c8710d5a2a9207ec14b006a0024a90824b01fa2f946498cab27fe244c8a691d7086d03f60a59521049600d430e950d07ae0fcc3f8816702a25adc06a80090a7e09e41ae80eb01fa340c1418d470e924ffc4898919229a212c11283c5187e092419e428398262f543a48249207604c481f877f0ef5092e0a5950d07ae0fcc3f881672d6e0354141861f083617ec14580eb04950a2e13c851f23bd0a0e01a814b2a4254341eb87f102ce5adc06a80090a7e09e407e897b180a30a43dc8bdc84f34b24409813e84e31084670425d8bf21f12125d5a70449066601a8bee829700d40a5819904962beca3f8cb084972a641258b72833300d40a581990bfa09c412e8bee84e30664138814b0b76046400488fe84e30664a3f803502962ad20cccb97033219d40a58aa284df149c69c423b84762e9a12bc0091a15052e2dd814a847709245c541c78bf6108407c852706f1052e0a581c70c3e220431a88c1229a09c40a581c70c3e220431a88c30ffa23048a6823b2cfa095a11dc61f110209ba0e3c03500122dcc5fe969b1825052e0a581c704760a0c17e82791916242c8eb42838c3e0bf435985728477071c11d827905fa113467842798836323a11dc44d0475037e1c880de838f00240e38b8f07ea09e443394a1073a2df213cd14d05fa475c5c641c788365c648eb82fd1741052e0e38035029509be31a88c1229a09ba138d1d705fa336a137d1d713b5095e8eb823b85fa15ca0e3c035033230a4b3e87fd10d20bf437d4199806a2dea0a5c0091809026e2d18236806b16ec04d8035033200c40a58cf10bf6100430e852b04fe0d246a3409b8296026c58241998136052c01a8039160a33141888d58818f45640d383b1018e17640b99315042900e6b5b8039033e19441224039885a19cc11881670072178c501414b8136052c0e381992a6a18fc6a08afb1962510c67041998296026c0cc8236838f026c0048487038e08dca44863f082a00c421c86af10d1071e0a5809b0333152430d888d006622340048aeb193a1b7c685414b813600d40a595350c7e0c1a0a5c0090c3a06640a5861d046e00c42a48615006624dc295815125ce2bea0a5c71f15f6052c68141998c3a5adc2fb8199018e00c40e384190012121c8f441c782962b7a0ccc5f7033200cc2958a0915e9066600484872e0e33f2063d159034e11e204dc0c7033200d404d81ab0476071c018423b818e00d40d5877502070c146a040c7806a040c66280c7013600c40d58cf11a5a0e441528d58820700d4081809b006206ac0e3c8831981040e01a80c7013600c40d581032d7e1dd46944103818e026c01881ab2ebe27a43ba8cd2818f026c8ac865308560ec42ec8f1d07aa0c6c3dd409b88ce284408185d90bca06940cf82ad013620e40134035838e031c01a8209a8fe331201ac0c7006a2c120e3cbc7018f00d406382090012071c3fe88c313925a6c68195351a29082606380350bee00240e382090ffa21a4461838b12a108260048aeb28fe32720e3d67d15d6549464e41b788322e82063c5f70c3a18d4461891500124ffc5d34035806a00c406385fd07fe071c8ac88b1034e18640db83ad0c6a230c3fe820902a204c40f841b7838e456430c80c7006a06dc678820b1a8d071e0db8035018e0c140188d4703e633c466285991a59031e0db8bc6806b06dc01a8a11020600940d2819f178e0be400480c71a22351c6628d2d1ab2105c1c89530836f0bf40db969b006106de18281b717962edca44841505fa225c01841b785fa00c40d9c6bb139106661828d46829714ac01940c7818e14fc09f40f7864202f617e803080430bec018401b836e230a004c5fb0642006c0188009017a008400982ff09e203dc4e485bb185103de46688711322306205ec305002618b4190801b05fe186c31a88c30ffa0024018825680430024190801b00622fba004c01300124fe40d940098bf6071c190801b09e20bfc00981c9029608ec1af861b0c6a23344388991176e186c31a88c3122a1ff4460842105820664a5380f70542101c4b28021017a456c3a1800884770c8400d84f105fe071c0a584210c360b0431a819b119a21c44c88d1c8297006c11d8409064213c42108013058206440a58773273d08ee190801b09e2108417f974f0582066c1828af4838f08ec0e38321003613c447c8cb0838f0c54190801300360bfc2048d97038e1024461854f172d08ee11d8451196108ee190801b09e2108417f830504f25d3c56641b38642006c13884f08043101c0104101932253343f2405d8be20bd2017c3f10dc9))) (q (ReplayFast.packedGroup 6 0xd9458c8b7b1716065437296670fb10d960a9837906020d921bccb2502b252543ff837917b90d962fe802f11ee2cfa0f1c0b103c6095a154d6af172d078e0f18ba103c6054c2fe85bb19e20d9429985c319c9078e0a985bb0bf6078c5bd82a90dc9078e18081e3005e082c61441e3841633120a9c3c1016221dc3cf81e3086e0fac01683f10022185425395c5046e4b9c57a838f02a22b240cb81532a86075a1f8c1e3086e0fac058861d1546240c1d2845f0c3a240c1d285b704160fc221bc0b110ee109c1e0879f0772591c1ea89b309d22b24ae08af483c70f040588ab507524534460843708a20fac21080b103c60e94229845f8b5a08da229c61d032a114c0ae85b707e1114e058898507422b220f1c61d03c511461e080b110ee0c843cf943d077254dc2118af515921d54ae04437875220243fe80b1154652541f5967d0b760fc60588b04874b149c1d243eb81622a321e0c0b115bd0ea6058895a874b02c457f437d8ffe0de63fb848086c314ac1b04377a2821a120dfc06b037d0d9630d8a6a86c3186c48140d18f2a03421aec5fb0b950d26042858486830fd453c433f883e066c2fd87d4865f0fd41ce88e486330fd4b3542bda4864eac10a40b1860a02c20ccc3fd04920e8419f40b185fa1e8467082bd0b4618bc058828b057a0cbc18189c302d62d7412488cf07420664a468959030605741fe8749067e564c423419999c202c4145816b065e066417a8303119e34744e189d108020c2c15081f3100652520ccc2f501620a2c1978303119e05ac68e89c3072a0c2c0cc895903ea260c18c8808833302c414582bd065e019c0b5830313860a84467813d0332060a198c62f16ba274439e8182865f16bc15ec0b10aad063e1d0818e853f0924150841d06160e4ca148795105902c618280b085070a8415e423b84ca0a7a114cb6f04922db207bd1af274201d411640b181ee004c058816b8f42340a058c2290b6e186c05889d101ee233c0b5890284531e8405889d101ee233c0c180130606259cb2987ff11460aac68140f78f42170c0f382290162274407b89590bfa201c17e8282845308a42dd81828453340c058820b13a103de11480f70c5e0c0c68189c30476149c156c5c303cd08ee29f8b5d055a5d8a114c0f71a0616ec6a080b113a2060c18193c31385082e2a486a881631e84058820b05fa08a4a0b85b70306060468183031386233c31782ad16ba0e84124902f0f0a21fa114c2fd0162082ca0b88cf0a7e15f40f3822901f6256413881952a2e202c3df823a863709245ae431999c25b5468e423b8c36149c23e85c90fa908a6058857d0d81082e058802d060a233a058c7a1060a18bc058853f2646452c1568b5d1a06270c12485c3206605ae29381e68163170c18281e701620c84aaf8261030625640fa8228816316ec181830503ce060c68180b112b207d410589c2816317ec6a0816b0162060c4e1854908b61d2435c42299a82131c2fd85270c36152422d8d03285a02cc255420b9a82131c2fd861b0a921bd442e86c4836f08ec5cb40bd873e10644b64041808206dc05e829104160c14681420b8c3617ec31a88c1229a0a44ba48c04817b02f40dbc041130e17ec17f861b0afa18d44668871036e505c10582fd0c3618d4466887104522732105c2ff0a7e0b9c17e80fb0416114c20c8cf0836f0c142fd80410c3618d446688711b7a0bf45db81b708a5082e17f94170a7e0b9c6a380fbaa1a0f4c3f880d501f5010618282e700262d441738b5b00820bf41738b252b2a2d1a020c2ff0a7e010417e82e70c360c645ad820b16310c661738b4680830bfca8683d707a61fc40a880d50afa0b9c49d8319259208b409f95050082093218cc18916c90bfe173802d16c20b9c016806716d20c0c291861b05ce077217cc2f700310bd6670841d1a390bce1ff88c32d2a2332173c30300310b961858393053f107c14f42d58bee197a163d37f05a90af6201870c856f180cb2542b5881a0af2156c30306b90aae300882284e3106c13841a1aa46068201dc57d007500462068010804b009440b42a38c3e5a3214bc573199d0a460e4801283030c840c0428b86420bfa141c32109e100b60e4802c844b10044bb41998c0217520b4c5f7103500760ff801c829712d427a40358a56052a00cc5bb02d233140b48035033200642fb82fb15b25d3c648404391aa09e201ac169006a00245f0801907721e94112840d05f64f545ef8be32da62f3c132839321a650ac13e86d70085089601a8019060a2a9c0048be10bee2dbc6bb967c82d30064141828b044a1ecc20a85fb02d1089600c8283081a0ee41128035001230043d293d52da62f5c2548c0a8517089400c8283081a0ee40cc800915ce1e949ea96d3158612a45784283844a066400488ff28fe2f1a13cc2fb0ae5089600c8199006a0024112840d0f4a0becb69827904ae0ee42fb85490506272482e903f11860cc41979660850717dc2b9974f180909e657581b304ad08960cc822504af16bc11b42258332002430d8225290623fa112c00903662e9a0ccc305003103f699893a92c1900ce30f82a30c6900660198cb10eea00cc00c8d40806716bc2e180fd0332089412b861f04f232d429680330b76330a13cc0fd0332089412b85bb04f214b41fd85f92f1509e60d98cb284af002464c80090c3e) (q (ReplayFast.packedGroup 6 0x1fa44cb8019168d02c6058801b160a00d40c08a8d0fd22baa058c02f046e17ec00d80b1160a2b7c00c81b3139210842098aeb11860b040ba891503362bd41618a4703762bea058c01b005a2d845a3825d1519026600d80dd0031019e5bb8b9d01a62e52021d1a7003100ee1eb92c8806b006c8a58018805f006c03389350031008600d941705fd006e010803502d6004c01d85bb0306026401789590062063c30e80b1004221dc01a816b002602ec00d82ac8077008401a816b0162004c0178959006221dc17b8039138603f44e8402f805e14ac01d402f804200d4058816b0026095c01780210086063a017c021005e02642fc80350076062c2b9402f804200ec01780ff031f0bdc4e140ff807600bc010803502d602c40098257008700ec010803502d6004c30f80ff13a2088c19f818e805f008401a861f0ae623548a688c1005e270c8a5898d13a100be010803502d60a2c2b98013005e27d49db89d0807700840588876806f07d41134021860200d401082fb0062060401d81f701621e7c01b8bef008600d417d803103ee03f45bd41f78042010c00980350f3e10241d984250f2e15ca01bc3b3081205d4a1d939f006e07c41ee94d680870084230828b006a06042fd861b00620ea48a688c10c66170c1d24021806a008401a82790c3e00d40218b510436315426f852b0435010e01a80430043008401a8c04808700d402183011939010e10d821d006a0ee4058879f0562010c5d3840d0f6654dc17d84230eaa15cc62a96d301e21c64142807d0dba1c840fb961b1661010e10d8035290a1fec8a68042843700d40588aea830f061c29c850683cf03e42f641b9873e21c44279411124905ee2a4843d043205440ef856705be227c1c488ab0bcd006e00d82d482d357d4ac78d1c82a7186c5b4403582f6054c0c18035119e18bc05888770a5618740b48b5c806b170c0a981e7006a054c0bd8183037217dc31782f713862d740588877010e14cc2e688c70fc6049c6d280f3013200e44ac41b9816221dc29989d10c3a251a0c7c7a11a3905ee0a985bb119e18bc0bd85b703ce02c443b8085006a0bdc4e1861306422d7404f8249031d041e78690331e1e1de41dd871d237246948d7810722fd063e15e8ef282f705ec17b803482f7054c4e880b110ee03f44e1415385f600d601a8519031e00d40bd88cf005a452c058818f132e00d40a9836113a105ee0a9821b0162063c4cb861b006a18bc0bd91a7030617dc8a580990a6218cc4668871065e2d720bdc1530436106401a89d102f606e4198417b93a217f40bd8098837317f43178035031e054c380852b01ea06e210dc21b006a02c40c789970c36054c2fd914b1a8214c48d381830e92152431988c31142158c22d82ac843700d40a989d10436350429880b911c21a5a10dc1530a5600d4058818f132e274410581830e0217ec317815311c206e61bb80b32b46079c2c2808716b906661c88318831f00d4058830682f714c405c80f506ed02663d08d40806b026401a802d168e0ee4190879f188e05ec206830127aa5b4c648894d19ad05ee180809917420264648815301fb17eca3987fd1186173204cc035005a054c19080b1013203f420683012da605ec5b08b3f166a14c405d8249094e40cc7b784e9031e03bc1f7417b81fa09fc04c40fd860200d404c802d02a603f45b08b1914da56e40cc40fd816254d407e823681930a840bd4099860200d401683210f3e02640648b3f077250f4a9b84230eaa0f02064c035005a054c0648b611b5e2c92064c099081a054c01a83210f3e0ee4a1e953708465b4c3aa80c917ba152c60740c983ea36bc1fe8d29053e31e204cc03502a602c40648099046e019c0588153006a032404c8256819709941c98f8a81932fbc05888d510121ff4ba287b0813317ec1fe82a101922dec5ee81c3013251ca064c02f1b5e2f0a01ac21b037232440648615081a054c19080b101a2311c124803500224b9c13f918f116e2d1c065808308923bca01ac21b03722fec62383210192103430a80d102a602c412482a9006a2d1a154c15301921e7ca1e918f082a02cc517421ba29603220dcc0c902a6463c05985fb036f3164a3d85cc831f09242a58ef301062d5a01ac0831de600d404f40d1a4864eac10d40c981a22e840c780b1019208dc068899702a654d458c8427064202c45c581b70742020c0dc894f175a0c2c20e82650532078c154882683c735fc9988e38837354d40dc954f075e16b49478483274a3c32068c18f0162032411b9535132e054c068953503c506661ff8b3f2c0e2cd2064c1991742063c07e819902a617ec58c80c9171506661808379031e03f40cc4379831e03f40a9830103c50d96b9f962883c70d943ff87f716422cfc1bc8c3c81fb054c190879f07720c04b2383d507e606b427481e3171606dc5d6839301fa40ba0f1c1e3041616ec67841e383c60f0661e95c1194d078e0f99485054202dc3fd8801278a20d430b8c62831f054c05881e3031e08dc4cb83c1174206660a980d186ca20043ff883510962d1c6488c4702b202dc0688198878302c419083c116322dec5c581b70c3e020c1d084df0a3e5b648178ef30b5a49aa1e0c3650ff61ffc8a687f711aa2c945ee837982b212021b2c5fd28e6525459f418f86ca2fec5d085fd168e063c623436582a6) (ReplayFast.packedGroup 6 0x11f425e4065801216ec6b291590c3217641d881a705be54441ea85c3111205ea018d1590bb20ec445881a7085600c2019c0090032014c01980431abe5604665405580123592019c00922b2176445894410762104c8a591a7066a19c416f8069006654441f285c30ee61ddc2a382c705920da4924808f18e1014e004801904fe3532018c033070e0b7c1ea9227043100662e08019003500be41d885f079e0efa00dc009185d00662dd85c1001233dc004801900a6106c31181f5080200bc3728809102235942a495131abe185400d914b1995006e15096af00360c94059803080a71704021c009161101060fa840106160a74aaa40198b8200d420687a527aa0062016c009005900d60048d4c806318043a488a10536174c0328568805f106421886e4805b12bc652401b90620c8a00cc009161230bc67b8953190a34cc07882e480270f4c11840098062004c004829100362bac0178d0314922334438953b18a90026004801305fa00b400c809b0bf60e7c00d89e6805b0024009801905fa0e7c00d805500361fa4582402181063c3200cc00905f60024009801b0fd2351c17e81c90032168c2e340198012004c148801b0fd2351c17e8afb005a0bdc65884010bf607242be866f118623142db89150fee34e43cc80850a66006460c8c6b2d72027c23e83a10492041a00cc19513be0ccc0ea40138032004c010801b16a2010452488cd10e200d2020c01900120bec5ad40358d5a2cd2010c02100630bf4004402f85f60022010ca8d0033002400d82f88013002400c8031004200b430a918d016600bc00d8adf0a5611746234031806a002600c802f001200c400d8ba10bfa525430e9480806b010400c802d005e0024018801b19c233d41cf8035027a17ec0298ade8083006c0208019005e00240188ce115be0e7c02a4019805e010c5a3801b00320b9c4cb4043808600bc2dd8b46808701e4017809900862d1a04cc02f001200c400d81b319e101e60178009006233c41058ba0806b00bc004803100361fa46784033834e1b52017c0090062006c01787e9006a04540198079132e08dc04c80b10bae5252058c01b1492231c07a87e30eba16845dd4099803608245e3407980361fa42fd8dbd0cde2f1c46380f50fc61d742db8bba806700d42fd802f005a00cc8c780b3036d00ce01a8115001200c420085fb005e01e404c8237006617ec1a485a11a71026603c8035001200c42fd802f0036186c05e85b7069234e203cc035001200c4200801b005e1fa42fd80331a8d00d60048031005e01e401a83050bf6006c30e80dd154500d603c80090062006c01787e90bf600d4058809901f610643c185a3179503ee2fd801b0c3a2edc6a594950b421ff413797428163006c6a38647178d01e60048031080217ec017802d003601e40089417229608d456c866f0542230425387a515ea38cc9e24079805e00b40e48009006201e4058801b15f6187405e407980360024018802f0fd217ec01681c9160a351c20c82112a1a1fc491f86e900820f4c6dd80791ac500d62fd8034816304f429f80fa806b006c551864715f500be00d802f006a2c6407e8a8d0162265ca3f8b3e816300d40178b1901fa2a3400d861b0162520c59f40b1806a02c412a40fd801200c400d969b16ca01042d18b68816300d40048031003600bc58c969b16ca106417985a32a3e2da201ac01b00320c040048031005e00d405884010bf600ca058c01b05ce0c842dd88fe806b0024018801b05ce00644cb81b3049500be0048031003617ec2008035008600bc05880fd008206244be8b6881fb17ec0198a8c8163006c5ad9417231e2a34059838b28f63162017c009006a010c2fd803100360bfc0178b61151a054c29880b104aa077201ac0090062006c07e803516ca06cc9ff8b69123e0ad44388b5b1322452c59f40fd8bf60024018801b05fe00bc11b861b03662d946ac8b050a6202c413f8d468163006c20c812e8067187420c801b027100260198bfb0066006c00482e703022c94602861d0bf602c45bd80dda9025252058c0330c3a006c00482e7030230145928021017a306204cc01b008100ce04c8573003600241738b470bf610040588033174102c604c801b0ae600241738b470c3e00841388ce1073e25b204cc5fb0842006c496400980122fec0048099016206045bd801b156a2c9460294950fd236f43fe8c29185a230c2d08a29183902c600d8019132e002455a80b1185203744bd88f50a6616e460e40b1803600644cb800903660c042c740998162002404c8181164a301400d87e9185217ec2db8349183902660588009003600644cb80fd18520264a9b8c25183214c44bd88f481fb006c00c8997001227244668871238603761808c188163002455a40438036010a004c61f001203fc05880dd01fa04644cb823700362e8464885a102ee339208cc57300362e846de8b4681bb03fc05885fb0302006c5468aa315d61004019c159006502c607f80dd0232006c00c8301016104663cb80dd95be00242dc80dc81ff002407e80ff15be026c1ae8b4681ff006ca9b85ee81fb002430f80fd11aa4534460801b063d03f62db80dd8036071c57f40b180362e8408c8ce080130374058861f003623fc5828aa30012103c145890d13925574461854f15e902c605880dd80361e5c2b98cf10366))))) (q (q (q (ReplayFast.packedGroup 6 0x105c0494095881a0f0a048c091012a07940f58137026204d20b9c2d10c52183c1b381730d4e257a103c47d1775054e1038099172e054c2d485b317d6082c5f441538b662e5c66281590b7a180cb3e87fb0ffe22ac3fb88a30b5232e422e8c390c4606542a481530b0d11761d088dc840f2e5c22e80990b5216f42d9846108c60c1411b82070a3e54e40759785032213bc23284672b9e11aa103c7a70c52192c306846508ce081c235cad506fa30da233cad306fa30d2232cad106fa30ca103c20715b1118e0f98cad195613bc30482ab1952214c44f44618b6605641cf8fe70f0a3fc43a48cc488bb0c840e480a10b6602621bec15906fa1d8a224c7a70ec1090e1cf815d137507b621183af08120c540f6824326b50eb631387a906d31834279436185f605d218bc18b00220822159c40328320afa0b7c8010ffe20d4425816e835b4e7c1d683d503590aa638c91cb248d09be9dd89d30e310816094913f040908ae0c0836104360d240418053052e05641d08fe71dee57f4b3c41ef933e02dc5cd418786863b940e88fe080e702dc5e140299ba235ec0e58dea80230acc21380292a6a523431580110462016c0c8807306020c141b4833b04de1bd417d8859030e0d840f782a880e70c04014864101d60044a4682b305f605dc019809902ea0fcc20e82a1289e1ada014c2b3060a08dc01c802904fd00ee07a821a80530c1411b8039094e01cca19830108ba0bec21382b3081a55342ec822b231a4b9cab48175008611240a2803b01ea01dc1f9802900c901ce182823700720acc18b807304fd0c5e25382b3006501ce1828237032e1184972842705f608c42ec918d244e01cc18b84a705660fcc03280831dd1118618282b3008511762538305046e00e4213840d1b8222dc972856d046111661ac80b32cd1114e004845187f64fca223c31d072e062221bc4bb008a11da218c15101f9109631181950d490026004959a882b0024b4e440f8012258a1f9c00912a50fc6004892287df002440c405b8012016a11ec00904790fae004844687cb002452b43cf8012584a1e5c0092dc10f060049690877f002437143b380123c621d4c0091f850e9600495588723002450d438b80122c8a1bcc00916790da60048af286c3002456e435d80122fe21a4c00916890cfe0048a72867700245804339801214d2198c0091ac10c960048cd4864700245d5431f801233ea18ec0091a4d0c6e0048d1a86330024613431180122d8a17fc0091a550be60048d4485e700246b342e780122de2172c00918450b560048c0c8597002460142c78012305a161c00916b10b060048d3e856b002464d42ad80123422154c00915d10a760048b4e85370024687429180123402145c00916a909fe0048b6a84f3002458b426f80122b5a12ec0091949096e0048bec84ab002465f424b801232ba11ac0091665089e0048c8084470024629421b80123112108c009187508260048bda83ef002463041f1801231a20eec0091769071e0048bcc837700245dc41b7801226220d9c009178106a60048ba4834f00245e241a580122a820c7c00918f9062e0048b888313002463b418780122b1a0c1c00919d106060048b9e82f7002466f41778012357a0bac00919ed05ae2018954811b002c00b808d066905a6a9f820c82a7159424a81d4815f18a48f080af059504f63c88793026504e6b74839b15d904be1fc92a12ca9046608c8b7d01762e0a08cc0b7017230d2083c009179a34cc68b87d71ac903fe2dd96e281fb183caa240058012001207dc00919aa034c652407580ea4bda00fc039046e06a400f948881bf00243f9403b8c2a077c013803b0431037627c937e8183002406040c7801232bcb618d00818305a461740bd8012275a03cc03904ad01260048d568073002401c945500320edc03c942d264645942ec80bd085a454491192570d4201243c082eb06d2321205ec079007250b4991973101de0edc00c822302ea599401f93088073170401c40a5849202c204dc7651b2900e60048d1700320bec01c40658012321201cc009003200d404d80a5008601e40328c2f199600e46af831b01631cdc736914680cb002403240a58012006402180a5007230bc0048019006a026c02182f70802188c06f86751949029600482f71abe00241888cca8137002401a8019018e026c02196e1185e49244d383408137002400c80c7006a010c61786230cea002417b8c3b073a287a04cc0091995023e20086050dea56fc1e5893e80f30bdc00c4065818234ca00cc5c10031014e00480a4806f188c2a480368033002400c8031014a010a018c0091a2d00be96c8231003f0f4cab340198b82002467b8019003e09fc183401f801200c402980190826452c8d38d331abe35943028749005e007c0d2819f0ce20784109402f8a9201e200fc0090032469c02980430062452c6b287490a92357c263860501ea188469983210fe6104c20085db0bb217742ef822f2882007ca1c8c85005e211c48983390d8a091c374922100d21e143c6825a803f08bc2a48321011e019400f408fa34e19c49cc806903e101e6209843d00cb054419d884d1122159a019c0091a6500c600480190856069c458915907620c74a2085d90bca186401985bb00621d5c3b381e91aca15243a4860100ca489c00f8509030e054422c8d570ad2) (ReplayFast.packedGroup 6 0x59e0b3817283c30784235401985ae0062233c11500f10bd6baf82f4829b166c0a644378d1e10da1fac53908d10cae1fa889285ab101419542258c020892089c8b308ce2cb207dc43310ce453441d80fb04b6082416a811306b903ee07d91d72b5a0d2223eceff20f2046c7d6445b802216a404a81c0889303cc07a8bd0810b021402444318a5201220f7d3a700b6035454681ef07fb14a42de804883df4e9c02d80d5151a004459281ef06be16a411b81c103360bec29d80f3021e3e820f7c09516ad02760f78a711911003e00780170139056e0ad8bb6864f0c9c024415b82b6351a1b5c36d06d61f4a1e3c47d00910e6e99c81ea86cb01bcbab43578092021415880530406072408a815906ae3b5c95d8eb486af0d947b5967325250c9e243946f1e4a126487641d781320e8c0bb86f503ad0c4e1d5975c8113022402442c3882a0c4c16141eb898607ac02442b788b60122153c049013e0c9a0b4c8310ffa05a214fc2992ad620c441341e39f7611fc7c3407d831606a412483fd26620b5c03e942b09560c8c0f1829f214909ae21386292c6e54e4bc287a905f6061495641b981725a2a024c0490b5206e20ebd533078e12b20dcc0490b6613245af8d551aa60a9c69c83fb03ae34140ae8749055606e445441d79aaa13245af826b1776354c1538d3907f618042a480490c1e10440eb8315075619e460e81f50c465d2440488a1122a211426282b702a24c341ab93710e821e742b186e909aa354429d8500856f12f44dd41d788220fec30080490c1e348c0cb8399056e30749d1843d016605440eb87f50fee222c450886b28ce59ec3ca879f099614ec2a28d510dfe2bfa15bcd230732065c02486230862263a153cd5509922d7c1358bbb0092183c00892e7012a30740a88d23180e188c20f8985073631ca135c4c916be3554024826b1a721e9c1538d05076a112460e819518e6061469181c12c290a9e15b804884d713245af8d55009209ac57f84d7054e341415bc55f0ffe228c15584cc854f101c2708d532ca61fec40087ff0ffa453441a88a310d25d2415b8c1d0e821e542718d23054e32e463980b7057e0e8c1e3952689c7065c1cc978c89c316cc02444d796be135c434953b18e5135e5af80490ffa5954266426b89922d7c6aa826b060632e2135c04904d61e7c26b8c1d277e290467284891aa1135e024841b084a13362d98d5284d7101c26b8d5100921e8c5208c1d04d631ca264c5c1009112f61d18c72802b1214332866300290dce5388bbd016e32ea00ad1af002a005c532418786860dcc0c3413982722af2121caa515862ae41218abc89770e6c67c44b581ca010c0d2829d81420a7220ac41507460e84148441583e20e7c111429d9ed60a6e14d8279053a0584188429b882a0a6c0d4432980a60ca401844b187f610ca194c41b065111ee9b8975c851b4f8c03c41998b3e11ca083c31508460a3206fc04300a6071c13f84b1006a037c0838d850132066417b81748333071c02180351b0a02640cc886910da1ff43f1939708f602cc38095a3009203d42948127010e4922258c3b905f613a40ba95c100c9112e204844a857718243fe82bb0ec64e5c3748151016656ac28244af8316088c4308188847b08f416044ab864609940c043cd894a0c0c25483bf079912a61fd840504950f36252810b02ee12944ba955f082200d41e680b307820c0c04c86f5095220c4a6744a9a8c20bf40ba44a78dea0262252c05300850ffe1ff829107f206a21ffc3f507fe077218fc2ad00c20ad2016c02d063d120615c93c5105d06ee0ba81bb01310f0e07980f506b9069608a81a4868f045407281a51ee50cde07a817a834b29c40d282548667096c0088b9682a7054c15a4329934e249215dc915106210143ce9541057506ee0f983f5016e0ca20dbc05314da0a420d3d00503963fa20b1c3c3068e34920abc2cb04120e841c541238422062c26b8188811f057424040618062023c08a80790666129c254818b0492451c08a80790666129c254818b04920ff44198837106216ec414884b110a21943e18869034e0184255833680c31d1c3a585ff031609240db80bb02c6055c2b085c30376021c29795df094a0a6427181230dde1ac403084c90e0d023e08a80790666129c254818b0492023a255c3c52a4d12a6088953310020f1c41a86e6894f045403c81dd0c0e129c41b914528e5129e15880c7228d05be1fe816f04190cce05d82b1022a014c03c848f07fa129c06381dd0c0e0ccc1068801106a451a199c333112a451a253c48f073a0192247c05300610cee1589588852f086c14b839d02f50696247833b017e0692247c0bb016e06ca19cc4db24b6226c19c4487a1de43d424a8f28890700d420c8174827b1b5c36d813c8537056c14d447b838e04440bb4479831602e40c44313853a0e7411a42d188320b42143c3131d9e3f241438fbe86270c4c76482891d8d0c4e14a831288df40cc86d96bb1e3511b625892d288d715dc4dc446791662d4c5a544658b6616f48fd89e108ed118e1e9858a83d707ac464854d0afd1176805845d1e011186a5b802888bb072c7f74417a012072c7f643c3868e064c610436786ce0e8c1cd8d1886cf319c1cc8c5a85a3106c5e8420b88360fecae841eb919207ac24f84911e7d07ae79a8499220d04d62ee92e88127)) (q (ReplayFast.packedGroup 6 0x1624f806d000a040401280090342180405389b082030bf4026805b03421804149849f085e01b405380050606120c08081af038e25841d181228203040410d848d03110406217848307ee0e8c22981010dea534c0c1406d809a029c0028303060a01b425481690582092c16386f528260bf448d817b106a0a8415f823d04c20f320b4c06d02d20fbc0b48305009a029c002830305fa0efc223817302f201941cb8325147a0c8a0bcc25d072e08420b4c3030342180405382fd074a1144253804d02ed0406172825b054a0d7207dc6bd2e8101b6149806d060a013405380fb05820c6c0f8941303ce244a07dc0fb091a111a07dc4050542108415291f503120c74433826510765092036c293043a0c1402681a1014e0bf410d817b0012060c1928601072e1bd4228404d860a00d41288303000a029c0d0830505fa14fc0b48179083212a430089b10872572437488690e821ff403680fb0a0a094c99b81012caa1d8c11a815106b20e3c02641018342180420c80a713621ba4ae48741031609e41d1804d86064cdc17e81a10ab6029c002804d0262454411789b92e0103ee0538303016625945cb818b04f204041d1824705fa029c0028137009901b60d080a706060c14254800505fa14fc0b48179083210e443487fd04a209f4433914d0c0226c437481a300da141405997552b2a0b9a036c30303420c1405384a9083210e443487fd04fa219c8a681a30c0257243a089b10dd20bf42ad8005266e01340988137086e01b41d5801b038e0d640a8820a80db106407d89b700d9013602682dd07564ef49f5878b0e610b76b05905c83470e8c8eb838a82f3086c0bd8349074605e4085818082f3558cb2a416985fa05d4002816902f20c0c29f82fd0342029c18881a3093e0b741794311800a05a40a8932306060c1425480a7093e106421c959510d2269417342dda64600940e38065083207cc04c83f300660edc1cb849d0d92262a0b4c305006a0c0c00280a703421804182829305ba05a4012844d003505a61509323095214fc191831b08320edc0b442dd85260c0c18281a1014e001416e849e85f3473c9de942b03d50b7620e9323095214fc30082dd03160e5c22893f513160edc374874110d20d644188247266e5944ab542dd8a7e18041db841d054212a40b4c9b10872572437488690e8211640b442938606026213ec18b2ca608d2128c10b0009075e2038405172d06860d085a300a90686053800506060c1417e82510342075c01a8055038e10ac012848307f610e443587f710da20ac43487fd0ea60eac30489b10ec64e5c374815101660d6412393372b7a16dc02d812301120e8c14c944903b1075e01a827d07f6120c21c8867229a0bcc00d81752dbe09fa0d0c0050606557c0d081af05f2063c18884a90746075a128c00504a2557c02a425184a209f62dd805484a3127c02a8065014e0c0c18284a905fa0efc1d2843510da20ac43489150ffa02641f981c704fe1824a6a85b72eb2022412841d785f20c642b88330814f029c181830505fa00142418b5d03ae127c04c803302ea0e5c13e84a1038e0f34069801a84fb0c145ae849f014e00cc1cb82fd07e60c0c04c81d7000a0edc14981770dea170c2ad82b72e3e431c87994ad04f90a4e1498757000a0edc1828b5d093e029c019839705fa05d4181809905420fcc0eb8601090612a43cf853f2646071c0f985af05e6152424e82dd06d620f42e888a12846432486787170f1e432c3a085c30926158a149c5af000a0edc1828b5d093e029c019839705fa0c0c04c83f303ae120c17982930a7e4c8c0e384a303e61272251c3f30946433c2c990d08947511c9f59102852700141db830516ba127c0538033072e0bf40ba830301320a841f981d70c02156c3cf81770b861bd415b971f0526511c863449d8c4215241cb81750542128c2e9883d0bda145428d849c8947143c28b849da192473c87a4345833623b43784293a11e1c84a56878f04fa1d0486890e505260b520ebc305006a0c145ae80a7060612a417e8005006605d402a83972abe16ec0e3827f0c121bc40eb886910d61ff448a87f72e4e1d8c059815107ea168c04482f3032e0762053c005014e06840d7830505fa2d74181849f0132006c0ba827f05470e8c06940a7860a00d424e8305000a0bf40e381f316ba120c18a83ab060612a404c801b02ea0a841a285af0b760a8c17980550a9212240bb853f01f2475c45c8809101a202c3da82bb0ba621043df83d30a2e22ec6d68757014d0d162508344893b0014012830505fa071c5ae8483093a127c250c27f074604ba24fc30500691276002830506060bf425483ab09062d740e38025006a0d16304809904fe05d402a82a10746075c3a984330a7e21a43fe81690ec602cc0a895e925b906be21586530f7a17641189151035e04b41a2449b8e324ef492341e79076079a1dec0bf0dea139a090c0b901e6149409087dd0fbe45343fe83bd21f90f161e2918a809312840244087810e0122040c081009112662978048892f14840244495893e0122249c49d0091124624d8048890f1264024447f892e0122235c495009111a62498048883f12440244313894601220dbc3150625041e1d3810682ff04440db409d822a0272020c41f008102be0bf80ae811b104c0464339893a0ce20b9c26100f1) (q (ReplayFast.packedGroup 6 0x1854068801106c20bec1828151003a08d41bc838b01e2008401686dd0b6e051c0848fcc805b00441c581f504920d841508401071e122c1d7828a80430d840658011003a0e2c0788235091e0c041bc8249081a0c84039861501a20bec182809f0192043c763401d8602032c206848f064201cc30a80d1060a02f40a3801d0f4a00840648445084600b41ca8ef6804303240a8840d06421854068811c803b0c140658011091e0c8417d80bd0212215c0a3815106021034039861501a20d8408c8021088610fc8c7870b003614e40788db7003a1fac37c93050f5e18ea08cc0cb0022123c1908361060a0e840ab818f084218043a4897f08bd008655d8020817b16dc08c4021841202f4010402d864207dc01683a1054d04663d280c9060a027c0a8830101961034247832100e61854068801106c20bec08e811907420e549ea81f6823b00441908361071e0ebc00d842101e2074c0c9802d1de5046678683f101e2043c76540cb8f4a123c190836100e60c0418280cb0316084411a81190c120a8405b955105661ffc37488a306ae04740a9818f0e925ac42d6822682a7062c1808211016e123caa88357100a247c304840100e60bec18283f52e7e49f401d8f9a823b4aecad180a08197032c247832104920c040a983788197123c200832106c201cc18082fb060a032cb6c9033023a3bccafe809f2cf23f9414d85a1254a40c2091c0b70245047608e81690316048c108416981060de413c8123aad656e4aa840cb891e0c840398301060a14e4393809f0192032c77941198316056411a40cbad724ed49d5829b1dc6347c76f40c9810e021411a409da2b222c40d695972bc2176491a872f2b4901ce17d8301013a0c14072807314e2032408c836102d61e94065812309321bd435b883710ca13942a38f930e4252b47c8804908d205a475e83651f1d05ae42c80c8824716dc09140cb8422054c15a805b077206b427480cb04b9048e3d2811901920c04039809d14e20c1407287610b860a7208cc0c9060201cc04e830501ca0464091816b0b7a02140b0416b94e23af42de849882470c142a08073060202740728a71024605862e0805a82330c14bc2953905f6079495240c9860201cc04e830501ca0bec064818d0f5204640b0819f02e629c4224816b1ebe53b49cd873082e706340b98161823206341808073013a29c418280e505f6043c22481611d6504660c6830100e60274538830501ca046475a818d0b820c142de809e833f0bec18296190b7e586a0c6c0c9060201cc04e8a71060a039417d8361031a12947b793a527524cc47b88f7b051e3ad20c6c18b050608420b5c44914e21c740c640c981920c04039809d14e20c1407282fb021e11240b581611d6605cc0c6c5251ec905ce18285410b82027a0b0c449021e29c407285251eca1cb42a081611ecd05ae1b083e504120ecc2574161810a151c248804900b63d8c7b085b50b5615d2064c30100e60274538830501ca0bec064811902c205ac0b9809f02d23afc38e8289021e3b0c75b8eb30a36473c75d417380e60c1417d8301013a039453880c9023205842a085251d7a586422b8f6482d704641808073013a29c418280e50e5a1c840b484c11d7a3b0426c84b71d7105a604f84991d7905862e080c88233020c04385bf00b503261808053017a02741b080f100e629c418280e505f65a2204ec305019212941b0840d002201cc18082fb2da6149407a809d021e10843128fa31f561b645f9872d01763eb414a821081930324182803900b60c0417d8011274e56cc039852501ea04647d5854101090326182803900b60c049d382fb002256cc03980c917a259b45ef40c981e605cc623409d840656041994073860a0bec0398011021e027407a816100b60c0463c808302320324172411982d24e9a064c16100b602740398c79010603d48eb880d0fc6047c05993a702ed01ce0b0805b06020c140728073023206242de812280e70c14180809d02c203d402d8083019201cc17d810f02d6070c31284df0862016c76285a72bfa08dc0df8b4882d701cc18282fb021e0c040728687013901ce180809d02c2016c064830505f654e4952808301ca03d475a807302d620043f183fd024d05ae18081d7172e058402d83052ca6157c1b98c950b3e09aa039c30502c20bec180809d00b60324a9c92a501ca020c0398eb4819309540d281b30806123c0ac8249019205aa0c2c10f1f4505860bb809d06020bec182817901ca061408c80f52d122e0c180830501ca16fc3d482fb0b6a54e4bc29535033e109c07b8c752bc208dca1d818d078e31340b08f6c830b0c142df82fb010e0614a9c9535084e03dcaf0823705d20f1c77d4185984a02742df862502f710c436c4179803205e204ec30105f60c141b08c41013a2e6c00893a717ea043c079817303de00e601c81798b5608da0b9c1c9010605a60e28ec4813b080c0b4805b06020bec04e830501ca0d8409185410b4e3de402d817301063ad4952846d1eba144c7bb41738a4a31020b4c5c106c1048e0e4809f010a3ad2080c1c906020bec18287a90b7a027c0428ee503b207540e080c50b660e3c0c280d704b209bc92340a7860a00e40f781950b7a116c04f80851dc901b617d8305021d013604489ce804b1cac77f4009880650da002c2fd0526013400286f502ed) (ReplayFast.packedGroup 6 0x40462b8395189104065a984ba81ff3ce420f8f4281e7444488f846b1e9903c683c804920c103b605e8ef91dfe11a477d40d19dca032e2c18efa817b02f4831846b20d902f6248804920bd029e2d78574813b002c23b40958c1a14f48cd85070d2a1192043cc7f17161094641407d890a07aa039c40504920e840ae874927ce0aaa036c5b30b7a4fda00ecf4709ba3afa004c305003a0bec56f805d060a0074021830100da2b640048b0300e6027c01c807c80e70c1400e804305f6113c4ae810f0c1a2b24390872d00ba1ea41d6864b160e589c3358253078e1a3c0258ecd08ee02242da8a8c80db0174182801d00861ea418082fb15b22b240048b03089e14ec087895d00da01cc03e81eb266e0eb458383c71d9a3f4c14a8fbc80fb0c1400e80430a7618343d48301013e539c32581350b1216d48cd86fd23f501ce0218073013e16ac9694073a39e2b240218287026a01f2036c30505f60074021844f12ba043c29d8ac900ba1ea418083ad02f204d4583809f151a01f41e38089050e473c7664009854210140218605092e131c37a800915464e9c059866c80131bd430280091cda0ef202ec305003a16f4021401d80da03cc0398019075a01cc1828237012a01b4043801d003214ec227830105f6029c0688423017a0c5420483a700ba032c076807d013a249c22583550af2466a065c09506020bec18281072e7e032a05ecb41162602f459b40d1814e01b40398305046e02540438019089e0c0417d81c12c7e066c3e38b43017a2ce2053c073060a08dc03681950032113c17d963f00e60c1404a8087003214ec22787a906020bec04e8135021e466c93296f6813b0314b9f86ce812b01cc1828019075a08dc053806d810e01cc00c844f05f60c1403687e70892020c06883ad046e16f404f809508b63b940cb809c81a301b40398019089e021c17d853b0f520c04182813500fa034404f95d5097214da068c44901d65bdcb9f82a908821e349ea827b1ae9027607a8bf080db021c0398019089e1ea4182809d03de01b41d6823701a2506c21181c117ba303c0cb82e081a301cc00c801d089e0ed4602409d81a201cc00c844f010e2dec04e8bdc81db0704062922f14c5034618080730032113c5f740cb8812021c03980190a76113c306830105f6108c18a81ed00ba07a4283409d86a2020c59240878b82006203ed33725e60b4c8cd4041a06640c4779811b1f45007600c80730b82113c200801d010e010403e81ef013901f6020801d010e0a840398019089e14ec03e830106425b64065841d0b66089461440cb81962f4a020c01d010e0a840398019089e16a42e0807d03820c1411b80f1017a0104068819500da3e72068c1ef1629021e0398019089e16a429d85c100fa070400e8305046e0c0419096d905f6021c0688b27168609240cd900081a301cc18282370602006429d83212db20bec0ca89d5188d021e0398019089e16a429d85c100fa070400e8305046e0c0419096d905f62f4458f8bf10492020c0cb80871dcd01f600e801900e6170422782fb012a01f40688bd1163e2dc412483a102b2182405b816e81a301f400c85c105f62d1c00e8019012a01f4068860928e61fec8a68073060a16a411b8623089e0bec0ca895d0441034617d8ba080fb006404a801d00e60c142d482370a760c0419096d9089e01f421080bd01a20654a8b880b0fee0402068c0950b822c34065c24907fa40ca05ec6092d4a51ca03ec01d0032025420080730b82113c03e809d96362c2c124812280fb006404a83af003a01cc2d483010a760c84b6c844f00fa2db4114808307423c34043c19f206101f615084010c1202dcbac8801106a0ae41248bdc803b01cc18280190b5208dc2e0844f06020bec00e8095172e324403e8b1d06fa2f3a03ec60911ee1b9440487fd2cfa16cc59d401d86020bec6488073060a00642d482370b82113c1808bef187a00741d083931671007631180f10842007459c81951262020c39c93c7172d0076185823a80330c041b080190542026200cc01d060a00641808099060a0bec1808073091e0c84065801d00fa027404380bd08020d8409182e701e2061203ec0cb003a123c190807306020bec18280d1003201f4043d6d92662508412c93b50e5e14e4af0808707863b4a03ec30106c2123c00e80bd0196100419082fb0f4a0ee407f80ed0936048c03e40ff84f603fcb6040ed89a6097200cc3610032095a068c0cb05f6004427480d103e612ac70440d18602026400880cb017a123c200836105f603442558323083a0c2c1c993c52d5e2094417883d053255ac08b85ec81a300441b083a9060201cc247832108020d8405e80b7057220bc9e28837228a4f0417f96b90c1208341c88833105220ec065801d060a087c42d8269061a0cb416a86f30dda16e432b8087053e099c39480ed0772078c78640cb817a0074247840106c201cc18082110542032c10e809d062e07dc0f980b70901032e1b0830104220a8405e801d091e100419082fb060a08240fa842101e21e941dc80cb081a54dc9cf818f081e1d2442d882f108e0ae419e80b3016e0544bca818a819708440c58609016e087c91240bd817a019204ec42700220c0417d8305013902f6180848f005b092404c4021810e05ea00ec07301961854973830101961034247832100e6)))) (q (q (ReplayFast.packedGroup 6 0xe8c3fd914d2e922f7201bc12502460bf405f83050606001401b813f00a232ac0968c8680a306541388d47176e0144aa9413f824a02fc1828303021632c46358d4700e6340a098c5bd011104b6b6f880b0f7e065431185490b0e16f41e34037824a02fc091819505fa0c146708d47006e3502092c5b30009048e0078305183104862de848482071e3426840d588d6408a05fc0050b82024a04bc53d0fe2035404b407da25612547a8404d892601247a4400f80fa003c0028305060617042de85b3080e016c081804d024202fc6584121800a16f403e85c100b60c14181800f0b66101c0818d41009b04841d1804d198a02fc6ac412198f202fc61e4103800a151431487a30c9617d403e85c100b6003c20382fd0242040c4a297270ffa21a433484328207048403e8102824300142a286290f46192c2fa85a90b7a01f42e0805b0b66003c17e83050606048c21591e101ee04c409681208247101c17a8123024a327c6188ca302530e8c026412599620e640978cc482470bd437a8123097e080c0ad8ce105420aca091cd1d0912335a090cf771ef2121c75a40e791d64b6203ec07d0009003e00284ef000a1e8c0028161000a18a4007812d22a210ac96c854509960c0c0e480912866370407340918b520012007c00f000a1514314864b0c16132c090813f01d60244a46842b046206445e38bc31796131c24b82070f810246002800f0a8a04fc07586290c96182c26581210b8216a402d8bad178e2f0c5e584c7092e081c0cb87c0801f001431481210262024496c9151001e10ac2d49602824316f400240f987f20fdc5cb40f181e23bf200ec01d03921e8c14d401d81f211c434c892f2e06085c0e4801d11f6021424c8f4f1e961e547a4401d8392085cb81892f08e203e400e91b50e6211cc005937f0d3a0a6c17e80d722ba0224071846f09ba11fc2d485751d75007607c892f26fe5c0c8da8217003a022406b40f988e21a640e4829b0c925c0c07c892f1e023c143ca8f0881f3072414d80850a8a23ea00ec01d1ea102ee05d80f920c6107c83640f9892611fc82f40f582b2123a072c005094903860028042817741ac830846920f1025e306864b026a094c8cd804f00d902568ad94d52aa206d2049c09304fe0084592862906d2016a049c7a304fd01f63d18a40804301f459f827f0c4a024c54682f7168e2cd42de8020812701f41818b3e80fb2cd402d827f0012024c2d48b6916b6106c311807d168e0fdc04a8b19068a2d5c3cf853b05420ac40fa821d1336210c06980f910122034382838f073a1ed44208b5106120b6c15d826307a60f5c1c2876503d2097c398409581261e7c13f805b0a7601f410e8097151a035409a8094812f002403e833a812701f45a38009089a2d6a03ec00916b60bf45468b3507ee0ac420d827f00b614ec2d490fd101245343fe88672aa2549c1a0809316320e3c5a88b57061e05c420883152c46271413b823f14c616f41ef847b24621ad403e407b8076151a03ac52502ed01762e1805d00761b7403a8043094a016c04b808300f657e4afe967901760ca4160812103b902ee02184a500b60b2c17382e502b2199a04bc1f10652082203dc05b0086129420a80831dee0eec04b8eb52dee238c0d240758dba017402d8043094a105401d81230dd20194041807500f63bdcb7b83bb012f05a4072407b80b6010c04184a5082a57e4b7f83bb0856521c11680972d9206441bd80452aee01ec03082e3036501d602d804300ba129420a8065010601d4a4683bb068e3bdc17b92a480eb1b74252803b01761cc417782f100ea4a941cd8d748177016c021808300ba129420a80bb254a0bdc0a940bb8f163bda030c525055900ee02e85410a86129429c803b006a018417b804308ce016c20a851f017621b4052c43b249202640bb80a5006102ee02d80430fc6223c09980830252026405d817681730ca400d40618a82150c25285390076010c233805b082a00d424184b102ee010c43687e302ea55b4032403b8a8214e40bb85430a8214e4070803b00c2071c2528043071e0ffca8587fd10d210cc1d883c080c31294021851f03e20b040ee814701720bdc07a403b8a8214e40bb85410a86010c01d80b9038d00ee07085410a86129402185390076051c092818900c208420a3c24b00c20b02092c5410a86129429c80e1008600ec18f839d068d00ee2a08543094a010c29c851f00760bdc07a81dd036606a40c0965f2af60cba07ac4a5008603d41608291066e181c1bb40f5894a0ffc02181570fc60494241814710d21ff40bf80f50305051e0a384332cbe0a5a0abc80110da05fc0a3c2ad065e060a01dc4a50086147c0c482230316181c1bb82f7007503862a08543094a010c29c805b082a051c1a382f702ae3dccafc80e1059249f4154803b1f4d055e115805b008611e40418ef7254a2d320a3c5410a8614e436e8157028e071c02180b902ed051e25283bb00b60ffc02181472bf201940b4c0831afa35ec16482cd058a0dd46ba41478a3e1cbc7c28b5d038e020c0a3848e82af15042a184a50a72054e2db84b4828f0564102413384221cdc0c44123838e123c2af8801111e06e40bb411d85ee19cc0d88758811f523411b808f2bfe0aaa08cc78b0995045e15b8ef8821f16a46e04109a0a2414c2438ef6820f0abc09941018226) (q (ReplayFast.packedGroup 6 0x2640028043090600d401684a50042549c43480250022071a00fc0e1005a015408a801f0b4608dc215805d007603dc1e3809f01923bea02ec01f00ba16dc218405d822a1c0400f842b05ee565c381809f01923bf202ac035005a016c0088115038e0244247805d0ec60e7c04293ac805b16ec00f4025837600c2010c093073e00c200fc0e1022a0064009c4a5006200d402a8021003e004c021827f069e023c9244021803e00d401983c106160154049874902ba0caa00fc4a50086119c0e3803500620154032873d073a0f12009c4a5002600d402184670036010c1948020802700d401883cb038e0fac02a873d24910046009801f0022042c2524011800a004401d80130c2a452c15e801f0086009404f80c901ea3bca008c013003e0094008809f008603242188efc8023004c012802d00220eec21586150b6e48fc03092df087a036c1ea824d0156178c3bc814f071a0b7c0ef40618026007c012802d00220eec21580610b6e010c033822d2dee036c91540678026007c012802d00220eec21580610dba18548a582bd060e0bac6ba806480c3007c021801300e24b7c03a8069251500b6009861522960af4008801f005a105407a902e805b007c0694025835601e200fc4ef00270094016828d0c52183c00f816722e610f406680c3048a004a016c02508ce0382012c02501ca0014016402fadd204e2016c06b004a00b408c878d0b7a16a46d080ed2372039a016c629004a10449d180fd02da00440be8679023a0c1c3389637059201acaaf802d00b6019c24d97350b7a487c042811718fd00b6002802f005a016c00880250cf20d9c03585bd1606021477b402f805a00bc035802501fa0d2c33c817d02da10449d18629023a1e3463c80bf1ae900be0168545023100b6072802580b600bc012802d011a04540358629002202cc030842b06c602a48f0823107aa083c02580eb0322047c3f087f703b20e3c056406187763bdc01fc87b020100b6008802f022a009402d8415005a0eec03280831dee027c0e2803f265a0b2436e8284805b016c0088415005e0454012802d00c23bdc041806480c304aca43962c805b10ac0178115004a016c03880650106045404b802d00f6018477e40978f1a05a2016d243005a3bca038c12b007e4ccc116402f800a0094021860f00d601c400680d90096011cab4802f07aa025c05787a30b7a132c8dc878d01d902be02180ada91a183c20585bd0f46167426580a58e5a03b204bc10f008501c6021806b0c1e009400880a90776019c077802f24461edc11980ad245610f2033c043012e0b3c164849a804b01c4033917327460f4c39f8005005e0514057806b004a45cc9d183d3028a02bc2c8872d007646e405e40259d6a3be40128efd0e5a00ec8dc80ec804b147c19c8025099501c6033917327460f4c39f8005005e051405786290c1e257c07580710322054415e806b00b600440468eb51de63be4183810505de0bac3278f0303aa1fd43fc89150fc6049c28f84db09961e240b28c750d8a3132046c5bd0109019e033841304260cd43099497000a0234b19804300f65bdc17b810c80cf0044002804300b60c1c216807b00ea019c12580c701620b02033c011082a0294434886d11161f8c099808300cd01d68a8822d0bb2085435a96f680cf03ac03a8126801f003c033402f8c1e18a401740afa38a15bc057406b81f201ac35a962d22e503e631492d9046201a41e9963281eb026403282490061034e0218467012502fe9b694e1045d025e9f18ac8812303d40e34037806e4182033d10f223611ac7a440379dfa11ac835400f801e107c2438f36801f442424a8f40800b00142d9803701220c146a58091006e003c616800500ce024401b80bf01a6042c8e9813b026e0bf430795450b7a1e8c6d0864b0c321eac0a88097131e0eac1a5878d0326317c17c8d7481a7106c05f8091006e0c0c33e80d3229a219c219892507ee3262069c2fd012200dc18180d323ae3232069c091006e02fc33e82fd01f2034c66640f9817e024401b867d07ee2dfc43587f701f205740ed82fd000a034c0988c4281f3024401b8d6280cf051c05f8037012203e45c383a300cd03e60a980050b7a051c048803705fa0c0c07c80bf025204bc66141298252320a0a9c0050b7a0c0c0a380f9012200dc05f800f16ee30a40948bd8828f003c05f803701220c141818c15195a350c5d984550ff6453417e86be80cf0bf40a3800f012200dc05f830300cd051e0078091006e02fc1818cc3185204be63d82a319d9019e365812f00cd04fe77c84931dfd04b676e847f1db104967f58fed06263b5a091c125024612542498f2a824b43bc794804921f5025e77b809720a5048e792831321e1025e24a904e810f12548314073a04e125480f4051856e418201bc0bf006e01cc1d18051000a021c0fa86232e9220445c587a3012e16cc63f959f18f1021e05f803700e60e8c0434073817e00dc1fd857100a2003c5bd80bf006e0fec2b8800f000a16cc61485bd0f46151430780970d26192c30c80050c0215242a280bf001e0c0c5ee8bef184a01cc26382b70dea125c6028e7728da4d9a028c0bf006e0fe4028857105fa003c0928c2912f604ba043c00f17b9014601b80bf0746003c028965502460bf416882030afa04940434123801e00142d98c2880a3) (ReplayFast.packedGroup 6 0x16a007c033005a021c04c802100e200d400783ab00c603ec9328025011202f4036801c804b00cc0168087013200840388005006a003c1d7823724ca018c07d83ab01ae01b401280bc804300b4932806301f6021c007837f004200140198035075e08dc1bd83ab0f0a02641af93710096023423b82410cee196432d870f05ae024c6ba8243010a11f402080bd0d461b3446d88d923764554344826d1e41003e0198035005a021c04c800524ca4dc403d804b0b9e023423b8237012e197432c865b23ca006c00483c907021b4c049800f0862090a03dc033006a00b4043809924ca01c4036805b2e3e0074092406d8036023c01d807b0a0e03140364063806a006c031400f801e3bf2031c033005a1cc403684fb00c502669b881e103f210440db409787560d62048c5f30e7605343c7408b817a02d41898ff6804300848968f55090e4492043c061005a00cc01a8dc1038201ce03d8472805b00148ed97a303d500960428ac3157a00940168a90809302a4039804906264072009c0131dd502060788313010d01fe2438491204d01f677e806b9dfe11fc77d406780d602cc03384871ead01ae897912109223d3a033c47f016501967948f2708fe3caa031c0c500bf017402940598b063cf2015c03b00a5003e7f581d120a5001e02c80070056003c01991b500765c6c025825300a61e1c02cc02b000e01647a08f4908fe3d4202cc0590626121c8914059a256124488d402b800e00ac3968058802f0004021806926d2013c2bb84f909da052c057865d002e0524031855880b341bc248908280af1a3c019805508e100ae00280071e820184015404d808601a42398471001a197432d8a59099e02ba015c3c7046d005e027814911e65cb2003ce23000e02fc00b8069008600ac6c6805500c200cc00a402b8092420a00bc0bf000e013403e40078122015c053805f234a030404e90e10472016400b808101c626fc9b880072ef2019c7ff8f97090a4e84475926f27a61a7c8158fdb0132423c1b681430146025a00bd1a521c2388c03297a3249a40ac847836d00fe207440f91bb0fde005c2be806b0b1a019c94284fd26e23ffc7cb90bb25d600ac33b8659049e46ac1908856802f493484791a521c25e8c815807f10421f3c7118017225601d447585771fb63ffc08d808a813b0274060c057222a02fe03096268123419423a8091001646ac32c806708e1029e74f8e7d0d1e0a0204ec68f2c4e46dc005806708ed015e02b805f9e6e018404e40578626419402b805f08ea388c00b80750aee3ff40e597a32051017e02b83131c46165c02f801720f5017e9b4845c80af0c4c711805f002e019404e857d00ce16542cb9371211e40a48199761234a015c33f829521ba0db403f881d103e46ec3f7824f250a06741908ffd0282033a04ec03300eb46bc04e848480cb018c0328075235e027632c809c80bf016c03280a6802f010c03484ed00be02bc2c691af090a005cb7840bd825a3b6a05cc00524d500860108f430626447a05bc0f301fe1254243910a816b124423f8eda8167449c1898f4480bf017c034856b015d02c68f280af8be600061ed8000815b1e0436d81068157118402d40a99dde3bac2498ef0814310c424b8b02813343847ed82d92269025e375881d04e50046090801080db01b40084095a3360042048c1990021023e09a8010811b02a400840838996004203dc4ef002101e651d801080eb537c0084071a2e60042035c627002101a631e801080cf167c00840658b6a0042031c5ab002101862d4801080bf182c008405d8c52004202ac53b0021014e3258010808f192400840438c86004201fc60f002100ee3068010806b170400840338b660042010c47f09223d32000c021006600ec00080110b8216cc05085a9007214ec09e8545125e11b447d8de11bb611a46ee4001802200ec01980210b8216cc050803900020fb408a853b00b6250c1c18dd3006a085a01dc0110076170401c853b00b602146be403b802200cc01085c10b6602842a288fb1ba500e62de8010806b29c46cf40338022008400083e906b6151400885c10b66203c00896ad0b7a16a429d813d26d200d2010c0110bbe0864010955f0b7a037409e8545006500d68d780ec80670044a2a809f1c2a35f40248e20806300c40084021802216cc00885bd0022177c21e80050072215c2d491af0022177c10c80dd087a011c00280392456215cb568009004203b2018c53b00b500861f183e90eee1e341c3801f0041008e008805f0f3e1912010ce611b0611ac72f401f807e044a00dc7a3002100663b296a0802300440704013883e3bb2008c019006a014c021801f079e0fec2198867229a004410e80c08023123c00f8043022a004c00d80330022008406f4013891e007c1fd804300a60f3c2198869122a1ff44338851022a004c19f801b006600440e381f302221d8c9cb955129aa456c2d1802302be02d43408745046e1b8401d875b0129007e0298031003e006c021805508ce071cac78809229a219c3e5834116b9015600f80b90125010e1e5801f078100ee3fe876303e605540118371116a1b8403186f711ce1c8a016c54909fd009656082b71585007e004801e8043071c288848e803f007c016802105fa010c25280110586071c04c80b704fe01942478091049218240b74021803e))) (q (ReplayFast.packedGroup 5 0x18400d9627064e004c0e78777016e032c11b401b801a00e400d81eb2f46012401f80350125006e00d806f006d006e01a803900360014b14401b8012003404a801b011d0026006803900c200d402d8029004a00f40118043001211b401fc123039e04fc77e402380520184236803f00d2008c012803d005200d402d803900c200cc00a8e0d039e35ea01fc01b00be009401e803900c200a401a805b001a00cc9e989170712058c0028237032a0dbc614849900a1008e01c80010045009601c97a30051002601c80610052245c3bb8389121e12cc01a805b001200cc01f8043101e00141a1802514d100f6030803d0072589c014403d8052003401c8061006600f40248069008600046f58014807b00a4030846c806f003401c80ba8053003401c8029005a0292017c039006a027a016c035007200b2014c035007200a4016c005013d00a601c8005014200a2015cdc10382020c07440298072003401b402586ce1264017401f804a3bb200ec07f204a0c4c811400d805200e403080350066007400b800d003e015402d892f030d007e000804300d2031423b84730cba13b401e400d803a00040218069008e00a401c8061006600342158231003e01342768090803f00e402b400d803a01a4002803900c200d4019800d005a5c6a006c035007200740028069006603741a693710012018400f802b001a002c6e08d7880570074023803900c200cc23b915707a21e3a00fd15100f2118c183401d806a018400e801f00ba0014015802d9b8208bc118842d2bc100ae019803900e6007200fc01d00ba00ac01c801e805700e40198787005646d200fc05d0856003c118401d804200e40199371001200d400d808f003a1e043bb84372e3646d493681030212012c01d801f00a6141c2f18d950edd00760318035004200e40168045009e0074049402d800a006c03180350012018411b8021007200cc23b915727ee196432d878f0e620f44387842905da3b5404f802d00f9018e0308035018a00e4019971b001d00a601c803326e2018401a9267005207f40e083d907ce0d4c6f58dd11c0a1cd4706404181ae00c2014c1fd007200cc030803500520314b8d847300aa003a014c03524ce17a41f085e107ce00e4019977f070e1ddc3b986c3008206f4029802900610106005827508ee4fdc239865b0e1e0154398402180c200cc01c80748027004c80e80d51ddd004e0098487092a406a00ec01d004229a40e581d1090e404a016c02d010a024a016c0930112090a012cef108fe3bba010c01d00ca29a40e68ef108fe3bb2007c061001d007605e808b1ff2121c7fd400f806a00b4010800f00da) (q (ReplayFast.packedGroup 4 0xc00080090f1a02e4006400380121e3401c80b9000600840358487062641b2001c035012600cc01c80090f16000405c8061006a003c02793f708ee001400386590026004400080090f1a00e4001800a802702640154003800200243c5878d0072019c3bc800300c208dc3c285830f2a4472007c00100121e3401c8125000200243bc878d007201840198005046e003c03a80030016072c02c400d81e2020409f400b803a007a000c03900c200d4019806900860004006846d00aa46bc0058015040207ec0ff80ab101e009a006c00500121e3401c8035001a00bc0769267002d00360028039006a027c00680090ef2000c002878d0072018401a823701a200c40d38491082d003600280090f1a00e40308035006600bc076800d008601a46e081c108ee11cc0fe865d09da02c2006c00500c208dc019803900121e3401780ed01ba01c49b8803507560dec6ba83c700823fa2004c00900aa00d404980090076006c3c38061002600d4006805f03810036009801900ee003400d87770f0200248e58721259a24a404d825e8033003400d878700261ddc3c080090066008c00c91e500761b5c3b7863b0791008e006801b0eee1e04004803307ba008c8f2801b0eee002401d800d0dae1dbc31d80ac804736543908928802700b40028039001a) (ReplayFast.packedGroup 0 0x72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38144 : (runProg 6 (evenMask 217) (s38144,get4 s38144 0) p38144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h39 h62 h63 h80 h84 h88 h103 h108 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s38144 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,(R (R Z7293 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4420 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5240,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6289,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z157,Z3642,(R (R Z7467 u16 16) u80 80),Z157⟩,⟨(R Z986 u84 84),Z4737,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,(R Z5403 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2527 49),Z6560,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z332,Z3849,Z7722,Z332⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4871,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1971,Z5603,Z1971,Z1971⟩,⟨(R u120 Z2776 120),(R (R Z6788 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z504,Z4156,Z504,Z504⟩,⟨Z1406,(R Z5078 u84 84),Z1406,Z1406⟩,⟨Z2206,Z5980,Z2206,Z2206⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z6943 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,Z7357,(R u65 Z30 65)⟩,⟨(R Z746 u16 16),(R (R Z4511 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),Z5279,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6328 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3708,Z7496,(R Z193 u84 84)⟩,⟨(R u29 Z1044 29),Z4763,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,Z5444,Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z6660,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3881,Z7775,(R Z375 u16 16)⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨(R u39 Z2031 39),Z5666,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 (R u88 Z2879 88) 120),Z6815,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z541,Z4214,Z541,Z541⟩,⟨Z1427,(R (R Z5114 u63 63) u127 127),Z1427,Z1427⟩,⟨(R u108 Z2270 108),Z6052,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u62 Z3280 62),Z7060,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3540,(R (R Z7412 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4564,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u88 Z1643 88),(R Z5331 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2469,Z6381,Z2469,Z2469⟩⟩,⟨⟨Z270,Z3758,Z7557,Z270⟩,⟨(R Z1121 u24 24),(R Z4790 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1864 108),(R (R Z5480 u63 63) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2615 113),Z6726,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z406,Z4024,Z406,Z406⟩,⟨Z1335,Z4966,Z1335,Z1335⟩,⟨(R u120 Z2073 120),(R (R Z5724 u63 63) u127 127),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2946,Z6851,Z2946,Z2946⟩⟩,⟨⟨Z561,(R Z4274 u84 84),Z561,Z561⟩,⟨(R u29 Z1470 29),Z5160,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6140,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3335,Z7090,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3594,(R (R Z7445 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z934,Z4655,Z934,Z934⟩,⟨Z1733,(R Z5358 u84 84),Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z6500,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z295,Z3799,Z7618,Z295⟩,⟨(R Z1172 u24 24),Z4827,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1945,(R (R Z5541 u63 63) u127 127),Z1945,Z1945⟩,⟨(R u49 Z2688 49),Z6761,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,⟨Z1364,(R (R Z5028 u63 63) u127 127),Z1364,Z1364⟩,⟨Z2156,Z5838,Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z6891,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u108 Z595 108),Z4327,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1491 93),Z5209,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6212,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3394,(R (R Z7173 u16 16) u80 80),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R (R Z7301 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z694 u16 16),Z4434,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z5249,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6297 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z161,Z3671,(R (R Z7478 u16 16) u80 80),Z161⟩,⟨Z993,Z4742,Z993,Z993⟩,⟨(R Z1814 u103 103),Z5422,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),Z6580,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z347,Z3855,Z7736,Z347⟩,⟨Z1254,(R (R Z4897 u63 63) u127 127),Z1254,Z1254⟩,⟨Z1975,Z5620,Z1975,Z1975⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z6792 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z508,Z4169,Z508,Z508⟩,⟨Z1410,(R Z5083 u84 84),Z1410,Z1410⟩,⟨(R Z2212 u44 44),Z6000,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3096 124),Z6954,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨Z35,Z3510,Z7372,Z35⟩,⟨Z767,Z4520,Z767,Z767⟩,⟨(R u93 Z1590 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),(R (R Z6337 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3715,Z7513,(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z4771,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1846 108),Z5455,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2586 49),Z6676,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3983,Z7793,(R (R Z379 u16 16) u24 24)⟩,⟨Z1315,(R Z4939 u84 84),Z1315,Z1315⟩,⟨(R u39 Z2037 39),(R (R Z5679 u63 63) u127 127),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2883 120),Z6831,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z545,Z4230,Z545,Z545⟩,⟨Z1442,Z5128,Z1442,Z1442⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6072,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u120 Z3310 120),(R (R Z7073 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R (R Z7419 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z894,Z4594,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5341 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2478 108),Z6408,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z281,Z3762,Z7580,Z281⟩,⟨(R u88 Z1133 88),(R (R (R Z4798 u63 63) u84 84) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 Z1880 45),(R (R Z5498 u63 63) u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2628,Z6735,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4047 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,Z4979,Z1345,Z1345⟩,⟨(R u45 Z2084 45),Z5738,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2965 62),Z6858,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z565,(R Z4280 u84 84),Z565,Z565⟩,⟨(R u29 Z1475 29),Z5178,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2298 45),Z6160,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R (R Z7452 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z943,(R (R Z4672 u63 63) u127 127),Z943,Z943⟩,⟨Z1749,(R Z5368 u84 84),Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6516,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z299,Z3814,Z7623,Z299⟩,⟨(R u88 Z1179 88),Z4833,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1949,Z5554,Z1949,Z1949⟩,⟨Z2734,Z6766,Z2734,Z2734⟩⟩,⟨⟨Z488,Z4098,Z488,Z488⟩,⟨Z1374,(R (R Z5046 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2161,Z5886,Z2161,Z2161⟩,⟨(R u124 Z3035 124),Z6900,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z605,Z4342,Z605,Z605⟩,⟨(R u93 Z1495 93),Z5215,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),Z6232,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3417,(R (R Z7193 u16 16) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,Z7321,(R u65 Z22 65)⟩,⟨Z715,Z4452,Z715,Z715⟩,⟨(R u93 Z1532 93),Z5259,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z172,Z3677,(R (R Z7482 u16 16) u80 80),Z172⟩,⟨Z1003,(R Z4752 u84 84),Z1003,Z1003⟩,⟨Z1819,(R (R Z5430 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u113 Z2552 113),Z6596,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3868,Z7746,(R Z351 u103 103)⟩,⟨(R u29 Z1267 29),Z4907,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1983 39),(R (R Z5637 u63 63) u127 127),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2867 120),Z6800,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z512,Z4194,Z512,Z512⟩,⟨Z1414,Z5093,Z1414,Z1414⟩,⟨(R u108 Z2220 108),Z6020,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7010,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R (R Z7402 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z773 u80 80),Z4530,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1613,(R Z5315 u84 84),Z1613,Z1613⟩,⟨(R Z2456 u44 44),(R (R Z6344 u16 16) u80 80),(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z244,Z3721,Z7519,Z244⟩,⟨Z1095,Z4775,Z1095,Z1095⟩,⟨(R u108 Z1853 108),(R (R Z5463 u63 63) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2591 49),Z6704,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3998,Z7811,(R u88 Z385 88)⟩,⟨Z1322,(R Z4943 u84 84),Z1322,Z1322⟩,⟨Z2045,(R (R Z5697 u63 63) u127 127),Z2045,Z2045⟩,⟨(R u120 Z2887 120),Z6839,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z551,(R (R Z4252 u63 63) u127 127),Z551,Z551⟩,⟨(R u124 Z1449 124),Z5141,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2279 108),Z6092,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3320,(R (R Z7078 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R (R Z7435 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z908,Z4600,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5346 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2499 49),Z6428,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z286,Z3767,Z7586,Z286⟩,⟨Z1138,Z4803,Z1138,Z1138⟩,⟨Z1924,(R (R Z5520 u63 63) u127 127),Z1924,Z1924⟩,⟨(R Z2652 u60 60),Z6743,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z459,Z4055,Z459,Z459⟩,⟨Z1353,(R (R Z4990 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u109 Z2115 109),(R (R Z5760 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),Z6869,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z579,(R (R (R Z4310 u63 63) u84 84) u127 127),Z579,Z579⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5194 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2303 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3359,Z7125,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R (R Z7457 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z960,(R (R Z4692 u63 63) u127 127),Z960,Z960⟩,⟨Z1759,(R Z5377 u84 84),Z1759,Z1759⟩,⟨(R u113 Z2518 113),Z6528,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z308,Z3823,Z7691,Z308⟩,⟨Z1193,Z4842,Z1193,Z1193⟩,⟨Z1956,(R (R Z5571 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u62 Z2751 62),Z6773,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z495,(R (R Z4120 u63 63) u127 127),Z495,Z495⟩,⟨Z1382,Z5059,Z1382,Z1382⟩,⟨(R u108 Z2173 108),Z5946,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z6933 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4351,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),Z5223,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z6256,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3430,(R (R Z7199 u16 16) u80 80),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,Z7352,(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z4479,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5267 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,(R (R Z6314 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z189,Z3684,(R (R Z7487 u16 16) u80 80),Z189⟩,⟨(R Z1010 u24 24),Z4757,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1825,Z5437,Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z6620,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z357,Z3876,Z7770,Z357⟩,⟨(R u93 Z1287 93),(R (R Z4920 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1993 39),Z5654,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2874 120),Z6807,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z525,Z4206,Z525,Z525⟩,⟨Z1419,Z5104,Z1419,Z1419⟩,⟨(R u108 Z2225 108),Z6036,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7033,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3534,(R (R Z7407 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4551 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1630 u16 16) u24 24),(R Z5321 u84 84),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6349,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨Z262,Z3738,Z7534,Z262⟩,⟨(R Z1116 u24 24),(R Z4786 u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1859 108),(R (R Z5472 u63 63) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2605 113),Z6721,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z392,Z4015,Z392,Z392⟩,⟨Z1329,Z4954,Z1329,Z1329⟩,⟨(R u120 Z2068 120),(R (R Z5716 u63 63) u127 127),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2921 113),Z6846,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z557,(R Z4258 u84 84),Z557,Z557⟩,⟨(R u124 Z1458 124),Z5152,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2283 108),Z6120,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3326,Z7082,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R (R Z7440 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z930 u84 84),(R (R Z4618 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,(R Z5353 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6440,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z290,Z3793,Z7600,Z290⟩,⟨Z1167,(R (R Z4812 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1936,Z5533,Z1936,Z1936⟩,⟨(R u124 Z2662 124),Z6755,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z471,Z4078,Z471,Z471⟩,⟨Z1357,Z5007,Z1357,Z1357⟩,⟨Z2133,(R (R Z5801 u63 63) u127 127),Z2133,Z2133⟩,⟨Z3015,Z6874,Z3015,Z3015⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4318,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),(R Z5202 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),Z6192,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3376,Z7151,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,(R (R Z7462 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z981,(R (R Z4708 u63 63) u127 127),Z981,Z981⟩,⟨Z1763,(R (R (R Z5389 u63 63) u84 84) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2523 49),Z6540,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3843,Z7702,(R u39 Z320 39)⟩,⟨(R u88 Z1235 88),Z4852,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1963,Z5587,Z1963,Z1963⟩,⟨(R u120 Z2763 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z499,Z4142,Z499,Z499⟩,⟨Z1391,Z5068,Z1391,Z1391⟩,⟨Z2182,Z5968,Z2182,Z2182⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R Z6938 u16 16) u80 80),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4368 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1503 29),Z5230,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z6276,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3436,Z7259,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3456,(R (R Z7296 u16 16) u80 80),(R u1 Z14 1)⟩,⟨Z671,Z4422,Z671,Z671⟩,⟨(R u29 Z1508 29),Z5242,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),(R (R Z6293 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z158,Z3653,(R (R Z7474 u16 16) u80 80),Z158⟩,⟨Z988,Z4738,Z988,Z988⟩,⟨Z1811,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1811,Z1811⟩,⟨(R u49 Z2528 49),Z6564,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z334,Z3850,Z7728,Z334⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R Z4875 u63 63) u127 127),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1972,(R (R Z5607 u63 63) u127 127),Z1972,Z1972⟩,⟨(R Z2785 u126 126),(R (R Z6789 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z505,Z4162,Z505,Z505⟩,⟨Z1407,(R Z5079 u84 84),Z1407,Z1407⟩,⟨Z2209,Z5988,Z2209,Z2209⟩,⟨(R u124 Z3093 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,Z7362,(R u65 Z31 65)⟩,⟨(R Z747 u16 16),Z4514,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),Z5280,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3710,Z7498,(R u1 Z195 1)⟩,⟨Z1065,(R (R Z4767 u63 63) u127 127),Z1065,Z1065⟩,⟨Z1837,Z5447,Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z6664,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3974,Z7782,(R Z376 u24 24)⟩,⟨Z1309,Z4932,Z1309,Z1309⟩,⟨(R u39 Z2032 39),(R (R Z5671 u63 63) u127 127),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2880 120),Z6817,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z542,Z4219,Z542,Z542⟩,⟨Z1430,Z5118,Z1430,Z1430⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6060,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7068 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3542,(R (R Z7414 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4566,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u88 Z1650 88),(R Z5334 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u108 Z2472 108),Z6384,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z275,Z3759,Z7560,Z275⟩,⟨(R u88 Z1122 88),(R Z4792 u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1867,Z5488,Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z6727,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4027,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,Z4967,Z1336,Z1336⟩,⟨(R u120 Z2075 120),Z5732,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 Z2952 62),Z6854,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z562,(R Z4275 u84 84),Z562,Z562⟩,⟨(R u29 Z1471 29),(R (R Z5164 u63 63) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6148,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3337,Z7093,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,(R (R Z7447 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z936,Z4656,Z936,Z936⟩,⟨Z1735,(R (R (R Z5362 u63 63) u84 84) u127 127),Z1735,Z1735⟩,⟨(R u113 Z2511 113),Z6504,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z296,Z3800,Z7620,Z296⟩,⟨(R Z1173 u24 24),Z4828,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1946,Z5546,Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6763,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,⟨Z1368,Z5037,Z1368,Z1368⟩,⟨(R Z2157 u44 44),(R (R Z5842 u63 63) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 Z3028 124),Z6892,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z599,Z4328,Z599,Z599⟩,⟨(R u93 Z1492 93),Z5210,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6216,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3395,Z7180,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R (R Z7302 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z695 u16 16),Z4435,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z5251,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z162,Z3672,(R (R Z7479 u16 16) u80 80),Z162⟩,⟨Z997,Z4744,Z997,Z997⟩,⟨Z1815,Z5424,Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z6584,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3857,Z7739,(R Z348 u103 103)⟩,⟨(R u29 Z1255 29),Z4904,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,(R (R Z5624 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u120 Z2817 120),Z6793,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z509,(R (R Z4186 u63 63) u127 127),Z509,Z509⟩,⟨Z1411,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1411,Z1411⟩,⟨Z2215,Z6008,Z2215,Z2215⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6960,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3512,Z7383,(R u1 Z36 1)⟩,⟨Z768,Z4526,Z768,Z768⟩,⟨(R u93 Z1591 93),Z5298,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,Z7516,(R u65 Z226 65)⟩,⟨(R u93 Z1082 93),Z4772,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1848,Z5457,Z1848,Z1848⟩,⟨(R u49 Z2588 49),Z6680,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z380,(R Z3988 u84 84),Z7803,Z380⟩,⟨Z1316,(R Z4940 u84 84),Z1316,Z1316⟩,⟨(R u39 Z2039 39),Z5688,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z6833,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z546,Z4235,Z546,Z546⟩,⟨(R u124 Z1443 124),Z5133,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u108 Z2275 108),Z6080,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3317,(R (R Z7074 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,(R (R Z7421 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z901,Z4595,Z901,Z901⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5342 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2485 u80 80),Z6412,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z282,Z3763,Z7582,Z282⟩,⟨(R u88 Z1134 88),Z4799,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1905 109),(R (R Z5502 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6737,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4048 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z4980,Z1347,Z1347⟩,⟨(R u45 Z2089 45),(R (R Z5742 u63 63) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2966,Z6860,Z2966,Z2966⟩⟩,⟨⟨Z567,(R Z4288 u84 84),Z567,Z567⟩,⟨(R u29 Z1477 29),(R (R Z5182 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2299 45),Z6164,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,Z7102,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R (R Z7453 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z953,Z4676,Z953,Z953⟩,⟨Z1750,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1750,Z1750⟩,⟨(R u113 Z2515 113),Z6520,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3816,Z7629,Z300⟩,⟨(R u88 Z1180 88),(R (R Z4837 u63 63) u127 127),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1950,(R (R Z5558 u63 63) u127 127),Z1950,Z1950⟩,⟨(R u62 Z2742 62),Z6769,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z489,Z4104,Z489,Z489⟩,⟨Z1376,(R (R Z5050 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u108 Z2164 108),Z5890,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3051 u127 127),(R (R Z6902 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4343,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1496 93),Z5216,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3420,(R (R Z7194 u16 16) u80 80),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z7344,(R u65 Z23 65)⟩,⟨(R Z718 u80 80),(R (R Z4466 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),Z5261,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z174,Z3679,(R (R Z7484 u16 16) u80 80),Z174⟩,⟨Z1004,Z4754,Z1004,Z1004⟩,⟨Z1821,Z5432,Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z6608,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3873,Z7747,(R Z352 u103 103)⟩,⟨Z1278,Z4908,Z1278,Z1278⟩,⟨(R u39 Z1984 39),Z5638,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6801,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z518,Z4195,Z518,Z518⟩,⟨Z1415,Z5095,Z1415,Z1415⟩,⟨(R u108 Z2222 108),Z6024,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7011,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3530,(R (R Z7403 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z774 u80 80),Z4532,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5317 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6345 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z247,Z3733,Z7521,Z247⟩,⟨Z1102,Z4777,Z1102,Z1102⟩,⟨Z1854,Z5466,Z1854,Z1854⟩,⟨(R u113 Z2602 113),Z6713,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z386,Z3999,Z7814,Z386⟩,⟨Z1323,(R Z4947 u84 84),Z1323,Z1323⟩,⟨Z2048,(R (R Z5701 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u49 Z2895 49),Z6840,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,(R Z4253 u84 84),Z554,Z554⟩,⟨Z1451,Z5142,Z1451,Z1451⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6096,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3321,(R (R Z7079 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3574,(R (R Z7436 u16 16) u80 80),Z88⟩,⟨Z926,Z4602,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5347 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2500 49),Z6429,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z287,Z3769,Z7587,Z287⟩,⟨Z1140,Z4804,Z1140,Z1140⟩,⟨Z1928,Z5523,Z1928,Z1928⟩,⟨(R (R Z2653 u56 56) u60 60),Z6745,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z460,(R Z4058 u84 84),Z460,Z460⟩,⟨Z1354,Z4991,Z1354,Z1354⟩,⟨(R u109 Z2116 109),(R (R Z5773 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),Z6871,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4311 u63 63) u84 84) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1484 93),(R Z5196 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3361,Z7139,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R (R Z7458 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z962,(R (R Z4705 u63 63) u127 127),Z962,Z962⟩,⟨Z1760,(R (R (R Z5381 u63 63) u84 84) u127 127),Z1760,Z1760⟩,⟨(R u113 Z2519 113),Z6532,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3830,Z7692,(R u39 Z309 39)⟩,⟨Z1200,Z4844,Z1200,Z1200⟩,⟨Z1957,Z5572,Z1957,Z1957⟩,⟨(R u62 Z2752 62),(R (R Z6779 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z496,Z4122,Z496,Z496⟩,⟨Z1383,Z5062,Z1383,Z1383⟩,⟨(R u108 Z2175 108),Z5956,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R (R Z6935 u16 16) u80 80),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4352,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5225,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z6260,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3432,(R (R Z7200 u16 16) u80 80),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,Z7353,(R u65 Z27 65)⟩,⟨Z722,Z4493,Z722,Z722⟩,⟨(R u29 Z1556 29),Z5271,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3691,(R (R Z7488 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R Z1011 u24 24),Z4758,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1828,Z5438,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6624,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z360,Z3877,Z7771,Z360⟩,⟨(R u93 Z1292 93),(R Z4921 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1996 39),Z5658,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 (R u88 Z2875 88) 120),Z6810,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z531,Z4210,Z531,Z531⟩,⟨Z1421,Z5106,Z1421,Z1421⟩,⟨Z2231,Z6040,Z2231,Z2231⟩,⟨(R u62 (R Z3182 u61 61) 62),(R (R Z7038 u16 16) u80 80),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R (R Z7408 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4552 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5322 u84 84),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R (R Z2461 u16 16) u44 44),Z6357,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨Z263,Z3739,Z7552,Z263⟩,⟨(R Z1117 u24 24),(R Z4787 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1860,Z5474,Z1860,Z1860⟩,⟨(R u113 Z2612 113),Z6722,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u88 Z395 88),Z4016,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1330,Z4959,Z1330,Z1330⟩,⟨(R u120 Z2070 120),Z5718,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2927 113),Z6847,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z558,(R Z4262 u84 84),Z558,Z558⟩,⟨(R Z1460 u84 84),(R (R Z5156 u63 63) u127 127),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6128,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3327,Z7084,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R (R Z7442 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z931 u84 84),(R (R Z4619 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1723,(R Z5354 u84 84),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6444,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z291,Z3794,Z7606,Z291⟩,⟨(R Z1169 u24 24),Z4816,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1937,Z5535,Z1937,Z1937⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6756,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,⟨Z1358,(R (R Z5011 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2136,Z5802,Z2136,Z2136⟩,⟨Z3019,Z6880,Z3019,Z3019⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4319,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1488 93),(R Z5203 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6196,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3378,Z7158,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R (R Z7463 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z983 u84 84),Z4733,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,(R Z5397 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2524 49),Z6548,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z328,Z3845,Z7706,Z328⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z4858 u63 63) u127 127),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1967,Z5593,Z1967,Z1967⟩,⟨(R u120 Z2764 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z501,Z4146,Z501,Z501⟩,⟨Z1394,(R (R Z5072 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2187,(R (R Z5970 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3089 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4403,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5234 u63 63) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6280,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3451,Z7266,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3458,(R (R Z7298 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z692 u16 16),Z4427,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5246 u63 63) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6294 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z159,Z3654,(R (R Z7475 u16 16) u80 80),Z159⟩,⟨Z991,Z4739,Z991,Z991⟩,⟨(R Z1812 u103 103),(R (R (R Z5411 u63 63) u84 84) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),Z6568,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z340,Z3852,Z7733,Z340⟩,⟨(R u120 (R u88 Z1247 88) 120),(R (R Z4888 u63 63) u127 127),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1973,(R (R Z5616 u63 63) u127 127),Z1973,Z1973⟩,⟨Z2787,(R (R Z6790 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z506,Z4164,Z506,Z506⟩,⟨Z1408,(R Z5081 u84 84),Z1408,Z1408⟩,⟨(R Z2210 u44 44),Z5992,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6945 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3508,Z7364,(R u65 Z32 65)⟩,⟨(R Z748 u16 16),Z4516,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5284 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6332 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3712,Z7500,(R u1 Z200 1)⟩,⟨(R u93 Z1070 93),(R Z4768 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1840 u44 44),Z5449,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2578 49),Z6668,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3975,Z7785,(R (R Z377 u16 16) u24 24)⟩,⟨Z1310,(R (R Z4936 u63 63) u127 127),Z1310,Z1310⟩,⟨(R u39 Z2034 39),Z5674,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 (R u88 Z2881 88) 120),Z6829,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z543,Z4220,Z543,Z543⟩,⟨(R Z1437 u60 60),Z5122,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2272 108),Z6064,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7069 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,(R (R Z7415 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4587 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5335 u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2473 108),Z6392,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z276,Z3760,Z7563,Z276⟩,⟨(R u88 Z1124 88),(R Z4793 u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1871,(R (R Z5493 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z4974,Z1341,Z1341⟩,⟨(R u120 Z2076 120),Z5733,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 Z2953 62),Z6855,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z563,(R Z4276 u84 84),Z563,Z563⟩,⟨(R u29 Z1473 29),Z5173,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2290 108),Z6152,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3339,Z7094,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,(R (R Z7448 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z941,(R (R Z4670 u63 63) u127 127),Z941,Z941⟩,⟨Z1736,(R Z5363 u84 84),Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z6512,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z297,Z3811,Z7621,Z297⟩,⟨(R u88 Z1175 88),Z4829,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1947,(R (R Z5550 u63 63) u127 127),Z1947,Z1947⟩,⟨(R u113 Z2720 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z483,Z4088,Z483,Z483⟩,⟨Z1369,(R (R Z5041 u63 63) u127 127),Z1369,Z1369⟩,⟨(R Z2158 u44 44),(R (R Z5846 u63 63) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3029 124),Z6893,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u108 Z600 108),Z4332,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1493 93),Z5211,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6220,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3397,(R (R Z7188 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R (R Z7305 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z696,Z4442,Z696,Z696⟩,⟨(R u93 Z1529 93),Z5253,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z164,Z3674,(R (R Z7480 u16 16) u80 80),Z164⟩,⟨Z998,(R (R Z4750 u63 63) u127 127),Z998,Z998⟩,⟨(R Z1817 u103 103),Z5425,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),Z6588,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3861,Z7742,(R Z349 u103 103)⟩,⟨(R u29 Z1261 29),(R Z4905 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1978 39),Z5632,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2820 120),Z6795,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z510,(R (R Z4187 u63 63) u127 127),Z510,Z510⟩,⟨Z1412,Z5088,Z1412,Z1412⟩,⟨(R u108 Z2217 108),Z6012,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6966,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R (R Z7398 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z771 u80 80),Z4527,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6341 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,Z7517,(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),Z4773,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1849 108),Z5458,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2589 49),Z6692,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3991,Z7806,(R u88 Z382 88)⟩,⟨Z1317,(R Z4941 u84 84),Z1317,Z1317⟩,⟨Z2041,(R (R Z5692 u63 63) u127 127),Z2041,Z2041⟩,⟨(R u120 (R u88 Z2885 88) 120),Z6834,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z548,(R (R Z4250 u63 63) u127 127),Z548,Z548⟩,⟨Z1445,(R (R Z5137 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6084,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3318,(R (R Z7076 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,(R (R Z7422 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z906,Z4596,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5343 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z6416,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z284,Z3764,Z7583,Z284⟩,⟨(R u88 Z1135 88),Z4801,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1906 109),Z5515,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6739,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4051,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1348,Z4985,Z1348,Z1348⟩,⟨Z2107,(R (R Z5746 u63 63) u127 127),Z2107,Z2107⟩,⟨(R Z2970 u60 60),Z6861,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z568,(R Z4292 u84 84),Z568,Z568⟩,⟨(R u29 Z1478 29),(R (R Z5186 u63 63) u127 127),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2301 45),Z6172,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3353,Z7122,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,(R (R Z7455 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z958,(R (R Z4690 u63 63) u127 127),Z958,Z958⟩,⟨Z1751,(R Z5373 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z6521,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z303,Z3817,Z7688,Z303⟩,⟨(R u88 Z1181 88),Z4838,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1951,Z5566,Z1951,Z1951⟩,⟨(R u62 Z2743 62),Z6770,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z491,(R (R Z4118 u63 63) u127 127),Z491,Z491⟩,⟨Z1380,(R Z5057 u84 84),Z1380,Z1380⟩,⟨(R u108 Z2166 108),Z5902,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z3079 124),Z6908,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u108 Z607 108),Z4346,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1497 93),Z5217,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,(R (R Z7196 u16 16) u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7345,(R u65 Z24 65)⟩,⟨(R Z719 u80 80),(R (R Z4467 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1553,Z5262,Z1553,Z1553⟩,⟨(R u109 Z2364 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z178,Z3680,(R (R Z7485 u16 16) u80 80),Z178⟩,⟨Z1005,Z4755,Z1005,Z1005⟩,⟨Z1822,Z5434,Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z6612,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,Z3874,Z7754,Z353⟩,⟨(R u93 Z1281 93),Z4909,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1987 39),(R (R Z5642 u63 63) u127 127),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2872 120),Z6803,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z519,Z4198,Z519,Z519⟩,⟨Z1416,Z5096,Z1416,Z1416⟩,⟨(R u108 Z2223 108),Z6028,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u62 Z3169 62),Z7015,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,(R (R Z7405 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z776,Z4535,Z776,Z776⟩,⟨(R Z1628 u24 24),(R Z5318 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6346 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨Z249,Z3735,Z7525,Z249⟩,⟨Z1113,(R (R Z4783 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u108 Z1855 108),Z5467,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2603 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u88 Z389 88),Z4007,Z7833,(R u88 Z389 88)⟩,⟨Z1327,(R (R (R Z4951 u63 63) u84 84) u127 127),Z1327,Z1327⟩,⟨(R Z2056 u56 56),Z5711,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u49 Z2901 49),Z6842,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z555,(R Z4254 u84 84),Z555,Z555⟩,⟨(R u124 Z1452 124),Z5143,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u108 Z2281 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3323,(R (R Z7080 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R (R Z7438 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z927,Z4603,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2502 49),Z6432,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z288,Z3773,Z7592,Z288⟩,⟨Z1146,Z4806,Z1146,Z1146⟩,⟨Z1930,Z5527,Z1930,Z1930⟩,⟨(R (R Z2654 u56 56) u60 60),Z6747,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z465,Z4062,Z465,Z465⟩,⟨Z1355,Z4997,Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R (R Z5778 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2997 u126 126),Z6872,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R (R Z4312 u63 63) u84 84) u127 127),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1485 93),(R Z5197 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2308 45),Z6180,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3372,Z7144,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R (R Z7459 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z979,(R (R Z4706 u63 63) u127 127),Z979,Z979⟩,⟨Z1761,(R Z5383 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2521 113),Z6536,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3835,Z7697,(R u39 Z310 39)⟩,⟨(R u88 Z1230 88),(R (R Z4848 u63 63) u127 127),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1961,(R (R Z5576 u63 63) u127 127),Z1961,Z1961⟩,⟨(R u62 Z2754 62),(R (R Z6780 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z497,(R Z4126 u84 84),Z497,Z497⟩,⟨Z1388,Z5064,Z1388,Z1388⟩,⟨(R u108 Z2176 108),Z5960,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3085 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4366 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),Z5226,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6264,Z2329,Z2329⟩,⟨Z3433,Z7240,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,Z7354,(R u65 Z28 65)⟩,⟨Z724,Z4495,Z724,Z724⟩,⟨(R u29 Z1564 29),(R (R Z5276 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6318 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3697,Z7490,(R Z191 u84 84)⟩,⟨(R Z1014 u24 24),Z4759,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1830,(R (R Z5442 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z6628,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z366,Z3878,Z7773,Z366⟩,⟨(R u93 Z1293 93),Z4922,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1999 39),(R (R Z5662 u63 63) u127 127),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6812,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z536,Z4211,Z536,Z536⟩,⟨Z1424,Z5109,Z1424,Z1424⟩,⟨Z2235,(R (R Z6042 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7053 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3538,(R (R Z7409 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4556,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R (R Z5326 u63 63) u84 84) u127 127),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u108 Z2466 108),Z6360,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z264,Z3741,Z7554,Z264⟩,⟨(R Z1118 u24 24),(R Z4788 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1862 108),Z5475,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2613 113),Z6723,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u88 Z398 88),Z4022,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1332,Z4961,Z1332,Z1332⟩,⟨Z2071,Z5719,Z2071,Z2071⟩,⟨(R u113 Z2933 113),Z6848,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z559,(R Z4266 u84 84),Z559,Z559⟩,⟨(R u29 Z1468 29),Z5158,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6132,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3328,Z7086,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,(R (R Z7443 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z932 u84 84),(R (R Z4620 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1729,(R Z5356 u84 84),Z1729,Z1729⟩,⟨(R u113 Z2508 113),Z6448,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z293,Z3795,Z7607,Z293⟩,⟨(R Z1170 u24 24),Z4821,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1940,Z5536,Z1940,Z1940⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6758,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z475,Z4082,Z475,Z475⟩,⟨Z1359,Z5014,Z1359,Z1359⟩,⟨Z2144,(R (R Z5806 u63 63) u127 127),Z2144,Z2144⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z6886 u16 16) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩,⟨⟨Z593,Z4322,Z593,Z593⟩,⟨(R u93 Z1489 93),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6200,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3392,Z7166,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R (R Z7464 u16 16) u80 80),Z141⟩,⟨(R Z984 u84 84),(R Z4735 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u39 Z1770 39),(R Z5398 u84 84),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2525 49),Z6552,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z329,Z3847,Z7709,Z329⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4861,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1968,(R (R Z5597 u63 63) u127 127),Z1968,Z1968⟩,⟨(R u120 Z2772 120),(R (R Z6785 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z502,Z4148,Z502,Z502⟩,⟨Z1395,(R Z5073 u84 84),Z1395,Z1395⟩,⟨Z2189,(R (R Z5972 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z6941 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4418 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z5236,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z6284,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,Z7267,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3460,(R (R Z7299 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z693 u16 16),Z4430,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5248,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2338 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z160,Z3656,(R (R Z7477 u16 16) u80 80),Z160⟩,⟨Z992,Z4740,Z992,Z992⟩,⟨(R Z1813 u103 103),Z5420,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z6572,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z343,Z3854,Z7735,Z343⟩,⟨(R u88 (R Z1248 u84 84) 88),(R (R Z4893 u63 63) u127 127),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z1974,Z5618,Z1974,Z1974⟩,⟨(R u39 Z2803 39),(R (R Z6791 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z507,Z4168,Z507,Z507⟩,⟨Z1409,(R Z5082 u84 84),Z1409,Z1409⟩,⟨(R Z2211 u44 44),Z5996,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6948,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3509,Z7371,(R u65 Z34 65)⟩,⟨Z750,Z4519,Z750,Z750⟩,⟨(R u93 Z1582 93),Z5293,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z218,Z3713,Z7512,Z218⟩,⟨(R u93 Z1076 93),Z4769,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,(R (R Z5453 u63 63) u127 127),Z1845,Z1845⟩,⟨(R u49 Z2579 49),Z6672,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3980,Z7786,(R (R Z378 u16 16) u24 24)⟩,⟨Z1311,(R Z4938 u84 84),Z1311,Z1311⟩,⟨(R u39 Z2035 39),Z5675,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 (R u88 Z2882 88) 120),Z6830,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z544,Z4227,Z544,Z544⟩,⟨Z1440,(R (R Z5126 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u108 Z2273 108),Z6068,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 Z3309 124),(R (R Z7071 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R (R Z7417 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z883,(R (R Z4588 u63 63) u127 127),Z883,Z883⟩,⟨Z1659,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1659,Z1659⟩,⟨Z2475,Z6400,Z2475,Z2475⟩⟩,⟨⟨Z277,Z3761,Z7578,Z277⟩,⟨(R u88 Z1132 88),(R Z4794 u84 84),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5494,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2626,Z6734,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4046 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R (R Z4978 u63 63) u127 127),Z1344,Z1344⟩,⟨(R Z2078 u103 103),(R (R Z5737 u63 63) u127 127),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2956,Z6857,Z2956,Z2956⟩⟩,⟨⟨Z564,(R Z4277 u84 84),Z564,Z564⟩,⟨(R u29 Z1474 29),(R (R Z5177 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2297 45),Z6156,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3341,Z7096,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R (R Z7451 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z942,(R (R Z4671 u63 63) u127 127),Z942,Z942⟩,⟨Z1737,(R Z5364 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2513 113),Z6513,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z298,Z3813,Z7622,Z298⟩,⟨(R u88 Z1177 88),Z4831,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1948,Z5553,Z1948,Z1948⟩,⟨Z2731,Z6765,Z2731,Z2731⟩⟩,⟨⟨Z486,Z4095,Z486,Z486⟩,⟨Z1370,Z5042,Z1370,Z1370⟩,⟨(R Z2159 u44 44),(R (R Z5856 u63 63) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z3034 124),Z6895,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u108 Z601 108),Z4334,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1494 93),Z5213,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z6224,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3399,(R (R Z7191 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R (R Z7306 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z714,Z4451,Z714,Z714⟩,⟨(R u93 Z1531 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z165,Z3675,(R (R Z7481 u16 16) u80 80),Z165⟩,⟨Z999,Z4751,Z999,Z999⟩,⟨Z1818,Z5426,Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6592,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3866,Z7743,(R Z350 u103 103)⟩,⟨(R u29 Z1266 29),Z4906,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1980 39),Z5633,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6797,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z511,(R (R Z4188 u63 63) u127 127),Z511,Z511⟩,⟨Z1413,Z5089,Z1413,Z1413⟩,⟨(R u108 Z2219 108),Z6016,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3100 124),Z7001,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,(R (R Z7400 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z772 u80 80),Z4528,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,(R (R Z5306 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2435,(R (R Z6342 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z233 65),Z3719,Z7518,(R u65 Z233 65)⟩,⟨Z1091,Z4774,Z1091,Z1091⟩,⟨Z1851,Z5459,Z1851,Z1851⟩,⟨(R u49 Z2590 49),Z6696,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z383,Z3992,Z7807,Z383⟩,⟨Z1321,(R Z4942 u84 84),Z1321,Z1321⟩,⟨Z2043,Z5693,Z2043,Z2043⟩,⟨(R u120 (R u88 Z2886 88) 120),Z6838,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z550,(R (R Z4251 u63 63) u127 127),Z550,Z550⟩,⟨(R u124 Z1446 124),Z5139,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6088,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3319,(R (R Z7077 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R (R Z7434 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z907,Z4599,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5345 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z6420,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z285,Z3765,Z7584,Z285⟩,⟨(R u88 Z1137 88),Z4802,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1920 u103 103),Z5516,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2651 u56 56),Z6742,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z455,Z4054,Z455,Z455⟩,⟨Z1350,Z4986,Z1350,Z1350⟩,⟨(R u109 Z2110 109),Z5756,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2976 124),Z6862,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z573,(R (R (R Z4309 u63 63) u84 84) u127 127),Z573,Z573⟩,⟨(R u29 Z1480 29),(R Z5193 u84 84),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2302 45),(R (R Z6173 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3357,Z7123,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R (R Z7456 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z959,(R (R Z4691 u63 63) u127 127),Z959,Z959⟩,⟨Z1756,(R Z5375 u84 84),Z1756,Z1756⟩,⟨(R u113 Z2517 113),Z6524,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z306,Z3818,Z7689,Z306⟩,⟨(R u88 Z1184 88),Z4839,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1954,Z5567,Z1954,Z1954⟩,⟨Z2744,Z6771,Z2744,Z2744⟩⟩,⟨⟨Z492,(R (R Z4119 u63 63) u127 127),Z492,Z492⟩,⟨Z1381,Z5058,Z1381,Z1381⟩,⟨Z2171,Z5942,Z2171,Z2171⟩,⟨(R u124 Z3080 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u108 Z611 108),Z4350,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1498 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z6252,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3427,(R (R Z7197 u16 16) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z7349,(R u65 Z25 65)⟩,⟨(R Z720 u80 80),(R (R Z4468 u63 63) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1554 29),Z5263,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2381 u126 126),(R (R Z6313 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R Z188 u84 84),Z3682,(R (R Z7486 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1009,Z4756,Z1009,Z1009⟩,⟨Z1824,Z5436,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z6616,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,Z3875,Z7758,Z354⟩,⟨(R u93 Z1286 93),Z4916,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1989 39),(R (R Z5646 u63 63) u127 127),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6805,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z522,Z4203,Z522,Z522⟩,⟨Z1418,(R (R Z5101 u63 63) u127 127),Z1418,Z1418⟩,⟨(R u108 Z2224 108),Z6032,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u62 Z3172 62),Z7022,(R u62 Z3172 62),(R u62 Z3172 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3533,(R (R Z7406 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4550 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1629 u16 16),(R Z5320 u84 84),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2459 u16 16),(R (R Z6348 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z261,Z3737,Z7526,Z261⟩,⟨Z1114,(R Z4784 u84 84),Z1114,Z1114⟩,⟨(R u108 Z1858 108),Z5468,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2604 113),Z6718,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4012,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1328,Z4953,Z1328,Z1328⟩,⟨Z2067,Z5712,Z2067,Z2067⟩,⟨(R Z2916 u61 61),Z6843,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z556,(R Z4256 u84 84),Z556,Z556⟩,⟨(R u124 Z1455 124),(R (R Z5147 u63 63) u127 127),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z6112 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3325,(R (R Z7081 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3581,(R (R Z7439 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z929,Z4604,Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5352 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z289,Z3774,Z7597,Z289⟩,⟨Z1148,Z4808,Z1148,Z1148⟩,⟨Z1934,(R (R Z5531 u63 63) u127 127),Z1934,Z1934⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6749 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z469,Z4067,Z469,Z469⟩,⟨Z1356,(R (R Z5001 u63 63) u127 127),Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R (R Z5782 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,Z6873,Z2999,Z2999⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4314,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R Z5201 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6184,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3375,Z7146,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,(R (R Z7460 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z980,(R (R Z4707 u63 63) u127 127),Z980,Z980⟩,⟨Z1762,(R Z5385 u84 84),Z1762,Z1762⟩,⟨Z2522,Z6537,Z2522,Z2522⟩⟩,⟨⟨Z314,Z3842,Z7699,Z314⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4849,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1962,(R (R Z5580 u63 63) u127 127),Z1962,Z1962⟩,⟨(R Z2757 u56 56),(R (R Z6782 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z498,Z4134,Z498,Z498⟩,⟨Z1389,Z5067,Z1389,Z1389⟩,⟨(R u108 Z2177 108),Z5964,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z6937 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4367 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),Z5229,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z6272,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,Z7257,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3503,Z7356,(R u65 Z29 65)⟩,⟨(R Z745 u16 16),(R (R Z4510 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),Z5278,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3707,Z7495,(R Z192 u84 84)⟩,⟨(R Z1015 u24 24),Z4761,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1831,Z5443,Z1831,Z1831⟩,⟨Z2575,Z6656,Z2575,Z2575⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3879,Z7774,(R (R Z374 u16 16) u24 24)⟩,⟨Z1304,Z4923,Z1304,Z1304⟩,⟨Z2030,Z5663,Z2030,Z2030⟩,⟨(R u120 Z2878 120),Z6813,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z539,Z4212,Z539,Z539⟩,⟨Z1425,Z5110,Z1425,Z1425⟩,⟨(R u108 Z2269 108),(R (R Z6044 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3264,Z7057,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,(R (R Z7410 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4562,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u88 Z1637 88),(R Z5329 u84 84),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u108 Z2467 108),Z6368,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z267,Z3756,Z7556,Z267⟩,⟨(R Z1119 u24 24),(R Z4789 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1863,Z5476,Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z6725,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4023,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1333,(R (R Z4965 u63 63) u127 127),Z1333,Z1333⟩,⟨(R u120 Z2072 120),Z5720,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2942,Z6850,Z2942,Z2942⟩⟩,⟨⟨Z560,(R Z4268 u84 84),Z560,Z560⟩,⟨(R u29 Z1469 29),Z5159,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2286 108),Z6136,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3333,Z7089,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3593,(R (R Z7444 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z933 u84 84),Z4651,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1730,(R Z5357 u84 84),Z1730,Z1730⟩,⟨(R u113 Z2509 113),Z6496,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z294,Z3797,Z7611,Z294⟩,⟨(R Z1171 u24 24),(R (R Z4825 u63 63) u127 127),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1943,Z5537,Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6759,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z476,Z4084,Z476,Z476⟩,⟨Z1360,(R (R Z5020 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2146,(R (R Z5810 u63 63) u127 127),Z2146,Z2146⟩,⟨(R (R Z3021 u60 60) u63 63),Z6887,(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z594,Z4323,Z594,Z594⟩,⟨(R u93 Z1490 93),Z5208,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z6204,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3393,Z7169,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z146,Z3641,(R (R Z7466 u16 16) u80 80),Z146⟩,⟨(R Z985 u84 84),Z4736,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u39 Z1783 39),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2526 49),Z6556,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z331,Z3848,Z7718,Z331⟩,⟨(R u88 Z1241 88),(R (R Z4867 u63 63) u127 127),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1969,Z5599,Z1969,Z1969⟩,⟨(R u120 Z2773 120),(R (R Z6787 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z503,Z4152,Z503,Z503⟩,⟨Z1396,(R Z5075 u84 84),Z1396,Z1396⟩,⟨Z2203,Z5977,Z2203,Z2203⟩,⟨(R u124 Z3091 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4419 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5238,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z6288,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,Z7278,Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38144 ok38144)
