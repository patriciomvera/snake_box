import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s43114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162371) (lf 1153030366324899862) (lf 57349)) (node (lf 26941055131685) (lf 109964249595968) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 9372080992216517935150) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145161) (lf 1130494775867523092) (lf 16175145161) (lf 16175145161))) (node (node (lf 1122313) (lf 3359035) (lf 7969876242132420296752) (lf 1122313)) (node (lf 1974449) (lf 117660831105108) (lf 1974449) (lf 1974449)) (node (lf 102762974726248130400632900) (lf 7896107283534492270646) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114734831) (lf 138005219573878) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161191059) (lf 3309929) (lf 8560262135479863541828) (lf 14161191059)) (node (lf 136901614297269) (lf 9297942734051098345516) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810635) (lf 1117024657037197376) (lf 1810635) (lf 1810635)) (node (lf 139104664576181) (lf 828759097586614280) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15369347237) (lf 1144021519279570988) (lf 15369347237) (lf 15369347237)) (node (lf 1728707) (lf 6715425586424339398702) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1144050653250650196) (lf 7852597349) (lf 7852597349)) (node (lf 136905775456441) (lf 7969741115451901263886) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1204363) (lf 3227913) (lf 747687703466000420) (lf 1204363)) (node (lf 6936768500368374268044) (lf 131954482479168) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1080962874132135988) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 1130538756467507222) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 3342661) (lf 9076770958549554233392) (lf 1155085)) (node (lf 64324987412517) (lf 117658683703382) (lf 64324987412517) (lf 64324987412517)) (node (lf 122610110881991) (lf 1116992771199762486) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856913457) (lf 1130534361642156102) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 450583) (lf 3252619) (lf 1062968266563715152) (lf 450583)) (node (lf 1564851) (lf 819749695819005996) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1135017065582329928) (lf 16980353229) (lf 16980353229)) (node (lf 69827109511255) (lf 882780299124572168) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11745419399) (lf 95663954616366) (lf 11745419399) (lf 11745419399)) (node (lf 1026932878448541828) (lf 819750796135940142) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 1144052852273938528) (lf 16443547845) (lf 16443547845)) (node (lf 2056315) (lf 7969786154746709934100) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 1098968476817162276) (lf 4630814725)) (node (lf 91276186993368266130636814) (lf 109957605818435) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 9298077846437966217268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 138001058676774) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1417357) (lf 3375445) (lf 108863999836230) (lf 1417357)) (node (lf 103915996881045) (lf 136347495694403) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 9372062982216054931510) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303419347177) (lf 1130538760896692312) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 153933104447496) (lf 3359103) (lf 1153051261475323992) (lf 153933104447496)) (node (lf 16980091061) (lf 7527172396562072010796) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348696) (lf 112156629172300) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136905775440087) (lf 1153040260990173192) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 15637815463) (lf 98962489376803) (lf 15637815463) (lf 15637815463)) (node (lf 57729259987013) (lf 900815589428756526) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1130531058946473992) (lf 16577798375) (lf 16577798375)) (node (lf 141304224653501) (lf 6493992586751244533782) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1543626759) (lf 3391789) (lf 1071947978161913894) (lf 1543626759)) (node (lf 35737416622125) (lf 112163272949836) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192781) (lf 1144013269855109172) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 1130522265537675312) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745222791) (lf 3375457) (lf 1108015263054217324) (lf 11745222791)) (node (lf 11437512784544503578646) (lf 1135043453861691459) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354006221000) (lf 1144026463994478656) (lf 136354006221000) (lf 136354006221000)) (node (lf 9224480056519836713138) (lf 1130538762775740532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 303139) (lf 94568939421740) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 94564443127852) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 9372026965513663807564) (lf 1990885) (lf 1990885)) (node (lf 2039929) (lf 1153018271025725452) (lf 2039929) (lf 2039929))) (node (node (lf 1044936279761125512) (lf 100061195821110) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 1135002771931168814) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004680) (lf 1130534357749841932) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 141304358887615) (lf 8707655918795945803798) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 90119) (lf 3227907) (lf 8560262110191096102934) (lf 90119)) (node (lf 59926672416781) (lf 10939433024) (lf 59926672416781) (lf 59926672416781)) (node (lf 7181279307) (lf 819754093865517108) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 1130531059751780372) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004103) (lf 3350935) (lf 7969885249331675054128) (lf 13490004103)) (node (lf 3691405331) (lf 131952334995540) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726246480931749908) (lf 9298059833138968330294) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773485231) (lf 138001863278660) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 3195245) (lf 1153049061109858372) (lf 1220629)) (node (lf 516157) (lf 7379508371979579588652) (lf 516157) (lf 516157)) (node (lf 2056415) (lf 1144050653250650176) (lf 2056415) (lf 2056415)) (node (lf 139104664461493) (lf 7969786148149640167432) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99517413499013) (lf 878301994572759086) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412128261) (lf 810743596075876398) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 1135024762163822678) (lf 7315693637) (lf 7315693637)) (node (lf 141303956283577) (lf 140749837549582) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1597587) (lf 3195149) (lf 1153018272636338212) (lf 1597587)) (node (lf 8707709974640019669132) (lf 138549404860480) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 900818887158333492) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 138001058660388) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1207006482449645572) (lf 3293511) (lf 1153049059767681072) (lf 1207006482449645572)) (node (lf 11363716799950764670996) (lf 1080981565829988419) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804250415255) (lf 8855401025763917086774) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129722499121) (lf 118755510911056) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838921751) (lf 3424633) (lf 140751984590928) (lf 5838921751)) (node (lf 2056371) (lf 9150404810258172526636) (lf 2056371) (lf 2056371)) (node (lf 6510338135) (lf 9298122893429356281928) (lf 6510338135) (lf 6510338135)) (node (lf 66528440148023) (lf 1153029265873731592) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15503515783) (lf 1135002774548742190) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821732469624815622) (lf 9371765740242601426990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 9372081032898448162936) (lf 1892455) (lf 1892455)) (node (lf 2072827) (lf 891813891221798932) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 9076770951952484466724) (lf 13221568645)) (node (lf 131403519221927) (lf 1080973874818842696) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040681615) (lf 1080962874132299828) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823917) (lf 1130522264866586662) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758472325) (lf 3490133) (lf 1098987173078532166) (lf 13758472325)) (node (lf 9002857885867424759956) (lf 138551552344160) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288983) (lf 963880277192015936) (lf 6510288983) (lf 6510288983)) (node (lf 1153054011731837160) (lf 1130537662458789992) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 153937533632520) (lf 3473791) (lf 9076861061328427384936) (lf 153937533632520)) (node (lf 1564735) (lf 8855337969871575646252) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1144026463994544204) (lf 843877) (lf 843877)) (node (lf 140204310421687) (lf 1153051256106614792) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416589989) (lf 1080971125033140276) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453641) (lf 9371846805035894243374) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 1130538755527983112) (lf 16040911047) (lf 16040911047)) (node (lf 9445872513899808129212) (lf 7969732112650693017622) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4764917767) (lf 3457327) (lf 9076861025044543668262) (lf 4764917767)) (node (lf 1369155862660497452) (lf 112156629106723) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1513271053890756680) (lf 9372062981116543303732) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129856897071) (lf 1130537658700693552) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1171593) (lf 3490145) (lf 1108019661100728436) (lf 1171593)) (node (lf 101717107859607) (lf 1144052852273938499) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006221000) (lf 136347495596096) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329415253) (lf 1152998479547695112) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1351843) (lf 963864884029186092) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 8855401020266358947884) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990887) (lf 117654187327572) (lf 1990887) (lf 1990887)) (node (lf 66528306077785) (lf 1062950676525318156) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3154485291) (lf 100066497658934) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 9150548926545760272430) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404873) (lf 1130494775464869902) (lf 132506789404873) (lf 132506789404873)) (node (lf 9445881521099197104318) (lf 882806692101259286) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1153040261929697302) (lf 1138821)) (node (lf 130304007577771) (lf 117653516083264) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 9150404814656219037748) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1130494776001740822) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3473729) (lf 972874282441506864) (lf 1138699)) (node (lf 12148170899) (lf 136347495596099) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 918834385984782390) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040911023) (lf 1130534361507938372) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704687637) (lf 3285391) (lf 1044943972181082182) (lf 5704687637)) (node (lf 516147) (lf 810742497369554988) (lf 516147) (lf 516147)) (node (lf 1126021967398977738) (lf 8855355999663247949896) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1117027414004498612) (lf 882806691161735176) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 8412526040113556504708) (lf 900815593925050414) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9150395804158429397038) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 9372026971011221946454) (lf 6778560549) (lf 6778560549)) (node (lf 141303956185305) (lf 140747018469390) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1409359877) (lf 3391763) (lf 140749837729828) (lf 1409359877)) (node (lf 26941189349391) (lf 139646432993344) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871749) (lf 9150485879449511854132) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930162339885) (lf 1130522264732368932) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1155211) (lf 3391821) (lf 1153052358302613552) (lf 1155211)) (node (lf 99517816152213) (lf 1135024766928781398) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1080963973644025910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577312605488510795824) (lf 138004682096720) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117657878806662) (lf 3219847) (lf 1071986461069115472) (lf 117657878806662)) (node (lf 4362575925) (lf 918828887084367916) (lf 4362575925) (lf 4362575925)) (node (lf 778327) (lf 1144024264971386952) (lf 778327) (lf 778327)) (node (lf 113038991888536552793096246) (lf 8707754990291166740488) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 127005875298439) (lf 98960341893155) (lf 127005875298439) (lf 127005875298439)) (node (lf 13490512007) (lf 963865983540789294) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 1130493675550572552) (lf 7047274535) (lf 7047274535)) (node (lf 2072701) (lf 1062950677062189076) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 828759099599880230) (lf 11074183301)) (node (lf 131403384938639) (lf 1135017068199903304) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783528134) (lf 963869282746941492) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104127590605) (lf 1130537658029604902) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154239495) (lf 3424599) (lf 129754720993360) (lf 3154239495)) (node (lf 1499191) (lf 139651063988320) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 1135017065582231616) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153054011731804336) (lf 1130537662727225452) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1810573) (lf 810742501865848876) (lf 1153055660864077932) (lf 1810573)) (node (lf 8523358271) (lf 918828887621337132) (lf 8523358271) (lf 8523358271)) (node (lf 876647) (lf 9298122895628379537484) (lf 876647) (lf 876647)) (node (lf 140204310192311) (lf 7969669056758351577100) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 15637880997) (lf 100059853537315) (lf 15637880997) (lf 15637880997)) (node (lf 48933703852101) (lf 8855355985369596788782) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 1130500272888872972) (lf 15503777959) (lf 15503777959)) (node (lf 14093884496544902529118) (lf 7305658333195195957270) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208302727) (lf 3375413) (lf 972878686393663536) (lf 11208302727)) (node (lf 11879702701) (lf 1080976071694614604) (lf 11879702701) (lf 11879702701)) (node (lf 16309215443) (lf 100061195796534) (lf 16309215443) (lf 16309215443)) (node (lf 110621361578709332567834670) (lf 138001998348358) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11879424137) (lf 3195235) (lf 8560181070686570725444) (lf 11879424137)) (node (lf 135801968320663) (lf 783720897457799212) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 1080981565829988416) (lf 761931) (lf 761931)) (node (lf 66528306045013) (lf 828744803935240200) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1351717) (lf 107213927219244) (lf 1351717) (lf 1351717)) (node (lf 175926223011888) (lf 1080958476085887020) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925315) (lf 1144031961552699476) (lf 1925315) (lf 1925315)) (node (lf 141303956300021) (lf 972854491232206860) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 11745468587) (lf 1080971125167358006) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 1116988373153349678) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803301) (lf 1130512367651176462) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304358969585) (lf 1062950677196406806) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 9076861016248450646038) (lf 1138823)) (node (lf 130304007577765) (lf 6442999872) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162635) (lf 918833285130879028) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 882787998591647766) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3178821) (lf 140749300170800) (lf 13624254603)) (node (lf 16308920467) (lf 138551552344148) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 9371864823832450269238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946281) (lf 140754334285892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 3457393) (lf 8707836089169320017990) (lf 1237015)) (node (lf 1564861) (lf 9371756731943835041836) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 963880277192114248) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511283) (lf 1044936277747367944) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10847144912193109418018) (lf 918841538044854318) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1026932878649893058) (lf 7379517380278345973806) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241445) (lf 1135039055815114848) (lf 15638241445) (lf 15638241445)) (node (lf 9445854497302812360920) (lf 738671708118220820) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 2483134469) (lf 3490073) (lf 972867685371740196) (lf 2483134469)) (node (lf 25841409253391) (lf 109956800512067) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 7896125296833490157620) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091627) (lf 1130537657895387172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13758472331) (lf 3178833) (lf 972885284000301124) (lf 13758472331)) (node (lf 134702859493557) (lf 131952334995552) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061472918) (lf 9150666024534118629430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303419363565) (lf 1130531064315183192) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1543675913) (lf 3441021) (lf 140753998102608) (lf 1543675913)) (node (lf 8389107765) (lf 1080958476085624876) (lf 8389107765) (lf 8389107765)) (node (lf 2089183) (lf 9298276015816687157320) (lf 2089183) (lf 2089183)) (node (lf 136905775538359) (lf 1098953083654373384) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11208532105) (lf 900818886352986164) (lf 11208532105) (lf 11208532105)) (node (lf 8486466154191170060422) (lf 1135002771931004974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 1130511267736879112) (lf 7986798663) (lf 7986798663)) (node (lf 14020088513050138345532) (lf 9003074038853966594068) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1006706695) (lf 3260711) (lf 1153018272770555942) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 1144024264971190339) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783495310) (lf 9371909858729212428340) (lf 130856783495310) (lf 130856783495310)) (node (lf 9298240007368016167116) (lf 138001058758704) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11745222791) (lf 3440987) (lf 1071975470918910040) (lf 11745222791)) (node (lf 65425170161703) (lf 1135039060579942512) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510288969) (lf 112156629106752) (lf 6510288969) (lf 6510288969)) (node (lf 16577896691) (lf 140754334613612) (lf 16577896691) (lf 16577896691))) (node (node (lf 157236471185422) (lf 900814488306475052) (lf 157236471185422) (lf 157236471185422)) (node (lf 516143) (lf 9150503889449974857772) (lf 516143) (lf 516143)) (node (lf 942115) (lf 1135019264605683788) (lf 942115) (lf 942115)) (node (lf 9372063017957968232630) (lf 1153011673955860492) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 15637880969) (lf 900819991971561526) (lf 15637880969) (lf 15637880969)) (node (lf 48933166948361) (lf 963865983540953134) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 137998105182220) (lf 66528037642313) (lf 66528037642313)) (node (lf 115457101795695841518534718) (lf 7305703369191469744150) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 1107986675215024176) (lf 13355835527)) (node (lf 16174686383) (lf 1135019269370642508) (lf 16174686383) (lf 16174686383)) (node (lf 51133264076869) (lf 1116992771199598646) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192090799) (lf 138004548485228) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1543675923) (lf 3178857) (lf 1062957271447371844) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 7895990184446622285868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 131948912312384) (lf 680011) (lf 680011)) (node (lf 68727329300533) (lf 1153003977105915912) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10773348923200854310916) (lf 1135001675037114412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 9150666019036560490540) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 139646433230932) (lf 1597603) (lf 1597603)) (node (lf 141303956300009) (lf 1153051256375050252) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15772016811) (lf 1135014320695902262) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 9298239972726016966702) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016101) (lf 1130534357884059662) (lf 16712016101) (lf 16712016101)) (node (lf 141304291885304) (lf 882787995705966614) (lf 141304291885304) (lf 141304291885304)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 972859988790345750) (lf 90117)) (node (lf 33538393350181) (lf 112161125400640) (lf 33538393350181) (lf 33538393350181)) (node (lf 1044953874296258696) (lf 819754092523339828) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16712016073) (lf 1130500273425743892) (lf 16712016073) (lf 16712016073))) (node (node (lf 4899020805) (lf 3391803) (lf 8560172052492199690288) (lf 4899020805)) (node (lf 1466419) (lf 10939531348) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 900819987475267638) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735727) (lf 17181925560) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 3342697) (lf 8707836088069808390212) (lf 12013723795)) (node (lf 16711622839) (lf 9371729710346070769708) (lf 16711622839) (lf 16711622839)) (node (lf 2056413) (lf 1135039055815114816) (lf 2056413) (lf 2056413)) (node (lf 139104933028069) (lf 7231916385199915925512) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12148056197) (lf 810743593928343587) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 810743594733699118) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1144052852273938516) (lf 7047258181) (lf 7047258181)) (node (lf 136905775325369) (lf 828759097989267470) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1335435) (lf 3293449) (lf 828759099465662500) (lf 1335435)) (node (lf 8707709976289488486564) (lf 136350381572160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 1116991671687970868) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930564993069) (lf 140754333909014) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 42334217674763) (lf 3162439) (lf 1153040263674527792) (lf 42334217674763)) (node (lf 64324987297813) (lf 117654187327555) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881943) (lf 1135007169977679926) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856716849) (lf 1130537660177088582) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 712727) (lf 3277175) (lf 1071975465952673872) (lf 712727)) (node (lf 1564843) (lf 7896026213243641315372) (lf 1564843) (lf 1564843)) (node (lf 1810637) (lf 1144024264971288648) (lf 1810637) (lf 1810637)) (node (lf 69827109511223) (lf 7969876220142187741192) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15503581351) (lf 107214061436974) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 8855256906177794457646) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 9298276037806919712880) (lf 16443547813) (lf 16443547813)) (node (lf 1024123) (lf 8707655917696434176020) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 1107975676206120996) (lf 9463472261)) (node (lf 91277957943850287122169894) (lf 109964249792584) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097415308) (lf 9371864822732938641460) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 130307900154029) (lf 1130511269750145062) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1679501) (lf 3391829) (lf 972886383511928902) (lf 1679501)) (node (lf 134702322458773) (lf 136352529055840) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401685) (lf 9372080996614564446262) (lf 5973401685) (lf 5973401685)) (node (lf 132507057856689) (lf 140754334449752) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1261056275651919880) (lf 3383707) (lf 1153052360986968152) (lf 1261056275651919880)) (node (lf 1548461) (lf 900814489111822380) (lf 1548461) (lf 1548461)) (node (lf 1585320401457348688) (lf 1080976068271833164) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775440055) (lf 8707908112678497615880) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12416508041) (lf 98966986031156) (lf 12416508041) (lf 12416508041)) (node (lf 40136939708425) (lf 8855337970971087274030) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1130533257969762312) (lf 15638257863) (lf 15638257863)) (node (lf 9445872513900345131228) (lf 828752501456273430) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 140748629082150) (lf 2617368583)) (node (lf 62125695688749) (lf 963882476215304227) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192777) (lf 9298239976024551850036) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007367613317292) (lf 1130531061630828592) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9597722761) (lf 3408225) (lf 140753327554668) (lf 9597722761)) (node (lf 11437512780695877238806) (lf 1144050655733727352) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564376776) (lf 117653516222528) (lf 14564376776) (lf 14564376776)) (node (lf 2007157) (lf 140754334679156) (lf 2007157) (lf 2007157))) (node (node (lf 319523) (lf 94563637682220) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 1135001672419541036) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 9298276018015710412876) (lf 1876163) (lf 1876163)) (node (lf 66528440393833) (lf 882806691430170636) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1044936280432230536) (lf 963870386754863158) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57730333745161) (lf 1144009971320127534) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196226605860044872) (lf 1130537656284774412) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 9445881521099734106334) (lf 9002803823975835500566) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548871) (lf 3260675) (lf 8707836062781040951318) (lf 548871)) (node (lf 59926403915789) (lf 5637693504) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996939) (lf 7896026217641687826484) (lf 5167996939) (lf 5167996939)) (node (lf 109412288176133265261412394) (lf 1130534358286712852) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1122437) (lf 3375425) (lf 8560181059691454447664) (lf 1122437)) (node (lf 7717969971) (lf 131948912214083) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400518164) (lf 9371846809433940754486) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040943791) (lf 1130522266879852612) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704425491) (lf 3244397) (lf 9076861041537218084932) (lf 5704425491)) (node (lf 499763) (lf 7527082324569524437036) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 1144052852273938496) (lf 1728715) (lf 1728715)) (node (lf 1135043461982863588) (lf 8560081958509419560968) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 125906229502117) (lf 95661806960675) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 7896017207143898185774) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 1144031961552781398) (lf 7315693605) (lf 7315693605)) (node (lf 136905641238745) (lf 882783597659455502) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 101166076264484) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 138546787147840) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 7896107282434980642868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 1130511269615927332) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887797121270128132100) (lf 3342663) (lf 8781713125362212110384) (lf 9887797121270128132100)) (node (lf 101716973740197) (lf 1080981571400237142) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 9150548930943806783542) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129454063665) (lf 138003205521488) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 3449251) (lf 1062977062656868432) (lf 118209782145171)) (node (lf 2056363) (lf 9297978762848117375020) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 1080973869248675912) (lf 8523620447) (lf 8523620447)) (node (lf 69826975260727) (lf 891787498379329544) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100617059360903) (lf 1135002771931029550) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 900815587818078254) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 1130480481410842632) (lf 7449944167) (lf 7449944167)) (node (lf 2089211) (lf 101165002522644) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 8707908128071660404772) (lf 10000375941)) (node (lf 131404458762415) (lf 1117002669690388552) (lf 131404458762415) (lf 131404458762415)) (node (lf 14966907023) (lf 1116991671688134708) (lf 14966907023) (lf 14966907023)) (node (lf 139104396091597) (lf 1130531060959739942) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758734477) (lf 3539285) (lf 140750777417798) (lf 13758734477)) (node (lf 9002839869819446395028) (lf 139646433230883) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401673) (lf 109957605818432) (lf 5973401673) (lf 5973401673)) (node (lf 9445818464107210014896) (lf 1130538761970434152) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220749) (lf 3506559) (lf 1153051262549065832) (lf 1220749)) (node (lf 4362592311) (lf 9150485875051465343020) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 963882476886474828) (lf 876645) (lf 876645)) (node (lf 135805995245751) (lf 1153052355618258952) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11879620745) (lf 1116991674574110772) (lf 11879620745) (lf 11879620745)) (node (lf 57730333745223) (lf 918829987132964910) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 140754333794312) (lf 16040911015) (lf 16040911015)) (node (lf 9335178535360133824700) (lf 8707601875600417259542) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4765048839) (lf 3178801) (lf 1153051258119880742) (lf 4765048839)) (node (lf 1369155863667154990) (lf 112161125564492) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1728595) (lf 9372080995515052818484) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 1130538758212337712) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879440521) (lf 3514795) (lf 140753864425588) (lf 11879440521)) (node (lf 135802102669479) (lf 1144052856904466556) (lf 135802102669479) (lf 135802102669479)) (node (lf 16644776136) (lf 138546787287104) (lf 16644776136) (lf 16644776136)) (node (lf 68727329415221) (lf 828743704423596040) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1368227) (lf 94564442800163) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 9150548925446248644652) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892547) (lf 1080981565829988436) (lf 1892547) (lf 1892547)) (node (lf 1693419988264583256) (lf 140749837533196) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3020251147) (lf 100062001127478) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147973) (lf 9298122879135705120814) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 1130500273023090702) (lf 16175145191) (lf 16175145191)) (node (lf 9408965512754617893054) (lf 891813891356016662) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 8707908120375079010326) (lf 1204357)) (node (lf 130303739125925) (lf 117660831105088) (lf 130303739125925) (lf 130303739125925)) (node (lf 1925323) (lf 9297978767246163886132) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 1130500273559961622) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 3506497) (lf 1044931877553176624) (lf 1006739467)) (node (lf 16308936883) (lf 136352529055828) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 8855355989767643299894) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114718383) (lf 1130537660042870852) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925139) (lf 3342703) (lf 1062958370958999622) (lf 12147925139)) (node (lf 1007679) (lf 8855247897879028072492) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 9150503904843137646664) (lf 1810525) (lf 1810525)) (node (lf 1135041812513980596) (lf 891813890416492552) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1368103) (lf 900827139535339566) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 9297969756748374245422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 9298276023513268551766) (lf 15906709733) (lf 15906709733)) (node (lf 141303956185273) (lf 8781623034677966864398) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483101701) (lf 3375385) (lf 882795692287361060) (lf 2483101701)) (node (lf 26941189316623) (lf 139651063988288) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 9298059832039456702516) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 1130531060825522212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11610988683) (lf 3457357) (lf 1153055656837546032) (lf 11610988683)) (node (lf 134702322573477) (lf 1144031961552699459) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 1116992771199860790) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13577312605488242360368) (lf 138005084799056) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117659959222418) (lf 3375485) (lf 1108015258624950352) (lf 117659959222418)) (node (lf 4362575917) (lf 94563637657644) (lf 4362575917) (lf 4362575917)) (node (lf 1040479) (lf 9150666034429723279432) (lf 1040479) (lf 1040479)) (node (lf 113039213253971785714155574) (lf 972852292208951304) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 8486322024707295297670) (lf 98966985769012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 95663954591790) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 1130494775062216712) (lf 7986864231) (lf 7986864231)) (node (lf 14020088513050675347548) (lf 140749837598740) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 792724799251415078) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 1135017065582231619) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122059348295822) (lf 8855401024664405458996) (lf 122059348295822) (lf 122059348295822)) (node (lf 139104127590573) (lf 1130538757541249062) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1215997189164187654) (lf 3539287) (lf 134152767570000) (lf 1215997189164187654)) (node (lf 30239992635415) (lf 1117024662070427760) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288981) (lf 1144024264971190336) (lf 6510288981) (lf 6510288981)) (node (lf 1153054011597586608) (lf 1108015258960576620) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 14832279693) (lf 819749701120606252) (lf 14832279693) (lf 14832279693)) (node (lf 4228309039) (lf 7896125292435443646508) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 9371909871923351961676) (lf 942183) (lf 942183)) (node (lf 135805189939383) (lf 1153003977374351372) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15637717129) (lf 100066497396790) (lf 15637717129) (lf 15637717129)) (node (lf 57729796874309) (lf 9150503890549486485550) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 138001058463756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 14093884496544902529086) (lf 8707610882799672016918) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13355786375) (lf 3391797) (lf 1044936280431722544) (lf 13355786375)) (node (lf 132503030849709) (lf 1080976073842098252) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 963870381587300406) (lf 14430134419) (lf 14430134419)) (node (lf 13503521126143666995246) (lf 16845832272) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1450125) (lf 3260771) (lf 1153030369411907652) (lf 1450125)) (node (lf 7010591510958326464662) (lf 7379481350381815316524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 1117010363385823296) (lf 778323) (lf 778323)) (node (lf 66528306044981) (lf 7305586267904576503816) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 55528894341157) (lf 1080958479508570156) (lf 55528894341157) (lf 55528894341157)) (node (lf 565315) (lf 1116987273641721900) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 131948912312404) (lf 1925283) (lf 1925283)) (node (lf 136905775554793) (lf 140746884251660) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 11611234443) (lf 1116992774085738550) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 1135002771931267118) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 137998239399950) (lf 132506789388489) (lf 132506789388489)) (node (lf 141304224751857) (lf 1098979474215436310) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1153051257046138902) (lf 1204359)) (node (lf 130304007577741) (lf 13087014976) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 98961684168756) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 1130512368188047382) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476787339) (lf 3195205) (lf 8707836077074692112432) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 139648916504660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215052822) (lf 963870381587464246) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856946257) (lf 138001997496390) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 188435) (lf 3482023) (lf 8707908146763358076998) (lf 188435)) (node (lf 1548467) (lf 819749694476828716) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 109957605916744) (lf 6241820749) (lf 6241820749)) (node (lf 66528440377431) (lf 1062950676256882696) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 10847144907794593103878) (lf 107214061338670) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 918844288368394372) (lf 7527091332868290822190) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443613413) (lf 1144046255204073568) (lf 16443613413) (lf 16443613413)) (node (lf 9445854497302812360888) (lf 9002749779680795328532) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4630618117) (lf 3522841) (lf 1044925280483409956) (lf 4630618117)) (node (lf 61026049810471) (lf 109964249694280) (lf 61026049810471) (lf 61026049810471)) (node (lf 990904631520952460) (lf 918833286473154612) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057873101) (lf 1130538757407031332) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1155205) (lf 3244369) (lf 1044942878038360132) (lf 1155205)) (node (lf 101716973625493) (lf 131948912312387) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 9298239977124063477814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192107185) (lf 1130533263338471512) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5972877333) (lf 3473789) (lf 8707908156658962727000) (lf 5972877333)) (node (lf 8389107757) (lf 1116987273641459756) (lf 8389107757) (lf 8389107757)) (node (lf 53332690018385) (lf 9372062992111659581512) (lf 53332690018385) (lf 53332690018385)) (node (lf 140204444672231) (lf 140746615816200) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15637733541) (lf 98966985932852) (lf 15637733541) (lf 15637733541)) (node (lf 1646665) (lf 1144009971319963694) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1130512367248523272) (lf 7986798631) (lf 7986798631)) (node (lf 114852565098911132447113276) (lf 9076861015148939018260) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543577607) (lf 3309863) (lf 140749837746214) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 1144024269602144328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978770662473870) (lf 1080962874132398132) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298240007368016167084) (lf 1130511270421233712) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171591) (lf 3490139) (lf 1098997068683182168) (lf 1171591)) (node (lf 65424633159703) (lf 1144046255204073539) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120967257) (lf 1080976068271767616) (lf 8120967257) (lf 8120967257)) (node (lf 16443662547) (lf 1130537662861443182) (lf 16443662547) (lf 16443662547))) (node (node (lf 157236471513110) (lf 900827139401121836) (lf 157236471513110) (lf 157236471513110)) (node (lf 8523341871) (lf 9298077842039919706156) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 1144026463994642508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9150697582724241866934) (lf 1153012773467504652) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 828759099600830600) (lf 900819985864613942) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 95663954755630) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 1130522263121756172) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304358953199) (lf 792716003158392854) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 140749837828144) (lf 11208417415)) (node (lf 1450157) (lf 1144026463994478659) (lf 1450157) (lf 1450157)) (node (lf 64327403610181) (lf 1135007169977516086) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735783) (lf 138004682702958) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10109185075051545919507) (lf 3211625) (lf 1071964470836330564) (lf 10109185075051545919507)) (node (lf 9076653869361651826838) (lf 783720899605282860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844770111562) (lf 136347495694400) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 68727329169461) (lf 738665111048454152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10773348927598900822020) (lf 1135014320024813612) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 9372026947921477763116) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1117024657037197396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141303956299993) (lf 828743704826249230) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 15771984011) (lf 1144014371850010678) (lf 15771984011) (lf 15771984011)) (node (lf 1044953874296258756) (lf 9372026949020989390894) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241481) (lf 1130538755930636302) (lf 15638241481) (lf 15638241481)) (node (lf 141304291885296) (lf 7969876227838769135638) (lf 141304291885296) (lf 141304291885296)))))) (node (node (node (node (node (lf 286725) (lf 3195139) (lf 1062931982679932950) (lf 286725)) (node (lf 26941055082509) (lf 112155286855744) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874296242312) (lf 7379517383576880857140) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9150666052579048063176) (lf 138001058529300) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1188989884648439812) (lf 3440955) (lf 8707746005082144538672) (lf 1188989884648439812)) (node (lf 3691421747) (lf 6443139139) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 8855337975369133785142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194287) (lf 891820486613844036) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 3359083) (lf 9002983993249698086980) (lf 14161207443)) (node (lf 16711622837) (lf 6715425585324827770924) (lf 16711622837) (lf 16711622837)) (node (lf 1827027) (lf 1144046255204073536) (lf 1827027) (lf 1827027)) (node (lf 139104933028021) (lf 7305703361494888349704) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15369412773) (lf 878300895061114926) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 7379508373079091216430) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1080981565830070358) (lf 7047258149) (lf 7047258149)) (node (lf 141303956283625) (lf 7969786151448175050766) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1597579) (lf 3326217) (lf 792723699739787300) (lf 1597579)) (node (lf 8707655931444491223180) (lf 136347495456832) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 1135006070465888308) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662989) (lf 1130494776941264932) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 42334217674757) (lf 3211591) (lf 8707908134668730171440) (lf 42334217674757)) (node (lf 11363464594523139899412) (lf 117660831187030) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415303) (lf 1144014369366638646) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129722695761) (lf 1130538759688732742) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5838659591) (lf 3342711) (lf 1098997064119550032) (lf 5838659591)) (node (lf 2056383) (lf 819749696624312364) (lf 2056383) (lf 2056383)) (node (lf 2072797) (lf 963880277863219272) (lf 2072797) (lf 2072797)) (node (lf 66528440279127) (lf 8560172030501967134728) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 12282290311) (lf 1080959579020197934) (lf 12282290311) (lf 12282290311)) (node (lf 12027736550504451858498) (lf 9150404811357684154414) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15369543845) (lf 9372063014101892137072) (lf 15369543845) (lf 15369543845)) (node (lf 1040507) (lf 9002803822876323872788) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 140748494864420) (lf 10000343173)) (node (lf 91277957943850287122169870) (lf 1080973872671359048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040681671) (lf 963869282075836468) (lf 16040681671) (lf 16040681671)) (node (lf 139104396091621) (lf 1130512369261789222) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758734477) (lf 3424597) (lf 1044943977549987910) (lf 13758734477)) (node (lf 6936804533563976614036) (lf 138549404860512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 918844280247222336) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419347121) (lf 1130533264412213352) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 153937533648916) (lf 3408255) (lf 1153055659521900632) (lf 153937533648916)) (node (lf 16980091053) (lf 7896107278036934131756) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315920) (lf 1117004865827668044) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905775308983) (lf 1153049057083326472) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15637880999) (lf 98962489499700) (lf 15637880999) (lf 15637880999)) (node (lf 48933703852103) (lf 9150485876150976970798) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 1130534357481406472) (lf 15638257831) (lf 15638257831)) (node (lf 9445872513900345131196) (lf 7231862349700968775702) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4764852231) (lf 3359023) (lf 8781623047872106397734) (lf 4764852231)) (node (lf 62126769446959) (lf 963882476215304259) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271052884082760) (lf 9372026952319524274228) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1957999) (lf 1130533260654116912) (lf 1957999) (lf 1957999))) (node (node (lf 1171597) (lf 3440993) (lf 1099009163311087726) (lf 1171597)) (node (lf 11437512784544503480342) (lf 1144050653250650179) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16644776150) (lf 6443139136) (lf 16644776150) (lf 16644776150)) (node (lf 66528306159701) (lf 140754334695542) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 352291) (lf 107213927120940) (lf 352291) (lf 352291)) (node (lf 139650796011694) (lf 1144008871808499756) (lf 139650796011694) (lf 139650796011694)) (node (lf 1876131) (lf 9372062994310682837068) (lf 1876131) (lf 1876131)) (node (lf 66528440393817) (lf 101164465651724) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1044936280432214152) (lf 963877534855512118) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 99135754527527676485877828) (lf 963865984212058158) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196226605860028488) (lf 1130538755796418572) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 9445881521099734106302) (lf 9076590800270807924758) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 8781623039076013375510) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 13086916672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679563) (lf 819754094670823476) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 1130538756333289492) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004101) (lf 3408193) (lf 9076689893756261417008) (lf 13490004101)) (node (lf 92487031301390908245950482) (lf 131954482479188) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 918834385179476022) (lf 1761367) (lf 1761367)) (node (lf 17114718439) (lf 1130531062973005892) (lf 17114718439) (lf 17114718439))) (node (node (lf 3556941829) (lf 3162479) (lf 1153051260133146692) (lf 3556941829)) (node (lf 499755) (lf 810742496564248620) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 918844280784126024) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 8707655911099364409352) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125905692565637) (lf 95668450885678) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926090784102505085681668) (lf 810743596881182766) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 9150666042126304673878) (lf 7852564549) (lf 7852564549)) (node (lf 136905641238713) (lf 972855590743834638) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1089541) (lf 3293453) (lf 972878685588357156) (lf 1089541)) (node (lf 1433647) (lf 138551552344128) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 900818887963639860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 1130512369127571492) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1207006484530044938) (lf 3457353) (lf 9076861030542101807152) (lf 1207006484530044938)) (node (lf 101716973740181) (lf 1117010368419266646) (lf 101716973740181) (lf 101716973740181)) (node (lf 122609976533143) (lf 9298122883533751631926) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577312605488510992464) (lf 138004279394384) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782145159) (lf 3539321) (lf 1071984262045827152) (lf 118209782145159)) (node (lf 1126004373065187498) (lf 9371765739143089799212) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 794719) (lf 1117002666804510792) (lf 794719) (lf 794719)) (node (lf 69826975031351) (lf 7969885227341442498568) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 127005875364007) (lf 1144009973803499566) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430052551) (lf 918829986595995694) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 1130481580922486792) (lf 7986815079) (lf 7986815079)) (node (lf 2056435) (lf 972878684514615316) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 9076861023945032040484) (lf 11074117765)) (node (lf 96218744414351) (lf 1117002666804314179) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040648847) (lf 1135006070466052148) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091565) (lf 1130533259983028262) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 3359063) (lf 118759604551760) (lf 1171471)) (node (lf 9002857884217955877012) (lf 139648916504672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901719) (lf 1080973869248479296) (lf 8120901719) (lf 8120901719)) (node (lf 1085498367919587504) (lf 140754334580840) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1810581) (lf 3539327) (lf 9076870070726705397868) (lf 1810581)) (node (lf 4362592303) (lf 9298059827641410191404) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 8855401037858544992332) (lf 942181) (lf 942181)) (node (lf 140204310323415) (lf 6493929530858903093260) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15637815461) (lf 1135006073083625524) (lf 15637815461) (lf 15637815461)) (node (lf 48933166964745) (lf 7896125293534955274286) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 1130493675819008012) (lf 16577781959) (lf 16577781959)) (node (lf 2089087) (lf 1153011674626949142) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 882806693846089776) (lf 9597689991)) (node (lf 1369155863667154988) (lf 112156629106755) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 5839167571) (lf 900819985864589366) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324271) (lf 140754334122032) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1450127) (lf 3539297) (lf 891820483728162884) (lf 1450127)) (node (lf 135802102669463) (lf 6641611587432091074604) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 139646433132608) (lf 778333) (lf 778333)) (node (lf 68727597867093) (lf 6124994647185017716744) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1400995) (lf 94568939520044) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 9298122878036193493036) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892515) (lf 1117010363385823316) (lf 1892515) (lf 1892515)) (node (lf 1693419988264484952) (lf 7969876222341210996748) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 7181017131) (lf 107214598307894) (lf 7181017131) (lf 7181017131)) (node (lf 110514274869385) (lf 9371909855430677545006) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 138001058480142) (lf 136904835915977) (lf 136904835915977)) (node (lf 141304359002361) (lf 972878684648833046) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1153049058022850582) (lf 1335429)) (node (lf 130303739125901) (lf 6442975267) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663115) (lf 9371765743541136310324) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 101165137092630) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3522881) (lf 1062946276331094064) (lf 9597722763)) (node (lf 12282388627) (lf 138549404860500) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 9150503894947532996662) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372026984762366017710) (lf 1130538759554515012) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12147925125) (lf 3375473) (lf 140750776565830) (lf 12147925125)) (node (lf 417835) (lf 9150395803058917769260) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 9298077857433082495048) (lf 6510321749) (lf 6510321749)) (node (lf 1135043461982748852) (lf 101164197216264) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 56628540203047) (lf 918829986595848227) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840344261) (lf 9371756733043346669614) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 9372081014206750490710) (lf 16443580645) (lf 16443580645)) (node (lf 141303956054201) (lf 9076861011850404134926) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 1153029267752779812) (lf 4630585349)) (node (lf 61026184060967) (lf 918844286085726280) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 9371846808334429126708) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630988) (lf 1130533259848810532) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13758472331) (lf 3490125) (lf 891820490707484740) (lf 13758472331)) (node (lf 134702322573461) (lf 1144031966183538774) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 1135007169977778230) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13577312604388730732592) (lf 138005219033168) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 963870385950048390) (lf 3391869) (lf 140753326932048) (lf 963870385950048390)) (node (lf 8389140541) (lf 963864884029161516) (lf 8389140541) (lf 8389140541)) (node (lf 1827031) (lf 9298239987019668127816) (lf 1827031) (lf 1827031)) (node (lf 140204444672243) (lf 1044909887320621064) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11879637157) (lf 98960543318068) (lf 11879637157) (lf 11879637157)) (node (lf 15503909063) (lf 1080959575597252654) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 1130500272620437512) (lf 7449927751) (lf 7449927751)) (node (lf 14020088513050675347516) (lf 1062930883168305172) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 7969786164642314584102) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 1135017070347386952) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855441318030) (lf 9150548929844295155764) (lf 130855441318030) (lf 130855441318030)) (node (lf 130307497500845) (lf 140754334040102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222795) (lf 3359067) (lf 17181376592) (lf 11745222795)) (node (lf 65424633258023) (lf 1135039058432458864) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385289) (lf 112155823800384) (lf 5973385289) (lf 5973385289)) (node (lf 7986913395) (lf 1130538762238869612) (lf 7986913395) (lf 7986913395))) (node (node (lf 120958896734348) (lf 94568939257900) (lf 120958896734348) (lf 120958896734348)) (node (lf 516151) (lf 918828888426643500) (lf 516151) (lf 516151)) (node (lf 843811) (lf 1080976068271931468) (lf 843811) (lf 843811)) (node (lf 9372063017957968363734) (lf 738667310071709708) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12416589961) (lf 100060054945846) (lf 12416589961) (lf 12416589961)) (node (lf 44535120437257) (lf 9298077843139431333934) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1130511268005314572) (lf 1908841) (lf 1908841)) (node (lf 14093884496544902398014) (lf 828759098526138390) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 1062950678941237296) (lf 10134610055)) (node (lf 1450159) (lf 1117004870861127756) (lf 1450159) (lf 1450159)) (node (lf 16309182611) (lf 100062001102902) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735787) (lf 138003206307928) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1450121) (lf 3309923) (lf 972885277557784644) (lf 1450121)) (node (lf 9076653869361651925158) (lf 7527055302971760164908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 1135024762163740736) (lf 778315) (lf 778315)) (node (lf 66528305913909) (lf 7969669054559328321544) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10773132750418740527108) (lf 1080971124496269356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 581699) (lf 1135001672419639340) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 136347495694420) (lf 1990851) (lf 1990851)) (node (lf 136905775554777) (lf 8707836057283482812428) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15772000427) (lf 1116999922186387510) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 1144009971320225838) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145189) (lf 1130531059349127182) (lf 16175145189) (lf 16175145189)) (node (lf 1157564759124410608) (lf 140749837615126) (lf 1157564759124410608) (lf 1157564759124410608))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1153052356557783062) (lf 1335431)) (node (lf 130304812884133) (lf 131948912050211) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 963869282075672628) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722712109) (lf 1130531059885998102) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624270987) (lf 3227973) (lf 8781623053369664536624) (lf 13624270987)) (node (lf 1482805) (lf 139646433132611) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 100062001266742) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129856946225) (lf 1130531063107223622) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838659603) (lf 3162487) (lf 9076861042636729712710) (lf 5838659603)) (node (lf 1548459) (lf 7379517379178834346028) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 1080973869248577608) (lf 8389369941) (lf 8389369941)) (node (lf 66528440377399) (lf 140749837500424) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 10847144912192639614982) (lf 963877534318641198) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 819750795330633774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1135043453861691488) (lf 15906676933) (lf 15906676933)) (node (lf 9187586568371679461560) (lf 9002758786880050085908) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 1062939679261327396) (lf 2483200005)) (node (lf 61026049810447) (lf 963880284506996808) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062962225558880396) (lf 8855355988668131672116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873069) (lf 140754334023716) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11610988677) (lf 3293521) (lf 1062957276547874884) (lf 11610988677)) (node (lf 134702591025317) (lf 131954482479200) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 9372026953419035902006) (lf 1777753) (lf 1777753)) (node (lf 141303419363561) (lf 1130534362850115672) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5972877321) (lf 3506557) (lf 1153049062452035672) (lf 5972877321)) (node (lf 12685058221) (lf 1135001672419377196) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 9372081006510169096264) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204444672215) (lf 8560262102494514708488) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12416589991) (lf 98961684193332) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453701) (lf 7527172397661583638574) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 137997836746760) (lf 6912794663) (lf 6912794663)) (node (lf 141304224719085) (lf 1153051256911921172) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617319431) (lf 3326247) (lf 882796791798988838) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 112161125466188) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 1116991671688233012) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855504637150434525356) (lf 1130512369932877872) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1433743) (lf 3539291) (lf 140751985377368) (lf 1433743)) (node (lf 11437260579116744491030) (lf 1144046259834699888) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901705) (lf 1117004865827602496) (lf 8120901705) (lf 8120901705)) (node (lf 16443662515) (lf 1130538762373087342) (lf 16443662515) (lf 16443662515))) (node (node (lf 157236471513102) (lf 918828892922937388) (lf 157236471513102) (lf 157236471513102)) (node (lf 1040447) (lf 9371864818334892130348) (lf 1040447) (lf 1040447)) (node (lf 1892581) (lf 9150666036628746534988) (lf 1892581) (lf 1892581)) (node (lf 9372063017957162926262) (lf 828759097855049740) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1044936280432230564) (lf 900827140072210486) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333810761) (lf 1080959575597416494) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282196226605860044900) (lf 1130531059214909452) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 141304358953151) (lf 7969786155846221561878) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13355901063) (lf 3473719) (lf 7305793455477668479024) (lf 13355901063)) (node (lf 16174686381) (lf 1144026468625399884) (lf 16174686381) (lf 16174686381)) (node (lf 48933972254741) (lf 1144014369366474806) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194343) (lf 138005085356148) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 3228009) (lf 1107993268392165444) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 8855220876281263800364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 138546787385408) (lf 1827037) (lf 1827037)) (node (lf 139104933028083) (lf 1153011673687425032) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12148121765) (lf 1144008874291871788) (lf 12148121765) (lf 12148121765)) (node (lf 1630403) (lf 9372062976718496792620) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1144046255204073556) (lf 1876069) (lf 1876069)) (node (lf 141303956299961) (lf 7969669057857863204878) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8633859947400709554314) (lf 1144021519950659638) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 972888033719779464) (lf 9298276001523035996206) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136905372803273) (lf 140754333843470) (lf 136905372803273) (lf 136905372803273)) (node (lf 141304291852528) (lf 9002893895968383074326) (lf 141304291852528) (lf 141304291852528)))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 140747555340310) (lf 548869)) (node (lf 59926672416805) (lf 112163272884288) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 7527091336166825705524) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1130512368053829652) (lf 1925227) (lf 1925227))) (node (node (lf 1122439) (lf 3473723) (lf 1153029268558086192) (lf 1122439)) (node (lf 7717953587) (lf 13087014996) (lf 7717953587) (lf 7717953587)) (node (lf 102762974708232082422267924) (lf 9150485880549023481910) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114718443) (lf 1130512371275055172) (lf 17114718443) (lf 17114718443))) (node (node (lf 945853788350218387) (lf 3391851) (lf 1153040265016705092) (lf 945853788350218387)) (node (lf 136351858475188) (lf 810742495222071340) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827019) (lf 1135043453861691456) (lf 1827019) (lf 1827019)) (node (lf 136905641205941) (lf 792708306576998408) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15369281669) (lf 819750793317302307) (lf 15369281669) (lf 15369281669)) (node (lf 55531042086981) (lf 7527082325669036064814) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 1117010363385905238) (lf 7852630117) (lf 7852630117)) (node (lf 141303956283609) (lf 972878684111962126) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 1335443) (lf 3178765) (lf 7969786163542802956324) (lf 1335443)) (node (lf 8707709976289488486540) (lf 136352529055808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 1144013269854847028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722662957) (lf 1130500274499485732) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1206988890263601156) (lf 3227975) (lf 8781695110963702595632) (lf 1206988890263601156)) (node (lf 11363716799950764785684) (lf 1080981565829988387) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119311441649815) (lf 963870382258569270) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129722695729) (lf 140754334302278) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5838921751) (lf 3375481) (lf 1108004263508508752) (lf 5838921751)) (node (lf 1466539) (lf 8855256905078282829868) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 9150548940839411433544) (lf 1826911) (lf 1826911)) (node (lf 66528440279095) (lf 8707745983091911983112) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 15503646887) (lf 1116988376039227438) (lf 15503646887) (lf 15503646887)) (node (lf 12027736542807803314182) (lf 9297978763947629002798) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 9372081028500401651824) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1007723) (lf 1153018271562596372) (lf 1007723) (lf 1007723)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 8707836070477622345764) (lf 11074084997)) (node (lf 97318524510351) (lf 1080973869248479299) (lf 97318524510351) (lf 97318524510351)) (node (lf 13624729743) (lf 98962489638964) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823949) (lf 137999850012710) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11610988677) (lf 3473749) (lf 1062958376059502662) (lf 11610988677)) (node (lf 9002857885867424759972) (lf 138546787385411) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 109956800512064) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303419314353) (lf 1130534363923857512) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 153937533648904) (lf 3441023) (lf 8781713156148537688168) (lf 153937533648904)) (node (lf 2072765) (lf 900814489917128748) (lf 2072765) (lf 2072765)) (node (lf 1585320401323098192) (lf 1135019264605585484) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310421719) (lf 9076861008551869251592) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15637733513) (lf 107214464090164) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874311) (lf 9298059828740921819182) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 1130537656016338952) (lf 16577847527) (lf 16577847527)) (node (lf 9445872513900345000124) (lf 738672807629848598) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2617434119) (lf 3408175) (lf 1153040263003439142) (lf 2617434119)) (node (lf 62126769446957) (lf 963882483530252364) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271053890756684) (lf 9298276004821570879540) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856929839) (lf 1130534360165761072) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879440525) (lf 3473761) (lf 140753461772398) (lf 11879440525)) (node (lf 93696104730988573316399126) (lf 1144050657881211000) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136354006221000) (lf 131948912214080) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528306159669) (lf 8707493781512778776584) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 417827) (lf 963864889196724268) (lf 417827) (lf 417827)) (node (lf 1441187619047702576) (lf 963864884700430380) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925351) (lf 9372081008709192351820) (lf 1925351) (lf 1925351)) (node (lf 66528440295513) (lf 972878683977744396) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1400875) (lf 100062001020963) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 8855401021365870575662) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803303) (lf 140754333827084) (lf 136905372803303) (lf 136905372803303)) (node (lf 9445881521099733975230) (lf 1153018271696814102) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 9002983967960930648086) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 117653516058659) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 8855256909476329340980) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 140754333892628) (lf 15906726091) (lf 15906726091))) (node (node (lf 1646729) (lf 3440961) (lf 1153030368069730352) (lf 1646729)) (node (lf 12282405043) (lf 136350381572180) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 7896125297933001785398) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203773452463) (lf 1130533261996294212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704425477) (lf 3260783) (lf 972886377069412422) (lf 5704425477)) (node (lf 1007677) (lf 7896017206044386557996) (lf 1007677) (lf 1007677)) (node (lf 2056395) (lf 918844281589432392) (lf 2056395) (lf 2056395)) (node (lf 1135043461982863540) (lf 1153018270757289992) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 125906229436549) (lf 107214061174830) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 8855247898978539700270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 9298239994716249522262) (lf 7852564517) (lf 7852564517)) (node (lf 136905641107641) (lf 1071934784022380558) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 872488965) (lf 3244303) (lf 1062950678135930916) (lf 872488965)) (node (lf 26941189349415) (lf 139648916504640) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114897932) (lf 8855337974269622157364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429645) (lf 137999715794980) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1207006484530044932) (lf 3375437) (lf 1153051258790969392) (lf 1207006484530044932)) (node (lf 134702591025331) (lf 1135024762163740739) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 9371909859828724056118) (lf 135804116066455) (lf 135804116066455)) (node (lf 13577312605488510992432) (lf 138004547862608) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 100065692762246) (lf 3187075) (lf 140753058463824) (lf 100065692762246)) (node (lf 1548349) (lf 900814488306450476) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 1135017065582428232) (lf 8523604055) (lf 8523604055)) (node (lf 113039213253971786519461942) (lf 8560181037701221892104) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 127005338427527) (lf 1144021519413788718) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503794375) (lf 95663149285422) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 1130485978969063432) (lf 7047274567) (lf 7047274567)) (node (lf 2056427) (lf 1044936278552674324) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 1153051257985663012) (lf 13221601413)) (node (lf 131403384971431) (lf 1117002671837872200) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040845455) (lf 1144013269855010868) (lf 16040845455) (lf 16040845455)) (node (lf 132507057627309) (lf 1130534359494672422) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3154239499) (lf 3408215) (lf 127555697705040) (lf 3154239499)) (node (lf 9002857885867424645268) (lf 139646433230915) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332425) (lf 1117002666804314176) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153054011731837104) (lf 1130534364192292972) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1548429) (lf 783720904101576748) (lf 9076897092324469669996) (lf 1548429)) (node (lf 532543) (lf 9371846803936382615596) (lf 532543) (lf 532543)) (node (lf 827427) (lf 9150548943038434689100) (lf 827427) (lf 827427)) (node (lf 140204310323383) (lf 828744804203675660) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12416491657) (lf 1144013269854871604) (lf 12416491657) (lf 12416491657)) (node (lf 57729259986953) (lf 918829987938271278) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1130494775330652172) (lf 16577781927) (lf 16577781927)) (node (lf 69826975227967) (lf 7231871356900223533078) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 10134560903) (lf 3195187) (lf 101166881570864) (lf 10134560903)) (node (lf 11879702701) (lf 112163273048140) (lf 11879702701) (lf 11879702701)) (node (lf 102158438002440724053245970) (lf 918834384642506806) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826438291503) (lf 138001864130628) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155209) (lf 3162467) (lf 7969885260326791331908) (lf 1155209)) (node (lf 105015642742935) (lf 6715398563727063498796) (lf 105015642742935) (lf 105015642742935)) (node (lf 761939) (lf 117654187327552) (lf 761939) (lf 761939)) (node (lf 68727597867061) (lf 6493929528659879837704) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1466531) (lf 94564442988588) (lf 1466531) (lf 1466531)) (node (lf 175926223028272) (lf 9371909854331165917228) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990891) (lf 1135024762163740756) (lf 1990891) (lf 1990891)) (node (lf 1693419988130267224) (lf 1153029266142167052) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 7181033515) (lf 1080963977066709046) (lf 7181033515) (lf 7181033515)) (node (lf 128107668906183) (lf 1080959575597514798) (lf 128107668906183) (lf 128107668906183)) (node (lf 16712016103) (lf 1130511268139532302) (lf 16712016103) (lf 16712016103)) (node (lf 141304359002353) (lf 1044936278686892054) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 9003074039953478221846) (lf 1597573)) (node (lf 97318390243469) (lf 10939531328) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 900818886352961588) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 138001058545686) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3547567) (lf 1071953475720052784) (lf 11476770955)) (node (lf 16308953267) (lf 138546787287107) (lf 16308953267) (lf 16308953267)) (node (lf 103366625961301253300994070) (lf 9298077847537477845046) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1974385) (lf 140750642700356) (lf 1974385) (lf 1974385))) (node (node (lf 98966046916740) (lf 3408241) (lf 8560262136579375169606) (lf 98966046916740)) (node (lf 11585104751533025017898) (lf 9297969755648862617644) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510321741) (lf 9371864833728054919240) (lf 6510321741) (lf 6510321741)) (node (lf 2023543) (lf 972878683709308936) (lf 2023543) (lf 2023543))) (node (node (lf 10846928735012479320070) (lf 918829992434565166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713432342661) (lf 819750793988456494) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 1117024657037197408) (lf 15638241477) (lf 15638241477)) (node (lf 136904835801273) (lf 1153051256509267982) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1409392645) (lf 3424537) (lf 891802891542118436) (lf 1409392645)) (node (lf 61026184060943) (lf 918844288233209928) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 918833285667848244) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 1130534359360454692) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11610988683) (lf 3539277) (lf 107764488208452) (lf 11610988683)) (node (lf 103916265447573) (lf 131948912312355) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 1144014369366736950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192107241) (lf 17181925456) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117659959222406) (lf 3416479) (lf 140753863868496) (lf 117659959222406)) (node (lf 4094074925) (lf 94564442964012) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 9372026963314640552008) (lf 17114587351) (lf 17114587351)) (node (lf 136905775538391) (lf 1062924286098538504) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12416508069) (lf 107214463828020) (lf 12416508069) (lf 12416508069)) (node (lf 14430036103) (lf 1116988373153087534) (lf 14430036103) (lf 14430036103)) (node (lf 7449927719) (lf 138001058430984) (lf 7449927719) (lf 7449927719)) (node (lf 14020088513050675216444) (lf 9002983966861419020308) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1105927) (lf 3227943) (lf 9002803832771928522790) (lf 1105927)) (node (lf 8781442908838841073806) (lf 1144024267454660680) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130856783528078) (lf 9298122882434240004148) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127393965) (lf 101166881923120) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171595) (lf 3391835) (lf 1044953873154637912) (lf 1171595)) (node (lf 65424633258007) (lf 1135039055815114819) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901717) (lf 963882476215304256) (lf 8120901717) (lf 8120901717)) (node (lf 7986896979) (lf 140753327054956) (lf 7986896979) (lf 7986896979))) (node (node (lf 157234323701774) (lf 900814494413422636) (lf 157234323701774) (lf 157234323701774)) (node (lf 8523341879) (lf 8855355984270085161004) (lf 8523341879) (lf 8523341879)) (node (lf 876579) (lf 1117004865827766348) (lf 876579) (lf 876579)) (node (lf 9372063017957968363702) (lf 7969732107153134878732) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15637881009) (lf 107214598045750) (lf 15637881009) (lf 15637881009)) (node (lf 57730333745221) (lf 9371864819434403758126) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243913) (lf 1130512367516958732) (lf 62129454243913) (lf 62129454243913)) (node (lf 14093884496544365527102) (lf 7231916392896497319958) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 1071957878195994672) (lf 11208351879)) (node (lf 16174686383) (lf 1135019267223158860) (lf 16174686383) (lf 16174686383)) (node (lf 1089988771729391762) (lf 1080963973643763766) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194347) (lf 138004280049768) (lf 16175194347) (lf 16175194347))) (node (node (lf 96766553849992) (lf 3342691) (lf 1044942872669454404) (lf 96766553849992)) (node (lf 9076653869361651925142) (lf 783720898799976492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007711) (lf 1144031961552699456) (lf 1007711) (lf 1007711)) (node (lf 68727329300565) (lf 8707538817509052563464) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10773348927599370608674) (lf 1116987276527599660) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 614467) (lf 1144008871808598060) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 138546787385428) (lf 1990819) (lf 1990819)) (node (lf 136905775554745) (lf 9076861010750892507148) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 11745452171) (lf 1135007172595253302) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 9150666020136072118318) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835899593) (lf 1130533258372415502) (lf 136904835899593) (lf 136904835899593)) (node (lf 1157564759124410608) (lf 7305793441184017317910) (lf 1157564759124410608) (lf 1157564759124410608))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1153056754604359702) (lf 1597575)) (node (lf 130303739076749) (lf 131952334995520) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 98962489475124) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 1130534358420930582) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 909820592747806859) (lf 3293509) (lf 9002983982254581809200) (lf 909820592747806859)) (node (lf 29140480991253) (lf 139651063988308) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 1080963973643927606) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856913489) (lf 1130533262130511942) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 188423) (lf 3211639) (lf 1044953867785797712) (lf 188423)) (node (lf 2056381) (lf 7527091331768779194412) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 1117002666804412488) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511271) (lf 7305793433487435923464) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 12282355879) (lf 95668451147822) (lf 12282355879) (lf 12282355879)) (node (lf 1026930679425286276) (lf 7896026214343152943150) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 1144050653250650208) (lf 15906676901) (lf 15906676901)) (node (lf 9445854497302006923448) (lf 828759098391920660) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 4630683653) (lf 3408159) (lf 1071946878650286116) (lf 4630683653)) (node (lf 61026049777679) (lf 109962102308936) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 9150503893848021368884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 1130500274633703462) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758472325) (lf 3195219) (lf 140750643200068) (lf 13758472325)) (node (lf 134702591025301) (lf 136350381572192) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 9298276005921082507318) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303419363505) (lf 1130537661385048152) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5972860937) (lf 3539325) (lf 9076861052532334362712) (lf 5972860937)) (node (lf 1548469) (lf 1144008871808335916) (lf 1548469) (lf 1548469)) (node (lf 12986944728738600517712) (lf 963882476215369804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204444672183) (lf 8707836055084459556872) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11879637129) (lf 963869282075574307) (lf 11879637129) (lf 11879637129)) (node (lf 48933166964805) (lf 900815588623450158) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 1130522262853320712) (lf 16040927463) (lf 16040927463)) (node (lf 141304224719069) (lf 1153055654958497812) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 972868784883367974) (lf 4764803079)) (node (lf 1450033) (lf 112155823800387) (lf 1450033) (lf 1450033)) (node (lf 62127843418185) (lf 1135006070466150452) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368015970476) (lf 138000521101360) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11745222795) (lf 3318163) (lf 1062977067757174888) (lf 11745222795)) (node (lf 11437512784544503578662) (lf 1135043456478969976) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762043081) (lf 1135019264605519936) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577880275) (lf 140754334629998) (lf 16577880275) (lf 16577880275))) (node (node (lf 1288081174635397134) (lf 918841537910636588) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12819292335) (lf 963864884029325356) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 9298239989218691383372) (lf 1925349) (lf 1925349)) (node (lf 9372058511608756486326) (lf 7969786150348663422988) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1044931881714614408) (lf 100066497560630) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933703852041) (lf 1116988373153251374) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282160193960349040712) (lf 1130533258238197772) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 141304358887647) (lf 8560081966206000955414) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 882802289357127728) (lf 13356032135)) (node (lf 16174686381) (lf 117653516222531) (lf 16174686381) (lf 16174686381)) (node (lf 64327135043605) (lf 900819986669961270) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 135252279255158) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 3260777) (lf 140750642348100) (lf 12013707411)) (node (lf 12416639157) (lf 9150368781461153497132) (lf 12416639157) (lf 12416639157)) (node (lf 1810643) (lf 139646433230912) (lf 1810643) (lf 1810643)) (node (lf 136905641320629) (lf 7305658325498614562824) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11611185285) (lf 1144008871808360492) (lf 11611185285) (lf 11611185285)) (node (lf 1663171) (lf 9372080991117006307372) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1135043453861691476) (lf 7315726437) (lf 7315726437)) (node (lf 136905775456473) (lf 738668409583337486) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1417261) (lf 109962102112320) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 9372062977818008420398) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712081641) (lf 1130493676355878932) (lf 16712081641) (lf 16712081641)) (node (lf 141304157634800) (lf 1153029266813255702) (lf 141304157634800) (lf 141304157634800)))))))
set_option maxRecDepth 524288 in
private def p43114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22a4962819aa5bb209444488ab24894b6e0e2902aa5b304f47e345b986ea16e424783a8a5af4a5c0cd52d58daa1cc294bd29710b94b4e2759038a5a31d8425484e8a59f04fc7cc52cd824e0ea2965d1a911494b261ff84eaa58f0afc08b52c591be216a961c79520894b060b1819d2532066c1689043045a4afe2e387db24a24af62b78694a5674acc04244a38afe178224fc4a3093e144295dd2b50bc14ae62f092b7874e4ad690988f8800b01ec810807d206e16f403a8f7f0002001400382330336217444488ab07521234247813305da410a959c03125633e64957c14b2521155e2ab8551255b08d40cd52ab8ade1c2a954c3730b1a11ec1c852a7904a4a9644488ab074d488e3ed904489730df41f69222896f12dc28284b8a5471b642d0857aa54311f41c8529f89d60eb4272529d8b420fda94dc37b22d94a6616d927ea52f222448185dca52b0eec1f485e10b0640ca949c76920560afc8205291806600bc7aa528f8b7212541d4528d91be208a17dc5cd00e60ee217cc2f906420bea945c0610126003293fc16324fd4a2642b9287924220ba942c4a707714a0e009800f025d4a060078130a4ff16c4033819c859f1b643bb875a85970b3c18d82caa4fb1e94295835d0faa49ee8af815aa4f314d41d684b0a4ef14e434087e2a36b0d8c8da4b07a4ea309419d8b06a4eb0cd41988333162d04de28184fd06c21f9a099c137003604ca939c73f23c91c561a7852d09e11c3e20684528cc71c542b0870e8cbf198c2af865ea4e324ec431c91b10c549be37786f519d549b62d785e0a4d707a412252698b4a0642933c60d0d2949962d0870ca4c70d7c179526181fa04c292fc55d0abe1a528b4c2450f4a45a292ec8891205496e2ce919882f3058401c820b02f1496607e8116a12b1eac3d487f88ebb1b6438847598eb215a43ae5093a12a425c34c9092a4af05ac0d9c5cf036549561709253928e21ee495887aa4a3171c3ed8756a49f0dec2d283a0a49b1d5c3aa82f10965492e0b681f3005549263ed8694a45b017c9165247803a15ea2aac5490aaa05e2922c5bd074f0dd41d3424b84961f8434a524386ea01ac1d45241851e0cb291fc16b0b9615ea91ec8ef103948ee082849f08ed48ae1e4922a9097021442592399262207a91bc8fd10db248443652358bbe48ce0cd923191de23e245ec8df117921ae497886aa457487c9158084a45f484c45c522d86ea0e9c04288a3245724bc40e522987c20f1c6dd52278902489649c88c5925623121fbc37b07ee488e024839ea44315ec3d686df0a21487e1ba816310a6228c0ce8729075124d618b888b12862202494c34d06d1204e49a881311c6150240ac8151251487619a87b4a43714643d9521986e60e3a90bc375074948564249213925e228a908c16102f11ed63d187b48f671e8c3d9520f8f460ce43da52098f5a4822906c3730b060f4c1c7520b9056213236dc7df0a221b6c38552098db61442903c58307ae1782278c4f10a8148163d585370ea21f9a901c3550242056a900c5fd0da5477e1a691dea3ff0cec31987b8a3fb150c278c36d085f23a44758892885310a4278842ea3f712648fcc8d110811f2629087c8a3ef104c3d785390d0e1fa41918616a3eb1ea43e387c90db2166c2bd51f380a60e6a403c00d100e20128f8c7ab0e6a1f9c28286e0a3df150c3eb91eda2ba238241bc92b106d47ae1b187eaa3d31a842d585e2a3cf16140bc51e586c21f922a6c7310a9a17828d2c00b000246928f1c2970659478614782f4a3bf0cd41b651dd80a6045a8edc92f11f1476607e81348fd71eac3f551d786f605a402a802aa3ab167421983a0921b24bc48651d3a39e23ea8e8c5a500aa0e7244fc8df113d473e498884aa39b0a7418351cb81fe0cb2428c0510586045a408c81110a146962c185e1233a0e4241ed1a510794726206843aa37b46f441e51c78cca096240dc83d103623842a151c58f5606cc2e585cf0fd5470e0b581b28207040c09751c181fa04ba8dfc1f104de09628dec94311c146ee2b7870ca37307c412c51b7a34e150a8dac7ab0a721a4c3f451b382d617440d951b18fda33f2415c921105546be29281549217248448551ad8db21c2a8d5c7a90f9146a6498889a919b250c4664861926e21828d3d16511c546964a1893291a3205446851a3913e237c42751a18c0610128cfc1f123051f963d587e4a33b226c49888faa3371bbc19c87b6a333183432d491992321ac28cbc875125624e28cac1f104a9464e2e086049283171c3ab49199282250c48a4817902e24628c8d15d1265097617e832704b9463e0b6816f065946360f88226a3171ea41a286570f9546261a5916ea30f45c41b55185a2e20da28c1c17d067a08828c0c33506662d328bfc2a722fb2234439c93710e545ee1bf83810a2145e62368498a2ef0a3c8bac1f1067a0cb28b9c109028945c68b2888c97330d341a58b98a2df0a14170516d8b420e7a477c92f10a522561b8836e9033206444a4803900623bc2ad5169a2d21f5a8b5c24522d32524434c91b10d121964a18864a2cf03f40155165926e24d28b1c88b22c3250c41e515f929621164758844a2bb250c4a0515b867e0b1a8acc33d0445455e1b683719282250c445436f86e20c241b745478a5a0d3c0ad45458a8e13b42a2515586960dba8a9c41308a1) (q (ReplayFast.packedGroup 6 0x411434b92c10ffa40fc3ee92df0d32463c1968f7f207a1844123530ba06e4d349a9902126923bec02f930b1152237c4809357093d4c2e9858efaa6af0014936858320664c560279314a6ab0d041965349a69240da9a9d02b26a302640de9024a5bf058c97d823f25bd4d3e815878309c94d363b084e4a69716bc95342f18f9a1d620d9c07b02d60bc40d9531586f600142d7926d094615f498a903ca6933bec02f9347904a222499ec8ab000a4ac62d783a68a9b240c492854c813340ac77d8099267a12349589037000a097c2ea81df00fe04f47e382e9027e4bf2958c00507c60dd42d7805f0752228c497881d25614d162c0876924d94d0e90385e12066160482082bf23b94d068ec92cea67f037c015533d800a3bec04c825f0baa40ac0ef92cf027a3f1c03d82e923b14cee24883a8a67317442e49021207e4ab60b192aca66f16c497153358b0616ac35085de8133026481c53338b021d8c936532d8b5e4ada976c6d90b424bb224fd29101090266002825f0baa0794961825f000a17540f281df265a3f1c174809902a7129c099409984be00142ea81e5265a3f1c0ef807b02d63bec717903706ea16bc1e7805f09d60ffc1bd9335091a0ea4451892f103a4ccc7cc80fd00a600ac042929102a6026424f533585d204ca999c05f000a0f3c998c03101094b469689042a65b4a7c77d81391f32016c002903706ea16bc1e784e5091a0ea4451892f103a4abe9578084a63f166c30692e18f7a196292ec82524ba177a942d25d104948e634991eaa0771a9c2ef4005a07640ac91c903b20560014970528380fa4a12002c00520764a0c2cb903307b24c7c81c5283a5060df400283bb265a40e41ec903325e24b3a225c44b0a214cb6002931f877613aa97bc37d00fa12bc1dc52f180a60e7a487c9231222243a8f7c52b23dd4a0e81d9283263e3bea941d283001e007c81b8005077640ec1e192f720652426498890888b31034288445588aa141c22c5283a06e001481d902b250640e41e692e183b23bea941d03b03b23bec978903b000a0eec1e190330b2e071402f931d002640842de8375250604c4168848d25c24baa435c86b04d14bc681d8005078640cc1fa92e99f3204e47e352e190ba222445583aa84d7058c13548578ce621744448912905f08cc0cd8857124220bc06980932659220629c917a8a9f250c4408316800b40ec2a7800500fa01cc7e38efb20564ba43cb92e0a5d340ac03c8f7f00e63bec03e8fc700fe408402b92e125e20fbc0b185c304664ba441188df10b64b8c0cb85bb0b6e0b44821903f094a1d643ad86810ac21812997c5f90af5001681d902b03b20012996c0ef1ea94cae1fb9032a5b703cc1144005a076153c81b92db204216f477d902b2656001497852e78daa1d94398400580ea3dfc02b92e310a624bc40e808525ce001481c52e382c64b8a995cefb1f8e04f481c92e725b640dc8108057010a16f41ba88251046222446f88ab10b60ea409392eaa6531b643aa53278b26183435b865ca64b4a2406953238e8a0be2990c0f52049153e2a78efb20764c7e0ec902aa63b0dec1cf531b874e034c94388a6a633142c28384b0a62f03a47bf426b833609ac435c86b10a54c5621b83a0a60f0dec0279306a6270adc156832ca623103422b530f8c1218da986c48d0eb14a162e1837d07de4a12985c05f24894c261ba82db251e4bac962d2c511514c1e21b839ca60b14d428852fb8b6a0e9a2abc93111364aa22a7d03b0a9e155a952d2a510b9091e1238211013607f297cc4310a214ace39a857a8a9f153c2a492f9206e017c9598549254d4be697c805d25b6408297cd2f91046237c42d92db2042066c97d902aa563021409f92b0a5e724c4478855aa5db0afc38852e1827a40e21fac59707e9155e81d92ed25c24bcc81c855720561e0482181c52042058c02e85bb25f2208c46f885b033a04f409f82d11f8e4bf68e08f988aaf155c821902b038a40840b1805d0b764be441188df10b64bf23aec60d0cb9155e97990390b86164c96d902100ba4be440f8825104624c444488df1136244c42d902b0eba40cc1f586050d2e1adc361903f204a16dc2ab82350ce54c0e1b9803507214bce2e183ef25e61e5c81552f38b264bca980c48d05a204d2979d2f30c090fd61bd83f4a5ff16f491652f589524762979c6c120894bb681d903d25c24bb481c92db2042017481592f92472208c46f885b103e24c444d92f525fe01740b185c306fa0ee40eb902525b2410c2dd819b25e608d481f52d9895e4b6297fc3eb20660dcc01a8391071e4aa423e875d084a41047cc90431eaa0afc16d804b24b23f1a97ec19b25f74bcc81f81d7046a40923aec3730eb94be61be8085005a00d481983eb25ef165c1cf52f580ba058c41188df10b606740cb85b725e640fa3aec03507224aa423e875d20820afc7cc52f3889a3dfc11992f183ae409291cc79320891cce0fc832c8e5f48e444d45538e66154c39752ef806a4aa23aec035255241042ca875ca5db170c1be83ef0772129c2528fc72086016c974882311be216c96d902102c616ec16d819ca5c34b8481d43f580a60fd2975c1630b7a0672911d223207d4b7696e8084a5d30214973c02d006a40cc1bd859707eb0fd41cf52e5806248b2971c23303354b8681b92db2042017c96e92b2a5bf) (ReplayFast.packedGroup 6 0x40840b180e901de3dfc7aa8037251603d4406902511be216c1fb485381324c847e388a31f3204ec81c86712056214c960902091474b641cf8761206e001445183bb25a5228e7e3839f0ec240dc002932b20424c2482188530afa1604338904120721b64949871090a740dc002839f0ec216bc1ba933d111221749758127075222a446f8901252a411236dc5af25c2476c936439f9226001481b839f20720f2c97885af1c5e4094919903f11463e6444d90332056214c49788f90bc2178c2519345208a15f434b903d20821ef430687890cb21fdc21984310db5214e1cf903925e200144298fc7206e0f2c0b185af06ea3bea451c09925e2001481288531f8e01bc81b85af073e40e41e59233207e011407e92e1125e23e42f085e30946481c9a290450afa1a5c81e903320821ef4306837b0cb6045c98a92f890a7001481b839f20720f2c978813b10a64c247cc902b0b02160c821904123aa40ca1cfd02b2586026407a839e89cf1674983439f800a409404c903725720f04819804906f60eec33885af06ea139c246839f0b3a40f435385dd11f224bc45183aaa57319c400290370b5e4ae2429c1630b5e0dd493688f9125e214c45192cd033945de1af9176a5a70f2c969532ba58240aa980c0e908a94be619e924b04414bd614e8116a5e3026481092ed838640aa960c1c301310fde002927f05a20fda94ac0050b5e48d42ef903f0d2e4a5496052e991122172963c099008a001403780fd258e41043b1904305da4bd2970c16306ea214c451819d26020ea296cc91320494b3e07e802b0186148c208843e922703d404c4671813200142be858326550bc604c800524a240fc17881d520490bc60b185af06ea1a8411a92350336152c42e88891156244c1d482f10ce148ce0b191e9046a48ca178c48d05e10fde04c8163033608d481f92510ac20fda95bc40d087d4abe0748098a46b058c11a86a124694a9691885dea54318348a95295800a4a462d792a49df7214c451819d07520b44481c48d026523c629b91ea913700fc903919d1135230e91885e090474adc2ef4607a56a177a256c50b09750ab60768454848f103422840999df6001412383db20660dec1f19039079e40dc1dd8099204a40ac2568053073e168482084e3091a129425390431f8e16b447887630daa1cc4491891110b249fc15644ada0563bec002824707c640e41e79037077612b425390450f2a13a2256d2e91df512ae240849f91c60e4649b88c2848f3bec9a9902100ba00149a990210b620e441be849f048e40e477d890325c23e649488fc7095612b494a90331046181a94ac005240e208e48088df10464aba8eac77725d9240e002876725b2410a44dc3730b064a821c8d02b093e123412390391df600142ea903708060dd42d7805f07522294454893111be226c4809345027e41047cc839124da481c2be903306f64bc21c8c13f1f3200143b0876720864bb48198583006a135c1c8460780a6001471785e1094615f481e83a123aa4be224fc247207202648128efb000a40ac3039295093e410c2d692cf01fa4cec03e81bd23b24084168816300ba067442e888912064d0a99dd2cf000a127c82185ad252a181c815824720723bec2ea90370806017c2dc848f115228f469388df060624048ec92070bc2003c819857d073d4b3e77d8247259e40e224fd295205602648128efb05da4b847cc91d900ae01f481b9347093d4b861239039027e3bea94acfc72523091c81c813d1df5181e815824720723bec00287610ece1da48219041208a1b6430390210b62017409e8fc705da0b3c92885cd207e40dc96f8f7f00ea4d028b6c3752675181e2e782eb059d15362098658856f040428842478132409477d8005048e0adc24684a5094e410c7e3805b2056181c478854d1112209424fc0f3093d23c616d82ac8c0f001477d82b7048e129482184a71f8e40ac04c90250ec21d8c8229041037a408494c88551262226c09c8f99057e13ac33183e90f7a052c819903d1eaa4a441b98583084a0e3a2a6c5ad0a990ade04c90251df640ac15b805d05590ade81582471df600149a88fc70c0e4d349a790430b5a0adc03e800523b20b44174902102c6067442e888912064d22303c24726a23f1c03e902b06fa3bec002881f104a208c9a989311112237c81088f11136240c42d81630b62067416891d9026a3e64009803126b2410c30385e1252a15f42c1839f2065181e1be80050e3a1d8c82290410c0e40cc1f4916c8c0f00141b98583071e156c2ef84170c0e1a5c30d903d0b364b829acc07d23b23e6400285cd25ee0b3c1f490412066160423f935786e60e429a8d02b048e00149a990210b624d3c821929910ba2224481934d2693178494a858120824cce3c784e6a617058c0ce42479df6001481b83750b5e017c985848d075222a445188df125e240440e824724da160c8199315093d091e77d903700be40ac00285af06ea4c2c24683a9114624bc40e88a911be240442d8099204a1d8412384a920864ccc82081bd2042058c0ce82d1060e0afc15bd3311f31091e77d903700be40ac04c90251f8e091c8219309055b06f481042479f8e1d8477d903700be40ac00285af06ea4c2c24683a91152237c480885b0132409471793512042058c0ce82d102723e6418382bf055a0adc82085810bbe))) (q (ReplayFast.packedGroup 6 0x23bc0bd921103364c2c19b829f03d20d4c405887905c110f621e85010885229e2de806b046a250a404d1c9081a13f422843a78b5e0f1c1d388a7242622ec47c8808a57309442e591c2a3b7476c81f516d80d245b2957c6fd0af54a8e4708540842b08543088096a50f150443788e28a97152c9435297886e0e8294ac3a308a94a4e0fc857aa51f096419381f70056041c282c5050a16115a945d19d0bc54a2645c8464a50f08dc33952778c2a025e04b81fc8bb746742ed5269882e0e82906c41f241917962f28464a49f0d84196524d8afe1a942ed438f8b060e3a303c3a70d3e181a922d213123948ee2bf86a50bbd40fe01d903ea47316349ab5233824e0ea2404c4650bbe105c91940d39012034a91ac09304664082919c57d073948be1d392b50bc548ae2e08773265120269438808a4474b2c1d445e5917622722f1c5e50a92178a90fc59d256d41262639048a40b01cc49751ff8822027a12ec35f04b947ce19382fca3cf108490c51dba33a462a8ead18b0b0600fc47d91a926ad47468b0815aa38b105422b51b380c64cda8cdc5b10335462e2c185dea09717241dc50458ec61772821c5af0d560e9c9178468a0834b147bf503f88424832812c0652049250e4a1891ca07b16741ce503b8d561aa482550398a0a142c229503786be0bd2819c597263940ae058802aa04b24742de82331285408606992890335250e45592e9033524ae27e892a926f0b4409949318ba20ee2497c5c3077124ae2808452924716ec91549218b9e493248dc5b1246924462da92de920f0154927490582d6471247bc7af0a2123d61e5934491e7017497148eb86f64a8a474c06b2611237e1ba928e84971afc12548dd82c2479a46dc7a323fd1eee3d187ba82ef05840bb417582c205d20bdc16102f50e2e1b9838a871b0dcc1c6439386e60e4a0cbc163032d0ea61ba83a88337058c0cd419982c606623e9c7a50fa51f663d287d88fab1e943ea47d18f4a1f4244bc7a323351ede3d187b687570dd41d547b98f461ee23ebc7a50fad211e44b88469077225c41d488391d6220a464c8eb11d122d647588c8911323ac45a483991d620e2407c889101d20964448824901b237c40648a991be22a2416c8df105922ce48d88b2915b246c4564875925621d246bc93711ad21be49b886e901724dc40540fb926e03ea458c9371161182e4a1860a910b250c4424877928621da46cc911124522ee49088ba88df24c4237428d92620a32414c9311051200649788008c17241430548d7920e182a2adc8f70ab5235647a855a917f23cc2ad44fb91ba13ea443c8d909f5221646a84fa9107236c27d486f91ae13ea237c8bf08dd0c5e44283169063221c18b480b91060c5a146c86f051903ee41880fa801b202c006480990120032400c80100192036406800c901f203c0064fc78ade196a7ccc06525f53dfe03592ea9eab05a493441798b1605e277dc381247524963d59276923b01ac92247c98f521f2244dc37b23e51b863d686e083fb05b40fe47e38f561f8a3f3c7ab0fcd1fa63d587e8832305a40c8439b86f60e6a1d0c37b0741185e3d786168f8f1ea43e347c58f521f123e1c7a90f850ee61be83b8853705bc14d4477870211da3e5c7a90f950e761bd839c87330dec1cc48578a7248e2402c5cd25ed19c61b09204874b01fc8d942f186f64742115c52123150266193832305e9001604c8005206e0bc40329316833b16bc1ba92bb0749001604c822b000a1d8448e903907e2214a002c09925da001404c819d07da40cc1f89039077640842d8822b11363e6407e8099045601bc1d68130833b408481580050b62058c1be8099045601bc0ce90390ce2129c1dc8f550266172407582d1207e3f1c812419da55e00142d88099045601bc7bf806310ae12342579043100a067481982d107ae226c97e48579efe018c00285b106fa0264115806f077203d47aa85c9204a152c81f82330d42215c99c4853894e13a2402c06301323bec00285b102c607548128233100a4b5a0cecefb000a16c40b1809907ee214c0ce485d87ae226a429c3d710ba40cc4448853124a4b548204fc7846a1a8494b81989eab0264115806f06fa0ee42e4903f000a16c47bf80f500c64094350929726713bee04c80050b02160c8208853206538be3e087fa923b08ac00287670ed240ac8219041095e173417682ce87ef16c40b188c3033908ae1fb902a844b089418e822a9227140422b48538b4212e2417c6850d99201604c80050d4e40f42ce84b887ef02640e18fc70132408407a9025255e0fdc7bf45598d32176a1fbc0050132019c2d88163105d0e7e47d88f9126224bc402891d001a1564398438f8b5a230c94c42fb87e20df425282fa85e302640029037073e0fdc17883bb07960f0481c9033253a41043b192d085e30fdc1cf8761206e0264002902b071e40e43b387692086410482281c305da1b641789020871f026499083f7073e40ac9638f990ce2001481b85af06ea026442990430ec64114820929d206600fc9959021246a487c81f892f113223e41c7903b0bbe105c81e8697263d228e306865890a719c481583f7073e1d8400290370b5e02640e184a905da40843ac923524450fde1cf8761000a40dc2d7837501323f1c4518f9901f204ec815903910a60f04819929d20821d8c82190450386) (q (ReplayFast.packedGroup 6 0x4b0a7cac435089a112a418c5b100ba466c985828506a6091443488309dab113488e4ed388fe48e221ad0e1227e4b047a38f9500b23b548858035010a4a34480881d11de10d483492bb26160b4485691490b0617843b0830721c244fc9608f471f2a016476a910b006a021440f91cf1da60a7415d92c6a15b10d483492c11e8e3e5402c913f1daa442c01a8085103a23bc95d92e3268e42b295dd0e1227e4b047a38f9500b23b548858035010a207c8e78ed3086a41a42a485b12292074482681d7215a4bc40a58f76a29f15bc388513f9daa4c2488550198a9e217c1074ed59daa3ddc0a58ed29dab4b4c8a48ed300a63b549608f471f2a024c01780590736105c80c881f257540669608f47005e20a40544ed5886a41a49608f471f2a0eec9b4881d2426406489f83e91da940661dd90e1086a41a49608f471f2a016496991490b624da440e88ef26160b4447990ad251a240476990190bc21d843b48307057e453a969d2c11e8e00bc769843520d20fd489f92d3223a16f41e6922ca5a73b4c2cb805325f93b4e8708fbb25823d1c769931ea4d347340bd4ed3a5823d1c09c8ed2a033161497d4ed39f2a49a48a492d3215a4b047a3803100b210d4834934d010a16c4972911d08963b4c80c807d094e412c1f4910b0b06110c97dc1c920994b4e21a906925823d1c0188f9500b246cc42d928d25774c540425269a5823d1c018843520d23e5402c9317223a16f40eb90ad25c6216c94692fb01093b5648e911c886b10d496991488dbb164495d429b8dba0a6a21ad373223a4d349608f471f2a01649a990ad086a442c01a8085251a240489986ab0bc61d842c1881f23524d5c41088bb08d2134494f913e886b112c9b9911d00fe4b047a38f9526a642b402c8ed524d244fc1f48931088a128407b843525a3013c1cd5269a69a4b047a39351010a4a3448092d10bc6208445d881f239e1da4870914f036e41349b88f772266013c2d09268a6a34b049a88f46a6ef0fa498e5373a5823d1c1e785af1f2a01649539372a6eb16841d05373a5823d1c042935180664d429b8c58525e14d469a8904ca6df22341b5536d90da09a29b5c5af079e00cc9b2c58524b94d8e0fe832ca6b718540fe5359806602129a9c1bd21c1453626f87108a9715bc2af871088974534225914926b24d8c826854b0b0a16ac9a9454ba6b640649ac854b1eee453422591490b564b047a38901251a4d929b4c02f00b202129b3c0fd0576045a9b1d367103a23bc8a692c11e8e4d44834805d255a4d8c8565367a6b640649ac854b1eee453422591490b564b047a39365a6ca015c02e805f20d24474899869f23b6442c9b49367227d4da625383e912614d9e9608f47027e3eec87082e923814d969ac92c11e8e152c9af8f76a6b74d649608f470a963ddc017805b010a43849ad904d25823d1c8a6805b103a23bc0e481b7215a4ab483453618b4a4d829b1c1c921c14d8602a931ca6b74b047a3805b26b2152c7bb914d089645242c2935b22654d7e0178084a6bb24049468084a6b700bc2d5869f24bb49740425359889645249a6d2c1262a3d1a250c4a1093a14422a5c44b22924b047a3854b262b0f84899454b889645242a5904d0b0a45342d5934d262a4a3448093538bbe1a7c899534da5823d1c02c80e51f294c5698a890da58202147a3454ba62a4b047a380e51f2a016404280e51f2a453422591490b562074946934d121a240485686a10a96177a9a8c1b721c14d369608f4700b2112c8a4914d103a23bc0da9069267308fc8cd5315a5823d1c018814b1f754c1e1d080c5032149a693484648c0f16ac303444ba5823d1c225911d25f64534225911d268e42b498388a720d14c1e8a6844b223a16d49608f4703764134961c03324594a6e029929a88974b047a3844b00ba4b52225d33922664b047a392c3089600b40198035209a442c2cc92fd87d64c72961d2c11e8e0f7c1ea92c3227d112e9a390ad229a44cc35192c11e8e021440f8821235222ec22592fd1eed112e225805100a641348f3910a8897119420b84212216165c9834447888e112a956c5b725594bf60729347215a45349608f471f2a438497e88ef269a071483452fda1c24d3c9608f4700b2207404292c11e8e4bf488e93171f764c2488583f5262a44fa984d2c126123d1a9a7d2c11e8e00cc0e8904ca69b16dc47953498b2a1e14302534783ae43829a2c5912431479e2c891e6a68716d4017922ca683103c30b533d851e0bda99dd24510394ce698b8fbaa66f16dc02e823f010a4cae91e819aa64316d4916531f827e44fa98bd2c11e8e04e409f9019250644fa98ac3df22654c261ea9132a60f0fac1ce52fda5823d1c97dc3c922654b0607792c0a5f31aac1e385dea5834b047bb52f791761192960d0e101ea42b40e781d9038641348a490690b0a08142d892f1109221348e788ef10da23ec8d98f9522661aac2ef8269078e4b0297ad219233a177a91ac06324694bc601c820524210eae24683aaa5db0a3c1af82f6a46f09a491b85e2a5d713f425a52e1867a463296fc0c508794b668e788fb0bbd4b5e03585bd25594b5683492d3838a4382968c6ab22654b0611a92c122394b362c8921123464d5a965c323044d4b1e0bd904ca58b14d498852c387ea442a960c44d22994aee02092f502f5110e40f881d239e) (ReplayFast.packedGroup 6 0xb9418882e2853703fc14d519b80ba466a2edc58325de1da42ed46dda39e1b72a45c053074115662bf8558a913165c25c5487894a1d62a42c5ad0ec61782a41c2a302f552060358606a54b4a940cd48c39186066aa3fc9930d26296aa3ec1ff04d1468e2c891a2928701ac4a151a38082468a488c06b122151ee02085912421491e00f9246a34748648d19210a8f3037412949438b7a250aa3bc0e508ad4a5e2ce804f252d51d62c19218a36f46dc3dc48218f7a1fda361c6c30b261972054c0a910562082a39c5910082212e4259210a8e300d497f51db87a6476a810c23f0b6e4082a37c53302b951b62bf85dea8d7458c1b55469911a0d9aa33c8631121410e1e39042a8cb14cc885915f24054d0e1e4934290d708d443592aca8c71cf4258490d8082164448691a324314db69b8936d109951861be8450a7c704449f1545f8fda1f1aa2ec0e908a5516e06e80f6a8b31a8c232438d8e5e0e32a2bc6fd0dc15156110865ea58314cc960545381ba470a8ddd1bb0cb502ae90580aaa8170144a0554518ade19829b5c05f26d5513e035891aa637019498d544d80ba0212a25c05f07515126306923ea50b4a14a23c5ad0ece1782a22c189044140fe81f889d117610841e98464a88703a422b544187f24c72a1fc5670cc150f6408855aa877016c0425439812602aa2f2c5e5243150de02f86a70afe0f3c2d7925ca86b10941ed9218a867113407b5431a4321cbc042542f810203daa16c0dd04b150ae29693f0a8530174956542786fa116aa12c37d08a5508e04783fea843023c30083fea83f0d3c1b5541d811e077a96cd2d911b9506e0918158a83318ec323857aa82f0e041be84b2a82b14648c387b8a7471fcc9d154138fe60d1c29293df23561bf4a03541190f6223aa07c7af0c261442a06c4eb096d502e16193d8a81307dc12c54078c8a18e42bd54058e021c242bd50e18a5643848f68540a8071c74372876aa80314a42958cf6a7ff15a42ae8710a1c30d5c87053fda37a15129fdc155253610f29fcc5e907660fea9fbc5a125364c749fac0c902a94fce285850709694fc60ae93efa37a15029f3c27727cd4fb68ae916106ba4edc0ae8665019a116a256c535095a116a9f5c717023249f29f4d0f71e6a0f0c8884f4587aa0f4c7a25109a1fe3ca41f09108a7cf067c12b53e581b60edc22a53e38a3a1bec3dd922527b94f860cf82fca47b48f498553df868e1f1a9eec46d098612129edc52527454f4e199826127a54f662d18190a7af1a4c12b425b8e7a14dc3f3425784b60c8c12b53d58fe21cf449252c78e7a215a46dc517258e236a9e9c1e9041d4f463258438a79f067c17c53cd8d064f12859c66321654f2e04c8254a79316640c853c78faa251c97e53c586c61fa29e1c36906e21f529e0c6ef0dea34829dfc519112d4ef62398106a7770edc3875397a72e24e29dcc66b276f0d7429987d6a76b105404f514f8b36453c32e52bd8ad24af29d9c51f0f714b5613192d4a38f03348e353b18e7e1f9a9d7c7a50f4634f29d6c80b10f20b723e9c66b0fa54eae2d1859f0f95438629590e0a753134424253a783d2098c10753a58c66147c3dd53a3868e46aa9d0c51f11b54e6e430887327354e7e34280dd08ad4e760848482a737083c18a82a6a7331c143e3475d8b361d729cbc8c509094e5620a80d7013d4e4e132907aa723064c38b82f8a71f06ac931538d901a23529c5c7490e9e18f6324863d0af54c262979308a7130d443ea538786721bec3db5381817a4e029c2c1f104e20374349836304b14e0e33587d6a70302cc015537f84f605f40ed537d851e0b229bdc507087d4de633190daa6e710ec9adc59d26394d568c287b6a6a71c5c08c82f8a21714cc8854fd18a3a1dac7e887b6a6a30da49a7d1710f7122264448426a4a7494c3ea534d83260b7a8cbc339232e1eda9a3c87b10814c7e341836304aa01dc12c5317a2ba1f5a98ac81912594c2639087d4a60f05f416352fd8dea1daa97dc3b50af54b9603b802aa5ab19ac48c52d38c9a46aa963c93d119214f2961c2bf0cc5246648c87d6a4e349c410652c186ba1f5495dd15f02b948269048710a32f465c15352b9a2ca225a953c2cd24730c9c11152058c32109a8b3c51d0dda1eda4a3c815128d44ce441894aa23b1cb43ea510b86ae438639187d4a09b0a842a74fd1902a24e2444c88912793e5649c8f47902a1dba77fc2211de707d432c4eed82321c5c17b4ed5833e094a033ced500ce01ac0348eec80cf3b5477f80671de53b5602d805d00be3f42486c59125e10fce1f99204889701d48b344359f2a24349608f47086a00b40198035209a442c2cc931c886b43842258435089a44749608f4722660f2476a8084a1c3112c21a844d223a4b047a39133079248e44864f95921a0eec7ca83eb223a438491cc81d2426247496a50e187763b549608f47010a24349a790e0a29303f48eb4fbb8e221c2c14793549f2b4b047a3910b006a24341dd84350896113488e922d0b7a4b527bbc84b25e13b56225843525823b547a3490d886a112c9608f47121a3b5602f8ed4921b10d42258ed525823d1c486802d006a442c0188fbb005e3ddc7ca904d0b4a438415d9306921b4b047a39149079e16bc953890ca27f4d6c19650ad8ec2178a834c07725713e569608f4722923e5488e83cf0b5e)))) (q (q (ReplayFast.packedGroup 6 0xc9c11054958a72526ca4a87e8abc314c41ae911d025249eaaefc35b26110ac6158832cabbb0cf40c481150589576e147873f05e957663c281e0abaf1c5c3ec515f83e2094c8ca80cd0cca457ca3755d5877617828afd15f276d0b4e1b182d2aba714bc9c155d1818e08828bcc4c322f1573e09082e0ab9b137426a8d74ab971a04aab55c98a6a0d843a895b2ab8f0d84ac555c58a66480aae1c0cb2b83148c95b55bfa07212caad4c28f2ace45dc3d695a8ab7b0d2c1b555bb852203f416255b9864e0b32adbc3350f6d56d63a887eaab671a043f555b18e0a56be3f993deab5b064c12b55ab8c9a1fcca5155838cca560a3e9c7230fa556a6147917706be1ebca6b55a7819a055a31dc63b2681569633287d8ab4705f413e8224ab4317f420142d38d1e1a24169559f8e0e0614165559d8c9e08929e9d3d306662184a34559b8f9650140fc9520ab330c8c3f5559788261a1c30b5595875a0ff2120c24109ee05723dfc7bf22f65012ac9d17b23e956460c182c4ab1f18643de820d02e20b1aac6c71710ad562e3409558ab131fbc8da55878a724c42ac2c64b0f91560e0669310ab030fac22a557f833e0bd2abed4e7129955ee1d68454aaf30e142145577a4f652f2abad4bd1dda056aab9c4ff0a161102ab8c5ff0d9555be0b7951eaadb06b48ca51c7a76e471ca37556b884a42da9bdc4fd26f555a63d781f50659559e19e818b0e0e0b1a120d16110ca09042a755658cca558e06692c4aac31994366555f86420c6416455398e7e54e2aaec62b03d20832a8dc0cb2a35556e38382caaab314e43f455578fe249caa74d16302b552dea7494b6aaab45943dc533f81c24cfa8bac29122e9554e2fb87070f393f4637684d71fa14fd608a93f4aaa31b8c3db554f898635d2aa6c70b0591552e0898115005547c61b0828f0bfa1fc48f892730e7e547433886750cf60bd417b9247247e00a40985549a2c6055aaa3c32704a95516371876aaa870d3ca7d94aeaa830d3ca3594aeaa7f458c0ae51d588fe4752a9ec33d064e0ac4110548589be5212a9dc127028954e629c87e6aa6f049c7fa55358a2645eaa99c327063a4a4aa98c327063a0b1aa13c37f284d54be0918ca6aa5b14743dc552b85261b82a94c96d12e215eaa93c8391125549655c8abd0af5548e3158b54a3e30a4c37f91f091e31cf447855218826185aa8fc29100555476383879a85a70cf48ba918f052615ea120c24105a6055aa8dc52302a9546641b8146a9db1d3ca765517881e10440fe5293a31e4a4c1965511869a5442a8ac19305c54e2e340853906c24e2c3f5551382960892a88c34b174146e61b191b8aa1f0a4c196550d86f60df41fd550b8a3e29aaa84c12902ad541e2b0855d0eb5534ea6982ccaa0b0cb48c781f50af551861bf9460aa0701ec482550183160892a7fd46b240553f68bd924aa9f7458c1b354f9809e0e8236fc6df0af55286a509174a9ef026c0fe54f583120892a79c51d0c561ee2a78c33d0a46032c0aa82bb044953be347857aa9db1d242bd54eb8fe246d2a74c73f10ad539e40c836aa9cb0d0c0658226a9c7147462354e1834e0772a6fc1290a62056a953c33d02fa09f495353b38c524ecaa6ec18503c9536e3328242a9b30ec422a54d78af61d0c0d682f4a9ab0a3c97154d3864e08a2a68c6e925e5533e308832c8e871ce43a1857aa99b19dc33e857aa99705f40f254a58a6a115aa42c3ad096d19e633c867f0af54fee29193faa5ab0d6c96a51ef8f4a47ba172c3c105c9176e1f185daa9030f1ca40502180c64082410c6c5104151b62d8946ca82b0cd4a0a53a98a2a4ea2303c3c70c0d4be62d792f8a7ef16849fb538386b64e0a90fc40d243d520e29494a48ab316ac2ac541b8b0252129f1c58f29054ce619c93e2a60f14c4a0d52e3867a4c1a966c05d2671479e01c91e691af010496647a780c64b8a305c7a70c1511be1bc846e851b1e9c46b416782ce0a32a5ec533297944761ab911ca9470d04a51549b8a72526a9a2c04126894e8e29293a2a70f14749c352ef87b24bba769c03f1da54e960379260a6ef0cec9d248df80a64dda034c06911bd53268c2920ea91b167ca46429b856a0a6aa63c5a129154f7e29293de926301fc4984f5580aa3d52a62c7a9068e1f2c328863f0a2211c42bd54c386ba45848ae8533297a056c38b81190969530628b84610a8552fe2998933127e45848ae881902ba4edc11b91dea97b0d743ea5263833e498a88ec52f22394fde1cc852327ed52ee2958540a43f487c21d54b9a58e52de3ff91b4a96b0cf406091770a060552a47c27f0bfe523aa59c1210a8d376e6ed8510a3f747ec0ad54b186460c6413d8222a95f14c4091815aa95b099449454ab819a0572a54c541294f47b43ea54a5897e45e276ac35f1da924661a8866b04ca2462a51c7050f895286193831b02fa088a972c25504b202549725239867a48e2a4fc33d060a05f491cd239260d527619a9166a9371a3439d87e2a4af01dc92b549980a64d6aa4bc6570f915256343857a9037206c0ae54938c321b3aa48c3630d061f92959c73b2565523e060834302fa0c148c181e5064e021c04582c50226492aa46c04d043e0642218c43108661442911c59b28910b962d780350b060b9493684d7099a488c9ab42e5806a23ec47c91a924264d5c261944a85c7) (q (ReplayFast.packedGroup 6 0x21dc2a7815704720b72b88c66b0a660a141ab87a504c65bd40f48945107e5c42a3cc19f28f15cce8c887b8ae23219c3ec971104855cc60d381e2aa5f0484a9756f98a4a564ab6ec3552df146662c991988e1b168c38656dbadba5b6c62f56dd8dde5b72b97c303033e026476a572d8b461c4a89fc021052a44faacfc3052b3d5cae27290a2a3130d2c8c457298a6e1fa236fd17b0dbe1442b93c6532e4b1c0c3e2572386321f1ab90c53727895c7e08c815e82530d54094571d8b361c4ab8dd1711251251e4a3876caa370d0ca8d569b86be5a6ab8cd21f0cb51ed631587b4ae2f0cc4153571582024772b89c05104415c4616d815aae1f0cc41b6570d866a1ee2b85c41f1a215c262388510ae0f1cdc23884b0ae0b04441535703845e0b72b80c385216d48862e69220adff1c5c3b556fd82224f72b7dd5c50e465be6420887b2b9d5bde1aa835d196d5bd60f4833710155bce28f88968f6b1bbc3da54e58c9e5392ae7c2852b9d1eee19c87baade315742cf8070addf13dc901563586ba58d2957c0cd255d55de1af819f06ba14cc931957705e95a1e8b287b5041b218440582a10419548e8cc860d2d81525ea4b8d5916ea18b46cc5497a92e18a4a915497ad0e2dc2a08c345292d0b7e142834b2b7a504416f56ed868a1bf43e356eba2c656f2b74c34506595b9e18182f4adcb060411255eb8bea57aab71c3610a725b6434387eaadc31cfc3f556df82e2186411256dd8dda311ab6dc6f51aed5b6629c857b29da1a343f556338e4658cab45c35d2d155b5e14b82f4adab09bc0cf835f22bd244e27e8912ada709bc0cf835f232959d61a8967488eb11d437056d18f5a0a6419656cfa2c245748e356cd8df614740889196ad970cc4b5e56c9875a100ab63c33927655b1637592f2ad8705a40b581dcad470c5414196a2ad83157434a511d824e4472b5fc66b21615a76b4e888aad7b0d441b556bb9116457498456b986960d4465b56b782460512b5ad2b30f8714843e155b58c021b4a9ecc1dd27b2078a957c1190e2e199412e47c38ca21c0c3e147c986c256d2379c5210f921f1c31f8651255d1b9e37386f30ab55ace37a82a6ad63170c2bd56af8a42192c95b56ad88da120ab55d15d27055aa636c93ff0ead5a960cf825c8d23067c76a8257064e1a42aa3d6a51da905660ac8119279e498c3ed9546aa730d84a9c56a7a70e35e2b52c32724c54f9e34293e6a7b3011c9ec56a385ea4d360c98242a4ab1c5c9a6511d86ae1cb492a911ca377166c8dd56a1869e0d9ab4fc29506595a768b0946ead3745848ae9575064e471ab4cc83b125a1db2b4bc599044946268c4941106cd537e44695bca38f0d748e3534786aa537a094c1290a620b849a3815a803300640fe56958b2a1c32afed6952bfa32dab4ad6951b3e1ca46c556958e461cb46c35633ac66222ab49c333041953be34494eead2318040f2568f85920144163568d8a660d740ad546f86ba51ba2f4c5e9075e0ffaae6d5cd1a36135c6965527aa4e051ab45c36b22c65712b44c68526215a1e3198d54ad0b10343498456817302e48ff5683899633bab40c3ad2b7f14d4adf567f82120552b3ec665019a095ab3dc56f0ace1d6a165c59b0cb5063e08a818f059559e69e287e50a6e173c3ad56778b9e078ab3ad57d0fad1a463ed8690ace707dc9da567182da05ac12a565fa67e597ab37c8170d5d59b683a902304163d72b35d34705b94aee9db835d0a664aeab34cb2516ee51945b956678b3e196ab32c1a304ad598e14787070dfe535a399c7af0e651a4612782f48d171a2c348857aacc3159c32d565f84ae50240d5802a85af0d5c29994bd05ae056aa87c7ad2a1d5976025804d0595517e1a0870528bd596e26b8d68acb31c143f693dea7eb148c19f93f4acaf11cc2885591867e0454ac8437186e2594ab2ac5710055594e199836ca9b7064ca6d56519082593e41b8144ac9b05a40b782c6a5f7115c22a841325f529ae5358a6f005503ee14480faac9745ec2918a6eac9345948b355758a660d748b0915d2ae94ec61b093b0ac8f0b142d182c8ac8b1c5c25d5643a53e4372b20d499239157fe29884c32bfd58fe47d85dcac7b13541c284812c7713e4213407183ba079403891c2ac73545c19656378a42192c3e55635a612252c42294aeac674574a5e563186a20db2b17c075025d58b639f82f6a2d719ac1ad916b2705050e0408142ac57176435a562989da1f5ab13c7070dfe5332b12c5cd0ead588e1da8450ac431ca423684c102521262b0fc5ff0da50276287809d08264d8a31dc6750c75587608c8144abd316fcaf4561b860a4b8ab0cc72908da47ee29891faac1f1a1cb0756178baa0782b0ac33d044a0b0c0aa421f867a0b0c10f8154aba3491c8e147d386a61f4a0c4c33d03125742b09c5cb0d29584629c87e90fce1a1ca76560f8d1a5012abbc717023255dab06d46519f5582e33293b6aa3354644205609875e1152b03c6190f65581623887370dfe54aab01c63d2c0354842bd55ff88da47ea93dc35d0a6649ec9db55fd99661c8465355fb87823caa8afc35d22bd57e614782f2abef13acafac385220d57ce27590a2abe30e1487a4fa79e1e3e9c09c8fe6abdf20f43d9454d8a721532af6c06f025d57ae2f5857a8a9b114c387854cabd317043f555e7875a579629a8450abc7) (ReplayFast.packedGroup 6 0x51a2a7cd4f90742014c0aa4f0baf863c8cbe28f3c9e0b3c2c78183c11e095f7e2ae83b8afbb0d043e55769aed2252aa53d4a70a855746366882f0cfa19dcae85317a62e2382bedc52b27115f661908319058d5f5e1a087bf0f955f562a297d3885e0dbabcad7950ff15f4629287caaf2b5e2c29283812f295f3e48383feaf9b0d448f757cb8a12143c22857c9874a078abe3c3db21e9588e29a962284d708d413557c3af8644041e19116af8b0f0479657c3879e0f6c87757c18a2e145466a57bf8a2e14545e557bd8a32145454c5631866a58c2bddd36108795ee66da97b7827a384a04ec33f2a9655bc04e57b583c61b34a1f91c2af67462c8ce9474af631744a0c57af86ba50aabd6c14d22f6552abd5c4db1a254aae2cd92ab0cc15ea62ca8599058d5e9e2698d0c84d716dc13557a5860a1fe2929c5190a2a33aa173d25305cd5e8e8b19652af43134c2648ce2af3f0d44482579d89a613246b748b5916a224aa69c05529a55e6e28b851514c15e6600a80172f2f0d04bcad4050f954d5627e9354a95314aca5457938a4210e2a28c56128a15e46322864b07415e3e19f956f05920b1c0b4954aaf1b148c21c578b8ff242542928510836706cc258578986b25d82bc3c16902d60782bc2c32105995dd60b49774af0702fc01557818aca15cc330543f8aba50fabbfc4db099213646935505867a5412bbec88d22ca56dabbdc3190fd555aeab590d0aef331ec9a38cf4aeef04cc083577582d6076abb9c35917595d3e300974f080a100c1d2890705fe0792bb8d10f223e0f3c799576fa98e0b1a1ccc59d073153e62ce94f8aedb0d843a496d6aed710945a05767a37a056abb0c52d27de056aa9fc34f2a7d493e3d5828f249d5d762d0870aa9a70cf4027805329a55d5e2728404a84f136c26984d91a3d4a3e48382cc9f0b0ccc19a89789e131464adb42918a32145c66f409b85020a4429c8681284e115422b8501082a026c19f80c102aa460c0b6976a81371a043f887ef01360a4422a853908ae4a7c20a8413284e4c4419f87ab1e125dac00e8565231e470433087dd0d9a4fcc300892e9e131a0404d82910a72115c2808455284e0cfc0aa80bb1e120d8c42b967104ae068494784af02653c2634085390522115c280833f02aa03bc05d87f10fde026c22a929f262253f41d2974f07363e14b2f8f090a5a5d742a0906511c22e5cbaad16124053e161cd853908ae104c20a81fd08aa0e9494f94270f563e14bb097430a5a0d3ca8f87dd27e60464bab815aaa3f0cfc84ed18f2a3e0cb27c2d4fd1e1214b4bae834f0a824194476881906d60cccbb34f099f0a5d547d0909d1e1241540189336aed7552c039814b01ed5da64648542aecf0cd45805065846e08cc8325765847e4272bb1c5690aba1c2abb0c3b72e855d7e32795c2a6ab1404228429181da0a42482c33526a90a4614893850522026c29c80c101b603a40be95a323061b04191890503bd5d76a1593f12eb30d641aa8b96aeab424478483d521010a461488349019a0cfc3f787f10d0214e43d580e501da036c06b94612eaa4fd42068523087e10ec288815526b6044caa595e70aee11dabaad4612eaa597cbac954b0aca15cc33086cd0c0214b40ae9757a2c2222cbab5759867e0554280852d02ba458444597592eaf5d5c1b55551aaa20b22badc33306d55d66af39742aeaf13648c05755a9fa50aaba9d49d2ea30cd48c3574f8c02077c4838404ae9b45949d04f5f9ebe082c813574b8a5a0d3c40d5749867e15bca7b950e852303b414848db8a5a236a148c6810a720cfc3d5918f01ba039406d80d701d25184aa58290acbf136c2698ce8aa2751ac0ae42918d0214e43f5809b24ae518419f87ab231e1fbc3f881550a0211442e695132a9a0a44015818303b556e61ac942aaa271a0429c87eb24ae518419f87ab231e1fbc3f8951305260aacadc81deaa270cfc19694f70ade157c308870b0d9a074416654fd8a32145c47bc5151a8d026e340853906c20cfc3d5828f065a026ca7e88f708ae104c13f827903f923de04d94fd0a721a04a1387f10fde0d843f5974b0e9e1d2419f87ab231e0a3c19697490226597c47b81fd29da18f40c5951291ef0d8429c86810fe21fbcba481130fd61d24ae48477082623daa7ec4152e99026e19f87ab06c20a3c19687f10fde14e4ba597490136036ca7e574986c21a0429c97490fd502760aa802b09fe041a04dc0dd0d0214e41b087eb0e9257243f887ef067e1eac147832d2e92044c23b809b03fa027447bc14d11ed5d26147833f2e915d36340853908ad5d2e3f887ef067e1a0429c83610fd60a3c08a974985fe55329f8c52d069e4fc2aa6c2c90db25532ba3cfdd1e1204e47d054fd82260534a7e574591921512ba1c4c909b6134c6b6574189b61db2b9fd0711e0204fc7cf55b98fde1fc434085f50d8215ec38584132b72185aaa6d6472a995cf626484db19e55cee578833b1771471e8ae916103e209c41af91c6ad6b13fc370423986b208e2b15c45f2c55217e42f93a6a7230d342999390a3ef526c29c96b50c7e47da9c8c2670662455e8ab93828fb314cc8b0915d10ca056c3ec824302324e42b5ac6f32d6a0c643f3573986b252bab37d66f12911d769ef875d27b55cde2cd865cad57028407b485fad56217ab9ac4cd02465944a574239a2c2))) (q (ReplayFast.packedGroup 6 0x4f47fa458d8ef21e042c680f520f51636b1087810ee61de487590bf0b1a1dfc86e960121aa03bc7b584210716228440892f0a48716f492152f183a64bc481856218f021de485f877f2c41597686083bf216d595687f83bf2229593622f9700aafb55f49c456278a565da49c45621a1ba0f4486a51ed8a5a150c8f694bcac0342fc23d90eaa94f14aca5355db8c524542ae8c4db0a89532619882670c565322acdc12106aa5d8288ec28522395606b4e836eaadf099cb29555b866a5426a5d94f9a9ce23b29a7c33504ce18ac9a79652a72f1c14bee53418d62205c47351f78fda47da964c36b2e8a224a3f2c3630fc9420e2f586cca0fb18fc9a04f8186620daa263c529098e15024c9d3870df64e5a0afc35d02bd0acebf18454855f0d6ca5442aba1060f6c1e7907c81630a040584215923e1cc2058c2b3060a0cfc159809b0ff2425429280b10d821af43e582bf2b0205540728455253e180417f81c504ae0d94beb81332e8614b47c040b181361fe42929095067e0acc05886850d721f2c15f82af02aa030493b8993065902c604d87f9212a0acc366864d0f7a4b2405880bb067e03940a5845506fa085416681df00fe55ba10ac2ff036e0aac12b82152fe1537618095daa3e314c4b105043860247c2172c05f05c920863c4882080cb019482154cf868a5c9aa62c3552a114f8e01e93e288eb037cb394299853211d2a12c0330009110e01e84428db701ac36d53ed8a4a5312972d67125c94f1e29993eca7370cdc9cd492380d6248a8dbc519236d4c4e1a893c6a593026c3fc86cd0c72149484a833f056603dc0aa80dd29ee4c4c4c9c2ff06c9131694f92c8889313642698cc685df134c5d742b385de0acc06086c12b450bbe159827f29950ace04d82ef0d721af433e86770d7e13143f983410a4a5f74bcc82b30892113cbba97948f7f145498b42b38e120d043d480f701860e84bc381e5280a1efc159837d0a6a5dbc1ff9654898b0bbc35f86850d7a1ae4332809b2f0e078ca6e81e50306131406680db01ae1124226844f20d21fe4a12838106f65e341ff94fd132612f4bff87450961509614786772c4e1d0ca6684750055264e4ad95b9135d256e1ae9316898b0bbc35e86bf29ba5e1c04d80f7067e052c3fc899306fa0bbc35e97870d7e537419f80f70296026c3fc8993284a14d406181e50306078c3429039299e0e74a7c895b098a3c2a4c9d627299a0a4c164495b94aa28dc4c98a0114b6256c9d094bf869a52faa7cc6bf0d7a1ae43c3877b059254ac14795d0a99f556c1ff53178a564c5c2a05065894e5faa177c28105dd3e4ebe98540901320641b742ef90120bbc83295811f254196292834106fa1ef4b26906501b6035c072954b02a941961a087bd2c9a1b041be850501ee052cbf482c90b9a0a4ca034f9385de2024292834106fa3e4c06d80d701ca533c0aa4f9385de202429297dd0d9a16541be85c32c021c041a087f32cba026c28280f702960b14bba860103765014acd84130c2e5e2ca5283230a4e5dfcbf5875523c23e06ba394f920ca3e0411a8f92a9f35efcbbf854111c24584a7c574f86a25d6aa7cd203172e5fdc5cf42ef90120df4177833f0186148c07b815501b6035ca67d7752a950bbe404809b0ff248ac360965d299e0bbc20294f901ba5d3aa7cc59d067e244ca7c54cf80fe078a177c09b0ff220241be922b2f0250fc1dc85352c0a0bbc07280b101764bec383978e85df202419f97810d820df407b80dd01ae552c0aa850303c60794bda94cf03060bbc04e522b8bfe1b32404c45501ae036c9aa965d0136039419f8155022a20243f9922b0d821ef4bc884032f1e518429a9655aefe3c2c5278a5b2c6a28f2915d5810fe6115406d80d726aa0cfc072815501ba0334be5809b0d9a5f7416194c707fa48ac0ed480988aa4d5419f80e502aa045408980d701b6597404d87f92b426004c01935b0e0e202433097812ca96006c0086cca4570454089833f02d61714bd6802b0a6a5dfc91583492f3650aac00c09b0bfe1fe2bd8c37d02d65ec2bfacf2307a63cf2a67d43f2386537414794cf0cc15f3e26d84c916d55d96163929b058948ae0dd91c3051e0cb416382c524565fd282ad0652eca4152b2ed65d01b6035cc0086c103ca060cbe7837d253e1e1cbc757cfacba600436081e50136601436087f90c965f3c27558058fe61e1cc01d35501ae036c072833f02aa5934aa5837b0ac615c44048660b0031b343c8860109d5297628b851514b9597622a965d0f224a7ab2ec45506fa03dcc0087872cba02c40f1807f2f1d600694f8454a84b0dfca1257ff898a5ff651e84bf14755fee51e89dd2bc2296aaaac3352aa9131626284cf15015f5e29a834108aa244ca5283b50826463cbeb5581881a192cbc98521256e02fc366859701ca560498e57f98a12114abb7d29f09d60ffc483976f05895fde1a794aeafeb0c8c04c933d00f64982bf9c93108a95fc61b2832cafdf14242878456afdb14d425957eb80fa0ee2bb3d7670a855fa619f86c506fa191431c87bd2c9a54ac0f197e78ba215eaaadc9072ab60e82b00c16f2c015f9626d84d91a755f8ea5283b8ac030c9c1499600a1173c441e08f12a107420c1e1908aa18b42ec1e190c4afc31c1cbe254d3a9a60e6abe2c18b0b4d580e2bd81f52c0551a63dc916506a2) (q (ReplayFast.packedGroup 6 0x39040e68e6f2f02086473885c30b92078c73b8e7b24765e042e48e7b0b8639dc03e805506f601740b4821711f22404477928d259a37b44a18e7507c604fc70280fd005602549af8dd292870fa49b048a78f521d843b197631cf9085ebc085c31cee5f5c10b4219839a39bcbc082191cee17bc2f58823aede3a0a10cc09f1b6e390402e85d5079e078c10c932d042f51b473c96670d8a3a0a0e6ce41013e085c73881cd03c639dc2c1809f1b6e0f0c2de805d1046086634b96671cf21a9473941cd813e36dc10b8e71078639040e68e59043216fc45342199cb2390410c88a7914e39ea10cc2190d7a3a0a10cc7af0f561a541168942842f1ebc3d6816906fa085c73b85992d61085e7208169020e027c6db805d042e3a042dd837d0baa0f6c0f182190b9239ec919918b24771a5c34c96671cf148ce1ed8035094701749ae42198b76027c6db80350f5e1eb40b4857b0b3e061473c941711f646a49068e72842f0df43d7850f0f5a142428187ab100a12bc2e6922107761d7c3aa857d0bf20b443b083f71ced041e04f87ad064a1eac19482f3020e07346db8e411cee385c2d882171d0248ec10c8e6f2466128c73885cd027a1d7c2528e74a467160c3d687ab2316178434b87612cce2504be98e78894716c402e88f911de484c9198f7e8433027c6db81cd1cee48ec02e87af0a1e1424281816906f616949108e71265a5e042e38e7b0a1205a41bd85030f5e143c2d292211ce2027c6db81cd1cee48ec2d887ad0f52553473e943502fa08643868e790ec2128aaa6c581290239caa1acf55063e1ea4194940b027a39d43ba954ca4770f6c1e78e6f1ce21734bc04217813e36dc7208e17020e073473b929911de23e410b923b07760f6c9b08e6ea477506c73e940b0272381210bc107039a39dc7208e17253223bc47c85b1013e36dc10c82171cf20f8491d54178f5a1ea42c183db0bc2506c3b0870d1cf9085e08381cd1cee390470b929910aa46a404f8db70432085c73c8dd3286a39bcbeb857f1c82385c94c88ef11f21c5c2d894170bbe5e54be9c6991cf550d6017857f2869599e3d787a92ccd5e562e497811d11599e10c9666a46b1d849038dbea097484c95849f5a6c236e217dc57f0d321772083c329064a0bcc04f85090a1a05a40f1859905f627d42df85c309763a04195832504aa0ca41798e591c82385c7388e7b05b6125408349f582d20ca419282f3013e078c2cc82fb0f5e1eb4bc0857b06fa48d44fa87910c06412c7538db7078639ba4fac5090a1a0df425d8329064a0bccbca904b2fa627d46e48ea507863a524fac7ab13ea0b6c70b57d39b6639141e18e42af2b0df41dd941693eb27f44f2872113e95dbe3d487ab0fe9505e7208e171ce223a474052359b6e385c09e8e74a0971424286837d09760ca419282f30f56277451e8a5b0e5a3a0217dc7af0f5a14243d585c10ebe1d5c2bd877f282d027e0e7976f2fa6027c17d904b0b9a5e040e5c1cb1d160f4c755504b85f639d41e58e7085f70eec17d93611ce20f04737409fafa65dbc1dd809f26c25f7204fd7952ede0eec284850d00e6027c25a904b01d25fba0e5c3d707ba3a22083c235173d027ebca97d32ede073c0e581b900e60df4023832b0a1e0ca4286816901de03a404f802b020e5f8cbf58e951c86396c6ea8def0b5a48d2bf5c3d31ce55f8e2d288deaf2b5dbc1dd81cf03720c9419497e3100a0bd40a997952ede5f4c0e78e6f07ae39d2bcad7952fc55fa63b38e80afc75f4cbb797d72fbb5f741e383d31d0d5f7674d83c11d115f5e1dd9360afa7074c0e78e76aedf073c0e9976f1ced5ed6738806b1c815dbe07481b90396073cbb78e5911de39048d98decaf331d9c73a57958b4a12e2bb7c1cf03965dbc72c57919cce1a7c72f578d8d3e39742e48e66aedf23e40e781b903a65dbc73b578b8f5e1eb40b497810af63a342d18ed31d915e063d787ad02d20dec2d2857aaeff161c23d841f07155dbe3d7850f0a12140c0b4976f06fa5e042d292212efd5e067208e6f0b625e048c5576faede5e2c7388e6f0b064be4739578b8f5e1eb40b4837b0b4a15ec2e3977faefe3a043b385e32f031aac739577f9cea3a0494e941b1cf95dbe7388e7b114e3902bb4ce9d1d1a0f0c6e0575b8b061604749574780d64a92ba2c20724215c9e031823325493d5e1038f56ae03118431491b6ad3b160c1e0926cace716fc2e581deace316c42f052a58b624a92b10c34f06620a141b38239111552261a885192ab55106268851529754cee1a6826506da0c3412252f18cd647ba865c34f0a5a47f27d9c33b0c5646da169c7ab05a5247629691b691e70484b2892028b1b030c21e439d873a16343c087790efe43741dd88f31e3a0f34865880525e123cea4490cb078a43521cec58d0f021de42fc839d1e3a0124a20439d8efe1de43c090dd25e216343c08779073a432c1f58804873b1de43c0805f073a23cc82d439d8b1a1e043b9877921d617e430181c10bfe06ec83d90310b1e00cc7bb8f6b009e139c86a839d21c61aa410380c5169123ce3c087790efe437499d88f311562472479c5bd00be4ba47d98f8911e641ec9ac81cd20613ece03a92e9027e3dfc7d9960185a247022c6c7790f0242fc3bf90dd0ee643ac2c68f1d25de228441280352c42021402f805b21963fd43018804a5e3) (ReplayFast.packedGroup 6 0x41c4818219071636fc3ca8dca87170f746de4219813e240c2d88095020e07246da828d11f223bc8d98dad03320b446fd921311f6381c6e38581075636fc3728dbb04320eec1eb89f48433371c168872d1b921b541be8dbf2352058c3d787ad0f5205a410c97810af636e42cf837308f6370c9798d7f0c3e0e2a10cc2d10e5a37246da832b064a172412a8dc5043208d41d98bc48e5b1eb43d596248dcb1eac03583cb0b72490c9868dc88757240c04f8095020e16c40e48db5051a23e447791b31b5a06646fd92130dca372494c8daf0e5a36ec03583ab126d1cb6253844d043336d419583250f5609546e2823517fe1cb45f4419983323dfc11a82191b7537ee14688f911de027c08381c9012a36d448187611c0e371c3b187691b9236fc372c6e505a20bb493f8dae8dcb1eb43d59487128236ec96b8dc4851b027c08381c9012a36d448185b10f5e143c284850302d20a346dc837b0b4a37ec3b086e51c0e371c2c087630bbe37249108e0da45236f2703c7ad0f5245226fdc095013e041c0e48db5120637ec37285e29bf7025404f8107039236d448185b10dca17742c08dc7045e37466de83dd1b7d1b963558dbc851b027c04a89030b62160c1468dc70dca178442dc3d31b791b9621b8dbf0f5a1eac3b087631b92372c37283c11b761c362e684a50ea91b963d487ab23161a5c3fb44378ed2481a146c095120616c4083809f0f5a1ea415e870d045e48d204ac903012a0a341e7805d25210a3604a88ef11f2216c94689030b62041c0e487ad0f5237ec14685a51ba25e042d2837b0f5e143c284850302d2381c2c086e51cd23a8c75f83e10d5648842f187671dc10a3621b828c9c173a4c3b48e8a9bf7025447788f910b64a3448185b1020e07240b4822f1bf60dec2d297811c0e01742bf85810dca3a8c76883e126be0fa42738de29c0f381c1f085df0d565e32703c7af0a1e14242818e5f1d363acc91085c91d6a3ac43b186a10bb937ee083822f012a23bc47c885b251a240c0e4828daeb60a341f08df987b63a22146c5b10bbe0a3472d86ab1d11025602e8903020e072404a83e1079e37c672f91b3255a1f4e7588e9b089a37ca372c5811d6508be3d687a9057a1e3c3864095820e10dc08381c9120602546f8822f12024a34146805d020e072448180951be223e495691b31d2237bc22692451d0d0a3601a944c845f5d6c02e92ad0b624c2c16890250bbe178435587611d66506c372803506e6466c132822f00ba4ab42d8930b02c6513440f928d235251d414693028dcb1eb43d58e9512823a42146c7a90f561bb437288d508120a344a287d31a1537c62d8805d26160b443d687ab1cb6160c21b8e691bca1784a0d87610ed239ac7308757290e37c472e4de5806a4d7221bc7ad0f520af4b9640959206041c0e487af0a1e1eb428485030f5205a41bd85a5012a10dc6f292211cd6506c73482bd0e1a1e247364de5886e5e0402e8e5d1be237947344df18b02506c73585c71cce181c72f4de58b4a1eb43d48dd1857a1c4a21bd78100ba23e490984371cce17249588e5c886f4b346f58901251a0174042802f01ca374204ac05d120616c408381d1255a10dc75886ab012a0af415d8edb1c16160401884a38946177a04ac05d255a46cc6fc85a506f616c498582d10f5e143c28485030f5605a46f28edd24423a846f8935f1bc25234767946d11f2484c92181271c3e01d404a4df1903a4a3490989012486178c24687610eb1379602e92ad236637e4bc087ad0f521c5c94c85d31c3e01e404a8de126be4a34480941b0bc63b6c3b0870c812b0174a4680951d9e475ca3680fd1202382c9469330886f240c8d997810b62017498581070f5a1ea42e38df126964d7c6f28dfb204a506c21b8e0d291a37647038de29c1b1eb43d48eaf1da2381e35590ad0e1910de2d287af0f520af40be8ed11bc610dc3304dfb9206041c02e932d1be1379602e935f05a237ec75a8de50d5602140188e0d0576523421a946d11f2484c921848d024e47647104df1af02171c2e491b30f5a1ea46f88ea51d364a643558e1b1c0e4a34480941b0bc63a8c3b09149857a1c32703c07500ba4d7c0428dd7006202548a48e06a04b1a9ca364e098b923a72481c903020e07443d487ab0ff23b32481c10703a2392c04f8dc103920c144818e1d1c1240947468f5524763a741e48eaca04b50d46e04e09860a074404f8dc100ba072473187af0f5a05a47048e8d006a021440f881d235223bc9568ec7204a3a741be85c90af615f42cf92191d8a107c756502591d204f476587831d7138267aa923b1d3a23a48128eca9207041c181830503a2392c04f8dc10392398c4818e8d006a4bfca38944d06fa027c6e0805d0f5e1eb40b4881f103a46a447792ad1d8e17242bd978b030e4964704547187aa3ab2a1ac3d91d9a1e5475c52ff9b823a347258e9d2ed251c2481c9031ea940963be8ecc9207392c91d8e9d00ba40946ee8ead07924d7c40e92131206490a812d23b1d3a01541bd81691cc63ab41e490251bea01d404a802b01fa382401892fea82f1a74435523baf02172476381ff00ba398c43586a31d59476603a91d8a4671eb43d587550eae12341688deca0831c847724deda082490a4a1c7af0f5a0df4b584219889a371210bc3cf00be4cb20e6c37d2441041e083809f1b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x505e14287290251461619c9185270d4f463d4852522f54d9e886847f029a3ef29abd0ff084a3dca9a5c3352b794cc6564863312e14cb6a5d835129f14c361a894a8a607046438b84b69d473a8c2a052ff82fa067c0fe52f986c25372956c1190a8d10060478400a1130dfc1bd93d094e70cccaa04975a78e222a4afc95f14e618cc4ba495f8c5218ac4af4e1f9c3e4222905c323044147569058e2106fa0dec8ea92f9078a4ab40ec965ca5f347549058e2106fa0dec95681d92169475690583bf07a2475297bc58b2e894ab61be837b255a43c41ee90eca55b0f2c1e290f6a4170dec9058e21255a076485c83bd21994b5e103947aa4170df41bd90ef1c42443c1e9920a8d230d8434852cd840a3dd2956d2ad21ea0f0488f52ad878e0ef488052918052005c08b528b893e120a93fd7c3079a0f8c1ec90f0a49b14dc2884f23877e0f2c7924e219c423c8a91dc5710ad6158c2ba952514de18a4564523584ea0374b9750258a724092917c2c304493c8e1be837b245e3c8c79683bd1e6548be1be837b245e0f241ea90eea45f0df41bd90f50786443a914c52d06aa5d9a910c5fd07f5483653086ed14e94756710837d06f643b41eb911103b24302710ce2106fa0dec8ea520ba22e076486151e9a2ce2a1a8ecc3db2bf5475e0728454a3ab467478f83c51e4146761e883bf1e5538861ec8e20a293238c2a250ad84ca477a825c27b02fa0892812c37d0702518a782c08f07f93b86a2e83fc9dbb0df41bd94209da722cc2134ebf8a5a1502751c4c909a62a02556c4db09922ab2549c4d309b62a4a745c68108a138861be837b07be0f348764e1fa14212547ee4e1b87c2160c01a92190e5e384231bc55d0ace19722a8c6a90f4e154431b4e1180b20f84042484b80be00cc4254e0d8b0a177a155c2ab1e09381e94b94c702a9380619d862b0a321ee26fdc2050072108c0bc920b28712436210890c9bcb1b341128b489b5f161497c4a498c1a5b0432c49f580824d5a49bd16d1c2d240ebcc97e91d810eae07483aa914f0174a0b44a38b621aac251485b8d364c3a411d77f0ed246a447d924c8eaf1d8c3b48dc91b7e06646db470d8ed239f221bd2a9233a10da372c7630ed23ad473981991d5518d606e84528c0f1ebc3d486b70cb117963ca87f68a9303ac22943ab8a1e5fe21c5c0e51bdd0bc60778dd2857717f4a86428d8f2a425210cc7ad0f56173c1758756830f1ebc3d582492c25054e76687631dc5027e9148dbd079e3a6a048c6a100c621aa034c09f00d206ec048838b0ba25e040a9818728e237020c3c3db10b5054e6dc8e8d07c23a22048c069012206dc739409180d202440b481530b4608bc178415382a601a40db81bb02d20864146838b0ba208bcbc0857d030e06141d585490d4a177c47d91a9057639ba2a4ce8d1c3a00d420f805b28610eae92c8e771cde39f470286a523a90e2e048806905e306dc73842bb806a4832146c069036e0a342cf8e78851b024403481b702d239c4117c7af0f5a0df4bf3421982a6024403481b7036a06ec3d787ad02d216a4bc08219045e3a74762837d0b3e15ea117c069037606d40db809102a616a4bc0809f02d2086411787af0f5a16ac73c859f0af60df41ff8ea114921ae4753422f812201a40da87af0a1e14242818169045e1aac2d68e5d1cd639941be859f244108be0488069036a06ec3d68e631d3a3b14351837d0b3e5124763421984321aa43528e62843339bc2a48035083e17920a9c069036e027c6db41079212534431a409180d206dc04f8db700d206ec04881b71ced0256355869f1ccd024603480912f02173c3d787ad0b4a0dec91f83cf0b5e017c0db81b51cb239ec74086a1114e48ba048c3cf0b5e017c03481b71cde3794b4e918b0ec21a5c4114069813e041c0e48903012a38fc6d980691c86054c722821911f646a404842198b064be47234091812a240c04f8db300d2390c1ed8107039238fc0a98e4505ca39241178e51012224020a9c3db02a639241178e510332394ca0d88fb120246a4048d28d012106663d687ab0f061c320a9c37d07b61ebc28785090a0605a40a98e532442167c2d18e4d1ca21a9c97787692515054e1ed8583006a1eb43d485ad0ece511c42e88fb1c0246a415d92a92e5a3942048c0351da6380402882bb022e03f4a1d8e1080d3027c04a8db3020e072471f890300d2391472397810b92393c350850906f605a42d285030f5e143c9108e5307c20244724822f07d23944178941b082e4bdc47e409187c25e042e48e4f0a120dec0b485a50a061ebc28792211ca61d9c8f488fb105204f409f8e111c0203f403e82bb23ae3d540a5809103fe373c01780a680d3015404f80951b66041c0e48e3f120607441d1805f00d2100c72386ab074d01a6723822f1ca216041e7805f2f02015430392f91c9e23e448085c724264a347298069010a384401893671c010256481809f012a054c7068095013e240c14688f902a636ec035904a82a7025404f8107039236d4481828d11f223bc8d98dad089a025404f8dc51b96027c08381c9012a36d414688f911de4ab4000823512061a8410c83050716054c6df88fd10da23ec8d487891b8e4aa46dc947d1ea9054e04a809f020e07246da8903051a23e447791b31b5a08642d8819905a21e0c6e4929902a636ba1c5c095013e) (q (ReplayFast.packedGroup 6 0xa4097923b13ca007c014812f2476290c3d585710ac60dec7ff96590a7245ec56181510cb23d4c80d84251fd1422e014801f218a0d84097908b24770df41c085370e7a12ea910ca1313ae28b48f4c4c9237b1464acd50c584b6007c014813128c6422e4f28029003e04c47fa49e58242048c4f25089a40642241a789d6a113480ca5789e49ffb146419a90ca8837106c94349998fda54e24b8c5190a5a204c2b885630f62196428c83350e2a1ee49d9825f04ca257c4cc834312e13fce1be837b1fe64fa41e08ff7879e3c827f9c37d06f643b48ec91109fdf22cc4734fe9869e2b445338fbd8992048cbb04faf8a722b0a491c36312453eae1a794f88137026cac54fa98fde571a7d1c5190a2e28b43898a069ef70df41bd91d524422802745d2b911c52b4628c851714f123ce08888f29587148c8bd4a4386fa0dfc29c8e8a94372384ae849c7a40646f4ae849a38a721a5422a4971818246323c5c64d274515e632593a288030d1432687c480cf0d1496940658af20a0420089a327be0d1c292806706fa290c0aa80e501de25c4a46878f0f163eac7cf8fa91ef601947d74971943610041a78971138e4f44a1a8ac294874a444b8ca1b1346290c200857927b619344b88a878666507a521c579080256c400b8029004a007c4f68a6b13462a1c28d8ac309ae4f7c371806706fa0dec446888f072220dc40a848b02920e140408a4307fe2b262ea876e934710049e885790fe61fbc50d8ac315a22b244d1888a959310049e88ac90af2286c3f78ad106a20d1c29285710ad6158c2ba836f06d6097c199952901821934b0a87ca93470d448ae930913452b262bc840114361fbc56883510fe62b0ca1a89c68e27148484444018af2100476e8a4309d64752200c713138e15e418285ff1f46290c7de8401010212f450d834f15920cd40338fcf829220dc447836a9f7b0df41bd908b218a3c627d1c37d06f6508a200c37d06f647542008a429e1b5fdc09196509dcf045c0aa4abd90e64dba552c6ef066a225c537d197127e0c44a7349ed86fe0dec7e747139592286c19a941f111a45949c38a868af315e43898ac9066a286a389ca1b27a21ea42bc85710ad6158c2ba83310666271ca94853915a21c4c4d1c53515491c4e2bc8309157a5784a5789ed108a45dc4a595d3134515e650d8f0d0af24f4429283470e26271c3829659272e2b4453780c102aa3b9c12f953d2c353b9e1a8836d111614d48b08ee694df15c42b1837f06f63f1432e47138af2286c14e83470a4a2af403385710ac600a400f8017004a045c2de815514d603cc06089710cba099c3168fa28af315e414e8ac900ce15c42b18029002e15d454387130df629bc32c923b022e3ee2537c5710ac600a400b837f06f6148c06184410cb6045ca8d457995923c3455e837f06f615e49d98a6f0a46030c22086192a5a2a1a2bcca87138e24fc40c8a1b15924d2c4f6828f060224e4462837f06f63ef42bc8fcf8a463f16061843a8af3271c50d8ac9269627b418085710ac6196491d85790ff6438a2bcc301003e518c93087ab0af2007c01285372f593ef6564851d067e019c2b885630b7a0b2432c923b0dc63ef49ee87fb0f0e40945524f0d94362b0c7868ac91c3247a2793c819283d3c369e885352a822a92773d7f71549388629c93d092471a0c12c4067924614945648a8700ce2b0c50d8335293a38668b8941e80cf386449180670baa0df41bd892b01d20ffa70cc923150e149428184fd2c96148c2b8856b0ac615d41bd8a43070a3864a9286592476117c87c4e199246290c8ea84e309fa0df49ea946112562b4433280cd2575248e03385d502120df41bf837b07022a1c08889c7067e055407783ff1486388404f930509c51bc6a0f917126ed110e495815480cf51d4033810906fa0dfc19f80ef02aa13f4a2e4067a91a04245438111138e0cfc2de80670de214940a884430ae2158c491904b1dba1962491ca6f0ae2158c1bd93310cc23b9c79384211e6d1bc60848a870222271c19f85bd14de019c2b8856b0ac615d41bd8155018203cc50d897108863b74a92865d04ce3c32221c109150e04444e3833f0b7a29bc2758a43070a110a2dec52301860552221ca870222271c182806706f63c42033ca87291a0df41bd94dd07fe04444e3813f291a53447f482ff13da286c1a5813929ba3fbc561833f021215c42b585630aea1804a9281d103ae0b34193806708fe1dbc49688192ade25c4081c0c12305019e0848111138e0cfc7f481d1059a071417f83bb027200c41be801f06f6040c0338e191ffa3fdc7e78ff91f8a021437885bd1246110a7f4c33f0272042400f837b05920a3c7f981031fd15376a688111138e0cfc084837d06f613ac5218305218a0b243c8828f1fe642faa68c111138e04e4084837d06f653442758a430f160c1486254d1867e15c42b185751fde1394385852527a2055429b8edd018603043fe865d27b53fbe014801f09be180c1828feea91b0df41bd948ca8430d44a10548da3aa0ff45215487868e0552786cf071e06107c786547d866a5502a3ac9c702222a1a7f9c139003e2a1c23f81031fe53fbe0988feea8bf1484a2f547186820b22a31c28f06c258b285ac7170959422e84583cf07b642d2a1cc6810d9d24163768904a86b14d429c8aa515a2508619896bb2d79) (ReplayFast.packedGroup 6 0x5274575499b93fa0d44bde93170cd6266c1bd837d14b527f6bde837d06fe283451984d30a561504470916106ba52bc7e28a12923b0194bde852d123a2b64546833509a626767d58540923b14b44ce97bd155a2b741a783352e022984bb0959b123a04644fe89dd8e8a2772530c4d313da298248ec34f066a4c5c27886a30d3a247256ed7bd06f60df454c8aeb09a60d449f897612952033408c90b4955b14b4bde8ea311c2458455683352e0227b47f4499daf7a14b44cd8add204a099475188e111da457440c938323be2baa4cdc52d1336134c4ce92a2a04b5ef41a68add04ca409454f8aeb09a60cd438a502586f60dfc33593172bce0e0256ec34d2f7a2b7456c8a8d066a134c7f9d3f10e2a08dc98b4fc58a6a4f1a7d7c9ed2f353e8e2fe86cc935f51bc0ae8359135d26768b0837d06fe26bc1ae93c7295e14d44ce4f7b86ba52bc26493fc9ea723842a242e7850a0b9a7a2c52b27053c161ad92f09dc30dec1be84549dbb03041104ad18bfe1b42561c12124510e0625e91d507012ad629a84e323a92ab65758ab115570d74a574a7d81ba095a53cc5fd0da129d61bd837d23ad299e06697ae94b7037422a4a4f81c6115251dc0691c6238ac23d8e38946f3b641038e6c93e314ac28c833b131f204c3dc498980d200141038e5e892b0cac24a4981878e0f8478f47dfa3224e821fec51d08da04444c9437b86f6019215dc4bd23aa0aec1c0c4d314750dee1c089811f460dec25e84db1ef6289a1bdc7df06f614ac1fe853c93031f7c1bd89ed0cca5e6cbe647df86f627b43328981131e28dc8ea93b706ba12f44a59317108a1f7c29a8988931f26041bd852b0cca0df428b845d06ba4edc98b894b097a21140ae815b019a0464adf97fc93030dec29589ed070219941be837f276e0d744a5884502ba0334229853513024c5c28b8988930312f415d8aac92f714947734965819a50aa31ac53515690dee1c08a4314660e0452189ed14fa0df41bd86350d7a1afc35c896514b6475422e8ff3097a151407788ed103225ec11281cf219e42dc1e090c092f72a1c4c049659dba0e0231ac381148627b453e863508ba3b7452d463587021a144b2909906fa44541bd90ff0702290c4f68a7d0a2e26bc76e8a5b2caa18d41e193f11e7608cc0e3906292cb14b41c08a4313da29f428b854311da20644afc25f06dd0ff61c0866511c245741fe48818b06010497a444fae664eda1fec7d706a20d6c342898e870327b4227806507fa0e0425e837d06fe14e422987df019a220423093f1144122069f88a068fa30d3cab743fd8702113c1fe897b0fa21eac3328faf27b6019425e87ab12be22049ed801f0ac615d41bd870b22a24d9c5468a0d13e225921fec3fd089d27c6133856a92f7113c3e8897b0f5622024bdc5710ac6261432e495f92be2b644bd862d14f126de922884925ad1f4622783fd06f643fc4db8065003e15c42b185750a724f44060870b0cb23dcc89b9135084a483453c456ba6821512227c44f0ad615c434a837d06fe0dec06e892b1f8912560348222889f113c2b585710d2a0e0425e866506fa0dfc06e84530a4e14d44f8806515a2150424a88e10e2e45743e88add146625c457549f1889e1fea31ac37d06f643fc88a83c1225d113e1c086350a6a113c1dd84e293af3d14884444f8ae215ac31a844f0a6a149c27e86950702199403289d70ae2158c3fe8787068e1f2c32e8271018203dc0478a5b2daa5fea4ebc4bd13ae0d1c25e87c70eea5e6c24a49d78ad615d43aa84950a2e29f453a963514cd12561be854111c245848ae93b715ba29f424a84612229125656e8a3314fa2ad42a38461092a44e24e4c341273118d62b585710d2a0dfc1be86348fbf54d43d48ad087fb019400f87df27a21ffa1c0c37d06f63c1433283fd00ca4754527852d139223848ae8381276e0d64a3f49c9a3aa01944e485151475272626d8540936f0dfc1bd8523019610ea1c0d15d22c201941be837f070214b40ad815d276e046406697ed08a614e4a578ab487fb01948ea866506fa0dec00f83fd1392296a1fec0650a5a47541be8381276e0d744a588451192056c08c97ed07fa52bc51e43fd86fa0d74032852d02ba0334495838102b60464bf683fd14425fdc55543fd86f60df41fe80650a5a53044db837f06f603bc21d49c98c060fea4dbc0650a560df41c0835d02b60464bf68989a95e299a4c2c5210cb5054619a93b2804b0cd4278401f948600a400f802502a204bc91d852d130a28844f889c921120cc4b7549858a7214b41be837f2112210c8b088691116114c22880cd01ba19944c28ac313ae4cec4c44985936e4cec4c24ac394aa4f449104a55866256f20a8c1512a71277618193ce82a327741be837b02a229543c8942309c529568ea89e5024628f24f2c37d06f63c120a8c52d14861fb4a5b853913ba1eac0a8916111c2279475185192f392796a9a854093bb1fb439f8a430f560df41c08537204a12ec25e811915862b44a5b852d27de0546296854702b60d644c74025867e05444ee85710052007c01283610e7e0c04a3191e1051e04c48128787058e4bfc92749dd8fda00a400f812f247614e44ee879109c60df41bf837b28ba0ffa4eec53906fa0dfc1bd91d51dc229544ee91e914790546014801f21160c04097923b02a259649104151803e))) (q (ReplayFast.packedGroup 6 0x4bcc480817b0c42383414e8ed90d2e46ea1d4c7a90f5634f43918c88871f1eb43d482298b361c2a09fc04b1d4e3a0c09f81bd1cd904fe00b83cf0b5e01a471e85850baa1eb409f926d1c1a054c35086a71dbe488c76c413f879e01a471e805f00664d7201ecee51d0604fc11481c3007908a6025850f0a12152201ec04b1d4e39547418e6d045200f474c83a91d6d00f603780691c7a16142ea929d1dc6054ca0d86db11f603f48e7803d1c1d08a6025821b1d4d04fe772804b1d4e388c09f8e5511d2086e1e38eb6827f070c741404b9d06012c761813f04363b3494183f51c46383c0ec81391b95086e09f804b1d8626bc7728e8300d238f42ea85850b5a086c1148e0f007a473c47d8eb707c2372c94e815303aa17743558e6c845304fc0258ec30a1e140c46f859d113610fc10d8eb707c203bc6e5421b80d238f42c2813f00963b0c4d78ee51d06143c281821b1c4608a401e8e0f11be167444d814b087d08a642491cf11de23ec94c941b1caa3b8c0b585a1045d00f60348e3d007a1eb43d4817b27c60a74771878f24c9086e0258ec3027e26bc7728e8300d238f483284a70aba4ccc46f8ee31c1e506c8e993e2827f11046e5813f00d238f474c85910082012c761821b1cda08a476692831c46016c0429473103e081c8d48ed92432105c0258ec31d061e5c2e187af0f52164c30281c50c0e198434b8e551dbe07fc43542298882372c75b821b1cda04fc0348e3d1d321644020804b1d8626bc77285ad09461aac8c58e55120224c494684a7010a016c711421b9d6e04fc1148de70882372c09f80691c7a3a642c88041135e3b9474181bd03ae395476685bb0436105c70d92f51bfa1a7c2268ede843726bc7728e83037a39542dd81d71d9a04fc74c804b1d861ebc3d4899b083e3b6410d943f0cc241942cd8e2302a60e3a4cdc0691c7a164402087a92346345497a81ff0d2e18ac32f8ed884533adc74c80691c7a1ebc28785030f52028421082290876468c0ff82810e261982220c13f1d323a0c75b83a903aa39b21d4c0691c7a24341d4413f9d3204fc76683d31d6d04fe74c813f1b960f5475b413f83b23a0a025c9af1dca142419283290a1a12f409f8e990096388c25a84931262395417e82db19020f5c1ec8ecd07e6372a025c13f1d32110400b807d135e3b9409f804b1d9a170c3d787ad133627f42bd499b9d321654771876508f617e468f404b80d238f474c80411d061eb43d485ad0ece0f5c21b885d240e3b8c70788fb057e03f436e804b2e3a08a209fc9ed0b863b344f289af13da17442e1899b00fa01a471e8ecd0b0a39547729447027e23ec47c8dcb239e23bc503499b9dca3b343b38e55097a142419283290a1a388c25a82fd09260b6c655813b13361e624f6c4bd135e3b940348e3d0a1214344f68ecd0b0a2804a2388f911de283471184b5253224c472a4a0d935e3b944f68ecd00d238f42c28a01288e23e447788fb239e3a0c03e8a071b9600cc46e813f1caa05ac11781bd0b3a28da09fc0691c7a3b947668585288e23e447785ad00ba04fc98596011c1d281e74180691c7a070c72a81d51cda46cc9b88dfd01c6379a500c9ed13ca3b324f6c017097a26bc74187af0f5a14242868597248e15ec1dc84b513fa07644f649fd804e3a0c51f84db149627e6181812e935f3a0c0cc88051c4626bc7668ec31d06076409e8dca93db372c1ef8eb6935f3a0c0cc8ec3135e27961ee8eb6935f3a0c4d78dcb038639540348e3d0b0a2794b3888fb239e03d473680ef26e2379a4f2ce83100a388c0cc8ec30f521d843b48ee302764b0c70749af900a388c7418199027a3b0a4cdd29b1c1d0ea60778de6873b171c3d687ab12821d7c24683a907960e74766444187a23ada114ce991db201a471e832b0a1e0c7c2818de704521104105976a92e30ed4256491d864e0c741624813840a4db2389c65f0b3a10ea31ac7a90f561e443fb45e58f521eac2f240b5802e02d4bc14575802e02ec81542bbaf420aea2b8c0170b3e51221c6c035071a02122b1c01325010e0666c8d5b1876352ca108d5686ff005cbb694ee86fb0df41bf8f71083e3db21bfc423084a43d21bed1211eea108488142bb99ca130c677406589a62d92014c1610b2201049c6402586a214ac28c8024803f45848ae854726064e2200bc01f00ca290c00b97bd1dc20aec06680dd0a5a3afc4709161135d005e9e8801707762ad200bc01f0052005c1a3852506fa56c408b8a7502a90df69e8837d06fe28021bec0651526007c29687132f361504470916127a20df41bfc53509ca27921bec4eb0a6a0e0215dc2bb15250dee1a8833506d5007e1be837b0ae2158c2ba8065003e2a4c1bf87ff0e1618d45108a27145a27b437686592bb6281a31ac01f102627b431a48138a2a2b64569949d0a5a204a31ac515069e566c4b8976113f2048c3388ab086ff38841bd437d86f628345468065003e0d3c5498faf13da5d844b8812315322a0429b93d086f7019448e837b141a28cc28a84d30a561504470916127a20d74a57853514250dee48e806527a23ebc1bd8a9f09a60d3cbb081230c690dee032852d06fe23848b0837b06fa1154066946e870347544f297f714790dfe1bd837f29760e04af38ea2923b01944fe891d15265ef4296854111c64594530899b29122b62530cae7153e) (q (ReplayFast.packedGroup 6 0x382c2f18901251a38441c54091802e01a471585850d561eb43d487ab027e02446dc83e10066128c9b588dd1c863a1c42691cf02d61744117886d117623ec31e859b04da178c69a8d3708d23a4c3b4948881230cac12f831f00d204fc11086ab02a63a440e18e4301c602446f741538656097c18f806904421ae410d81c302a5086e3d487ab018a29220a9ce4300d238ac2c2825f06560c941168253089a3a1cbee9746827f1aac09f8db90436097c195832516921ae40e18e911c86095411a8af2827f01a471583e100662d2446e86b9239e3a4447d85ab1c1900fe12f804b007a01a4195850f063e140c3d487ab044610e401f8e891c563a3474786ab02c2162c10381530b4e1e241c78b4d169e2d044ac8b4b0c3e108c6ea813f03be36e410c80331d2a23742d68719287904fe0e1813e871f086c74641539d1a054c10dc28d0395054e00b8e8d00d238ac74782070b163a2435585030a1e10e4195825f063e088c3d787ad16822d244ab84230d9a15ecb398dd5247e04fe0718e432e4e37ba01fc5030a1e10e412f804b007a01a409f8589007e169c10d838f0d4e0f040028eb3131201040a988dd2fba473c372963e8783005c1c786a704be01a43d787ad083e0f4c6888153146a1b3471c857b1046171c7188e3b0f2a1d8c689438f802e01a4195825f063e088c3d787ad1c663ab4103841f0d522d045ab895d077a1b34704857a8437005c281850f087201a4195825f063e088c3d787ad0b5215ec10d8e331d5a081c20f895c843705ac2d685b1071e391c20f8a34807f00f4025813f0a06143c21c80690656097c18f82230f12086c01f85ad0b620e3c1ce841f1682081c71d82191c490e7675a82191c8d0e3e1e997dd0396066475a421b807a01a4195825f063e088c0258e331d5a081c20f8b41042f0f441468eb8807f1624034825f0d4e00fc1e083d307b600144c48dbd00822374424884d11de242c10b84251bb2038c6f987a70386391a10bc25f13124c3c0e187d30f4e391a01fc6a70b1201a40a98005083e01a43d492f5007e4b0c6ff41538d4e1624020820725b104fe03487a91d5e38d476286ab008216441e9813f0f12054c8c588fb239e05ec14e866282a716b42d884350432393209fc0171d8a01a43d787ad0b4e3b4409f85a90b6215ec0b58e4c827f01a471a859100821ea48c5843711f63aec8d491cf026a1e544fa817b0dea34e2025c1c5009501ae1048dcc809700f43c987a90f56054c09f828d0f2601a4195831f064a1ea43d581d903ae012c12a8223073a085c6e28ebd1d623b3c03583df0d52255c1c78b48842f01a41fa821b1c6239246df82171d750fd603480051c8e3abc10382350d3a0fd210dc0690d46086c6d98db11b8608d410383f595fa253c1c7421b80d20f7c10d8e4d1c6a08d42db805d07534cac9ac421b8d46143c28183a91286165c2fa84392e16086a1d4c06912ae264410382351c490e760eb81d900d21eac7308e3f1cbe389c7338db51cca16dc02e83df006618242c5869b266e37ac03c892f091a0e744028e6b07520fd422087650e4639a452b859512851106525838f1a650fd60b1930b13b6322c64388550e324bca1d4c1d703b236d402e87ad0f520b4417f930b2d2a216473488d925cd0e76bdb8e60871f17d44a1421b80d2390c7478db91c563a4410bc207114d054e01e87930f521eacbe5813f8d7a1fda035c0691c6e081c767404b8f261b043fb403d80963a9c035803d1d9a3a0c0ec8dcb07923ada035c03d1d9a3a0c03581c51ca901ae00b8e8300963a9c01e8ecd00d6086c3d787ad0f5604fc76f85bf03ae39b40a9857b042e295a10dc7810f2e3b942478ec2842f12343d687ab0eaa4104525415380d238f42cb85931d3226dc76c413f80961994be54135808246a48e789f50df605ea035c03d1d9a012c7538e8300d238f40e281d91caa372c921803311562094a26403d80963a9c0348e3d0b0a00f476183cb00d63b942478767033901ae0358edf00963a9c01e8ec31d0604d410c8e5500963a9c0358edf00d238f42c2813e826b0f2c2d780691c7a16143b087770bc23b8c47d88f9239e484c9f1916d1f32383c7118dfd01fa0bb403a86db026a395424681c32896372a035c04b1d4e00f476183cb0b5e3a0c3d685090f5614340358e550b96054c49082eb03861ddc3af8dcb1dc61234a2592b511e9054e00b87ad0f5e012c753803d1d8601ac72a923f0796175474185090f52143477284b1091e1d9c6948d270f321c1c37185a11856346474c847908fa465c1428303190101ae1e580691c7a161403581531dca511c95a85b882a701ac0348e3d079616bc2c285c724661d84b3883f711f20b44909839c807b012c753821b02a6372c741803d0f06086472a80691c7a16140258ea72466171c76f944f122239b40758dfc82a73a0c01e8783043239540258ea700d238f42c283cf2466171c76f813fa9023ada01ec04b1d4e00f46e583cf00d238f40198ee50b5e16142ea837502c21ea43d5813f1caa085c936876102a60ea4168838f1efe37b476c885525d21c8438d91cf0ab634f431088dc8753012c75383cf00d238f401985af0b0a1eac1d484410e520fd4a259215242111066f6872119150fd60ff85d502a61d841e780691c7a00cc2d7858506ea05843d487290e3a512c45288a9239e) (ReplayFast.packedGroup 6 0x1249ad803f00020124287850301de10fc1cd402d8dca3aca000c25f007e0244025803d00d201fc03581530002001481d8e331c6a36c4716805f286e00b41d3400184be01a43d581cb013e2d3c0ef820111f623e48e7921311ba000401992b11b7508061008eaf1d361a9c2d78e0c84031aac6d785e31c1a1d8438f82191d49072e7568ec51b823a742c583c91095054e12f80910f5e1ea42ce865b0d725f2a035c25f012201a43d787a900d61674273865b0d2e1ae40a980051b6238b46e693431c6d054e1028ddd1b564dac6eb406b84be01a4114815300d638d47628e9f0d564daa035c15300d6013c03482070d5238cc716805f074d01fe01f804b007a01a40e5820102a601fc71982071d89054e0348db1040e370a03fc25f007a012c01f81cb040208a4355821700d20f840a98e350b0a00cc10184a31c9a01fc07283e11c9a01a471a80330b0a00f43d7832b0f565fbc6fb96131c220a3476a881f251a333475d8c85239e2404a2382df02f501fe2e8893100fe1424286826d0d99054e12f822907c21aac034820703be08a403487a902d601fc2e8822f0b4238e40a987610ec6086471d41538bc623f445d84650c6634d469c882f02a508a64c48eae8403072c1d1825f00d208a413480051d5e36f42c280330d4e237442491cf11de23ec1008e4702d608bc2d08eb30dca17742d683f484d308a412f809103960b2c3558269089a1b345a483dd0bca36fa134c22904be02440e582cb071e24c42e8807f04d10e3e12f838d80d2077a134c0172fde1ebc3d6923f0b42371c3ab838d04d2470a1c6c6ab04be08b4417923716f20f743ca8dbe84d31424286826885971aac12f80690a1214341f08b4903be1b3403f89310ba209b634291c304d30a3417582e9096908a610b81cb00d238cc7568ec51b821aa42c580332422212442688ef121621b4134822d25a2105c9878ec7089a17246fa85511c9601fc8e183032129085e0e5825f0122143c281843f00d6085c7568ec51bba1aa42118b5728661b3210bc1cb00d6140c287843f04be024403482170452370c6d5842304da25742d0822f03bd08a6355825f07c208a2136c6ab00d6140c287843f04be01a411483e107ba370c6e38dbf08461d5c3ca8b5880d701a4136806b1c6909b610382051bbd08a6a198de4842f0e8c12f8069000a3abc6de8dd90b161a9c9b888131092473c11688ef11f60804723816b00fe17448e1822f060616841ce8eb30b5a4112100c05d1be1072e12f809100d21ebc3d687a90b3a196c33097b103bd0246034832b063e08842738494807f012c03480911c663ab47468591007e07fc0e58dc107aa51cc425805700b2016c02e8e9d1bea387472582e90ba2514a0e5c32b04be0c7c03480ef044100fe02580911d1a3ab401e82170096024474680691c663ab401f803d0f5e1ea414681cb1d8e1a8c11482010cc2105c9a2889d11765162100c04b1d7201a4719859100821e843d487ab0b36191c76492a908f6228446b8d0d1a42348c408820104064e840bd893305424f042a78d1f06ae0c0c63f42299d721ebc3d482cb1d9211ec68e41cb9d5a0a3475c80691c6624346ee825f0f5e1ea43d586b92a46197c16584171d92086c23d8dc103be0e3412880591be9024601f825f007a01a43d787a90122001474480410b2209b475885ab0d420f040e59335110223ec20b91cf0cc205ec2cd8eb3278210dc09a838b1d55072e12f8069000a09b475886a10b563a24bee81cb07b61e546de822926e20e3c6ec422980d200142c887ad0f52473c47d85dd0dca08a475943c18d4201a40028e89008207fc46e884d239e21b447d933507b636f40e18e47046a09a2136ce8900d200143d787a90f561ae41368dbd07b60f040ff865f2a460b2c20b822d1d664d1444c91a911de23ec8cd941b07eb3ad43be839c87830f6c35c8069000a01043d787a90f56468c46e84171092213c8e78a490cb223bc44f88fb045a166c8cd8eb325de506c7558795073909b610d813f80d20cac287831f0a061ea41e04091807e097c01e80690656143c18f85030f52024409f826d0d72086c1e0c43b28a9086e19583250436038c0e1825284371ea43d5821b2a4509b61e9826d01de0f02136c26d0b560f4c2c1806907ea38e41468e3114761da48d281c3123638921fac7ad0f521e24114426d8b560f4c35587af0f5224344408e0d082e23ec8e7947b03fe19842cd826d071f038cbf7426d8b0601048e7817b235227d428785090a061ea42868de3026a10dc37a838b1bb504fe01e803f01220f4c2c186ab04be01a43d7832b0a1e0c7c28187a9027e10ec110943f0cc2197c2cd86b9071e00d425183c10b564cd499091db11f637346f18dd71b9e473c03f826d02f50f060348e37121a37821c7cdc500d236c402085830f5e1ea42d59335110223ec20b91a9239e27d4a3d817b03fe19842cd8dc7026a10dc37a8dbf07171e5469c413f807e00f43d487ab0ff61ae409f426da35227d428785090f5204d437a8d39273e054e18191c2827f143c284947681231aac0348e2b0b0a02441028dd5027e390c0a98db907c200cc25141539c8601a4715858502a65c9c0718dee82a7072c07185e50d725fba09fc0691c5602441028dd5027e03bc6dc413f82d601a471586ab26d63a1c117859b00d238ac01983e1051a)))) (q (q (ReplayFast.packedGroup 6 0x1fc2fa87f680ff005c03487af0f5a5dd42bd85c503b501ae0348e291cfa0a8c702404b8b26012a02fc02d007a143c28487a90f56017c3fa86bd2885017e3d487ab0bfe1fea025c6c10cb500fe2f7932e805b000473b400ba3ce1cbc9af400780ba4d62000c03d00d21eac000802d000e16142bf82011c4e208471a4007807e00f4000806b0096072c003802d012a002c16880690f42017c03f88fb11f2473c477921323360d4c04f8e3b006605ec46e829d050a5bd443c830705c204f43ca8ec0813f01a43d5877d01d61d6424692431c5a00cc934407f8b621ea43d5807e80bf00b401e800100d6012c0e58007007e025400585b10f521eac02f88fb00ff177c04f967080bf039c03f802d007a0004035804b0396001c01f8095001616c40b191cf00be4bca073c03d000201ac02581cb000e00b401f809500160b543d487ab14b2294c3918a4d060a26e4b668a3880ff00f4000806b0096072c003802d007e025400582d505b216c43d087a90f561b5438e872b0bc234ec69e88f90f1223bc76d8cd3233608ec19a893506d1017e01e800100d6012c0e58007005a00fc04a800b05aa0b6403f80690f421ea43d5805f1a7a077c669833506d2222c0738b4f04de2f240f7854e81cf07b42a7405f8b6201a43d087230bc223e448088ef251a466c33681ef1d6238dc019817b11ba384419b883080170b4403487a90f5638947238e4f1c7e05842c2869f027e16ac706800b00be23ec72280eb1ca6039c97986091c9a1b143fd40e78f561b5438e872b1ca21e2469d4095807e00b4003803d0096000403581cb00d21ea43d580951c6e393c2c285b100ba0fdc985876111de1fdc47c86971c19025601f802d000e000401e80690f521eac2d5809500ba04d498580f111de389c0028e3b11f21a7c3be946d0fee1b1471a4095805a16ac01f800700d6000401e80690f5e143c28187a91c4a391c71f80330d3e383447d8901239e4a3446e8e1103fe039c6e78179012a3932073c06b1bd200040738e3e827f01a471280330b561a7c9b241358b5601a43d5805d261623bc47c941b01e2389c0028e390d3e2084a368e3481e316ac98588ef11f21ea43d585851c1a0fdc04fc6970ec21fda01fc07f005a001c01e804b000201ac0e580691b6a36f46d98dc51b6216c434f85851c1a23ec8e7803f1b5a039c04f40eb8efa1cb204fc0691b621ebc28785030f5236ac01c817911ba370c0ff80958d8a1c4c32d407f805a001c01e804b000201ac0e580e901ea01a471f8e5f1c4e399c6f580950b0a00fe11f8063254900b6000804b1cc604fc02580011cc600f403581cb1d8e01a47198e4b000e00cc99b80ed1be9001e01e804b0002001c731828d02a5001e0358001009600f4003802d026a397c1ee8e60805b1d840e5803f00fe00b410c809f07c20f4c6dc409f9bf236f2016c09f01d60f8401640eb8eae371a01fc7611cbe00fc1e981991cb639ac10c87631cd101fe287850901d6115a003c06b0002012c01e8203000e391c1f081d51b65001e01e804b000201ac10180690f521eac2d88007000a161403f87f70d2e1b142ee8eaf11f623e48e788ef02f237640788dbd00ba00cc985817b05a24732003c03d009600040358203000e01fe3ca8134800f00f4025800100d6080c09a80070332075403f4007807a012c000806b04060f8400381d51b91001e01e804b000201ac10183d307c2001c10c81d51b7108663d687a92eb9001e01e804b000201ac10187ab0f521fdc36281cb040207546e386d50b62058c03487a10f521eac6e28db11b86182417d88fb11f2473c97988ef000e002c5728a2515c223740bd819b0f9e0cd41b482a1042f5bd44464203839601a471f8e5f1c4e00fc2d8809507ba16142ee8e6111f21e540cc88ef1cd64a644298e128397072c7318e5f04060f7410b42038396080a10bc28d1cc1080e84a8e6300d2389c2c28e3f0b621d843c4877d0bc239a473588fb11f2473c47793e32532380c70980fd071a01bc4fc41cb8f521eac35f87f70bca1d843c4877d01ea03b40e5420180d216142c08e388397143c284845300d21ebc3d585c90d2a08b40a981cb040237246d88dad1b6616b42c280631185080610085850066085c47c820311de466c7234217ace217842d68e52840723e448088ef251a466c7088de8840301a47128e391c76466c918941a839701a47198e4b1d9637d42dd8063075237020a9c1351d5a3ae41ef813f81ea370209ac0f51ba20f841f18eaa80d70004025803d00d604d435f8186826b398c1468017026a1eb43d7923f0afa398409f906903860ba4bdc413f9cbe39846f583dd00d2389c0e18db50066384494689010bc6511c3b082191cd504d600b80691c4e397c3d687af247e1eac34b86a52c26399412892230b3a37ac7348e5b027e0f4c020821b1b6a0a347088e610aae207a035c001009601ac0de97911cc501ae01e804b000206f40354091ae9a2232035d7cb00d2389c0b08e671cc616ac2c28e5f00d605ac3d4822f038638346da88fb239e0244019817b1cb616842ce8e691cca1b343048d35148e5b12048c0691c4e383447d91cf0b0a1ea402092f5083e39940bd859b1cd24f042ed813507163982035c1bd00d501fe04f8ead1b820f2474e406b9cc6397c1f081c31b6900fe7318e5f078e3972000c03f0002) (q (ReplayFast.packedGroup 6 0x327c269852d072e23b440c88e322ca14542e78ba32e1a477c30c826120962c9a2e8cc770b9e2e8c1a68cb11f02224c4648c9f0a2a134c75f45cf98ee03741a785cf06320c7419f8c0f04ea09643498cbd2d9e222c7c045cf98ee32c41a785b908ea27bc2e7801300361744607809d193e046428a84d32ec1174613a80dd0b7203dc06e8c77069e32c413a85d10bb632f42dc8081011e321426c954119523f3ca5c8109235d176e2dc8cb118ee176c040808f190a13647c08fcf1126042446481550a2652ea2edc5b901ed17462dc8c7706660cc4593919f181d173e13a85b908ea03744f785cf0056022c07b45cf84ea03742dc85c9810e03da2dcc5b91962145c0618c928b7332c42968c77069e030459380c301de324c7de8ca90b72150c2a0845d097a136c6428cb90c065b222dccc7706663eaa2dbc6330aad16be28d963c8b1756fc22a81190cca49ea2c4c2611251161626485408b07137c93c457f8a520e5a242c6f5090915ee010801b073515c63a6874700d5156621785408aaf0cd49a845518a4a152632b80cb256d11069ee8441295d14be39e86fd043a128a281c49f0909037e0f891bf04e2094c8c68571044102de0f880b701be4ed2273c385084d128e29b87e288fb14949ed93df084a5cda23cc34f08cb59440ad444b824657fa220c8c510810876346868700d5002e1ea800a8427084c10e832c887340e493c4437806a0f5402e94308153024c0549368830f159c180828f0ad215740c34425868a5bb4a6791ab0c8201aa1fac5c72356183404a43c18c1a172403543978a2a1502064c397019210ea1d5c33522ce45c49a543a988da14a424b43a78a72104c3438456873b1d6c9278754809f013c94b83a10b421f2a00bc01708950e6e00b978e871f005ca82438d802e580a1c5c0172f2d027600b809c86af005c84e4329802e547a192c0172a950bc600b91f685cf005cb6c42e5802e5b8a16fc0170de50b6600b966285ab005c34542d3802e53ba165c0172c1d0a8e00b92fa8543005ca66428d802e5252136c0172c2109a600b933e84a3005c1694249802e4a4a117c0172a6508a600b95a88437005ca764219802e4e2a101c01725c9080600b92b283db005ca2441cb802e488a0cec017291d066600b863c830f005ca6b417b802e4fb20bcc0170cf105de00b874282c7005ca094153802e501a09fc017283104d600b940481e3005c9c040eb802e4b3a073c0172495027e00b923e812b005c8fa406b802e15ea015c0170055012e29b873d0fc500fe13c8256807b16b42c090448003000401f40338a3214ac4c7402d81de0552000c033005a1754000806900d60792019c03d000200b401987a90096143c28487ab0ff61afc228406b807a0004016803300960eaa02fc51d1325012e0b585d500d20cac18f83250a061ea419485d1045e24c483284a505ee0e94025805f0d0a09240f280ef243e088432f85a700920e6a02fc5d112620ca41929065094a0bdc1d2832b064a1ea43d5942d04ee1fea025c3291262129419285d120ca0bdc1d2816b045e1ea43d587870b36012c02f82770fed017e366976e80970ca449884a5064a174483282f7074a1a14bb74033812a000401f816b01ce08bc2d08033005a012c0348329063e0b1c2ea805f0f3a30c403580530a1a24c428492590969017e0168001012a00fc0b580e7045e1684025809f006620140b5822f0b3a017c07588fb239e385c09e8e791b6e05e417840eb82d608bc2be85e10bc616ac34b8e791cf61a9c0c38e5881cf000402f8017005a1614000803f01ce00cc3d687af02d6025407585a10af6173c04f8e811ce2123c0ce40eb802e00b42c28001007e039c04f8095006605ac0c985d500d21ebc3d6831f0a121eac194850d058e03ac2ce857b0b52173c2f084b10f3a23e46938d3b1862484c29781a71ce245b4643848f06ae0b9a075c0011cf200040168585007e039c01980eb1ce201ac93688fb239e05e40a58dd281d701a4194831f00020b1c0168585007e039c01985d518621e7438b80eb02ee2c248e7849504fa23ec0c3926d0ab23a82075c7ab006630d41038c2d182e14ac1a883712711027e0008e74812b000473a8033007e00b4000809500be39bc0738e710b5e1614172926d10ba36dc47d88f91c0a027c909893681cf1eb428487ab0a1a1d844908902813f03f402286dc812b00040348e29007e05ac1178033005a000401e80950afa39bc020809f01ce1b1435f8e791ce639ec20f85ab25e9039e020809f0afa1ea469a81871cf616ac21b918b25ea39f447d859b239e39e4319947a813f1a5c0c38e7b0b561a6421b8e790b3639f204ac033005a000473780951cb239cc48682f0812b175403481e4807f00b42ea800100d200fc0f0404b8e1a39d201fc0f5000201a401685d503b900ce000802d1cea0f74739402d807e03d40008db7005a00f401f86c70c6a00040348e29005a00fc01e80010382025404f80e71cea170c01986c71cfa390402e804b103e0212025c0170b1e1ebc3d687a92352473c95492111cde07fc2cb804b0af639e4522862b14a1039e0198e711c825ed496e409f805a00fc01e86c70f521eac3c287f6812b000473a83df1ce5017e0348e28807f00b402f803e80ff005cbba95ea807f1eb400087af00fe005cbba803e80ff1ea401e80010f56) (ReplayFast.packedGroup 6 0x1da6199834f02d61bcc1a385250f961864a0f85e111162234090916122ba27cc0ae82ff06c20d7c4e58ae3134e1e949db826103d208fc106905682df20841a7816f0ed1212e29684db106314642a04769802a009c08b82f310220c1c41088310eae1da4425975313762a0c28c977d1f01212e4e68111152920c60b5816927be1bcc1a385250f960d840aa87fd01de1b040ef476982d605b40b487571f4a3e6c3b4975312f2099c130820715aa26a47dc8fbf0d720d7c12a476993762a0c54a8519154905be410834f05e60074013816f02d20bfc19f812f059a04243b488310242212c5418a9509b646f2425c34f2ea6135c562852d08f120c64ef975313ed1da69ef86f30ed2254c4f489df066614b426d8fab072d1da609088310fde1f741b1876906de3f8c7f2888f0eca593a418d465159a2a6c26d88258a2a566a411c4cd1e19208640882f3142e14b451184db104228a428c959b0a82274c47182ff22ca225c4d948219446136c0b58015004e1bcc1a48a090a2a566ca1589d305fe0d841af89b3022e28bc4c686f502224c5c11f8f9c902708fc11b905290230bcc181881113a6285c296920322c2238429687551411204617983050f9e0c0c3c187f70a5a507c44988c90eaa277a3fbc2f3060a1f3c18187830fa756f4445916129651f3e198833312a11e0e4e189e9069e0cc47c082852a820484b45888b15421784566873d09ee08e442b899e8eb704840a2475589a60e5a254c76b262a0dba1b8c97709ae2582179d77505e60dc404789fe86e312a43ad82f306e25dd4b61856d0aca05ac04780ef01d21814525878304c2264401f87550d062764a328a568f0705ac0b490511eba59b47c180930d6e408483b44a98eb60bcc1b897752d8615b42b2816b02d2023c07780e90c0a12a44c8826120a259b47c1823f0d6e41da254c16b02da15dc01f8ed50d0625021b8d775011e255a179c75b2eea0204b6182f312aa25dc26e83710e2e175425481210246254c4b38751102625f2254c7170baa5a640a3437186e2051c41991610a8e25b21b8c16b0232048417c895285e70bcc3e7833302325dd400e83bb01d202040b5816d004e05bc098812f1daa1e0c17a8717100a12a43a8834f0fa609843fb837115c51fde26e90708f070d841a483330f0609843e9c9ad0a6617823c1c34906661e0c57184dd2a4e0d9a3c1c3490f051f3e17981192eea00741dd80e9010205ac0b6802702de288c26e8131025e3b544c687cf05ea0d8451795192d191f3e1ac81190e2e20143a88a2f06e314ccb4688451296569422a42f3aeea03a407780812d8605ac0b482f305f21fdc0b582f9077605a4199837109ba1f4c3e7812102d21f4c199816b05f215b42b28605069e048c4f185371f9e1a0448981090fd60c640aa47cf869e04844fd8fcf021227a4a4489f70dcb1494a43437182d60be40b4881085e75dd407480ef2d8617540b5816d02de1c5c3e78ed505e61b943a883491042208c5718371134d208e19984dd0f431e841b548218e2e17545118a2f09ba204e4a394bc8f9f1c5c0b487cf0fef1fdc4e947cf82d21f3c408c9f30fef04843e947cf866613743e747d39faa3f0c1028f4e8f9f1db4793892c8f434c543b64783af465a321b8c26106e252f23add7752d8605ac00a816d004e05a42ff875b0f0a1e0c3b480ef01d2094c18c97d906c61e823c1d6c30c061d6c3bc85ff003a009c3c1812f2d861d6c3bc85ff0f0a5dd4077816b002a009c0b7816905ea0c64bec83610f4325ec3fd478382d60be416d878313b227a4231906e8f0705ac17c82db13dd1d6eb6186030bfe5dd42b9856502d203bc074875b20f64f7c32d90d521c640c47c48dfb1ed51d6e3b980e901de15cc2b2816b02da0074013816f02d21d6c18c834704a60bd432d8769025e0b6cb3689528eb715cc2b287830ebe196c3ad93fb0eed1d7e00a802712f51d6e2b9856502d2196c9fd875f0eb518f650b8a1f0c7a280a3c1c5730aca1c1432d93fb0eee1e0c50b8a29143e280c296833b2e011e0e3af878115aa2ae45448a4514e2134c22e88da8f03099c857477792aa25e44b6897312ba0cd431e47698ed2253c4c6826713491da63b4895504ca25ca3b4c26104c6287a16dd0791faa0b6c828476789b6566a3b1c7d70d36150a3afc75f15aa18b453b475f8c6618ac53847578eae2b7c4e686f515291d5e3ab89bb0dda272a3add02f20ea08147b447578dde1bec547475582d605bc81b474392e64e845384127824e45ba397c2852d991cb618186030f391cae1a8871b8e1a4e1a389c4d5070a11ac241470d927e20647c046f38f520d1c8c746e58ada05ac2bb816f05e60be41b087548dbb222c27691d08db71ff48d546c7aa7e0dba30bc75110ad0c7631c86c70fd213f428391ab063a185a363c319064646ac28086168d8b086c8f246bf8e9a128a35ec6830fd51a2eba195cc8cf3067c8f0463d8a5a5c020f6c25903da094a31ad27f1e1646747918f1e8c0f14d41d6870e8bcb1304b0c45e1a8d6056a2efc7a30a3a21ba2edc4f9090517460fc907c8b9f134c296842f86de10bc1cb45b998ee32c464f84d30a5a0e5c476881906de174460785b9067e176c65d852502aa044c08a8c771962327c26985cf17460d3428a942b019a097c1308b272306172407345db98ee32c42dc85d1181e))) (q (ReplayFast.packedGroup 6 0x876005821c8a5f002c2b843f580160fd2212c00b084911f6005847c8a13002c29741878016061a21ec00b0ae902d600580b486ff002c1bf40178016005a1c6c00b07190e2e005838a813b002c04e443780161b7a192c00b064910ce005891a85e3002c17841cd80160732173c00b05cd0b9600582e485bf002c16f42d980160b6216ac00b05a90b4e00582d28597002c16542a380160a8a150c00b05410a36005828c84db002c1364269801609a2114c00b0451086e005821a8497002c490421980160862100c00b04010666005819882f7002c0bd4179801605e20bbc00b02ed058e005816282a7002c0a9413f801604fa09ac00b026903c600580f081d7002c075420b801623aa04ac00b012901ae005806a8057002c015416b8c325582011c13b1fa9002e0058881004505a61ad9168815723843aa4027a406458c8aa401d8a2e48a200ac8192add002e2b985650502007407a80f301da09ec13a80150016092c32e400b84be05ac0b4843d0156009c5388a0312ba265c199834d06da222c432820b20d6002c827420b83d2189c34d82430866082c77e8437206910ce7ac8ee910ba3dba013c43d02d2263c4c9800b0846107c7b7400b9f2e3d247bc910d00c6002a00ac565002a009c1d043eb9ed6435421190e2804f18f413d85650ae60a0432d843301da09d407a801d002a4c7428483eb004d14262b9856d13461c3a013c0270aee181c23b87a9081a1594bc385110a721bcc18c83650f8e0bfc1818710849726148e440ab9ee600147c890ff226a024c2c8820b26ae02aa0b6d10913ae44bc1ed8f3a803b03cc0b687430a42472495b840d01ea0a042b9856d003a09d43bb824b01da115c28482b30a720fac3fe836506065e1a3bbc74302da148495b87a90f82463a3a1c27b02da15942b982810cb618f606195c082db09ec140816d0e8628a44aa833b0c791d0e0b68f850502097c1a7877706da2234449916511921d0c4088a77158a25ee29694c0902325f49a747438e862b520b6c0ed050205b44d287ed133e03d412f85730ada05ac0b4894f0de60d1c4c486e3049603cc22a86e5298e21540f085d526920eb41f785730ada15942bb897b142e54a4199881092f72974ba1837d14062574199897a934b0a044cf80f5129e1ff40b581690f1257620b6c99f02da05a41a292da933f15cc2b2827b0cb914262b9856d08aa1c3c12585090a7238bc8c7499382d6264a4cdc51f0aad264e83590631eb6082c211895c93230cec9d0863324e1263e0028f590846413a4c6d155024255224c4c7ab06c2463a4bec5192a1525ee1be8715140525e6340958692ef048436e4967a2ba4584299896702b525ce08c964492db14642ab4967a6a652f2070c1a101c2095a4b0c5210f9503e6368860d0da5011e2ff827703c6011c0ee406181f2018440040d380c2024c0694959852a4ef24abc739052e0bda4a9c273231925463778f950f69253e1a397d08dbb0d3cab786dd269d037e1af81f104a606ac3d4834501be5a7c07840df868a1ea41af81f123c6037a4a3c0cd023256fa4a1c5370e7a1fb41b187e692830cd441f916122ca222c470970d06da1aa42a149379f5a04e478b490d8c96163216cc30105b12166130890c8a0f141c42c43a9897e0ea2109c0690425032629180c88bcb0d542f24935866255022d5c3d323b10bee2d582fa92070d7c48148dd84c6237244cc27f11310c763f7831c8d7b1adc8cc457b86c61af2009c0130af51256180946282bf14cc0af422f864608ba18fc31f09291f661ad87d8841b0cdc10649218f52564a48dc7a92df10c4618896a292230d8cb3c42d986be0b62151c535054524361a693d292170e64a69438d85420e32481c27528f11ed619b87b491f30cc48c448f586aa5bea173c36105cd23a62c996f091bb0cecaae4229860208a246dc0391eed230e1aa95ce84db0d84136422f865608ba455c5370ae21f9a454c2970dc1229e29a9688914b1fbcac248a183e2539244ed4f90a812266062959c912b1ea4b74488182d205b4436487986c60cb2436c3431db9131e263941e90d751bc11b93b68eeb1dd43f140ab807202ac908485d8b2210da3fbc2650fed21662858445096110e61d6843890ab0afc18348538bb21e823fbc533112a4e0a3e7c66b24f51e36b3793b68f0714647de475f84be088233cc2ff0cf11bc613f9158898f222c8b0915d0ed10dc619a941e85e70cd470c88968573469c263416f8e360c44b66402382d605a4179816f0dc6008c18283030f1a1e3c0ef808f01de0ae41b886f1069e1f3c1b5888d22ca3c243fb89f68de3009c00e812f02d225544e989ff024213647a88fc9040a3f721b8c783142d0ae61a3875e804705bc2b285770e2205bc17982ff057e0ae42de80231446274c50b8a0309b604841aa85172ec1008e179816f05720afc2de82ff0dc6005400e802700460dc47c2885312da2b143788a6a90a70d3c1b5888b111a45848b28f0913ee2086296920286e30bcc0b782b9057e0bfc371816b02d214940aa80ef03be1754408833312a625b44b08371104920461a7836b1116223c8b0881510222afca5989f290231dbc26d84d71505179609085e48ed351bcb3e93b68eaf13441cb416f90422044179816f12ee0ccc1a78abf0a5a1da456f8519283e1784446812122ca27ccadb82ff0ead) (q (ReplayFast.packedGroup 6 0x3bc20282b292eb134c54b496f89a6136c5484897912e0c3a465c3350a3229bc78448978a321e8c1bc83770a5a221444583711113134c505484786f20ddc899835d135d0e56b8383fb072a0a82187c30f1196211c3d285191365211e18788cb0f4a211c44b88891365225e18788cb112e14ac3d28a970a2a262244bc30f119614ac44b8109134626944b7896381860d4429285350aa2103495b96af2392258ca4c8a8b075a25d4ab749ad80a64a6c9ad894e934b042429589a512de297a4d2c5171385268e44b8109061e232c295896f1415225e1a3830f11961e9444b89a30b7a281244bc9a5061e232c29589ad112d26ae07282a2934b0d1c2de49a38a2e26ca4b7c37306f21454945839691970c3c42388cb1545243e487873091a703cc36687bd0da1232e50c8a85116e2b1c3d4835d0a66232ca0f836f1f020ccc4e2896f01821b940848479024227ac8bb89a104ca2aec32695a291970d7429987a506f20ddc445916122ba2214a3787d72aca26e245bc53306f20ddc1b885df111920c608c84ba90134a5c4a74447888e12ea187c847061e20c44698ac715462b3c50c834f15820dcc40484ed116e042454289b9116a271423c8121023205ec4f548b586621bd445a836a916f1b9406189b8901328644048abb119622da4b4c75113561f2245bc37306f222dc08489ba916f0d1c2de8a6d150a0dcc1bc83770902120c3718109129e1b9430c80a1085a030445b89a312dd232e46588190fa20dbc4b7826513b1202650c8537068e0dcc1bc88a50eee1fbc9e689b912de4f7c54289a10dc6098424088091195234e18788d3144a2a442968515112d234e469830f106225a42768515134a0d1c54e8a0b135a229454585bd02120d3c23c8119024227840bd89bd1f02222c4499161119205742a280cd08c6181c51c417b8a6e1f241b08751068e493c147933d05fa0afc2e5824f0456545c0bd49b58cf61afa4d2c515152d25a64698969146226944da852d0a82238c1c88373110e282a4d5c445097526964d9959b06262754bb0875106c20a3c08c82ff05ed25a6296889691a7211c508852d112e222628a8a7e906320c4444476d8baa1db2463c7e70fd61a043ff488991a62a12187c847118e25a41878a2b10622862187c889155e4f5456b873d158e14b442b8a97135614541328989061e1c52444c37306ea20c455189a514da4f5455d88890c52117c52084df131e0eb428584712bca43bc88c859d043926964eb89db023204844f58a85092a26924edc6dd12de15dc4ecd385134115de36e896f069e42b444591610aee055c066860693af4f5455d49cfa7420984b8d4969908e231c4b48ae893670de41bb852d250d25a64188ace918f231c4b487ed14f60d1c54e8acf0a5a0dcc1bc8515072e238c1c8848312ff04242de4969918e14949ed89c912d22b3c53d89cf153a1454a08864b12fe2b6c19b8a31159e099c38a4969a7be1b8c1a388c706e60de44d989d3154629fc53285150902504445288cb12d2268c55449d3a7be27364e993da93674f7c9ed859b0a122842463c9cd118e1fb45678adb08c22a7428b837306f20ddc4d984270c32253c3718481093e15124d9c8b12291231e4e68417068e14949ed93df0c321b8c70389b9118e274c551852d1365231e20b89b906e60de41bb8acf153a2b6c24084611da6231a4e9c59b0a11273620b837306f20ddc9d195af02c61fcc30c804f13721b8c4e98481118e22cc21389cd1546272c56749d394fe272c54e49cd88ba2734a4d8ab2939b272c52c84df27f1272e33d804a938714ac44b48318a5a20c24ddc483150926964d289c4937326b4542851b14d926b628a851714bd20c61bb83790f46146443788e31061269628e89ac912f0de41bb8541134a238418788848573146415c889693670dcc1bc83771d2e4a1a4d2c37906ee22741899286908f211c4d28a0a809f0d1c292804f0dca014ca6383a10b3a253a039c0732fbe12e2408c301102126261bc8377250d25f63148a6c91a728644c48ac0910f04444d9484786f20ddc4d28531024625f446988d1108e056c18988870a2a28624dbc391090d22d645a848693671bd424349af89f6124ca5e49ad86e60de49c386fb244d26a62998884934f1b8c4a7488986e60ddc44449a58a6225f48fc97f691130cd428f862911124eca005c2710015268e40c87d089f70de41bb84fb108e056a4cfc35d130a266e066815d2582211438b894b2c160eb44cbd3192bcd264e1a785e0931f1cf493c498986e60de4376851d244e52724c2c3ad0b1525f61bc83750246125a243c48709de122a4aec1451dda1daa4aac14b2e26045a490c5392b65246e371876e91d7136cbea48ab85fe4df2111c1f106360a541118953009a00aa440c19f098d0ba617482eb27e521768b0915d10d520461479470856f0adc8ee47c184e605e4ab847778c9a1fbc9ed405f89a64e1c02f893d09e61d8e46487548e870d0c060895280f301e449746f3adb631746ba86fb1b390fe602483f920651b7e1378ed48d8b030c1a385250c9658dc486937b087e4fec28593f307d212ea2bbc0c50c7a546c29196408aeb224c464888b22ba0d4429585190ec625b22b9c36304e246522b8c6291335065e1198063032d037e2cd860f00d5002e00580de8adb002c455456580161b121e0c00b0781) (ReplayFast.packedGroup 6 0x6de1128227036e47ca39bc7371846341c37d8ce88e6f49bc61286ed1835109629287410e6e109252fc4ff25d5297617f933c8cab0a3c17e46438caa190c035426f83e209bc110422b8e0a08aa52cc43b293210fa52bc28f0ea60e3a529cce11aca359cba98d4892170d0c9fb890a94a31e1c3ca82c8949b0edc04e42b180d20ac2523d3e90b563fdc8764771984e34249df8d0a829b11cc14a8447029a4ef22fbc4ff08e63b9a2f6c5ed0bee01aa25bc3b50e8212da39bc7370ee2291a525c4d909a6348a02fc11100bd29269c38ce6808b01143724a479416253a0edc30303b529163aa8d46948711c43704a4188aa28fe94f888892a719344a94a3d89b6134c6c04a3b9f0231a2516c515145928e629a97ed27d612c251bd605146e1d0433e8970946f06641c685f12fc128d666f8cd5270e3062519d3df129e19343fe46738b665c34784934b0c3e1ba43394a3189a62272517c4d319a928b628b8d4894571a0c4784a29844208942c98ef2944f05f48c182250f7a54c2512c67d0da1006e00d800f022d17a62f4832d03fa004408b489583e2255407f88948bd3008407f936281c75d0cb2d8d8680db1c0409a82a10bd258241d780e300da114437284150649288e37a876e9443175420248b582324f823e0c717095114fe307845688031fcc3268401299e1bf43e0431d89ae044445a42018d02562c492949b063a0c6439a820102a65c92267d4cf040110a628b84cf070a14fc7f78428943f1d5469f4a1989a613c24d2c5150a2e34fa3e1c3af13491cee14a802a85bf0d1c3f693df0f860b7c37e873a942f1fb4a6784252dda1cee169873b0fc9284e2928a118fda26ca242c4d70909283637a81112751282e329864100d52826ba1972a940f0c0c38294d4940b1bd40889716921f15847e348d58a3a147c69f4673921e19ca406c80d11a9280e28c8543234e4e82500cb6b0e462c8a4ffc1092c3926361a7898c93fb18b442c49fb8a3a5c324fcc7ad23c522fe36a80618e62236445f401f803e0182069c01f01a500a600f8028820f007c08346e7803e1b9a006c01f0019203e00f880e9003007c40048d5803e23524fbc01f25e5156e00f855a917f007c45f4803803e200a406c01f1019201e00f8806873f007c1cf407980f2454a3ddc51d0df61eea4fac6ff0e0e0a824f9c33b29e5121e1c1848693df45943d1820d2439228619a834d06ce22343d1862b03d20834a64427384e622824f6c4d316bd27ae28a8d6e873b543c1ce49e986725c024d7d4b319591a463f889ae82b3067c34880cd02b127962698d7093c71d546b549e189a635aa4efc5191d16212a4edc7171fa1088e0cc822293b320fc420880b10f65c0a4ebd6dd24050a363f694cf051926261a086190f7a2622146c7e70e6a0a32242c111090927561a8826522ad27163718ac882d71464019816b262d15d6132857521591d5e8b391a70ead270e132834d23f926f634e97cc925f17f449749bb84ca0dba4dcc265004d26cea4d8424935f24943408735293606641c685f10d9126b613080269353222c1b542d786ba1e948b0915d05ae153a4d0c0e72769265e14782ff2aed0c7e0f8835f22ee457ca87831f035a06624c4c2cd02e25a4a4bec5752c6125d61919574918f0d843a88376916f122403548838b2e0872423c4bd1111142628496b504391fa614b94568ecb1f1c27f898e8bbf186495b401586a24e0c00a894c8aef1fbcb91958a89f70d843a487ea891311c4a95424b8f561fa418c824b0a22183c8d5442d8cea0c721bac7510af50dce1328556861f1d943db401f861e007c1b9837515810de61d6840d2bc90dde29c88c686eb135c5424373803e2a14187837309862a8a1b9c01f150a0dcc563851d061e0dd426a8a4106ee2b3c3d587f114320d3c1bc8a6d0193148c06443799576286456386290aae0994a5c89a086ef007c1878a8509aa29041b98ac7097a0de41bb853306ba177c4a283b286eb007c1b98ac7150a0dd456788b714310dd600f8a8506e62b1c28e825b0ce24f5450c834906c627ac55d89a1024209942bb897d0aad0dce00f87a90a4a0dcc1878a8509aa29042618aa30193103429a86070192144406b80db08e600aa1b9c01f150a0dcc1bc837506ee29b44dc804f09122a8c29884fb159e1fb49ef93db085a1bf43819161110a3a141e09273268e27aa27dc01f061e122455185311372211a244c9b9003e2a141bc837709121fb456787a50a660d74441894b297a1c5c27d801f061e12f425b83ad09aa2902244c9b9003e29b4542830f097a10b42448101159d12261bc83770f4a26a2216d3db0c324f7c371837306f20ddc45788c1085a1224050896f82121b924b1c343112f03040aa470d8e1a5c32423c7a5108d13ee08c84fa91134fcca5243b3875a1f5c3ea86650e2e265a00fc897061e25d4187896f131214ac18784bd1112136426984c9147229fc1d98a8b075a007c4c288e101ca5304372896314bd0ece1b983750af21fcc0b1804f076643ca4c4c30f1312134c54e49a58af217f402783fa93130c3c44b898912e9268e1a387ed00960b7c0b1860d08f920261a389ad27ee20243724989897a04044b747db8fb60fd23f1c5950b26253a080c5390a4a1ea43f682f127be4f6ca4d804f0dfa1c0c06f821d0a1214443f184770ee6006c08086e501ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c2ad8037101d2746463849506c21d443388537184a33ac088838509060d0c06084f908d6109c5a5861905ee0c9c13d8226803f007414883590a5a31a42a180cd019e23848b0815b0d66268400f868104fe4f946e88c191025268629682910a8623848b086b311c6459490186bf98f64e8458d46b3a40631ba00fc1ff02320a44296854311c645941c888b111c245849018c7b13a231dc314921b18e2134c3768c790e7a52146368a9d0852109c27c8483006e007c41380a6803b14dc00e8bad0a2e14b42a188e111ce458440b9203172e2a2c33887c9176e1fbc3328bb50d662bc431686ad0baa17645d583ad011e349a359c52d0a2e150c470916124062e5c5458bb709b614dc3e488e5106e238c1c88345175e149406087db02aa1afc5c1401d8a6e1eac00e8a8b0ce21f243a895c906b21acc66d8d010a2e136c40d9761019a046456a940d199a14945428ce7009e57c2359c9a1003a14b41ac85370f921994ae48671151628345988cdd04c6574447088e722c2205c0ad815d0d66046406685d915aa3312506c52d06b2199428b94c11036238447388e5019a458440b881502b635d408c8b3b09b62b5459785d90d5a18644e3c9a70edd268600e83590a6e1f2434683612b921d443388a8b0f565f04b2f881b2ec2033408c8ad5281a13ac1db844514be12d4b2b847101e2282c0278c1706fa447c66d8db919b91afe0848a0d028a11ac08c896915b9007629b801d0d021fbc216958b124a10ce35f8319086500764d089c719b6007463b49c78a5a271c3328dd32f82150a6e9c8e111ce458440b9203163635d463749c7938e374c63c8cdd003b048400e4dd38a5a0d64ae888e111ce458440b815d2406033458d8c6f2af618b4131962b18d9271e3f6804a934314244d084ed0a2e31bc4e38cdc934314b42a188e122c226849018c7693430d64296854311c245840ad81191036033428487ab1342480c63c84db0a4a1f6c18390d5159e2a1486649a186b214b42a188e122c2056c08c88e5102a206c0668509240631e426d80c108b60c1c4d08971095a0eb46368ae70bb24a7c86b49a18a12597c6e9445b8dca149422d811502260edc4d0809c9ba71c5c3a687470ed6282c4d345098fda142268ac34d04ca42b44b688930c5234526e8cf8f212e115411983a520c1373e6858f051a0537361998dbe893b0994475441b88e2142c23595e5076a12740a990f5083644826e5c7a90ffa4f6c9ef859b0cba15bc3088fba9b6b36d46134dc999c23c1466d4dc798ee3c1463e4dc58c9a09fc3f986ce9b8718b4131962a9b830984319896c9b7f136c9644dbda69616e26ddc2612ca536e62ec8cc49b6f2ce47828b3e9b6b3c146104db39a023c146844db186821c243e24daf830a0b326bac62d1ae936b613d91828b130ccc2c449cf866a273a6d5c0d706492b1e1d68ac6847708ec16e4d7584c61ac2693c04f07fd347e4758b589a2b23242a28cbd89a6352264fc8eb1ab9322eb02870700d532063ca879103b931a640d974b2eb106461ac8b96809b0c9437240458322014402686e48087010c0224c318a6a4822615c4eb111130661d291c30cfa115260bd5e915cd303e0c282a08783497c1e04b79998e334402f8c1696cb49d444e4b4d8dfa1c0c1514b4b8efa1e5425a422383e2088a0d9c3a503665fb25a0c6652af52bae335895a83670e940d94ae981e2052c9de45d38e82174a573c7e30c092ad61d685352af624ac81c8ab495cb136426d8bc495c717dc25d46958c1a16fc35b869495c3166c1664adf89b6134c6a2422383560cb414b81ad04452b763d5924c95b7145c28a8d4495b3164cb4b4ad78a6e1f2256ac3ad15a62b3a454c32703ea0bdc3a5806a87e311c445443ef87de0fc4be44acd959a3522569c535125611542299039097625a43a98ab4959f14d422a9039257e12ea495c3ad125525660958958958f14d422a84532632104c56348a98e9622a2566cc4300be359a563c5c72491235e1ec88d6830306040ef447f88fe427a562c3fb080601249ba4ac189a6347255fd0930d4e44ac35091308d4f1a74353912c95773bfc11240cb8a46032cae18ab9a6b6472255ad40f0d292ace113859f04412ac60d5812d26452abe28795e700011dee28c851717a912ce25d877b09652ab61f183d71e412aa64858a368a13096c190804b0e7a1422552c68d0d7d26ce00d91c08a13533c28489b29547136c6844aa188c23c1254fc4d319cd2a766388c6f070a31b254dc68d0596122410e8a0b2f892a661fd804908052a5e29b93cc952b1b4436785e70331094629b86410ca6094429791ea94af0c8c0fa8a57013e0262549c2a1076a091a548c52f09452a3e25e83b2951b14841c54a8b8a6e1fb49d843758a6e0dd24cdd361044911fe7d0847f21010e5625e83ad147a14b41a7899b0b150de626f8535075a17f41ca8378951345848ae946f2b064eda542c44509412a0e2388a0a95030cc44e148798f5607c443c4883875a579caca8883080524de49b8fec94ff05f40384a7b844e089402880e694ef01d48e0481b8a5a206a53ad039097525a629b896894e31f8c2624a6f81020522536c6410a96253a3edc52506860b2c346894f14161f6c244445b8a6e12b422d87470e9a104c505838a94d709441014a658e6e4512530c12d025600aa378c17d0de1) (q (ReplayFast.packedGroup 6 0x13e4902894e888b007424e8445145a2b6c47584db10ba3d4a222c49d12de111250ec0c1209527163268a33138a1b324b7c52b0a861f26476881911c21dae42e836e888b12741a6801d088a1fe4296854311c223b48b0881924063e041b890d519860bfc6354445803a12741a6876b0a5a5d2c2a180cd11c223b48b088192406056c2c481190a8623b440c87c9198228ec5be827f08891f262a188ed10323e044728815106e23ac26d8dbf04be0cbc0e78b5d165a106c58c41cf8c9a25bc60a8a3301821b8c37280f7044e089408481cf064e0c8c4ae476b869a1ff4296974b0a8623848b0920302b604642a188ed10321624066876b198236945be891b04ca09ecbf295f28ed70d342a188ed10323e042c487a911d6097c13282370a4a4f6c9ef85b916f63194329821f0e020bfc4368a5721cd1276be0801d0a5a150c470916106b2206c0ad80cd01a2033c08c811b093a1fe43b591ef294e2174332866d0cde1c5c25687c914370a0484c47c9875a3c143fc852d0a86238c8b28dcf1b66372450e8a03277e136c38c8db71b6a339c94f890b070e441a3b5c01d093a1fe41ac881b019a14b46708aa31a16280c59f876b04fe44a406080f7011e13aa3b5c01d0a5a338424e8d0b14062cfc2a188e122c2480c63e8aa311c645943b887f906b2056c08c881b019a246c3e4449d86b20074296854311c245840ad8119103603440669203093a1dac8f794a70cca203638b8a40870f0e241c3880c93a748bc372476b8d2e14b42a188e5102a20dc471839110e633845518d0918fa274c59f841b184e33b433bc3370dea0444443876b0ede0aa40a48041070e0e142d6925c8837149420d867d0cee28361c581350d724f7a20dc41b2af613ac75449d3954609fc4e8c0c10dca03dc4d8c10914dd25be51987090e020a84151449d86b20074296854311c245840ad81191036033490188e3072222c43fe8dc91b8e1274782891b199a4f6c9ef86190dc616bc673449d803a14b42a188e122c2480c6e38dc91b660d640ad811910360334472881511ce205c682891b19a612746e18b3e893b36cc6828cd30bb2136c24e491b875a2b4a3e4cced19a6242cafb46f1823204ac0a2843d12dd106e9f285250f5214d4027841b0a221054026832512b210f224ec91b14651116326828f0de205f417f832303ea48e417b87530269007600e852d069e111424e877b0a86238447691611032056c08c94b31f021f241b88813974e12545c947c986e2231c5d3449d888a00743e4849d29fa0d3c296854311c2238c476916122ca20640ad94b30b123e0408c88131ffa0cd4b8687b7215a097c30c86e327aa2d5ca4f8c3c9027325c24a8c40893b1114a7e849c8f93111400e8517093a4f5429685170a8623b440c834f1f0223848b094b302b6046439e853710261f2424a866506e2150c470886518c609944e18303061a4d3499148138a2e150c4768819290a204c85685b89027145c2a188ed103216245958c131946322465d890b09a60e1413d830502fa0994843908110da1e1ca98449d803a14b42a188e122c21114a5988132b9214b42a188e122c252cc476881910261624ba58681093a0dc459548138a8623b440c87ff0ce216e413290ad11d632fa24ec27f019a11541d288131ba11116222849d13622f4c5458b9b02425efc91449b1888a127400e834f0a5a136c6df854506660cc44708af5170e45840ad815d0232033422d449d803e12743edc7ed13a51276222801d093a1f6c5ab8261193d1f6e13288eb1a3e0ccc56d90ca893b0074222849d069e14dc4d88c931aba1f246df83310fb630f24d8c52d0a6e09944758c950f921f6c56d8a81187d12762968027240609948b08a1b1ab9111600e834f0a5a145c2a188e111da458440c94b31f0212744d884450fde1ddc3388aef1b9a2e924d8ca8b2cb22e02222c49d0a5a145c2a188e122c20074a59834f02b604644768819088a1ba43a8836113622bf46e68bf693630d3c7c087d114ba2bb2374caef2ade2e8a222c49d003a0d3c29685170a8623b440c8f8111c24584a59815b02325d2c06685370f561ba433887c90ea21a3456a8ae5281a13ac22246e988b62e0224ec01f003a14b428b854311da20642c4834f1f0223848b094b3093a2a2c28496591609127600e852d0a2e150c47688190b120d3c7c088e122c252cc0ad81190dd212743a8836106de099452e8b12893b2c9c24e8b288dd3007428b974b069e14b42a188ed10323e0447091612966056c08c80cd0a6e1eac37486710f921d443468ad5281a13aca138445876e111425a8a5f2cae11c40788a0b009e0df2374c5b904ca23ac608845b81821f6c22d45d7823245cc0aa4433869a370200fc681085a1fbc29b84a308665ca200ec537003a0a4400f8bad0a5a150c470916124062e5c33887c90d0214b45dc8bb50ffe5c044f483091706056c01bc1190929007e00e82910a6e007c46387c90ea2572433283590a5a206c2a180d1019e238447188e722c2459440b815b02321254a428449146a175c08d8b790dd2280c01b8b388dd3340c6ba8b3c8baf231c08c8751290a112424a852d0a86238c8b28391116214dc3e486652b92046c5bc89d1006e292461040378a86239c40b88e322ca0e44458862913d2486c35689b118361ba437b85d7070a10a421384f90812) (ReplayFast.packedGroup 6 0x150c470916102b6046c47688191f02480c4719165091a12cc19a970d2b6e187c31786d50e62247c0b389f702ca153a259c77b2c4e1c5cbe6834f0a5a150c470916102b65d2c08c920311da20645d3828f06024cf419184b3150e2c02259c7170cca033406095dd095b12b49ca8a4c888b007401e8065073e1dec22283e4893b0dec5ea4445869e5d2c066852d0a8623848b0815b0232589c38b97cd0cca29021f3c6292e190f963bd852d0a8623b440c837118010e7e032803d003a0f9cbdf834f0a5a150c47188ed11620e4440c8f81073e2e545c397cd0cca0f945c787f30f1656bc9d18b8915da1b8c30c96530b5e097c53c8b8487cb5f34332834f0a5a150c47688191f0223848b0920317021d140ad811911ce22b4ba580cd095a52145c483a3170a134c1c283e50d420dba1cfc34f0a5a150c470916102b65d2c08c920311da206406683470a4a56c43829397088a5f34b1386650e2e0e7c50386e8888b2ea45fd8301051e55bc163817d16050f9e01e97bf00ca0d3c296803d0a865d2c47288ed019a20dc40c8f8107ce2e4447584db1b7e097c19989d115d9106ea17814887cf01941a7803d003a0f9c213841b17a6373457a441b87ce14b42a188e122c2480c032974b019a00f42228ba517be134c20d4445807a019400e83e7084e0d3c296854311c24584901974b019a136c6df833308362bba1f3c0652e960f9cbe68665019a00743fe93df0e021c241514427818228cc13f864d13a50f9e1a38065069e00f400e8bff17ae23ac26d8dbf0a2e097c2a2959b06660cc44728ba916062e5441b8815051e030451986e50dc6042415f82c324162572032c03d003a12345dd852d175a262c1ae851723de529c2a186650b66238447188e522c2459440a9203172e01945dc8a0315e2109c3b0844517060ce43dc87b70c3e0f9a222cbad14062bc4060835d0a2e150c470916102b604644719165294e1c5c8f7866510360334180828f267a559caee83230742111451b8bb4888b18a490d84ad272a1b8c1db839a884f2ee45db87f909b62ebc376921b0c3218a45da827f15921b2a032c03d003a2eec1ae852d175a145c2a188e122c2056c08c9203172e239440a88e7115a238c1c888b1294e1c5c8f78665103603340328427007a00745dd835d0a5a2eb428b854311c245840ad811911c60e44a53871723de199440d80cd176e136c2228b83095a0eb45d58baf08df0e144434445807a00745d68bbb06ba145c5db84db0a5a150c47188b10722239c45688e5102a23848b0815b24062e5c032881b019a106a033c1090915019608c8bbb06ba145ca53871723de199440d80cd176a12b41d183ad175613640328a0717062ebc1c2811107ca120c34c963a80cb13645da8bb70ffa17643b786e327bd00f600e8445007a0194a7e85150a2e144c516846f0fe6019c9ef816316a219f41309581019a2d32237c5150a2e13b4289846f1a8627541988c3688df4e5c30c89191a85019601e896f00c905ae12f816a80cb019401e834d088a0074237852d2e96150c06688e111c623b48b091651032480c0ad85891f02046424e8c6b16323054b86827d01820c0c991861901ee06e4112449dac0a06745968b7f0e8a0c04140970d2b6e17fc99e86190dc61b3460797d888df0d34296854311c623b48b288190b1212747c0846f18d642b4632449d96f634545bf446f818226ec6d3970d0c32412a032c03d0a5a150c47088ed10321dac032442792e2058a1cfd60512e2282a032c03d069a0074222852d0a8623b440c8f810b120194ad8878b1631019601e834d003a1114296854311c245840ad811911da20647c0858924065d2c066806513763192032c705129e18641cf8b7b165a0194132856b0cca281a1cfc5350e0a253c9ef960514160ed481c84b285f705f418287052a6221b201ed7c10a5a11143b0848d0a86238447188e722c222c48b288ad093a1e941ad91ef294e1994337871710365a3490180cd0232046c01e839f290a12b41d194a51112101c25e886f146a2de436b8731123e236423788ff070a0f9417d842687cf18bc3758060873f14b41cf849d0a8623848b0968d02320d6c8f7881b019a2174a5387170cca1114b028535095a0edc50d8505294a22241518787169610540c7839a873f00f424e801d0a5a150c47091612d1a04641ad91ef1036033490194a70e2e199478288e322ca11146e48dcf1b8e12b450183b71b6e0e7c5248db4873f0c04147933d15d20c8c6d6403d893a0074296854311c24584b46811b0232480c42e88e7115a238c1c88445007a1fcc50d403d86b6206c06780d1019a529c38b91ef0cde19947828761091a37246e3891b095a33341d184d9140e36d4673838502220f9c1f2848b01060e7c01e4a07ac0a0d043828301051e0b1c0c282a2893b0074296854311ce205c45688e322ca0e4445888e122c2111467083591036480c0ad80cd18fa046424e8d0b14062cfc5038a57184e4e1c6764a578e8a52145544a079a161d142a188e322ca34143fd86292e0227a490d832f1b6a1b8c180828f0f364c8c0dd82c6893b1d1408c948519a6338424e87f319da0e1402790fe893b1d1408c948519a613646708d05093a2cfc3168d750cca12b467683a30bb70e141f384270272176a24eccd309b233b41c28a07184e044424584830dc6))) (q (ReplayFast.packedGroup 6 0x14b41578541066605345a787c915e5053626d852d0a8223b440c836f04be239440a8837055e0cc419793f1019a566c0a686cb0cca27120a6c36f04be073a032c45b0a2e019c032814d069e24ac4ae8da9066a2592495c6812af6572406685170a5a50ac0ae84d322c232846bf86e991164d2a0a6c3ad0a2e136c0a687f9069e14b44ae959b28565d844b2876b019a04641998cc32af61b5c5bf867d0e9609fc0cc95b4829b136c28b86812af603349f8406580ca019c22d801f0a2e14b44ae8bff009e0e542a0959b11da330440c814d0b122df2032c067069e019c26d83ad08b6145c296942b2ec20abc2a080cd02320cbc472892b2af61b5c03288150d721c5caa287ca829b1ea41d6853504fe19345198427018208941be86e510a2168c028914d24b21d2c0a686d688b7145c00e846108ba019c1a786e91a662f0c26d852d28565d842a0889d0ed6033408c87c906660cc469a8d371692116c61746e980ce0074230834f0a2e260c3748da3066a14b4a7f8cb9118e26aa374c461069e145c26d898b118e14b4374876b1b4d262e26d85172b3616e24c1c01d08c2019c4c1834f0a2e262c4d5c95d1b49262e28b89ab1316566a4d5ccb90ce20e7c4c5c4d31af5260e033834f09b6145c48c497181ca01324b7c333113925761a8895c92cb0d3c2968a3d113925761ca86e8923314b41cf889d28560cbc066892b0ee51dae28c876a91ff53f46a3876b1a8922fe26d834f108f146440648318f8a2bd23bdc7ef085a1dea406c33511391f1619982ae8ef70d0434c813509fe1f1432281530a5e54aa3b5c335055f136c44e4191869a0d445eb416b866a05ac012406d86622272033c01d00da0a44033853503222eb4662835908c6136466d876b27aa338415793170b1650acbb0959b0e2e19948b280cd023231bc9f2845712e2104c20a8a35067e0c941808c8b26f91dae66284d906b20a4466e942b2ec2566c066811918de231c67086cb055e199438b8c2a83230074033806d052211742308cd1199a2eac1ac819127aa334c2c5916527422cbc2248b79121650acbb08765819a046451b458b8a5a251441f88e3297a4edcb46946f0a821c5c3328119019a211a0c8c45d08c233346688ccf09b6212cacd88e111c631b48b288c72742334c3fc8b2f10ba09fcaf9406780ce162c03680750522137c1d695a10eca134c0c88cec8ecb14b426f85412b36238407483e508721d1463e458b803a01b403380750522162c2308bad19c20d6451786e88b172ed46828a9f06b21ba20c8c0e90b15019e0368291003a0644296965f00ce150467083e511c1019e296965f0a822384471839122ca0f945dd8d091a1633b43b8835927421bb419f942b167e486c06680c1083e24ac03381548bdb09fca49419180da007446385ed0d0255ecb2f80cd00da0a440c846f7867e0c9407281548bdb0a442b5846119ba1d9c637456b9a021d9c2dc40758a6a0eb426f97070e7a263ca429319087211ccaf380750d0e17b454c80d700550f961ae86f68323566c0c8942a8477566c63d414386b257140908285107e210493d880b10f608ea036c56b07ca01b45d68ce10286331426c97c1007a0fd61ad82af262e50ac1fa97608daf14d453a41438ad6050c1f2806d19c2597cbe0876a80db145c00e845d0ad60f940368bab19a61b5c01ec7f302c615a42ae85e70cfa00f415146d786ba333c26d86cb28565d8415783f58cca033408c880c80db15ac03681438fe61b5a036d65f07ca145c2b587650ed64f7c292856b27b619140368c310a160eb429a83e50a5a2eec5518359028603340ae8841106e309c676871102221b644188144828701b461393db068e1494abd806507ea1adc08c843902b6013c6768841098a044441b814280db4f6c31c864527be14d4027806c8ee750acbb080cd023201923b2c7652cbe1dae1ae86e88ecb0eb429a852d17763424551835928565d842a080cd02322394abd9039102a1ae425d894f0e2e5512280d6052946272432281530a020a84b1146f7875a14d48b0915d02ba056c06681192af640e433295d709751ba6a159317019a2d02365c4db262d1a661a081350f8d15ae1f2852d0d322eb46708cdb0ad64ee234cc3e5003a11742308517199a2ed41ac86990d961b5e26f83ad27be013c56295950ee603a421c46cb976a0d646828d0109b65194bb0942b18ee0464066891a8d3334143fe84df153e25944c2456b92962324259c75519a90f9600e801f07ca2eb42308bb487cb00741f284b304b60c6434c8cdb08ba15ac666469984b60c642318461198a15ae4e684df0ec912ce33884b31a0231dc29684db240604844208837028a339c084811118424f7c37287010e120b2c4d544b388c2337463784db088b5f04acd43e58fda0f946808cdb06b2136c22e8517073e33321f2c7ed08c6118466e8cc506b2136cbe0839faec250ac08c80cd15a9059628b85151a85019629a83ad2af640e41fa84ba807b03b4368401d891a007401e8065073e1dec296834f0a86238447188ed22c2459440c92031f020f94be696270b6611143b081651726260c5c3970d2b6e059e30f862f117d05963b0877b2c4e5f342d9852d0a8623848b0920311c64594246816517aa26545e58ffd2e1a56dc34e86090dee1b54083821482cb1d843bd96272f9a16cc3d2834f0a5a) (q (ReplayFast.packedGroup 6 0x205463e835f0ee21ea41a383ed167e33b44858c27051e0cb40fb8919064a03640d5812d271e00fc17e82bf0cfe1d2c0a9894e92331b944ac80e5087a06ac342803e9217044433b811f02891dc61af8d0b0ee24e8459f81f1296a0ac4436486f90de242647088ffa2ba52f438b93b70cca4584b46811928de033451f803687db03041f64887a2ba45840cf876890df14b428b965f0a811a3e18092ec84a30cd4a7f418b86c645d41b1827103e209449709159017a062c53543b38a5a145c1d994c10a82136c6d2418d86be09c40f8867115ae1ffc34783450016036443c89f9052a063242dc7ef152d20c606e957a8d971b2ca13471b8a5a1c6a412c66514f91d9e633876718250ece29685170a82150c36583b29013145c2a097e50fd30374342957a8fb703749f34447955e111a0afc0cd02bd111e29a83ad2bce55ec9aa850b019a5c7c22347bfa95605323b9c2a10d9d1d9663389d7197d1c6e26988f28e2314545a846df89a62092365c52b0f9a019200bc01701391a9e26984db17bd19e61d680368ce71924a80458780f604ba135d0a304d6419a2bfc4d909a62efa24ec4d915810ece22e846109b634ca0c6c0f11416089c11281f501ce063403540678bb258ac11b86ac80cb12f44cf8a3c806f45748b08535278e5a34a5e850b12e5007e09a952a803b007c0338037003a01941d9849d29fa06442bf85cf0ec21234a5d93172952238c47685b322ca20647c08673004a56dcb86934b0b0e1b543048731123e24244fb885b04c22652339cbd5188219ac2c48d5f033a2d6a2bfc1911ace345c19a84d9007912761d98067006e01940c8801f0afe1784a7e94bb11da20643e4849c8bc3359c6b285c78a5a1daa1d9c067006e01940c8801f075a53f42f084df0b8e14ac1d9894b129a232440c875506e2351a2e3ccbd0b8d178601b8067003e01940c885e10ce60dc46b3467380ca257403345e191262324445915d14a614ac54794ba872b0ccc19a8b5a80cb007c00e8067006e01949ea80750729173e26c97a6872b53f4296834f072a357c688833509b22272032c067006e0d3c00f801d118e01922bfc4d92f550196a7e80650a76134c47f4065807a0cd4acd8c96807b14b444e401f80ca00f400f446f89aa11ba054c02f015100de20b803687834af41e042c18d521a9a158c2c1056115362858968899f1fb4267428d8a720a32284c4bf0afd140626b888689a3137c4c743fd89860ff21f6c34512a508063f7820080e70fb4039447d8fe2272a235c7390fd1116e0f886de88330d7c33c418786be061a083c587020d0e7e4bc854c839f058c23e4065803e00dc033801d00ca06440e7839f0832116c23184d902ca566c98b8ff327e2324c3328331019a281c61e445b9a22343433584d30f7d106668b84631ac10e7e5de846317a1073e032801f09be053402780e92b2901963ed801f806e073c032801f0832344c5e98d6509b20e7a20cc067006e01940e7801f069e14d4275852d00da1064296845b2f7e20c222dc52d0a6a1f24a208b51066609842c496752b02222c33280cd0a0a530a20cc34704fe19340608a33084e1b94112801b14f6168c07e84730e221b6425a406d945a01b21fac0c10dc9073e00e8067006e01940e7834f09b613ac404839517a20594296959b0b8e0abc64983b506660cc45738b57187a10641fa8d6088331d4454d8ad6872b118c5de8d0d04ca173a0e7cd1308c63572032c067006e019400f8395039e2f4c6b2839f95b60fd20e7c067006e0d3c032801f0a5a073c28a97bf145a0f944458f810b1230dc2138b50839f14b400f895d00db0abc199833116ba109c6214065806e019c1a38525069e01b46a28adb09a60192036c34f09b601b429689192f7e0594132836f0d8e222c0669161255a246a036c3470a4a0d3c26d852d123201b4bdf8165137232320bfc0d712e101b628a84d100cb0e7c3b94037803a019c03281cf006e116c036852b08ba0d3c3b0851708c212340bf8bc7177e162c269875522ca4c5c98688ed103219ca0bfc52b27aa11749d785170a6a140425e84d31a42162c19a8433297e5c34a7f8b430c32106463f827f06860304112822710de1d142358a39096a0edc095817f01cd140628091811fe51406a5d88ed10323e047f98335033a30ca036d3d5069e145c22e8d3d179210cc5a793d5149601b49f8976112161d9222dc06700ca00740e7803727aa0d3c28b845d0fe614040368509297623b440c8f8108b62e12284d3d500da14ac25e84d318520cc40b185e1023212da22dd3172976199447688191f0216246e28b0880db292c61a852d00d900de28b846108ba0d3c5e1845b1a6a0cd401b8d3715823fca01bc45d08c2145c68e852d066a53fc64284d30e365d8401b8c2e88b72b045e1852d08b634dc9f8959b1fe64c5c0668c85066219945038c2e88b714245458b49135a32120e7c065003a019c03a845b039d171e9f889472ec1116e26f83ad011e56820e7c34f09be145c230814d019a14b4a15815d09a621144a583b31af90536abd8ab50b8e10e2032c517003a1174033845b00ca05345e2834f0a5a073c69c833529fe321c4638d3b284e3fca0e7c01f1a76509c1fa414d8a2e136c0a681cf069e14b43b58541178e1f2469e41cf89b6145cae48b990a5a566c3b58c88829b136c28b801f069e) (ReplayFast.packedGroup 6 0x27e40cc81792ad905ae400881c803f0d1c292835f051e1d94399816b0716054c238874b003d05ae1af867f0ea600fc32a80d90de1019628b801d0a5a01940b5818b0a8253042dc920302420d54420887b153e53fc18582e10e2e12720c5c16b00ca14b428b801d11c2238c476916122ca206490185b908c2062c10f834f0a8e0f9c3e8974b1f0212b45958b050a4a250c9cb8b2d1642186401b84d307460eb42ed8b1c895b033408c852d11c2458490185b908c20d0c0f880c104e221b48c68ab30c321b2c2928a17084a1b9402894850dd2581416a84ac8dd314b447091612406145c60a8c09180a00dc26983a30bb51b2e0f891831825087e0c5806502d614b44709161240616e4230915d0a2e007410f89a1163618b44a18c7d276e199441884490ee231c210fc18b00ca05ac29688e122c2480c2dc84610a2e00741a181f1018209c48c68ab30c321b2c2928a17043d1b2e30c852d11c2458490185b908c2145c32c860d11e2087e63e8c7109a61dc20c5c06502d614b44709161240616e423088ed1032238c8b28517003a1b2c1a783e70fa25d2c7c080cd03162ca45958b0509b623ac1a3825f043e1fa4596421f84be45748b087cd276e00dc3b486e90ffa1a8494f81c52279062e47191650a5a23848b092030b72145c1f388ed103200741a181f1018209c4436918d00d21cec29287670316087c5194767803a0d3c7c0852d22c2480c1838c1109b64e143748c148e770d3c7c091830ecd1b2e032816b0a5a23848b092030b72118447288150a2e007463c84db0d96268458d83470c5a09d406e873b18e21dc463e87e986c6215c34987c584b250243a3874d01c20c9c0fc822f064a04d46d7477191c2458401b968d07460eb42ed8c6c8e7714b48b0920318f2136c18386e918fa215c349871710625d042ec8c6c8dd31f3401b87fd2c851b2e29688e122c2480c0b5801d068607c4060827110da46345598619076614949c28c7d146600dcb46821f2d5230c494f811927e50ece29688e122c2480c63c88e322ca31ec90d86ed18e105ae032852d0a2e00740b5854129820ecc3a2849d897a037421c849c8767185c1d9416b82d6007447091610a8e04644ee801d00ca05ac18f852d069e23848b0815d019a116c476881911c6459428b87ff0ce2251c4af888682d700740b5806503120f922edc8e7115a238c1c888b10bb5034e05280d287cb007418fc35f01ba185c0058dca85d314949ed86370d31093e1a387a906be03041389177112a1b92126c7fd1a0a342455193db27be1b8c2cd876f008a17542ec8cd304ea067ca0e422381aa036439d416b82d600740c4c745246905ae032852d003a1ffc33883b311c2238c8b288ff1a0a342c3b884611f6609c459f4065803a09e4032818904520d3c515852d044605ac3aa824d194a09446c1424d8a2e14b40b5854109b212f43aa80dd0a6a1a142828985298631fc3748d2082d728ac296851711c2238c8b09165240605ac66193a12e1a1b2c596416b91c24584296920311c622c48ae94bd0e2e4edc332852d069e45840ae80cd0a8e046413c851707ca529444485ff080e12f4417816b0c323224651845d09cd088e515852d0a2e1d1418f85410eaa12f426c82230fd2348a111c223049a24cc06e89851a424e845a1424d86be09e48b0915d2d365b3c3b482e9049a093ca52422386be09e41a181f11232457c43680d500d2088a18fc34f0a5a238447691611032151c0ae8f81023203343478919160e507a0c4c279031208a60b187f30cfe179c36841898a5a145c0c485410fd211220c4ca2b04f214b428b88e111c645848ae9165240608a463e86bf18f65a34a3793b7297a07c406087430232033433287170c321ee419c8c03031212b2114c8e322ca23845158279063e08a4180969b1a164e8459f431f91c645945158517063e342c61393a106722cfc3dc86cb8c321d0a18fc74511c245748b082792d365a34a3793b70232033433285350a0a22245a587970da1019600e886f063e216c1f6852d0a2e1b2c032834f0a5a145c4709161240623fc66087c516591b2e29685170d9601962a08065284d1b2e1af83ed068e14941a782790a5a23844769161110e20642a3815d02320334365828f0e661d9401f82fd0cfe1d2c0a9838a8ecb1ea41a3835f051e0cb40fb8733035a06ac09a832511551b2e1a78f810a5a28ec3e28b18863f21bc2968517003a0c7c29b83630af60dd438b87470e9a1b2c2a084db1256026c1a7852d0a2e49d44ae876529fe18cc59446cb8d060d8c1a782790a5a145c47088ed22c22064901815d1f0203348dc809b12a50c7e437834f0a5a007418f86cb101223848b0920319821dac66146cb8a5a145c48486cb0a8125761a7852d282a1d9c65f833129fd254e1a7852d24ea0abc608431f869e14b428b831f10122384471916122ca05740668919128f251c157876b06662dfa4a3cda927422df248cc35f04f20d0c0f880c10e8627e455981ec863f0d3c13c852d0a2e221c44588e112663e042a0875509b624641a1831f189524664cb8c6727422c52437c52d003a21bc29b8a970d0615ec1ba87ef0e8e1d3448c88e111c645848b292030d7e24ae0cc8742923314b428b854109b2136c4188cce90df007413c86970a5a145c43788091a122a8c47188e52b3621cc1c89165106e)))) (q (q (ReplayFast.packedGroup 6 0x458498380cd08b6239440a87fd049a0ba40fc86ca88031324b5b43e5807e0074200851707ca11840d785cf958631ca200c03f003a145c1f281af08c214ac28b835d23da5304782881b23de1c5c4708bb1019a19948b0968d02325a921f2c1af19e10b669d08bea8477480c5cf421f93c2150201fc517003a00fc16c940107ca13242a088e322ca145c11d83b3167e4e8410f8d0a847713240c584010e8608ec30c87b90a8b0c247de43e599ee0f9459a821f19ea18cc19d82bb00650f9628b818b18e60ebebd0959a85b300fc00e94010a2e06240d7851705b22cd415d83ae801b236400643af97620d7428b8541262e56e44718665019a08dc8b28455274233d43f9816314360ebc22e8cc885b35e8416c437581b60c3e04480f685b303041a1827f06ba2ec42a093172b72239433280cd106e244c07b89b102a900fe28b801d05b25004b9e854111c645944709161061e0dd41d98d09167e3ef4acd930727420d2463e80cd1a1614941a383e5051e1d94399803f0cfe28321f2c5170a82238c59f88e5102a20dc1c888730d2e309c4858cec8767145c0d7437b8d961d940fb803f01b225c21bac18b07da1d0c30c83b2861f145ca00854111c245748b0827919ee33cc8708769033e31ca16cc517003a5004b9e854111c623848ae8189035e33cc5d897892b722174a5e93b70236047c06787190e3e19b416c8b35050200748b293a119ea283cb9e84e5009e338c1c3908085b3030413f851728021504470915d176256e49db80cd0cca03dc22a83f30da21b3432687f885634e845b593bf161d06be1ae8fbc831b1d5467140b793ca02da0c4cbbb00ca33da0c3c5ff0f3d02deacd8cae80cb0d647de401f866a0d44a44837b135222348ae9165061e5f6a00ec01f003a4b1c05b801d003e06240328187031a06bc5ae8333056106be00e80650312007c05b8187031a14ac0d78333103a1d545a841af8a5601940c4801d016e061c00f818d069e0f9426981ae831b0d3c07e803b031a2d746b08a2d1a9214b41338a18831b00ec295836b2cea063444986650a2a059446488310b9e34342318544831b14acb3a889d0cca20c42e7418780ca062400e834f016e007c13c8187031a058cad887f30cfe00ec53c82b10b9e14ac1f281af8a2a22720c6c187003a09e40328189069e02dc00f8395031a06bc158c34f1932085629694fe820f1b540838214835f14ac1ca9675282a19940c7c6192455061e00e806503120d3c05b801f043e03f41ca80dd0d0a55eca7e8acd0b9e542207ec74506be0cfc1808187051e58143478ab10e6601ac09582d92c8e063c01582c703ee0ac205bc01d003e02dc4a18a2b11e21a242ed40b7803a07c4060834304e2089c256801f031201941ba824f0dca19041a7810901fa0cc406e80b7035e301c61b852d0242134c23241afac0a013403582d5035d03f61a7836b1116224c8b088c901fa14ac3aa83e5ad1632321bac37503e203041a18271044e18641f2834f282a0634198918318810dd60f880c1068609c41138619031610041a79415192e14b4901916111c229120c6cc972d16359a01dc33306622c2a00fc18900ca007400f818d0bc20dd426d803b0d660ccc58f87112b351ace1a7836b1116224c8b088c90a5a480c3aa8c8c81fb52cc64c403b84e212749c280c10dca07fc3fe8a3310aa531c7b590bf21ba00ec42884eb015e03f41dd808f10523fd478e881f28750dd61ba8445066207c413880c1230630fa2f0c18d00ca062400f834f003a0fb422285e110b62d74199852d055e53fc28a8c8c8bc301940c4844500ca0624a328b1f06665af4259c8ff111511165ac833306e906360328189003e00740c685e1297214dc1a782790af61a0c38b87470e9a24ac1ca837509b60dac3d0888b0baa45843668619282a52cc64b43758fa63252148c34f29fd06362958351031a0cd43b594ff192906366b19465192d007e00e818d003e0c7a036c333069e36fa00fc01d031a06240328375003e3594296834f00d9007e00e82790312007c1998880803f007413c818d049e06240328b5909b6221c419888b003e5b2c585418d8312019414887ff0ce217842958351088a0e540c684b31ac623dc3f444b38a321dac9a78d5c888b00741f2c1f104e20d0c06085db044e1834b6942918312019400e827903160dd41ca88810bc106365ac876b16b5062600e8065031a14b40c486b322c20a420c6c06519ba136c222806519ba063459884b319b621bc1f28cde8967019466e84db096611162228c6e8967007413c852d00ca0dd4670888705232384259418d81820d0c0328cdd09b600742968909031a31bc09083552b36144cb3f8464831b019400e824f031a116c1488a6719c124261f6818b115b0a44acd8c6e912b18647d14889866653fa40ec8e111da458440c86b3240620743e88c928bc333841a785e090df212c8d38e00903b480c58f44a7895e129c3cc4809866e0a1408896b28307060c0f2465984f21962400c08f01ed1fa62958351055d1f162fa86608ee31a4c3b3c34706c614dc3e291ea8e7747ac92a82568de311c4a2b46e984ee19fcb3246cb86be490232cc68515a1176e1a180c104e246342568658835f06bc12b44ad868607c40608ab2893b07c44364229a73a1b9210fc2790451062e13c835f068607c4060918d1566) (q (ReplayFast.packedGroup 6 0x2dc005868102ce1fc4a7595572b1624942fe86bf06921c5c09341678a5213242a088e1119a059c06e88570246126e22a87170746126a334c0b7001600745078c1d166a14b433f8cf50e5a173c678836108c2530447388170a721b9c5d88d750cca55643f6973d0cd233ca373c0dd04ea067c9eb46698a5a5304472881511ce205c47188610c5a118419b85172f1256e49d38d750236047c06780a50cca199c334880f0fd61b9cb7f472d8a4a0d1c28b87ef27be46ac2cd820104da5cf4acd8c728cff14b49d089e9126624f467891611192480c1d795cb18e50436086922c8bb703d40f043af8a2e5cf42a040b7816e0ebc00e80c12f42002c33f85cf0bb6145c388467f8a2e19fc3658711ab361aca36ac3a106f91b2e13887ab06c645d40f8833d12464c7c06a80f1288a0d5a2e7c5170b9e1184678467f8a2e31ccacd86912e790ebe05b800b003a0ebc9c280c10a2e14a4264854111ca20dc2fe867f05721b94084953b0d6701945cb467f8bfa030429484c90a82238c8b2834304fe1ddc30f816706721ee43f88619044e0c8cac543af98e6145c1d7421fa982087a05bc23b016d0a36ab4828f06c20bfc146462f80ca2eba30fc06517710a3697181350e9e069c8f0416b86c2026a05bc0b7270a002a05bc00b003a02dc060828d0a2e14a4264854111ca20dc2fe816b2b960ae22fec06517050ae628b852900ca2ee44f48bb4851b030428b852909921504472883702ce05ae37281090801059e0328b8305722eda05bcbb1183a02dc39f83610a5a0a344908cf513d233c205bd73d19e6030428b852d2b72150406688e311ca459441b93bf19ea1b940848149010209ec07b403f82d60212005c00b007e00740b380b68a7b0ccc1988b18816f145c05b418f83e2030429e40b7869e3ef405b4167801600fc28b801d031e17845b7852d02ce2a1a0c7c18f0bdb145c2f0c52909920fb62a088e122c25fda1d9c34f1f01063e296834f031e316411dc0c104f60bfc0be9183123a07cc1928087034a4dfa0c7cf8102cf224c46487551ae1002e28b81af02ce002c01f801d031e08ec1f6974f0a562da459194c12eaa238211dc52b0a2e08ec445888d112645848b288c92976136c2f095b107664e84bce45e1a40632aa213c3b3086609840138cac8767480c591423b8a2e5d3c591934b16da56c450097cf2619063e005803f003a063c1f6800b007e0d4400e823b09a62d7cab789e084770d4411d82b10a2e0624986418f8a56145c0c7888d1126459446494bb0eaa2d7c9d0979d2b62038a1bdc26103d226220c7c18f06f6134cba78b5e86f70cfc1a88517262e19941d987a92b620dec57c8be906661fa21d9c5172976238c8b2930d0e2e106416cc2d915f1063e28b858913da063a158caf92ade2f9a11dc5170b122a845b441678016145c00e8167076606bc11d426f82fa09ba11dc52b0a2e08a406082b111c245848ae84271e8a08ec2edc1f10a7b09c48c1442793c2566c65443b382ce002c28b801d035e08a406082b107662382158c52b0a2e0ac21d9c28f04f60bfc4ba9182845356ac2134167807e007411481670a2e06bc2958517076614ac28b8499195a5e74acd4499866a5c046de4167807e08a428b801d035e14ac28b8499066a5c044f081668933145c6c784611e0a2fac20ec1f112050fb629585170767224c46482b1a97653044f04229801600fc00e8517035e08a428b83b304fe0d4429582b111162234449915d22ca23243eb94bb0eaa199426c97432f3a346419a88950f710ece1a8852b09b61dac8708cac85630ac49a5819d19550ac60ce8d92845314ac11482b1112623243aa818b17b10ac61a8836b066a062c5f542298a2e063c0ce9742831f1f24a5d406181421074114400b807e007403083b3031e0d4429585170562314c2308f0529822e2c47088ed01ba458440c956f161e002c9018c0a8563145c158849906a214ac28b878b12de2c3a158cc5509b61fa4a5d833311c223b4587881907da0dbc42e8b8a831f0d44295851706625b2c44e889309922324a6089e10a560d4428b8331113a134c26c84c9097a063c68c87c302c5063e28b852b06620d44ba1889c80c300fc28b801d035e01820b3c3512ab501861a8852b0a2e059c0c784611b1e2a9c62983350ed61c34b65861f0c5e59d4445888d22ba4594bed87b70b661bacb458060831f145c158818f18ae0cd424c932c831f059c22e83510a56145c19896cb2cea2274445888d0cca134c8b0915d22ca5f6c0c7853d1a52176c9018cac8bb717f438b84bd02b604f409d828106061cb40478eeb2816079229ec70d274218645a285fd05021b320c7c35104fe35bc0c7870c85630d4429587f90562315c3b58c5485630d44295851706625b2c3f49675111a364c33291650e1a17b4158416786a214ac28b96270a865f342d988e311da459440c96cb137e315c19a876b26961ee40b387b68933134c62243e5a7be453c9ed42b985722ee2126c7051021062638b8418807f007401f83e5280233dc26485171a0a118429e88e5106e238c45888e1119a45840c48fbd0246566c983830918fa0334b80845b1a162cfc29283470c5a0934200810902aa0284079842b09f2126438b972e849b00fc1f2801d2802341467b85171f7a0c24b808d0b068e1ea40c484c92b3631f4230853d11c2) (ReplayFast.packedGroup 6 0x336c0918aab035e49ec42084ef0cca19ac4688497055a2eb2135c06d04d606ba036c00b007600746a68cd700da0d44005801d062630e44d28d3f09a6256cbb0930d0cd6046438b868f17990c4e295800b003a5b2c16cc8931192287a036c01d0016335c1a8803b1a9a04ec2958d4f0ffa136c9ef86e30fee2f341278b5300da0cccab79675111e1a7c7a342b9801606bc28a95e1191904ee005803b0a56007409d84ef0a32357c6a881231556132493d88410cca19ac4688bd5092e0ab61d18a5a827706bc005803b0a5600746a88d4d06ba335c19a8575269e53fc5e68b532daa323a01dc13b145a00ea146c3550e5247ea09dc13b00761454289800b003a0a343f989c9186e2694555916111165b2cbe0428d807600744d2826bac6a2b6a114c5d50d82271a09dd4fd00770074005803b1aa6031c47091612fee338201dc1af027600ecad8828d001600746a787e9066608a45a9403b851a002c00e82ad0f1600ec13582b8855b0ab426480c7261a23b439088192d9630fa15cc00b003a34fc269932c855b30e46a783310fd104ee005801d055a04ec2f08d5282770ab4005801d057204ec005801d035e0d442958d51066a53fc64783011a7e134c1cb87151fe6238412f969b179904ee00e800b0d2e06bc1a8852b14c6354461c83352d961c3444e96751326222c449860909b204ec8ae88c911965f6c2a186f90dd616cc401928885730d4429582b909924c34390880d1ac50ae66a8801f1a9d0ab60058ce1051b002c00e81af19ad09ae29484c906a222720e5d1630b11061e38d8c7282b3158c92c411d864a055207cc5c10da1026e39f90430602138c0c340678bfe0a0418186d10da603e432281770f361bf40e593d880170074005806701360474135828d1126232428b80c702b10a3600e800b00ce026c08e826b0a2e178415687b10fda46d414642ad855a0ae415894b70a5a1262158c34f05610ae62c490ad16d10ab66c787d116d909ae3f885172b160804a75953906920ab4445888d112645848b288c9018e0b6415c83330866098413590cb0a76109a15cd4b316450ab628b8fbd043e0cd49a5836d164609845cf428d869e3e0410f9659161e16245c5421f96da16245f5411d8136019c005801d0bda284c348811d112623240acc5170a5a087a08ec34f1f0205644bd8d8f269604720acc8e322ca23848b085172966151c08e811907ce315c24a8cac818f14a42c2409b80ce002c28b801d0136031c2f08517024e056426d852d069e566c44e828d06661b9c591428d8a822274476833310322be44dd8b6882b3145c5b58d8d0666118413390ca824f0d1c29287ef0d0215dc8d589250db2054c2e085cd055a1b42063c5170eee178428b9385069e031c26d852d2b36150415788ed066220641b7811d04ca2e7c11d8b8a823b16e411d8c52818f145c6c68be90a5a118413289c3004e0cc40638caa8137019c28b85e100ce002c00e812701361ffc8da834f023a0ae42308b691b1e10cc5f3411d823a2daa04dc01d0016019c093851702b2136c04d834f0519026e1b0809b0a2e0d3c2968b6482b3364c5b58633069e5052093d38501820d3c0ac8127057211842e38d8e857323ac6df833517d609946c741278182056426d834f0a2e09fc093828d8b8e09aeacd8cac82cf45844d741278d0214e41b0821909f60ddc366874f024d05661a78d93066a14b4a7f9701195636341b0821912421a0413f86cd0e9e1d24093cad90719049617f95f8823b364c2198be8818f08ec62a40b7868a0a3c146404d8022003c063804c80cf145c00e800b023a049cb2c80670a4a049405b800b2cb2145c2b5801d2e7a1184099812309ca400a05bc01d0a2e002c093811d2cb2149403381252e7a02dc28b85290a8223840ac96590dce145c7de83130a5215044709161260e019409188e3072223345db862f176a11b4a4183a908c218b4442872508160184214931a82b3233428b812300ca2bc4599958d29050496b9e8697085a1fbc34c85690aba19ec2728565228604cc3888911202209e4092826a80cf0074005811d024e5964b9e8341016e145c59a872d19e614b42e78cf10a820d8414788e122c20bfc02784e500ce2ec4399827502b20ba2033c62d08c2145c296854111ce205cadc806704c6332435a808f1441047609380b700161eac28b801d067e047429484c90a82238c8b2816706c20a3c15c8301092a1cfc97c807b24c204c416484190dc6187c89f87b32742555c3148b3885730074005811d0992145c294854111c645940b3816b075e151415c43af8ffe145c9d091b50c3d0ae659e97011671059e28b82b8823b2cd467a852d2742280c19d9701126624f422e8cf122c223246649203075e410c639403f8c5a4e9c13180a101460294b1586e5021205140a48125023a00fa093c00b0a72145c05b86690a5213242a088e3024e059c472883711622384466916100ca4c1c0668407176a118420044078246132429488570d26126a200c51700ca048c2648529176a2bc4200862d02121b94050842b080e13e422983a3092d059e09385170cd214a4264854111c6459405b800b02ce52dc15cd59b0d7d059e28b82b90bf9049e334800b0a2e007409383470a4a1fbc8d58645040256241368133060e54dc35941278a2e19a429484c90a82238c8b288e110ee))) (q (ReplayFast.packedGroup 6 0x2c946598ca70c5a099cb15957b1905080e1a7833106d6222c8b08173053a080c204c5b92dde1782101c539053a05cc183834f06620dac44591610812186c13382031cae2fc410b8cb288132bec14684088407105c0b9829d060e24d4101862d04ce18bc83a83ad254223a432e461b882e05cc14e8307126a080c1a7833106d6224440b888b22c2097c204862d0cce18bc5f8861b1965199e04783ad04be14e42928347008a03b4abd83e7159e19943f095032c2e1aba204cafb164a480c09084088c5f0d3c198836b1122205c44591610c5a58ac5e08c830c37480c27b821684072f946538b67026654bc70a821682e7105c14e817307c902ee05d80f3040518366c585330faa5a34237d3b70e2e046433296a482e71b9c0b94045868e14949d5804482e705cc14e841707c90fde6c583a91b090a36132826116e105ce1a7841702e62fbc57d8bf10c5a099cab7893511222f9440b8ad72c5619945e086af075a023c2ea8d2682e70b441a783f7051a365c5b9862d04ca16240f4888b111a22448b0886510c2205ca57969302e6361a146c28d0a720cc41a7836b111a2244430881708de2b5c3a886650712105c6b98b610c5a09949d38d75009e10848424389869e0cc41b5888d10e61bd418e811107121644154446f926a36145b3862d0c190a3630c85390662105c1a7836b11162234448886510c2205c3068ad70ea21994343865d0afa0e241988d7316c209949d384c124d602841468d1a87130d3c198836b111e205441b888d07221bd418e811109ae11bc97e8315071205240a2876f0b5a099402d925c8c1b0d3c198836b1122205c446839110c224d46c28b6704ca4e9cb1580a11a4a023c07b80cd0d8e13b427984851ad10fde168834f04be5c3c445888d112245844328861102e52bc3068d9716e6361c31681e92d2605ce56b81730cca35d4357926b0486117c06883f68c1b0d3c12f970f11164584a578891102e14e4306861b0ea20c5456b866504be105c6b98b610c5a1abc02785d50c5d186e20b8d8516ce27f44a78525068e02840aa84e5298e038c1be460d8c320d3c20b825f2e1e222c8b094af1122205c29c861b15ae1d4430693270cba167418a862f84be35ccb158d1b01ea1314aca4315869e5c3c4478837111a21cc44588650222135c5028145062a0a0c30fc1190559186e30c825f082e3614b158d25011e03b41d386c30cba1674bab460ba3e247e4a624609864217f6193829303d917362f28b6089fb1fbca48826f0b8259da216d3df27fe09be2169491279a13f404a424b8fde14e44928505122611542e6824a84d71fbc4da877a826f10b43f7826b026e1d3c13745ed964a2e849c88c0c87cb1ff41f245e197de2dc462d82171961173e06e95ac8b8f19ac13290b08b0b0c9c4ba44cf8fda133a2bbc1f52b2d15d60f3934d013115ae1b096e08a8b1bcc859454388be55e2120d161048104063f6949b02021a1c0e744cf86c6285c27e93c50fce1a24267453f8d0e0b2c10e853b8a5e122228bc1f32729102627b962083df1024333861b03de182a260c45f0bb21ab224cc499274d126e335844e8933519c2c444618fe24ec222ec1331fcd115e39f82e488a70d7c0cf830302ee5b5a222c5f10c921b4a219c2a1152910ae3ef910a842f0d3414282170b1110a642e888a884f58ccb654419a2fa0aa220ac2712319084629289630226013429c80c1068a0e9c20587e10d1a0e2c505950f04220dd4073440b88ae115420a83b1064904069ef85390eea0402203c4c12d59100619086f087eb146c1c28619134e122a1f3c7c72356166c32e860d0a7d0ebe87b911f07b23cd21d4c53313a90c4e8438f610842426216cd06d20de10847ae42b9860e4e4a146c0cd1001059655d832715c102de01d813b042a02dc005801d051a1324294965902460ae416c83130182059422243138dca042423c42d98992059466e42b998de5504786833302120fd458f428dacb2323c6a784db134a566a10ac13b016e002c00e833f042a14a426488ad069e0a34acd94ff1e1a144c1ca8109112d0a363c18c96842b35446478cd7069e0cd410a416b89ca40420b2c28d09de566a063c5192e1902de09d803b001600740b596590a4a09ac56f87ab0a5a02dc063917702ca1454be08a7316a10596091852d0a823ef4470834f119a3354ac69178818f0ae48b0888b11c2031cbe0816513765efa05bccd71a9a353c4d280b700d909ae3f7842d0d321574135416b82760a3c19f803b003a05ac39f849525f20c0403d813124c2004cb2386ff05c905ae296816b0076002c00e82d9296e0ae48b088e129fa031a16ccd5119ae22fc6a7416b827605ac01d42ad86c21faca6d82fc827704ec28a801d00160ab466a8935186d0ae6bfb9773295d04ee00e800b055a031c470916102760074005803b055a23848b09307019a233420342ad99ae30e41a7852d05b23e02137c7490436054c6d840b786c2099c05b8b5284d719ec2b2409b8fe2026a09dd7f700ca2eb2036c4db1f2500ee01d800b003a354c670834f145a3ef201dc03b00da002c00e82b91a9a335c64783510a5653fc3fb832f06660cc45e68b5318720304137406d807604ec036826b00160ab4189824d02121324786431380160c4c0058935024649f493d87170cd648d45c34313926a30f2156c4c90a56) (q (ReplayFast.packedGroup 6 0x4442208d8480b3016402d8b77014a2c94094c3510a665a2c09095c50fee009c185927b10822bec12f866501bf21ec2e782dc814b016402d8b77002e018e29987f715f6265c5888331126a264c5b3811913b9016e00b84170fda59649ef875d16222d84371804b02220d3c28d844116cd0166094805b2d72099c3168333002e018cab7888b111a45848ae88b100b2037a030c51b0a86135405284f900c1037e29293972d72105c65b94ff295e263427a84ed1b1603340278d79014a34c426f83ad2af64c9c1fd4059a7720162052c45f09cd018eb5c80df045a018cab7888b111a45848ae88b100b318b4ae294af2d1a51bca5e89e7194e046408d8717290a3274052805880c75ae41338333196e3184090970f050a23e4445916110ee480c0ab82dd09ee16ec031854f033607ac99240dfad72099c06f956f11164584ae285ec81bf5ae465b8c6117ea5c3c10b80bb911613dcbaa405b841e1234094834f0a4a099c1998017082e1ea402d93db27be1d744e486370dc6166c37e80df039e18440a6834704ce18b419987a906be0924141829501761b94084820d188e55bc446814111620e4418fc45f0b5d08368bf970e829b175cb87888d0722034c088831e81a735e43fb8bda80b7083c094834f068e1494133862d0666005c20b87a92ade2234430839100b60a3c3829397049a0c04b0280fd058e18dc0848171030a499cb49806b03d2183c18f8bda80b7005c1078745246a016a052c0d30a85016e094834f2ade224440b888b10ca457410782670c5a005c2eb805b0cca4edc3588bf508be07a41228d31019a137c0a6405b882e04a41a7956f041e005c027888b0666016c5fa8bdb006e0c0c1d6964d0bc1016e20b8129069e55bc446862d041e005c447883707221d14246852505a2099c19987a903d227f49c880a3014a2b2c6bc811106060c7c285841308d6016c381878700d60ed498c405b86661d844a7820d0aa6247c32e87e30f3a12f47e7814500b6046c403431f8a3614d4af385110e261782106ce7f041a43a2107c12902e70d3cab7888b22ba458419994af07ee362ca3780cd0c1904a600b84170201042e1998498802f083c00b810b1b2e366ca328cb08217083c00b9669002e186c3fe8417041e0ccc133954107ca00c431784eb2b9a09d485140599906571469840319b165a2c6534017841e05cc00b8d9718b632c40908b7106662adc1a7836b2a82222c4478d850a4a458441b881502ae35cc06684d72806051c0a2803100b2042408586e501420e9c07981290ee22fba094c859019e18643118631101e0ba200bc20f02e6005c42b80dd0d261c5c18f8b25162204a42548b66825355041858128863f005c1078173069e0ccc31682672ade550444888170d26037418f8c5d0952361a18fc52510ae1a4c06e84172c56050418f84a984ea1d9a18fcd252cf6541c32e96090715050662888311859005e1078173002e2dcc57d8b2516220a34090898d22aa033406880cf1116224444781ef102e20dc40a896b0a4a2d8426b9403028e0514018810b100e203c1d3881f0282186431282e9871616a42ad4141806258ac0424017869e105cab7888f106e083c1999541002e361c6598bf1024227f402780a10dca04240a28141097a57340409594802f0d3c20b956f111e20dc4488817041e0cccaa082670c5a14e4b15831f0cd2005c9ed93df05d21b8c165860f0946579c38b95cd0951005e20b83332a820d3cab7888f106e19a4027862d1122205c133962b002e2e845e08bdb0242263426b80cd028e2b1cabd808114e214fa00bc417066655041a7956f111e20dc334804f1116219413389fd01421b940848017190657343ad40178dca044c08a867b2af64f9406b80168cf70eb4332853f24d61f8c06683ff2bda2b52334d52f17ca27f405086e5021210260718144863f0d1c2928417041e0cccaa0826702e62e346288c0d185a27f44c680a1019a0f9c37289b315a9083e10787fd02e60d3c20b831f16e2365c6cd8c5b066658d41b58d851ae6222c01b862f09ae4a7c695804f2be90c7e10784170c3610245b98b772c6a0c7c5b34409841e186c3fe8173069e105cab7888b22c252bc18f835f18a20d0414784088c371ff40b9834f082e175c30d83332ade222c8b094af07ee18bc27595cd0bc2117c894462f8a6a0eb49ed92a105d1186e57d87f716ed178669883a917810fde1fb8be48baf2e345888c6106660ea2204c73305d1083e0b9834f0a72083c5b88d9718b60cccaa08341051e0dac6c2888b111a223c30b867115ae1d444328861106e14945f782cb1ae61f2c14681e909ae0dec4ff82ac841f1b9c29c8173069e14941a3820f16e62bec588828d051e493c1b781e716c2222c44784d722c2219441b94af16ce2b5c3a892770bae0ab2107c3470a4a05cc1a784170f520ccc31682672ade222c4468891111e45844328861102e20dc40a94af08120a3c92781e7009e083cb4980a102e2055408485e115ae0b2c17f95308bc314e41a78be51b0e1394071962b028a0524692811901020ab420287170ed91026133862d06c22e3462e8c5113fa58ac56b80a1185a199489f8155075a1abc2ea808f23ba0ffa0b9c417053a05cc1f2420396e22fbc0e5840882e705cc101834f06620dac4488817111621dc49a80dd10ae1a4c38b88c31962) (ReplayFast.packedGroup 6 0x33fc4cb8525033618640088ce519fe14cc3d48bb304c607a4335820d19de14d41078301049a1f6405088af1182336431b816900c2499c066840b1995083e67f8bb30cd614cc67d927b02d21e3408c80cd0bb20162106c12324f50066008801719fe307c00c8c752e222ecc0f3d5c5108a252c88e8cef0a664edc332883119ca332c26a88f28033004400b8cff0032004467f81e700221d141069235176508361ae826303d24ee4335894924f621a408c824303260c0c99141e7868e14943d483e5032b02842de4019983e33bc091853306ba339415d811108c9005e0088b370032005c00881951766004463a965919f6079c677869301ba12a20cac011003231d400b819505e2015467d81e719dd0656008826318ea285466c965919f6079c6778ce509ae065408480fa832b013cb2c85250dca039407980ef032a1f8c38484c508fd06561d3865d0a7e0a8c2b4838a81f7135c28d812106aa11940a2819509e620cc41a871d0e4e45840f7839102ae120c06780d101f60e1a0cac4d70a3604841aa8465028a13cc41988351076458443b81ef072224b40ab82e105c6120ca0180cf01a20a240ca838683cf179467240198022005c3738ce50682493c14787a91766098c00c8ad7059614fc4a7859f05fe0b1a00ccbb306b2079c29c836119de52bc22588430e2e21a43f582ad0d0e44fc00c8130802f005c0f5c5210f520d1c06185bd007f14e420682b70875005e0088b370022005c63a812119b2307c3d8803f03d633ec8d889430eba4f6c9ef81330fca18dc1678ff483d731d43168337282e33bc29b81eb04be0d8c14283550d26215c06e873b04b21c5c43d81e713ae13dc18b41eba82e33bc349885710621c5c66588c32c56205c43e403f802231d4142812106aa336431683371766098c0f4810119f60c1ca0b8cef007e20fc48b920302ae58ac27b80cd1996406404786672d5500fe439880919c9005e0088c1f00221b9c19b8a1519b22ecc316826303d2040467d801719de2b5c3328ce502221bd401f886710ca0e449cd89150a0210846ba403f8222135c28d8ad70cca1d445d9853906b20914066803f106a245c0a2962b0232016648d8cca807f1bd408884d706b221cc1c882a7090a0a0c27982ad0232119200bc359066e52bc266883f108621044308817106e00fa008c01100b232c400b8b711b36073e199968a80b3004400b8d9b039e265c00880171b360d4462d8f810022005c6cd81cf00b2222a00bc1cf0022005c0878d54839f00445b88bef051a0ccc00b8d55069a14843d483470b7a53eca5780a11b0906ae20692c50a2211c416a419b86824e5c36d417386d224a41a88bf4829b10340a64063819a018a0a6d65700c714d4962870f07820edc031414180d614142354055868214dc29087a9081a04a4b2b80d701b602d401592b70876487c029863f00aa14fc29784a30fd61ef4bc241298a6e14843d4840d26221c3cb2b83b7016a487c10e847115b9043e29c80dd2d09029631f86510435018e05a92b680b71f1c8d5859b04d9004600b87a90a4a0d1c0088b550b7a016c5bb8129164a018c5b996350149016e0088347002e2d542de81090a4a1ea402d80a581422d9a02dc34f295e4584445882316e60b7cb2c8afb16220a34b8740118022016c2928347069e55bc44591610b7a1ea4a5780a5014254bcb468d8a814b14941a385bd0f5202840b9405b8022005c6ad83330a661f44b4589d5111632445e78059a2c2457406e968d08de52f2008c34700b216f40088267066614943d4805b0143030c20680c914b1016e1a385bd02120d3ca9782f106ce222c4479161106e52bc2044059869e099c199801706ce222c8b094af1a9604046ab8059179e1a4c42b88310e2e343c26e885280b3005c0088c91069e099c19983671116458490181011aae04840ab80cd09ee149c4478837111a218453483470a4a588406780d1047230ec141828b0512350426b81450212043c372880f01420f9c1d393a706f6187431382e880230164178805b0c2e0d1c02c805b0ea214dc06185250f52004492795170a2211c4052401180b61d4456b8537068e016406183610a4a1ea400889f9014b487c1724011aa2e185428881fd002217da02dc34f068e01642de810906c21f4402d888b111e458441b94af014a493c9fa811301c607dc01581450356046409240a58fa2223c40a8c5110ae361c38b8d6901c64bf202dc34f068e16f408480c304ce14943e8888b111e45844328837295e2f940f485390c7a487c31f821b05ca038c14b861f02890166199801700b22f3caa086171a9501661a7836104ce0ccc29281e90a7204046ab9541295a352c445888d111e19c456b875110ca218441b86650d0e1a3412181931a82135c18a8c3b051e19541c589ff06f5005e02c8b710666005c1a7805b1b360294b458cb0814b005c02c834f00b6366c1a3852516e202943829397051e0c044cb8619058e2fbc0b8828d03d21624a339692814b0b446cd8533069e2dc41998c5b126a3e04b3a89931b0a222c33281190e8a4584a3780cd2d4a366c29983332cea0d3c7c0888b22ba52f42d9916128de264c08d811f0232223449a8d850f4a2adc3b08bef2dea033ca4282871ae634ac398811109aa247c7e78083100d016e20b87ed2cb24f6c9ef8c5b1ae618dc4d186e30a36))))) (q (q (q (ReplayFast.packedGroup 6 0x33940308cca806f016c02c801101821b9408482d101a6316c5f7800d86622adc1ae85330ec21e947c08935132659d4445888d1b0a047c08d866f22c2457401b946f297a0eb46b980cf047a34ac40584d5050e3f3c39880830019034e1ae85330f9a1fdc5e78b8d06623e0449a899307ee223408c874511620e44a4280d300c2178202cc05b022e33643e68bb319f24ee44a588451292205c3358cfb0ffa4f6c30c963524f651bc2608cef0232033402c4117822e1fdc146411798b6365cb659421111623fc6c2405b80b6045c4cc8cfe822f0d3c4cc8c6117ea366c198826506ce222c8b094af07ee1d14021c34f18c20cc45fa826506ce22341c888b11ab6004406086e50212013c6bc80610bc2137ca42925900865652030c06109aa0fd202dc12719fe2ecc1ac853919f600441a287a901821494372805b021229b4b9a811719dd049e00880c100221ea41a781271b3e365c62e8bf10a720994b87888b22c252bc6c3867115ae1a1c29286e5022f09ec09b8051022e49642a69656826f0d1411282210ca60c9c09b4127824e14d40bc8d551ab630ec5e78d4104ca1d4418a41798dca042429281270a6a0d3c00887a9009e29b413d817902e2014408b92592cae15346308d7906623e0437a841882f300441a282250442194c193813704da2fd46cd8265062504de3fe87bd0ea2290c17341278dca04244118d8b17ca36146288d4b0a7209940718d690dea1f041c4407f80d601fcb984017871a0a8484140118022005c325863c816b45842c2896728de069406680b5013f47fc0154017802e0044ad8809f0022005c09b9669013e2dcc0088017026e2ddcb1a812716cd04de5b9813704d62c942e68b66813f004400b95b1013d054e266954e813f027c0a98c7519f605e4a328cfe82f3005c008826b19de339430580cd0d02092a0a9c09f19f6004400b813719fe58d46778127824e253c322817f0e961222093c7090e0205fa072c945107e21aa04fc09f024e03941a7833306d60924445915d26121f34199822881cb0ccc2928017002208b411b93df27b61c24380815302f203946cf8cb71af2179410240e584f2039211bc011069e005c3f7836b196e222ca7f812110ee149c34280dd034e4e7c282819308261ba417182dd071604d40a9871705061b82116cbf117ea2e841358be50bca2f6a093c127069e36ec445915d06660924aef87cd045323fc0184127802e004411493df0e121c040938236845308b4292834f0666005c1a080110f521fbc6dd83651b3e32dc445888d111e0484a7f8861106e205427b82391af20a0c26b832d04520514084815506f603cc93b86cc813f027c199826f002e0044126954104b2507a137c011002e04dc5fa824d8eca069e13c868514f9027e04f8011002e4f7c9ed870102a600b6292834105020bfc0d385eb03ba078ca05802c846f005c008858911164584bfb820582fe362a04fc34f1b762234430809e82ff0a849f2817f0545027e027852504c207a400b828f066600443d482ff0402253c384870105020814047860107fe10140f186cd09ca1284309809e840b5734275907084030d04ac741cf8502587a0b1c5352cae02d2033c5351511005e008806704f2005c0b185e70fe62892033c0170022058c2f393a30c7256bc02283470a4a019c3d4820106ca073c0aa80ef11a603ccb3941cf853617a200bc01700ce00445b98b2516222cdc213812716ed03e662e946518c1039607c9490802f019c1a38011002e08140728c61183e073c60640e58022019c0728016840b0a0418387ef04de13f407486e881cb1a5c0728337040a08dc67d8249ad1632ca11bc29f2d720cdc1b5888f102a20dc446839110e6222c8ae916111ea5a34a5e8c9d023e1c7c37a811109ae0c7400c867705523f3c02083db2f65081619b8d7919fe367c65b88092d722af2072c3470fde10b200bc067060e004414080e5183e30345c6858911164584ae2801681cb00440228067060e0a0412493df27b64ffc03886010d6e57342759071205a43641028f67029603947d68f87022208dc5ed424980221fbc1248cfb049a367a124c0110fde0924033824d053f519463a424984922fd2033c0670fb60042033c0110502011403383030bfe53840b1406780ce004414f8b37176614cc1ad8cfb183e339408884d72e6a1194677811f183e33ec67284d70d2e23fc41988711182249c28086770706243466c429f80ce0044140824d849a0a365c68bf128425b2c12cc4b317c90936022824d16e6162444591612fee23fc6c3424dac6a09345888b6709665b2a126d6350a660d4413083330b125604b3a899311160344067866f0cda046c8ae94bd0e3223fc2728c511ad2038c81380290639019e008824d1f52367c3f98066849b00447d48bf516ee3184124ccff0b12223c40a8837111a0e4443986971af2044426b8501028a0e0c08f890d0cee356a00bc359008a149400887a9024e33fc5bb8c610a7a09842c481e91cae408c44591610a9e5fdc14f8d8b1f3e02840a5804f05b2356a008c017002233e2107c40d2f2506ae06e85350355006626b8a22802f005c0088b36802f005c0088019041e31d467f95c5108a252c41f839111620484292819b0c324ee45d995e124f633bc332883101ba339466592c500c23362122d60d19fd083e00c80170022) (q (ReplayFast.packedGroup 6 0x27bc4464089801a525c044808c80eb317c61d8c1f18c20cd428f807528d102366d08d9919fa1fdc5f940898672147c3dc8933127e457440c8173176633e49dc8cfe80b7013402d405796ea46145b0404f80ee1152003c0f3000d01360268aad075d01361e883dd07be3c92003c00d009e0a0400380570ffe075c871949704e200341408057009e1ffc00381d704be0fac6ac8c3b19b2013419c9541118e352a02bc0070502013c13d827503ae17e40e0860300ae01f61b0873f2dae0b9202bc00d292e097c03e804d00ae117c868404d9ab230ec66c8bcf009a324203eccf917de316c6cc8cb1009b0484026400784f6001a03acc5f0c52316a030cf352ee20f2c795405bafea3cca003c275001a0a04a4b804f000e016c3ff90e280b7001c140804f00b603d4006949721be43441f08f1a80b70034030808f00b501866978b471782343c4e78cca80b701d40278281001a525c003805b01120d8439f807d034a06d40468787086a03b405e856324b204c414c80610b4e115a030c3e9001a437c7d88f1b218e01842d6810c817b1cfc1b0895705ee0c6c14a80bd0b4e0b9205ec3e923ba110a03ec1e105f20bd47aa829507fe01f4098408d8e7e0d843ce84050b42115c4ab8563074102260068057011e022426f8403080a0e947aa81e0811354bc0998ff080b703d402d80070502013ca9c800d292e0234025825b0e7a14dc18c808903c23d540b64089874a172c8e1800f00f62b8a02dc00705020034a4b804f2a72015c047800d00ae02247aa805b234102260f083a50806016e26f8088800f0a040ea81c9037a0034a4b804f00b61ffc1839135209e452c8358f4905a216c402e83e1247a001a02dc28103aa07240de800d292e013c18180cf0f121e543be843501a6015c05e805b0406117c5aa8d5912ee3242069c3bb00ea54bc0998fd31f963bdc80b900b2026001c2c79284819f0a0418181d5001a525c027825f019e015c04680d31e6e44ac05e83cf07b61e3c88990f9094e226c80281391f69034e02b949700b6080c22f8bcf19223b5c09096211875033e1818075011102f679b912b07c64482046d52f0266401480983e11ded0226a9781332035018662f8b1118762e344e78c1e80b7336467c845f1995016604680890055015e6978b47185a320c5e08ccb0f46085a027c27b001a0a0432f404d8f465882008c6f321d5003600885510019010eb418cca802f02f4a7a400d8022005c13881f102060032018c32303ea15b200bc00d002209ec17d8011001a005c018827b02fa0304372804d27b64f7c089886d0c82215409a80e7010e06a49bf40318022003413d80c1144e005c37288551466044c026817d10da039c02d8043001a0044060904b02fa09ec43681f5144e005c3728855146600c4089804d01ce021c329864d0646013c02b80590a72305a02cc0111466003406086e5022601340be827b10da0164073405780ae077c1d2807b035201ac29d84e51f923bd47a88f0b201e163c46d4043801a0044060904b02fa09ec43681f5144e005c372885514661934089804d01ce0c8c02780430a72036c1088c1680b7004400695cd00b3036c1084031823200c2021c08700ae004413d800d02fa005c0ff81df074a01ec15580311fae3bbca398fc08063004400b80612a5d005e006823b002100360068017183e00441278c750062133c0f38cfe806300441278c75270a091200bc00d002e004426780c104e2093c1a78345082a00c40218c610242571493d968b1082199418580de8087004406081f104e221b40b886e502120cc414282a510e6537a01bc0dd05aa095a018c4cf069e07c46068cb70662131c1b589350346222c6538a0b2d9e10942004017802200340f8827110da05c4127834f01821b940848017006228cc371805901f100c69c28010802f0d14606833106d6016444686e310e628cc152828310f1003600b800d18ea00c4008878b0eee0912018c017001a2ecc66c8cf918ea0044090803114261f3c67f403199f233ec63a801101821b940848a1501f63392006c017001a30ec606803100221e2c3bb80f8806330345c68c5b1382004406086e502121fdc6308a1318ba03ec623400d802e5444008805b002e00dc00880c10dca04242928331142224d4067803100861e943fb81430019033e5fa968b1741010e00884250a4a28440218d9a806f00dc00b80112a22016e13f864d01821b944a782250212016a028c15301c500de00880c10dca042400b9511006e253c371805902e209ec11240378022005c06086e50036470408b8307126a00dc008801701821b9400d91c114da01440308d9b0ffa0ae45fa40618a6a194c297806109d6503425a83b51505018629a83ad0976142c238821d2bcd014613d8010806f54bc27280e31fd9005e01b80110f1600dc0288bb306b233ec008827f0c9a030437287771466089408485a32e6a005c6774051806e01440304083869e10a47c040518f9a0d3c008827f0c9a03043728a33044a042437181710b46016462e963518a2005e13f83450c9a089c191822500a2005c2b4874b24b206dc4544061806e0d3c008827f0c9a03043728777146608940848c6100b71b8c0b88059866210641b5403780b2016c01b8cd9176633e400880c10dca042433593b924f6251408c812311620e446778745290a) (ReplayFast.packedGroup 6 0x264c3fb888b051e04646b888650149040e1ac852d166a33c40f4973d016e098c31e8ce30a2a0e5cbb0959b11c20464639915d10ca0a3c7a28cf7014b14e405282ac81eb03d408141078a4602840658e6d01da181a081c33f003a16f407cc523014218f43d59523155d03d619f87a90a4a065400e40598d461aa422740558cea322a005c00b1706015402c80f509a62e2207ac00b027615e45c9834f01bf14b442340b58a6e118202cc00b17060d3c02c8b8b01be3ef202cc00b171e01545c1813b069e14b402c8b950186026c5c9851912fa250412f815d005a0334400857e8137148c3d4834703290166005813b0a460d3c3d58059172614649a78aed00db0284a8d405980162a2c5c486df170101560058b830a5a0d3c5c8876b17260d1c3d484db0276148c2de81091e1a02845c5400b8016015405b805902360de42bf4059816e01b404d80d3004a4fc406680b50182546c081827f0226049c02c80f6816b14b405b80d3004a15044719165067e01b404d93f1019a148c9fa8697082e1d8407a828f060202d419a80c71e121c5430c86e304be004c16380c30b1a10fc07b85a5263a104402c40b591c20d3c9fa833f180216f408980b481eb14b4012854111c64594acd834f1f7a2ea407c8ba7130e2bbc9869317018e3c242d98621020d026e069802517762ebc1ae81af09a603d2036c0b70a5a034c3f88063013e01b404d84d301f30d3c5ce825117c1027e327827f2402049a04dc34f0a5a026c28c8b0111122e9a04dc34f0a5a566c4238ba680db2ee45cb851905de566a031c7f10ce2026a02ac0b70016018c02a80250a5a01b425e857f0236134c5d78bdd17c20d3c4a087be80db14b4012959b0a82238c8b2806d013e03e406381178c3218f207ccbbb06ba06bc07ac02d1761027e11d8ba680db14b42a088ed1032238c8b2806d06e2027a036cbb917f21f445804055867e16f408993f50f5208ac036851509a60152036c523175e2f7457b87d1111602848b097f717b10156296822b2b36150447088ed10320154180806d17762fec3e88b0280db0d7405a4063816e4fd419f800b0f56517c2de8113004a018c2bf80c90235018e296959b0a822384471916122ca018c0368495249e4be408c807b0a8e039c04fcbb51c022bc2036c52d0a8223b440c88e322ca566c5cb816d069e0cd40638f0909e21864371825f293d018e5dc92ad102501560b68b96805b256cab2942a804b146407c400b816e002c012833f018616f408486a70a5a0d3c09a834f0a5a1dac5f08515072e4fc403688e5019a097c41b841a804b00942a88341114a58dc3258521018616f421f82b5081e04e4546802d06c9002e012800b176e136c02a8bb91096238c1c88bb9176e0cfc2de8109175e027c376864f090e4b7a02ac52d00160d04b1b86e3175e0e5c2de890d11c604241c189b6804b015410a80550ffe009407a833d0b7a044c08485230d4e14b41a7813510461dac08b8be117d6145403193f0826b211c5fe4117869e14b4411876b08f22fac0908671174d03d65db80551772212c4719165004a03145d786ed2436148c2ef402580aa1ffc353809f0a5a0d3c09a80f517ee2ffc57f8bfd04ce009207ac0f50ed60ccc08b8be0826b0d3c296813517be1dac5f04135869e14b428a83972b363ef4476881902da19c410f8be917ce21bc57c409f8a5a054a02ac0b70a4215242908055033618fc1a087fd0f8e04d43d485bd057e05cc1a7809e82f3099c0bd409f8a5a044c9fa80c3013e1d545f18bdf2c6a02845ec409f8a5a2384476916122ba20642a397f71042057408c816d019a027c38b8753297a2fb204fd33d05f20c8c0d8809e82e72edc5dd963501422ec202ac6a70a420d0406185bd021201548e4838302e605e20bdc5150e2905ce084817317be208c5ec4179976e2ebc5d8852d0a2a0e5c24f840682e714541a7852d0eaa3ef4476817310320ac20b9c8e111da458440c88210a8e05b408c817a82db2e8c3e88aee82d30d04ac24153976e2ebc5dc973b0ead002e0058bac8287145460d41398a1e58e209bc2bb06f21122093c0c50c9e5eec44c411b8992134c5ec41178a2a0aba086c27b1411040e0f991fe81f70c14140818500e103e628a8be081eb2c0428c8b01003e2c0a079c5190a2a313206fc5151711034e3f985211391033e09089d902ae08cc11893ac817b1e8c19b81e906b2413446e40a9845e0952003c27b04ea001a01fc3390f465a1a003c007050200fc60f8b37176607a467c800d19fa18ac19c841704be03cc07a80ed017a4c4429385390ff633fc33592d510be05a43c68f4b07c202a205ec00d0a4618f492d91c8807f02f41a7800d18be0cd41408c5b000e097c1b4888b22ba033c5888271018a2e349dc8c610f5600fa067c25f017a0d3c0068c5f066a0a0462d862b29c64d4205ec27b04be0cc400680bd069e0da4445915d0502001c067827517e5033e29180c3001a36649dc8da10c7a14e48e4925b01da4c4205ec281000e097c13d827506620d3c1b6888d22ca4e1c5b080bd06620d3c1b6888d22ca4e1c4508bda817b0cc41a7836d111a2dc45f781e90c7a18644f7403faa36148c01f408d8a460652044d51b00eb148c05040078502001c12f800d00ea09d4003828104be09ec006949701122d546ac8cd9072a2f3c0c8817303d2))) (q (ReplayFast.packedGroup 6 0x472430c951b0b7a496c197856b0f725de20f6c1ed042b02dc2908347018616f405b829d026b4724b8a813483db08540f6805f19d202dc1a78117282908564ef81ed83da341c198852d126a0a446c988c7197d07b60f684db053a040e29b80b70a461eac20688c70c7a032408180752cae0c1c02484eb025e24da0f6c1ed0a5a0cc449a834f01620aba0f6c1ed118e08020f6ccf503da33aa108c7ff0ce1083e08780b6840b199494a41318b8a0be2037c06f0261058e29087a92d5e1034081816284070374453420198f61c6c67541398d0a069c06e97f28197031432b83450829027e29480b7099204e406a82010346027c28c854111c645941018fbd00ca0c2400587b701961cda101c4c90a52080c04fc201034604e406a80b7184a5fdc8b0888b040a319c3f880cb013e002c2c48b16840b5504411832f12fd080609c80d5099214a410085190a8223848b082051556309a102c4c90a52080e28c83ec840304e406a80b70402309c61296350af2308a100c13901aa132405b8529040215e463581232fee06bc93d884122c213bc33288d11116125cbaf83a3162e162422a80dd0015080605b813901aa080463595410aa214f2100c13901aa06bc28a9635189504e609c83390a32132405b85290a82238c0fbd165022e1ee20b9c66309ca299209cc173016e043c0b981a3126a04e45dc41f38d721faa0b9c0b702e615e40f980b702e615e449a835d24a63ef20f6c5290eaa145437a849f2df905ce0b981ed03e724d468541ed926a58d46834173816e192c486894f07061b8c0b981e7126a33b20f3c9352c6a33a20d1c1a3016d0786b9086890ad907563408539043213ec2bb86cd0be60b9a02cc3350a3214b44be8059137a46da0cdc51d033505ce25f817283930d7c9e54051ae860142026c4bd009907062b08452837b509cae6410381b6040a080c2f1020106de13884ac816709c424e40af80162e3200ec29d003902b60598516800702bc00180ac836b1c8482441b183623d7c1048f568363411c966909a83530f6c92e40598a3201620d1c3471149066e37d9387244a122a071d3d501c5032e3f882790d06524439a80ca83330d8417e419594aa2e7c2c48b22832333b4b568cf6807b0d3c199803c831b08bc0f6405980b225f20c1c7f921b905ce28a850908da12aa09dc7ab06c645d419e8879067a07c413880c5017204ec1138ab302e600aa0bfd317295250ac9579760826f04dcb2f417ba9b203e206cd1630fa1035605b829d003a09d414e801d01720cfc2de8325018603642e440b983ee035405c417381b217f20b6c0dd0c0d05a61e4911682a7022c0c140bf84ae094c2df822e809303bc9b980bf009105369fa8328827709c40f8833d28890126024843a826b1eac29c8458821b0cfc2de401d803a002c09a810d0272132405b951b02123c3209cd25300c904d600e800b021a0d64a57916111c2222c03285090a32494c2c48b628253339cae98cec821b04a400e84c900160d04086803a82535964094410d821a16f2094c01d0682002c05b848d0b7a5d0c086c10906b214a40918464820f45942c540d38542032e36786d10bce04fa039c6810da1007600e80b6803f1d1c0cc401d803a002c065801f00e6034c1ac852d020d038e3f880e2820f5d7c31e861912da031c130893d0ec62d7a069c0d30a5a02c4baf979d0ab2087a071c40d12f21a0429c89252936036c2288735125e041a039c0d319ea146415d959b18e6018c67b975f0c7a2cd430c89f0803f032c00e800b021a01cc1ac852d01c602c4a158541019a23b440c85892ebe25e410f8b6b003e2dba058c51913d501ce1a081690c9658dc38487012d5e02c410782a100e6293a086c0cb003a002c1ac80c319c65cf428a942b019a5d7c4bc863d2d5e2cd467b861913e233d2083c13f0d9103e6291863d01862ae2065c08d00390286b0287f10e7a11f40258675191601ac2f88798811b023431e87ad155e191c150401d8142002c00e80cb19e202dc07c8d8f066a14641a689e12b365d847f98ca9023212546c840f9869a0d0438285210456517c4b087c716d2364413081e9066616243d2888b111a0b5c2a7886119520a0c1808200819702dc00e80a1001603e4086826506b20cfc29193f50b7a030c08981070c7a032c28b921f0c320c944b680db076235bcbce839f1b2a046e28a8aea820f030c291826506b2103431e843b243e1864487865b12da11dc3d78d6f2f3a10c428a8539020d0436115945f0a5a0434083851516be00546b8410d8fee2792083c26515d61c541998b6e81f303e467a851906b20aec57597612b3633dc08c849518e503e6296945f19ee4ee44a588c90319007600e80a101f21ea404640f9ac0a0cfc2de863d011a03e4321850d00021d042c1408d867e023207ac62b0676126a052c5350f521484094814c8143002c2968359014a028405b85510ffe03d409a8265021903d66798cf524a6338c42586ed11c618f48b296068143030419f801d0a464fd42de80f50ffe0284083832b00d21d7a081c535277503d62a8801c814b03d4052810306b214b408d81359b1e1dac6c6411bae8614b4132842f1ada2d7c4378d6e82072cd46798cf110de33d2052c103016e14b4ba180a516d235ac130842e814b5d0c1ac852d04ca18f42178b5f004e07a42c483331936) (q (ReplayFast.packedGroup 6 0x2c019852d004a0cc4a0f889311921d54148893500be019413c83311102326a019c52d004a0cc4a0f889311921d541a79513019a0a4449a806d0076017cb3a866500664b1464d403380da00ec0128331283e222c8ae852d00be4e2438b96750cca00cc44988c90eaa002c1a79513019a264c08c893504ba06b4962805880cb009429683312cea1994036803b069e558ca89405980da00ec0618523001635ac02c80651add017e019852d004a0cc4a0f889311921d544c98119052224d4036800b194a27746b840338a5a0094198941f112623243aa888b22ba0d3ca8980cd13260464148893500da00ec00580332cea4e243328717258a5a9464d403380da00942968331283e224c4648755126a00ec05b8d83013635c2012c05f004a01b409b803a804b009419c80b100661864036863d0075017e02f806d0076002c05282ba80bf009419c80b100661864012805f00da00ec0058ce70c56030c599802d86861052012c02d01560804005806d007609cc05880d5068e192cb1b8579008a0094036803b00360252055c0ab001601b401d802d013e080c67a4025acbe03549ff86e3001601b42468025265213945998ce9036a1c8421a820704ee4282055c02d0162027c036803b0af2597c06a801b0202338a016c02d01d601b401d80950136080204ac18719c500b6075802d016201b401d835d012a494c67580ab19e90256036803b012a026c15d409580da00ec04a809b19c50256036803b018602c41ae8523001614540bf9317285606b433280cd00cb1744032402d81aa01b401d80c32cbe1ff4058835d012a05cc929802c812b02c41ae965f00da1ff4005835f0a5600ec29180d5068e4f7c9ed86e50a964ffc3288109012a01ac14b88b508c904061ae800b0a2a067c0bf40eb8162447407581af0a2a31c2075c0b100da00ec291800b01d633ac67381e702463dec061927b08c6199466385d101ba582403240eb816214540d740b780da277c6c040b18162017c0368cec816301b401d85230186342c37281090a5a026c8e48cf70706132467685150eaa127c0c840a582da1122032d21f0281014e0598069043d00960888100803b045c019400b803a019401280b70a320d747de800b00be0ce45ec81f70b15009600e806506ba029405b80530a2a009404d8bd880a70d74052852d00a502ae269802c80a7002c05b80ab01362ee40298be08157002c5ec8053176102960058fbd126a14545d74065803a002c0368103003a01b400580b701362eec49a8bec803b0294032801d015602dc28c87b106b218f4baf861901622c1c01987b909a652fc60d40b18a3206bc19c805f0e1a1ee40838ce281570194052801d016214640d780ab066a30840ae8c1a81630ce428c81af015702dc28c863d0c321ee48b294bf0b16046a052c0ab00ca0d6400e8519016e01b4baf863d0c3202946138b1904c2155a055c06506b2007405b863d0c32029428c806d184e0dcc63240a58a3201b402f870d19d9014e1988a308037030c325890d068e15e437296370036014c9ff854b01d6082c36240658a5a0d6403280a5003a02ac05880b702c65d7c29a8a89111616241d98b168163027c05b80c3003a5d7cb5792751ade02c451840ab813e02dc06181290a5a02dc0b1853519d62a240554129ad5e33d2052c52d003a02dc0948195034607ac052809b18c5029600e80b71e8a09944ea894b061a23248b58755019a029462641eb86b214b405b83312cea5594a8941a383463114629851502b9068e296833113aa1f244f14195825202dc08d809b1a0633ac929815d89a62baa08dccf119c60aec08d4129825206bc49a81230a2a49ec3358c48825301b40d797390a2a21144a5812880cb007403280b7018601b40ca81a318b2057463541a3816e030c296806d0766224c46487551b0605746b84195816e030c0368d0b19ee05763d480750dc90196036815d126a0194627415d80da33b4032c51500c9040e600805f17c501b606a80b7021e01b2071d59b180501b6036800b02ba02dc071852d03460d340ae809f00da040c19a876b05223154ae48c10820706540ae809f00da319c62b84db0205068e0ca815d013e01b46128c1d0a32068c26d93d51845068e0ae806d2b365724601419583460576107815c82cf0d8c3d58523043d057600e806d0016059c1a6852d032a05746318c4909a6211a0aec16700da002c00e81950a5a02dc1a6826503d62c1c1b6888b22c20574066852301860e9cb8c863c83d702dc09ac5232a36031409a4195803a07ac05b416780da002c3d58167016e00741788c250a32019460e85390e7a01d4a8d821682cf01b400580b7003a308c1ac84db02ce0194a15959b183a033460180a5118d059e0a1806d816e07b4071806d126a059c3d880b70a46030c03681ed053a043c29c863d026a472430c951b24b6031c10b856b127e1cf440c8194843f0d0c4b1827103e208568e5895482cf087c10a80b70a46030c03681ed053a14e431e813523920d3ca8d925b1f02085c2b5888b0e7a059a10fc93500d9040628a850908da12fc281406d816e07b407181ed02021cf429b80b7053a085403682178a46030c31e8135239216f492d977a80db040405b85230f5601b2080c1ed05760404929852d016e0a742a088e111c645848b28523018614e4071863d026a) (ReplayFast.packedGroup 6 0x296090834b05220dac293888b0af621dc38b9515034d00960d482ed014a07dc13b80250396087a012c1a903ee00942dc934b01e606a40fb8335004a16e41a587a3001a222c446888f22c2459441b81212406055c27680cd2972050411c8283020e1cf408b833f01aa0514084955081ab12f426a843901a9041e01285b903ee041c0d440f3835207dc19a802501e616e213bc277014903ceb4580f284ef06a40fb80250b720c14083c1070756045a0e5d47d035105e61b182d30151046eb02821c804b0c340fb8277020e06a419a80252a82087a012c1a9022e14740fb8335001a009418980f30e8a03f40a094bf02361ee40bc8619018209ec00b80ad00be298499e411b81fa05040fb81cb023509de006827682370094006831301e65a3408c81f703521d1407e8141139e521417e811a86270cfc147924f0ce21d4456b80990ffe172c30a8c8b05720b1a186c1a9014a0bb61b881f6804b06a4012830d020d00960fb8025035203cc18080a50e56045a012c1f7001a06a418982ed004a0c041b880a486270c4c05281a906e305bc08b431383520cd400684950ffe5504338821e84ef09dc186c1f7069e5d4c08b4169a23a094a030c061061a05a41898f2c86db07ac9d081e686cf0ce490787b90dde147c137435ba14a1a6c8534355a4f6037a1a6d27b0345008e83880231f3d0bae0ef81e505d6495a1a4d0c31fd604f47894347836201b4122872f04a50d161a7813706b604021a0d185022e5b1c125433789d606f486d432f8c8e2a4c09f4091866602441b5432d829611d419240118ff20042194c329216e42e41ee90ba86530ca486683d321ad0ca61eb83d1219d0c7622284328443147428f824a82cb0cf4112816504410c5e301941c862b0d642b84293867a0a4c37f82c686270c341e38f3c861b01840b483dd078a3cba0b4c3e107be05a2184c21b05e90bf69fa80f880c30184bb883e3079a4442174c2e9148e16ac4c042fb920e0b342ce948a85e342f486884211ed10bbe099962f08e61342174ca4705d20f541de8f2e85d33c941e490f085cf0d3c1ac81368353003413b411f86a255f201ac0cf0175006626b81110dea0d3c19885332d964c4c232888d111e0c747e7871f023e21cc40a8035055200642c881a884c7098c0bf8265050d0b96036826504fd0b7e315878084c7098c1338136817f071c05f42dd899a254216cc39913350b5e006819085ab130c16a40bb82420dbc05d962085ab044478641c9814a06bc4f981c8859f166c16342cb8aba5982124c25709aa0922089c11302190b06300828103c50afe00687fe8573061445b401d8eb21fe400e901e803f2a94a1c801f12490ade3ff8010856b0b0455f86a30d56451a158c6cd0da61a043fc42af8636578a156c34f0aad059eba98228827704ec0b340438186148c8e4400b8016010a003c00b000d0036005800c8557002c37942a780160e02152c00b2a5d0a7e00596f68537002ca4b428d8016329a143c00b15f509fe0058bf284ef002c6cc427380163672138c00b1ab109be0058d5684db002c234426b801635a212ec00b174109660058c9084af002c6414253801631d2128c00b1969093e0058cb6849b002c68d424b80163502124c00b193909160058ce4847b002c5ed4237801635da119c00b1af108c60058b66845f002c692422d8016352a115c00b19dd08a60058d86843f002c6c2421780163622107c00b1b15082e0058cd88403002c66541f7801633e20f6c00b19f507ae0058b1083cf002c61d41c98016311a0dac00b18a106c60058c1e835f002c62f41a3801631820cac00b164906460058b74830f002c5aa417f80162cda0bcc00b16e105ce0058b6082db002c5b941638016119a0aec00b179d050e0058be48283002c5f7413780162eca094c00b17e1046e0058d54822f002c6b941078016365a081c00b1a5d04060058cfe81e7002c6cd40f18016356a075c00b1b41039e0058d9e81c7002c5fa40df80162dda06ac00b1a55032e0058d30818f002c68740b7801634b2058c00b185902ae0058b46814b002c62d409f8a660d3c090968b24060c2cb35409b8c925b9204ac6d10d9e104c3e2406d801633f2032c7ad0f5e01aa02fc3192595016e2df81c880b3002c63096a71b41015e00580571621013602d804d00b20ebc1ea910080b30f84be340118016198c008404f874a013c8e140538686039c0788220808b002c2a2403d8a3a4d3a01dca35270e5b1c673402586c20dda00ec00b2bf9006e3a2957e8017009406a806d0076002c00d84c909a61364622816d1851006e01280d5003603cc01e80d5004a2c1c00e852d133900f606a8025003603cc036803b0186148c0058053005a0d241af8619007a007401280d52976238c8b280c72b36304a01ec01d004a035403680df18d5006e036803b0186009406a800b0196011401e8279013e192c2bc801b09ca06c4587403d80da00ec00580cb003a009406a805906a2017c01e8515189255bc445809b22c25fdc622403d807a007202fc06d0076002c065802501aa2c3428a81af01362c3a02cc06d18ca2c6429e8179189d007601280d500b2309428c806d184e00ec0058c1b09a6017c583801c80bf306c269806d0076148c029835f01c5016601280d502860354012806d0076309c0d7809b183900ce2069304804b)))) (q (q (ReplayFast.packedGroup 6 0x487c194865b001e18448ff80b6862b001c006827b0502009418a823702e6091407686dd02460bf4303826a862b0a04012827504be003411b823d048a0c54125435b83da08ac984810086a708c4a3e82d686830294012862b02fe5504118432f8666550a194c6bb24b502161dd808484db0eec136431f8776485a189c3bb0bc502461ec809086230f6c048430d89ba0242185c3d501210c261e9809085df0f7c04842ed89960242174c3cf01210b8e1e6809085c30f2c04842d987920242164c3c701210b061e28090856b0f0c048427d877e024212dc3e3012109061f08090847f0f74048421d86c20c2200dc35f0035003e06d800e842b00d446341c98a6a0cba0e0c281100106fe96882d882f7023c160411b801a5e9204dc27d013500b6060802c81e715bc0e040cf84f621b205dc353019d02d61a98240801f003c0bd407b80ca0e3a02bc065086d012e1e88090806b4b1c00680570a6e01ec01282e500da012c0d78331069e09fc01a80070e7a1eac1a1823701760444b50825111160d8456b830310ca19942ba82151f3d01ee34b8461003d015e02b804b00d64f5402b834f006a012c09a802504ca42b42b8888d03ce45941a04057806a012c39e81b127aa009402b8ad7048a1bec9c38939127623144598135041618a418f809109be49e421c850708e203a44414057809600fe0068346806b4f5401a802504c604dc0bf800d00da18ac1ac81e9009606c401f8867068e012c0d8800d00da1cf41b08ad70606199418896cd048900d602580f300ae0b5c0f587a3006a065405a823f00f5015e1a7804b001a49d4079811b04c24f5402b411b83d20984006804b000e1cf40d780bb2d420944445888d06c22b5c18188650cca395c188880a81e7003413f804b00d502869c3824480f702d4025806b00af0d3c0528369111a4594012800d0096015c0e481ea80af003402588a100ad01ae07980ae80970c140254055804a054414d89fb0495012e39e8055094614dc3f5831901420c8416487852c8e0b145288323056a012c0069605021a01ec035952102fa197a03dcad7076a12dc03d85d280ab0284b02959f0439012e05087f10096096c02a955e814306fc26f80a1001a0c4c08d873d2af60bbca42411b837e137c39e9553023506fe0df82b5856a1fc415cc00d297106fe15a87f12c0a14dc17082e3043a0ae40c282e9037e226c2ed83a520d21c3a0dfc1850bb606fc1d2811c85d3003418942b98e7a0b84171868d0d0e322cb02821d056a1fc401282b92a620bb48ac826305d10bb6006831311d10ba683790750d4a41ca171c73d05c20ad43f896050a6e1eac3f5832105d21e1cbec800d030a4b8c15180ed004a0b8c11742e981221e7494d832885c30ad43f885370e7a1eac3c282e10fd60c8419197d925c600342f782b92a420b8e03a865e85c358142fc821c856b581439e804b04b60c8418c821d2f52547202ac47d00a909de26a8090828b1ff43fc86970289095e70f8491091e3f92126cfd91c3e124c846423f84c60092117c2b5157e0d6c55f869f0d4a42aa10fc08b010e00aa100c13d11ae3fe2026c04d080a02420fbcfdd20061a8c80641cb88be02420d9c4232ad506a609982a51fbd05a609982a51fc1055e1a78fce827f191c09f80652e1105163d8801e80c3100c0308090828306c41158169020104be1788f63083e3d9208ec3ff05d20242081c6350121032e1c28090818f20f40ad4035850a0d3c1988034816f0cfc08e401784f6005a048c091040102c609095a681570d448e389a881230034081833502820934055809101960034081816f016202dc05a8301062502de1a79753016d02ae12b834b0122032c0068103066a56f409082912a82222c44684ed045e45848b281572e1a033430c863d018e05449d0802501564f5413d80c1044a04bc1584091801a040c19a80910283550411740918a6600340818351066a0dacb3a888b111a19948b0916528de033496280c70a3e02440a8970d0156009430c827b01820894366812f83a603da08bd3612ec904161a8809080f714dc03d81b3020a04ba083c13701e705bc11e40d582fa0a4a052c335067605fa00fc0d5004a003403680a5003e03cca75827f033a064419982612a86041a079c01f001a094403680eb2b8a4584445853302420d2c006836b004e578493d833304be085c33281912c0a2a5200fc00d04a209cc00f946501d5007e8da800d04e601b4128827f01e6222c2c4819104f608dc2f2801f042d03ce090834b001a458443b97f702ae085c06689250d021c5cabd845505c6040c25784a5047e137480640a5801a01b40d7833104a20a14090834b004a03cc7c08993014a222c27b823904fd041e9ea821681e7003403681af06620944b4580ea81ab0094006806d04a2035413987f101d65a2c1988333035e06740c840d5801a094403680250ec21fe4052827f01aa064419982612a82263410b80cd0d0255ec22a8103074a137414084eb20a90356006806d04a21d843fc80a504fe04841a580d52a820a441b5821709ee222c8b082390d0202b40ab828527ca03340d78913064a258a06ac27b001a0944090834b06160cc40d780c1046e179426b82170a6e035443f88451072055c0a380cd285d035612882e10e2e568c8c186b92b31029600680a506620ccc0d786cb05ad) (q (ReplayFast.packedGroup 6 0x1a5c00f826104fe0b542258189035d028e19782d6802f1a5c00b95c9003d017e11e97530251005e05181eb002e017c01a816d02e608f44e7808d0495017e01a81ff143a1864327803d0a3e5c341a79750802f07ac01a80a3000e0cfc3d8824503da14743768201018219cc00b84eb016257bc30c822700be07d42978920802f028c0038201018219cc122803503da07ac26b86ed0a3a1ec409380b12bde186400b822503e60434a7882c321b507ce36a820a824f001c05180c10ce6091401a81ed0dda1ec429b8127037e00ac88290b9057a46b411280cf064607cc0184201848a00d40f680a303d604dc26b83590dda1ec43d180a502fe07a410a8201045e24cc2a78283011a02dc105802b0c6644149559102845f459c1224201814a00d40f687b10401085605281eb048a00d40f687b109d608060589649107d02c609b83590d020854abd80b104a507ae01a8537270a15ec052871703d609147e881ec83d7028c9c280a5006a0d3c1b5888d22ca05b40b993a1021e092a0b6c34f014a5d4c1b5816d111a45949d0808d04dd028e3d880350556198cae48307066e434c24686970d020eb413690e5219222e42da80a283af0c1c272805105564de20e5c0af04c207aa0cbc25704990346198833900d90246366822f0049012e003907a800b012c00281cb21a9012e2fc85f5057d01060b686ef05ad00160eb8599039607642cb8041000a03440e285930b2a17ec2fc85610afa080413c804b1e6e3ccc97b847b109e227c12d404b840209ec048905f22424bdc42488ef2852448c2268f8d032e1e9c16885bb224e4944025420184f643d487c8f2120ba4bdc103884911de50a487d844d1f161e9c2dd827721fa2014100427b84f643d479082e321d909ee13d8091056a443a13dcf2b04fa3cca12dc25b0725075e2fd827a81a3165c0eb81d90bf603440e5909104f717e427542799e720244892425b8bf217ec2fa82790002164c006825b03ae072c2cc87ff082e44d484c862905360b94a5894a084f3072c2ca85f50bf20034155800d0ffe44da12dc5f50049072e2fa80250b2e164c2c6800704b61ec42fd81cb0b2617d42fc820b007a1ffc16f42718536402a12dc5fb0396165c2c9800d0b1a09c211fc8d504c2273c4828d3e83f7001c0479690836707ec0d9830b06123c620fdd0b71e2a0c4486741b39e22090485d4183a43e06aa081c103207a060c0d982e105d23cfa0d9cf3104b644620c1cf4322760b8c88d412d8a6604b2097d4e92d410106002942500823c82096c7232785045e17881b3025d03f613d81be8097012c883912906163d02025c04b21fe0bbc794404b8096024479d40cb9fbe3f6c11f8fdc816f0cfc9fb889b251d01fe0de84eb030500ae12280cb0415004e0068007042a0cfc14783012c0a03f405b82fd025a00ac163968f002609e40dc8117076e01fc1cd402b801a085407e80b705fa04b4b02870713ea4f9415180d700560c944ac402bac0a003410a80fd016e0bf4096870713ea0a8c06b802a825b001c00687fb047607ba015c301051e04b41db802a825b1d140fd812d01b61b5a0fdc301051e00aeac8802a816f1d1429a83ad290a137c096812b087212c421e80d709fe02da03fc43d030a01fc0fd939483df07bc0124117867e0a3c08b82c72d1e004c13c81b90bfe047213cc745264602640968a61087a4e5213ac007001a0304baf86730442097e19a80072b6e1ee4371861907e20a843b9838d0d9a179c3fc4239847208ec1184239866a1f6c0a194bf139e08b431e86192a5a09aa108c06b04fd05760ae8261007907be14d865f04c642ba0f3d541042d070ea3e8230834709fcb9c8216830f00d410841718cbe0a6c857416182663fd20a3c19502da519406f410b8242094207ad5bb0b0d00f6105803d04dd025e2b780972a1d03b607381a30dde03aa068c0d105de012c78140d19e0e024483f40b59e1e0bbc84c40a3a4260c7a02ac00d0ffe40a201ec03d00aa09641a597530495015601e818704760d3c0f386ef018209ec19a87611f020bcc446851310e645944b1836702125b7c154403d801a09c2014c1c3038a0182003c275000e003401e827f06e200a42c4888b22c24574bfb8217042a03ac9dc8328807b0034003831501da09ec140829b0a3a097c156400784f605fc006806d000e09d409b4007800e0cfc13d80ed001a0a0414d83150a3a0cec3dc893b10c6009446e81711272231401480f5051e040417f8215058e02d4162402981da0c54006827b04be0dc401e835903d20a04012829b0cbe00a4199956f0216222c446888f22c245744309165106e4ee4b49805501d6058401c827104a2028c0138121131a5fdc27b80d1042e08e401a828904e61ffc40384d7103e45040a3808509d500a6006829b004a07a4036820b0a3a03d419d87b913220404499893b03de218c9d380a3005102d608486e327ba08aa014c2530a3a1ee449c88c512661e8c1ac854f05160a248b0851d268e02d4901822b01a213cc01a81ed0dda135c7e887270052120201ec37101da0c5412f803d0d2e09e400f8137069e057428e85b6807b0dc418a800d004a09d413f8137069e00f21b8c32904f60b5c0bf834f01da061c12f857081db03b4194c281004908164a288cf0fae081424b40ed8d2e001c07685230186003413d863d2392) (ReplayFast.packedGroup 6 0x1ae4a1f88e900ca013c330817b03c6104c30880870566035c1ab4049867e17fc003800d01ba1a1441780e10a0a244ca28832d2b3e055415186092eee10f2019c029007e005404f824f032a041412c4029801a00043fd81450bfe18f429180c30d72472400c8f55003e00cc01480070f2a32040f283a5260100ce101813880533d54003802901164d6a014c1df074a018200fc007011e07ec18b945b0f2a0e9401440198186001c17e810d10020dd46d5400180320004062863d2ebe546c012801f00ea0cac03480ce803f001c15281330146401c35186ab203a405434a80b303a6516a00ec40d0a6a04fa000c0190002007c1b28033000e18f40618647009200740a080d305fa5d244004049801a02341a340018066040400c8007001a009431e80012a4604dc13196be8003037400385230186200490f800105fa06ac0a04033802a029400c80670066007c012804904ce5a2c06f4049800e39b4051852300ad00ce00c840d000e003403c802504c639b4051863d0a4601d4064890f009200cc05a8efb1f4d028e00382a508b901e600c84170d2e01e41528133003a1d842ff81cf0c8e401c80a8163117a2404189824105920c2477c900109723ffa03cc067002a0294006968b015e023402c4067802a029414f824f032a14cc03c825d04c21624097888b00ce0a9203cc29f002a001c00f802504ce1b749a78e6d054a144c02bc0c30305007e32c82030039006614f80150032007c03c80a3049e065412c80570a3e52fc9a7825d0cb20092051c079003e027e00a80a52d1602bc0404079802a007c0528253041601e4051802480f30054105801f02fe18cc12980a50032003400386590bfe073c3688a2528a20a8407d81b1050a01e4122401f813e0064003800d007e0c140be833d0526007c06080b3209623a455d40a3815e4eca04fc015066a027c12c968b01e1027e00a833500320a7c003851f012a19642ff81cf0da2289430c8665013e028c227824e81470054090870d0699027e1828a7e812b0cd404a8024803f001c18e40198032007c0ff80a301b600f404f8024803f0a7c00a80a5003e0da4446916500ae5a2c040c0df274203c202bc1952742096200cc01d0a6a0a7c00a8081004a036c052801f0032015c1b580b11116037c42e828681b700540ff803d0a3e00540518335001a0a7c003836b11162234447915d22ca20dc3dc95b70c321b8c36782b10cca18049db824f01ce03b4090830d22e64a9a040c08103fe00f404f80a384a607b4a328100813f0a7c00a8335012b461c0a84081803e099c0a34057853e09bc078815d025a096200fc01504a607b4080820b085605fa00cc007001a1a1404a939e802b003403680eb002a06bc06880192d16094200cc01f0d2e003400a81af01d601b402b8273003208da02bc057001a00540d7806d01a203ac1a780070102020c051821081030034b87888b111e458433c883728de033411b8007022209dc0a4808101ee052c1818f9e80af003400a8027835e01b406881e6803f003400a80eb004a00340d780d10a6601b400389d51102084200ac00d01d614cc036801f004e009411d899705ae005413f4027801a007c0758533004e1fe40098217046e049c091846d0986210493d88d10cca125c1d1845526aa035c06d86f6804f0034036801f0fb608ec003800d00ae0bfc83d401f801a03ac00f800d04a214cc03680070216009c04f927b05ca064c412401d801a0a94099801c824f5fdc5558100816b02d48514109820e04c43024107800a464a05dc34f01b2056a05bc285017502c69d080af04a6041412740af927e206449991612b7a571408040a3910203aa049c1f502ee026203cc6fb0f7624e443a970480bf09fc08380ae80af0644130827e807309140d883fd00d9005e13b82ed04d5003e09380a30f62005c29c86810162015c492837706420c64191800f0ade157c2b383a70c76454ca90870b01b60bec36083b9011e5d5a007c00f002e028c01c80b100ae04a429c857b069e029431e954100be08c411f8228801f015c49286c1002e028c3d88039024e02c41bb836106320c8409485390af61a0400387b100f2023c0499311018604349fa800f01ae29dc04e40938cc250fc0c2809280f302943d884e105fa02dc9558661009a061404082cd00a204240ab405781461ec401c812701621a0429c8007002e015c19f807902b2024203cc6810a7257a4300839d0272059c03c83a682b3056492787db0c22059e0fe94f723890566b3d95070cc2103412385230399015e05187b1007202c429c8007002e0d843ee967b2a0e01cca1c86610b82103429180568253091401c80a3014a07b4094825306c2276c4904129802e08ac2f28244824f028c00b81272b961ec4155866309ca01440948245045606c40918111201e05647db4129825251f41354129869e51f40b3412781461ec400b81d701631fc42ff80728127013c0ef4073800e01ca01cc691002e02c415284e500a204cc7f6830702fa3f249c2829d000e07fc0608f512096460c191803902ea213441580a701263df4ac5892101d21b0417540b186c2562c06081ff000e005c3f884e503aa5d7c10c81bf037a0df401e40a3802e1a5c00f80a3001a02c411b8217001a0b5411d81ae8147028c058c00d00d9028e00b800d042e08dc16b80a3069e))) (q (ReplayFast.packedGroup 6 0x7bc061852300323d548e4401d8016001c001800501e600da001c00f00160094001801d04c6001c00782bf20f6003417f80448093003402a401d8006002c007800d003a061c02480558322070c0bf4049801e0034005801d030e0d7c15f85d5004a001c002804906fe1a2416982ff04360a5c0cc87e70232149c02a806d036207b416e822a80ab003c05d802480930d7c12a81f90ac90076005835f000617540078007001a0014018801d05961af448780a8803b003c01280150c560afc003801d1e921e040078025002a18ac0d881ed020201243da835d0a6604f40634031802a029400380df098e05fa00ec00f004a001c17f812521c641ec08c869d0c560d52001c00b083a002c11d800f001a002c00e8187002a009402f800304ca06c40f6810101a203948b2822e803b002c0078025001a08ec02f800304ca00f2001c0c1068607fc00782bf00160b44003800d20b23c3c83d8f6100ba00bc0e880551452105c0018827105a23bc42785552615002e007800b057e0074152813300a205aa00ec00b001e0afc00e8001004a001c006803104c607bc83d8019060d00c63d580070686030456c8031019e089c044800f001a228c0be81d10036017a005c001006a007415281330052180c005804380861e4c3cb901080873fd43c88fec8017003c012800b05da09940a1402982660a9400380a30f263f5200ec001008600a402385930039011e000803502660a94007800d008e013e31e829a809b001c7fa8fd51e9e1e441048fed0c060bb41184047a0361e4c7f84043801e0034016813b0ae606dc4514029801e0afc0008043000a00a2021c00f057e0004152813301463fd400281d1003a3f3480d8341040e0b5a015c2a500530d8c0f0401d801e001c00682cb121e05e200dc00721ce41ec11a905a80271ce4b6b400f80361f6c009800f002a0cd4019834f008e18641b5888b111a4594b86851d003a217411e401d8026003c00a801d0066011c30c834f066a0dac4469165243a5c34276811f005216cc28f801b060617fc3b08697000e41bc83985810bba23f445d81628027004c00dc01d0bfe00043f8807280270034036801d0036091428e8063020214cc1ae819d014a011c30c801304560aec3dc812308da24cc8b2820522c2057a00dc00d00da011c30c81b1003608ac99c8244803706c400e80470c32006c00e8035020214cc1a28745001a01b419c82450a3a04449c3844f126619948b0844704ee066c1c180430055011e00e85ff000e073c04887f10cca00540278101276e25148b28047014206c2023c01d039e1fc400080130099006e3a28303000e006c0cf972f052a011c134404f803a17fc0038091039e1fc43328001009a1d141818033276e49ec08c894522ca005402795b70dc60fc4150894d103258c49e780130c7a01ac041836d0182026a027c51f0a3a18f4125404d803a073c3f885ff000e0244332804d0066000400a93b7129625344228819069e5fdc7c0823903690136080820d0455010600392630446551a01ec00d007208aa00ec00f0002010400e800d00da07b4052803d126608ba01ec01d001e0404299835d001a1fe40f6806d000e45848ae835b276e199436786d10c321754a37815b019a046401e81b1009212f4b40830c807b0074007810122ba4edc332800d0ff2001c01e86d080931bbc7ca920e8083003c11d801d000e003403681ed0ff204040d8818b026e5d7c10596f312662174022401d803a003c019403faa8208b200ec007001a1f3400a87f9003a1b4436986650c3200a619a835106d659d444684ed2aa9007600e87cd002a0cd400687f900020d44003836b111622348b0915d22ca51bc9db80cd0cca1b3c22a861907e648743dc80f70dc6147c0a7814b018622ac153401d8f9a00a400e87cd007b0034000860105fe01fa00ec7cd002a0cd41a89187000200343ed821104c200542fa85eb007e144c28f803d003a18f201fc001001a1f6c1088261002a56dc12f8041039500a600a8033066a0d3c003800d00521fe484c836920f6222c446915d22ca00fc2fa81d90c0217ac78780b505b20c2c847908720ca237c7d3403f800e003415886d10c321994b14970c8053005401980010bfe0d3c003836f111622348ae916500521b8c1f8803f2c16024201fc61903920884b864029800e5e7c90e84ed0c3200a2019c015066a00ccaa0820e806700cc00a8335069e461c0068059000200540468275010100ce00a80010066038c1a7800d004a42b4132888d0ae24594078801900b100ce1a780dd0fb6116c01280df269e147411940298fae1994048401f85220652000c007001a00043fd80290182007c05981a70372516a00fc001001a1fec0a28029003e00540ce803f066a17fc14f83650066013402485ff0f2a03a40d9404d800e023c08e804d0f2a0fba00fc0c12ebe03f4483801e809303a402640338182026cbaf80ad0bfe1a5c00381c101ee03f4043821f06d63064445915d00661e243be829905420a8c02b4033815a030400380f7043e5d7c0e080fd03ba00cc35c8213122603fc4b14033800e1b3408b8665276e03c2014c00d00021fec0a285ff0d2e001c014803302360cfc0248365009e1b3433e80fb00e20a8448380972e920704b028057854a04cc00b84e3200640247a8903f1ff5013e0038153001a) (q (ReplayFast.packedGroup 6 0x1c0068009020206c41a1801103e20d7c8af91c7005a27e40d689330c8600ea008c0030012040400a800f001606c42998025026e4e0c4a2916501410026001800f002a002c012800d00660cd400483a9042100260018015066a00cc00080ab0009000e0048003006a002c0068026801300240018035002224d40b7826a8023000c01a800b007900260018035001606c4a3e81b48007000c005800f001a0afc0c386630556139402891448007002c007800d00060c1c15b4003800a4e140058035000a003c012800d05ce000c1728009066a025409a803e8013003c012800d05ca1e8c005813704a606c406880b6800704cc15287610006001c05181a91faa1e543c4877d1fc63f942c085ad000e000c0658007000a03047a681ff011e575477788fb120200bc414928d014e0024042400b80160014001800702fa532c077801280170064008800b000a0cf4001800f000e0034060817d05fe0c1482581651576186408a8325010e06041d28375000613ac08140138032001419e800f000e003411282af059e2aea008c0ad0009002e0c78005801e001430c800d009d00160028013001603740078007001a0044165890f002e148c000921f06be063200bc0c30009004631e800580260034007865f0022000c012800700da082c3fd8101014a147c85780052295004e0058003001e001c0068693021e197c048400b8016003c0128007001a098c00d400b80260044007802504c604dc00580170022003c01280350a7207a41ac800d00da18ac05287a3000e197c105816927660d8439f856b12661994432854f04860a0c0c996e6802f14e4008803504561eac007800d0a4618f42068511121e00e408984768017003c0128263000e00343fd800a802705fc008c00f000e003400980170022006e15f800b801607ba008c017002200d41a9801d00360a9400786dd004900760078025001a03640d1401b802200d41a98017001e009431580350fa21b74445888d0232048c4309165092a050c90e80bd0369005e008800d001e52dc0078025001a005c00d82a50dba02ec29882168037004400782b8802f0044007800d03220294aa08016802700440078025001a098c1338191014a004c00f8531002f52e41184013801e00941338011001a061c0244011801e0094000801104c6099c0cf80308023003c00687fb000e05c4007800d0ff6002e0618523000e000c00790a9004a003431e91c92132496c34f90b0800b1a842274003800a000c0e2800f001a0adc00580010006071c0e28603006a24c4152813300223faa002c00b000617140028065001e009400680010026005c01a802904c606841b180470cbe196c05c81f90299005e00181bb0016071419f80f500260004002800f004a001c15f907b1fea00ac1314013800617140058001270a470c03b81bb038a001400780070182033c157830f064601ec06a860480233bc417180428017002c001819f001e009400980110476098a009c00b051e000c0dd81c5001e0afc3c2915a8023000c0e2804a8017000c0cf800f004a002c13180070022071483d40118006067c00780250016098c0d281c7038a001c00682bf0f221fec301818712625cfc93083491e020b8c838400b800606942e2800500ca06ec0e2800f000e00341a180c1019e0abc5148225064616f4321807524c2255c17b87490021000e00181d90016005c00d80350266004c00781d30116021c003800d01de0d0c0298a290042027409a40178016000c0e981d9000a004c0008093019d002e00181d3011e0764009800f020e002c0008099019d002e002800f0006023c30285bf0ace076401b84e90d16005c00e800b0439005e0078025000e0a9409981f68027000c0078025001a004c00b800503b2023c30281070ace16fc2e182cb0046000401b82a5026613a4345900b0d3a4032011c00f004a001c0068023006e1fd485790b10d36426201bc00f057e2a42011c13309d200da00ec00f000a07640478108802f004c00782bf0006004c00b8003001e001c00281d9011e1814083805a802f003c0128263000e076483d40138006076400e80170116180c0078025000e004c991804105f20fcc131877f211e428c16090988027000c00e80170116180c003801302561d1401182692e5d004e00e80170006003c003800d274a004c18c835f0b7a07ba009c00303b2007400b808b0c0600140038013004603a405f4023801e001c00680f903dd006e39f8361006a006c17c401d802e000c0ec8001006a0a940b04017800607643bc801d0f0a1e4404385ef0c0600140078025000e00343fd803507e60a94099803704c605e414c843d06c6008c00b4037800e0b6c0cb828c802f1de43c28791001e003448786e107f2005cab982708047000c0ec8779003a003c00687fb006a04cc1528791010e17bc3018005004610f401b890f009a3fc201bc00f004a001c0bc826305b609247ee4023864e0c6c032800f004a001c8e596d1004605e4131401d801e003417c87fb06c200d400dc2f500170a5403740038016007420e801d0182001c1a1800b000600141818093044e4dfc007800d00fa1fec34a8037003604da01bc015001e00343fd8025000e01ac2e38032803b002c003800303b60c0c007800d003a00dc0c3873f25f20be42b193c8806f003c003800d0ff6) (ReplayFast.packedGroup 0 0x3001e000400a800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43114 : (runProg 6 (evenMask 217) (s43114,get4 s43114 0) p43114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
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
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h64 h72 h76 h78 h80 h84 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s43114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3317,(R Z7369 u64 64),(R u1 Z3 1)⟩,⟨Z1096,(R Z4516 u96 96),Z1096,Z1096⟩,⟨Z1868,Z5586,Z1868,Z1868⟩,⟨(R u84 Z2673 84),Z6184,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z141,Z3589,Z7645,Z141⟩,⟨(R u84 (R u72 Z1246 72) 84),(R Z4652 u106 106),(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨Z2157,Z5666,Z2157,Z2157⟩,⟨(R u103 Z2821 103),(R Z6528 u28 28),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z441 65),Z3799,Z7748,(R u65 Z441 65)⟩,⟨Z1443,Z5429,Z1443,Z1443⟩,⟨(R u109 Z2315 109),(R Z5747 u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2979,(R Z6818 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R u84 Z922 84),Z4368,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5509,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5851 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3087,Z7100,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,(R Z7493 u104 104),(R u65 Z28 65)⟩,⟨Z1142,(R Z4540 u96 96),Z1142,Z1142⟩,⟨Z1937,(R Z5604 u96 96),Z1937,Z1937⟩,⟨Z2743,Z6288,Z2743,Z2743⟩⟩,⟨⟨Z247,Z3641,Z7671,Z247⟩,⟨Z1316,(R Z4674 u112 112),Z1316,Z1316⟩,⟨Z2220,(R Z5690 u106 106),Z2220,Z2220⟩,⟨Z2847,Z6588,Z2847,Z2847⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3854,(R Z7798 u104 104),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1489 93),(R Z5447 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R Z5772 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3005,(R Z6840 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u84 Z968 84),(R Z4403 u112 112),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1763 u106 106),(R Z5527 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2556 113),(R Z5868 u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3105,Z7231,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R Z7543 u104 104),(R u1 Z45 1)⟩,⟨Z1169,(R Z4571 u112 112),Z1169,Z1169⟩,⟨Z1975,Z5623,Z1975,Z1975⟩,⟨Z2769,(R Z6408 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3707,(R (R Z7697 u28 28) u104 104),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1350,(R Z4699 u112 112),Z1350,Z1350⟩,⟨Z2245,Z5706,Z2245,Z2245⟩,⟨Z2877,Z6648,Z2877,Z2877⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z3880,(R Z7826 u64 64),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1533 93),Z5464,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z5797 u106 106) u112 112),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3033,(R Z6868 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1022 84),(R Z4449 u112 112),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1821,(R Z5546 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6008,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3199,Z7308,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,(R Z7608 u104 104),(R u1 Z99 1)⟩,⟨Z1203,(R Z4596 u106 106),Z1203,Z1203⟩,⟨Z2044,(R Z5646 u112 112),Z2044,Z2044⟩,⟨Z2785,Z6468,Z2785,Z2785⟩⟩,⟨⟨(R u103 Z345 103),Z3758,(R Z7725 u28 28),(R u103 Z345 103)⟩,⟨(R Z1383 u28 28),Z4723,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5724 u96 96),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z2942,Z6704,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4342 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),(R (R Z5489 u106 106) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),Z5813,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3052,(R Z6981 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4487 u106 106),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1837,(R Z5570 u106 106),Z1837,Z1837⟩,⟨(R Z2652 u20 20),Z6088,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3246,Z7338,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3321,Z7377,(R u1 Z8 1)⟩,⟨Z1111,(R (R Z4526 u96 96) u106 106),Z1111,Z1111⟩,⟨(R u45 Z1879 45),(R Z5591 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2682 49),Z6212,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3613,Z7653,(R u72 Z174 72)⟩,⟨(R u29 Z1266 29),(R Z4658 u106 106),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2161,Z5670,Z2161,Z2161⟩,⟨Z2828,(R Z6540 u104 104),Z2828,Z2828⟩⟩,⟨⟨Z459,Z3811,(R Z7758 u64 64),Z459⟩,⟨(R u29 Z1468 29),Z5433,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2320 109),(R Z5751 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2990,Z6822,Z2990,Z2990⟩⟩,⟨⟨Z926,Z4376,Z926,Z926⟩,⟨Z1730,(R Z5514 u106 106),Z1730,Z1730⟩,⟨(R u49 Z2528 49),(R Z5855 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3091,(R (R Z7127 u28 28) u64 64),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R Z7511 u64 64),(R u65 Z32 65)⟩,⟨Z1146,(R Z4546 u96 96),Z1146,Z1146⟩,⟨Z1947,(R Z5610 u106 106),Z1947,Z1947⟩,⟨Z2748,(R Z6360 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3649,(R Z7677 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1333 u28 28),Z4679,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2225,Z5694,Z2225,Z2225⟩,⟨Z2856,(R Z6603 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u15 Z531 15),Z3860,(R (R Z7802 u64 64) u104 104),(R u15 Z531 15)⟩,⟨(R u93 Z1495 93),Z5451,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2383 45),Z5777,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3009,(R Z6847 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u84 Z972 84),Z4414,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1789,Z5531,Z1789,Z1789⟩,⟨Z2575,Z5872,Z2575,Z2575⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7239 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,Z7550,(R u65 Z65 65)⟩,⟨Z1181,Z4576,Z1181,Z1181⟩,⟨(R u103 Z2019 103),(R Z5634 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2773,Z6424,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z291 78),Z3713,(R Z7702 u28 28),(R u78 Z291 78)⟩,⟨Z1356,(R Z4704 u112 112),Z1356,Z1356⟩,⟨(R u12 Z2249 12),(R Z5711 u96 96),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2887 u104 104),Z6664,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z3884,Z7835,(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1553,Z5469,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z5801 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3038,(R Z6877 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u84 Z1026 84),Z4456,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1825,Z5550,Z1825,Z1825⟩,⟨(R u113 Z2613 113),Z6024,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3208,Z7313,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,Z7625,(R u1 Z103 1)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4601 u112 112),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5651,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2794,Z6484,Z2794,Z2794⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3762,(R Z7730 u28 28),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1394,Z4731,Z1394,Z1394⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5735 u96 96) u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2952,(R Z6730 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4347,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5495,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z5838 u106 106) u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3066,(R Z6987 u28 28),Z3066,Z3066⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4494 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,Z5574,Z1846,Z1846⟩,⟨Z2660,Z6120,Z2660,Z2660⟩,⟨Z3261,(R Z7343 u28 28),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R Z7382 u64 64),(R u65 Z20 65)⟩,⟨Z1125,(R Z4531 u96 96),Z1125,Z1125⟩,⟨(R u109 Z1906 109),Z5595,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),Z6244,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z194,Z3617,(R Z7660 u104 104),Z194⟩,⟨(R u93 Z1286 93),(R Z4663 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R Z5675 u112 112),Z2198,Z2198⟩,⟨(R u103 Z2832 103),Z6556,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z475 12),Z3823,(R Z7770 u104 104),(R u12 Z475 12)⟩,⟨(R u29 Z1473 29),(R Z5438 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5757,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z2996 u106 106),(R Z6829 u28 28),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z934,Z4382,Z934,Z934⟩,⟨Z1736,Z5518,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z5859,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3095,(R (R Z7151 u64 64) u104 104),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3403,(R (R Z7521 u28 28) u64 64),(R u1 Z37 1)⟩,⟨Z1151,(R Z4551 u96 96),Z1151,Z1151⟩,⟨Z1956,Z5614,Z1956,Z1956⟩,⟨Z2753,Z6376,Z2753,Z2753⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3672,(R Z7684 u64 64),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1341,Z4688,Z1341,Z1341⟩,⟨Z2236,(R Z5698 u112 112),Z2236,Z2236⟩,⟨(R Z2864 u64 64),(R Z6616 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3868,(R Z7808 u104 104),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1501 29),(R Z5455 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5782 u112 112),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3023,Z6851,Z3023,Z3023⟩⟩,⟨⟨Z982,(R Z4425 u96 96),Z982,Z982⟩,⟨(R u103 Z1798 103),(R Z5536 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),Z5976,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3158,(R Z7243 u28 28),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R Z7567 u28 28),(R u65 Z69 65)⟩,⟨Z1193,Z4582,Z1193,Z1193⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5638 u112 112),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2777,Z6440,Z2777,Z2777⟩⟩,⟨⟨(R u15 Z317 15),Z3719,(R (R Z7707 u28 28) u104 104),(R u15 Z317 15)⟩,⟨Z1360,(R Z4708 u112 112),Z1360,Z1360⟩,⟨Z2254,(R Z5715 u96 96),Z2254,Z2254⟩,⟨(R Z2891 u104 104),Z6680,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4318,(R Z7847 u64 64),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1557 29),(R Z5474 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2495 49),Z5805,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3044,Z6925,Z3044,Z3044⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4469 u96 96),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1829,Z5555,Z1829,Z1829⟩,⟨(R u113 Z2617 113),Z6056,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z3232 u64 64),Z7323,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3563,(R Z7636 u28 28),(R u65 Z117 65)⟩,⟨(R u72 Z1230 72),Z4606,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2121 109),(R (R Z5656 u96 96) u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2809,(R Z6500 u28 28),Z2809,Z2809⟩⟩,⟨⟨(R u72 Z391 72),Z3767,Z7735,(R u72 Z391 72)⟩,⟨Z1406,(R Z5420 u96 96),Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R Z5739 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2960,(R Z6768 u28 28),Z2960,Z2960⟩⟩,⟨⟨Z883,(R Z4352 u112 112),Z883,Z883⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5499 u112 112),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2516 113),(R Z5842 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3079,(R Z7009 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u93 Z1070 93),Z4500,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,(R Z5578 u112 112),Z1853,Z1853⟩,⟨Z2665,Z6136,Z2665,Z2665⟩,⟨Z3295,(R Z7348 u28 28),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,Z7390,(R u65 Z24 65)⟩,⟨Z1134,(R (R Z4535 u96 96) u112 112),Z1134,Z1134⟩,⟨Z1927,(R Z5599 u96 96),Z1927,Z1927⟩,⟨Z2734,Z6255,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R (R Z7666 u64 64) u104 104),(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),(R Z4668 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2212,Z5679,Z2212,Z2212⟩,⟨Z2841,(R Z6568 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z512,Z3829,Z7777,Z512⟩,⟨(R u93 Z1484 93),Z5442,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R Z5768 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3000,(R Z6833 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R Z958 u20 20),Z4388,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1759 u106 106),Z5522,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2552 113),(R Z5864 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3099,(R Z7207 u104 104),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3437,(R Z7539 u104 104),(R u1 Z41 1)⟩,⟨Z1160,(R Z4563 u106 106),Z1160,Z1160⟩,⟨(R Z1971 u104 104),Z5619,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2762,Z6392,Z2762,Z2762⟩⟩,⟨⟨(R u78 Z282 78),Z3689,(R Z7690 u28 28),(R u78 Z282 78)⟩,⟨Z1346,(R Z4694 u112 112),Z1346,Z1346⟩,⟨Z2240,Z5702,Z2240,Z2240⟩,⟨Z2868,Z6632,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z567 12),Z3876,(R (R Z7817 u64 64) u104 104),(R u12 Z567 12)⟩,⟨(R u29 Z1507 29),(R Z5460 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5786,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3029,(R Z6860 u104 104),Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1018 84),Z4431,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1815,(R Z5540 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z5992,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3182 u64 64),Z7284,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3503,(R Z7577 u64 64),(R u1 Z89 1)⟩,⟨Z1198,Z4587,Z1198,Z1198⟩,⟨(R (R u103 Z2028 103) u104 104),Z5642,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2781,(R Z6452 u28 28),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z332 72),Z3737,(R Z7714 u28 28),(R u72 Z332 72)⟩,⟨Z1378,Z4716,Z1378,Z1378⟩,⟨(R u12 Z2260 12),(R (R Z5720 u96 96) u112 112),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2921 113),(R Z6688 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4331,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5478,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2503 49),(R Z5809 u112 112),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3048,(R Z6958 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u84 Z1035 84),Z4474,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1833,(R Z5566 u106 106),Z1833,Z1833⟩,⟨Z2645,(R Z6072 u104 104),Z2645,Z2645⟩,⟨Z3237,Z7334,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R Z7641 u28 28),(R u65 Z127 65)⟩,⟨(R u72 Z1237 72),Z4616,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2147,(R Z5660 u96 96),Z2147,Z2147⟩,⟨Z2817,(R Z6516 u28 28),Z2817,Z2817⟩⟩,⟨⟨(R u1 Z408 1),Z3793,(R Z7743 u104 104),(R u1 Z408 1)⟩,⟨Z1410,Z5425,Z1410,Z1410⟩,⟨(R u45 Z2306 45),(R (R Z5743 u96 96) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2964,(R Z6778 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R Z906 u20 20),Z4362,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5503,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2520 113),(R (R Z5846 u106 106) u112 112),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3083,(R Z7030 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u93 Z1083 93),Z4508,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,Z5582,Z1860,Z1860⟩,⟨(R u84 Z2669 84),Z6156,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7354 u104 104),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,(R Z7370 u104 104),(R u1 Z4 1)⟩,⟨Z1106,(R Z4518 u96 96),Z1106,Z1106⟩,⟨(R Z1869 u104 104),(R Z5587 u96 96),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u84 Z2674 84),Z6188,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u12 Z156 12),Z3591,Z7646,(R u12 Z156 12)⟩,⟨Z1254,(R (R Z4654 u106 106) u112 112),Z1254,Z1254⟩,⟨Z2158,(R Z5667 u112 112),Z2158,Z2158⟩,⟨Z2822,(R (R Z6532 u28 28) u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z446 65),Z3800,Z7749,(R u65 Z446 65)⟩,⟨(R u84 Z1448 84),Z5430,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2316 109),(R Z5748 u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2983,Z6819,Z2983,Z2983⟩⟩,⟨⟨(R u84 Z923 84),Z4369,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1712,(R Z5510 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R Z5852 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3088,(R Z7107 u28 28),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R Z7501 u28 28),(R u65 Z29 65)⟩,⟨Z1143,(R Z4542 u96 96),Z1143,Z1143⟩,⟨Z1940,(R Z5605 u96 96),Z1940,Z1940⟩,⟨Z2744,(R Z6292 u64 64),Z2744,Z2744⟩⟩,⟨⟨Z257,Z3642,(R Z7672 u64 64),Z257⟩,⟨Z1327,(R Z4675 u112 112),Z1327,Z1327⟩,⟨Z2222,(R Z5691 u106 106),Z2222,Z2222⟩,⟨Z2850,Z6592,Z2850,Z2850⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3855,(R Z7799 u104 104),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1490 93),Z5448,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5773 u106 106),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3006,Z6841,Z3006,Z3006⟩⟩,⟨⟨(R u84 Z969 84),(R Z4404 u112 112),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1765,Z5528,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z5869,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7233,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R Z7544 u104 104),(R u65 Z62 65)⟩,⟨Z1170,(R Z4572 u112 112),Z1170,Z1170⟩,⟨(R Z1976 u104 104),Z5624,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2770,Z6412,Z2770,Z2770⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3708,(R Z7698 u28 28),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1353,(R Z4700 u112 112),Z1353,Z1353⟩,⟨(R u12 Z2246 12),Z5707,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2879,(R Z6652 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3881,(R Z7829 u64 64),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5466 u106 106),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5798 u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3034,Z6869,Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4450 u112 112),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1822,Z5547,Z1822,Z1822⟩,⟨(R u113 Z2604 113),Z6012,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3205,(R Z7309 u28 28),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,(R (R Z7611 u64 64) u104 104),(R u1 Z100 1)⟩,⟨Z1205,Z4597,Z1205,Z1205⟩,⟨Z2047,Z5648,Z2047,Z2047⟩,⟨Z2786,Z6472,Z2786,Z2786⟩⟩,⟨⟨(R u72 Z380 72),Z3759,(R (R Z7726 u28 28) u64 64),(R u72 Z380 72)⟩,⟨(R Z1384 u28 28),Z4726,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z5732 u96 96) u106 106),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z2946,(R Z6708 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4343 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),(R Z5492 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z5814,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3054,(R Z6982 u28 28),Z3054,Z3054⟩⟩,⟨⟨(R u84 Z1040 84),Z4490,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1838,(R Z5571 u106 106),Z1838,Z1838⟩,⟨(R Z2653 u20 20),Z6092,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3258,Z7340,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3323,Z7378,(R u1 Z11 1)⟩,⟨Z1114,(R (R Z4527 u96 96) u106 106),Z1114,Z1114⟩,⟨(R u45 Z1880 45),Z5592,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2705,Z6220,Z2705,Z2705⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z3614,Z7654,(R u84 (R u72 Z179 72) 84)⟩,⟨(R u29 Z1267 29),(R Z4659 u106 106),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2162,Z5671,Z2162,Z2162⟩,⟨(R u103 Z2829 103),Z6544,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z463 12),Z3813,Z7761,(R u12 Z463 12)⟩,⟨(R u29 Z1469 29),Z5434,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R Z5752 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2993 u106 106),Z6823,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z927,(R Z4377 u96 96),Z927,Z927⟩,⟨Z1733,Z5515,Z1733,Z1733⟩,⟨(R u49 Z2529 49),(R Z5856 u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3092,(R Z7129 u104 104),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R (R Z7514 u28 28) u104 104),(R u65 Z34 65)⟩,⟨Z1147,(R Z4547 u96 96),Z1147,Z1147⟩,⟨Z1948,Z5611,Z1948,Z1948⟩,⟨Z2749,Z6364,Z2749,Z2749⟩⟩,⟨⟨(R Z270 u8 8),Z3651,Z7678,(R Z270 u8 8)⟩,⟨Z1335,Z4680,Z1335,Z1335⟩,⟨Z2230,Z5695,Z2230,Z2230⟩,⟨Z2859,(R Z6604 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z554,Z3861,(R Z7803 u104 104),Z554⟩,⟨(R u93 Z1497 93),Z5452,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),(R Z5779 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3012,(R Z6848 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z979,Z4415,Z979,Z979⟩,⟨(R Z1791 u39 39),(R Z5532 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),Z5956,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7240 u28 28) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,Z7552,(R u65 Z66 65)⟩,⟨Z1183,Z4578,Z1183,Z1183⟩,⟨(R u103 Z2021 103),(R Z5635 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2774,Z6428,Z2774,Z2774⟩⟩,⟨⟨(R u78 Z293 78),Z3715,(R (R Z7704 u28 28) u64 64),(R u78 Z293 78)⟩,⟨Z1357,(R Z4705 u112 112),Z1357,Z1357⟩,⟨(R u12 Z2251 12),(R (R Z5712 u96 96) u112 112),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2888,Z6668,Z2888,Z2888⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3885,(R Z7836 u64 64),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1554 29),Z5470,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R Z5802 u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3041,(R Z6880 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u84 Z1027 84),Z4458,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1826,(R Z5552 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2614 113),(R Z6028 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3209,Z7315,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3545,(R Z7626 u64 64),(R u1 Z104 1)⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4602 u112 112),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2083,Z5652,Z2083,Z2083⟩,⟨Z2796,Z6488,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z385 72),Z3763,(R (R Z7731 u28 28) u64 64),(R u72 Z385 72)⟩,⟨Z1395,Z4732,Z1395,Z1395⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z5736 u96 96) u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z2953,(R Z6753 u28 28),Z2953,Z2953⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4349 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5496,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2513 113),(R Z5839 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6991 u28 28) u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4495 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1847,Z5575,Z1847,Z1847⟩,⟨(R u84 Z2661 84),Z6124,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3263,(R Z7344 u28 28),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,Z7383,(R u65 Z21 65)⟩,⟨Z1128,(R Z4532 u96 96),Z1128,Z1128⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5596,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),Z6248,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3618,(R Z7661 u104 104),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R Z4664 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,Z5676,Z2199,Z2199⟩,⟨(R u103 Z2833 103),Z6560,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u78 Z491 78),Z3825,(R Z7771 u104 104),(R u78 Z491 78)⟩,⟨(R u29 Z1476 29),Z5439,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z5758,Z2329,Z2329⟩,⟨(R Z2997 u106 106),(R Z6830 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z936,Z4384,Z936,Z936⟩,⟨Z1737,Z5519,Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z5860,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3096,Z7154,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,(R Z7523 u104 104),(R u1 Z38 1)⟩,⟨Z1154,(R Z4552 u96 96),Z1154,Z1154⟩,⟨Z1967,Z5615,Z1967,Z1967⟩,⟨Z2754,Z6380,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z276 72),Z3675,(R Z7686 u64 64),(R u72 Z276 72)⟩,⟨Z1342,Z4691,Z1342,Z1342⟩,⟨Z2237,(R Z5699 u112 112),Z2237,Z2237⟩,⟨(R Z2865 u64 64),(R Z6620 u104 104),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3873,(R Z7810 u104 104),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),(R (R Z5457 u96 96) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5783,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3024,(R Z6856 u104 104),Z3024,Z3024⟩⟩,⟨⟨Z988,(R Z4426 u96 96),Z988,Z988⟩,⟨Z1799,(R (R Z5537 u96 96) u112 112),Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z5980,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3179 u64 64),(R (R Z7247 u28 28) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R Z7570 u104 104),(R u65 Z70 65)⟩,⟨Z1195,Z4583,Z1195,Z1195⟩,⟨(R (R u103 Z2025 103) u104 104),Z5639,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2778,Z6444,Z2778,Z2778⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3724,(R (R Z7709 u28 28) u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨Z1374,Z4712,Z1374,Z1374⟩,⟨(R u12 Z2255 12),(R Z5716 u96 96),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2892 u104 104),Z6683,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u78 Z715 78),Z4322,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u29 Z1564 29),Z5475,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),Z5806,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3045,(R Z6931 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4470 u96 96),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1830,Z5556,Z1830,Z1830⟩,⟨Z2626,(R Z6060 u28 28),Z2626,Z2626⟩,⟨(R Z3233 u64 64),Z7327,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R Z7637 u28 28),(R u65 Z118 65)⟩,⟨Z1231,Z4608,Z1231,Z1231⟩,⟨(R u109 Z2122 109),(R Z5657 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2810 u39 39),(R (R Z6504 u28 28) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3771,(R Z7740 u64 64),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1407,Z5421,Z1407,Z1407⟩,⟨(R u45 Z2302 45),(R Z5740 u96 96),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2961,Z6770,Z2961,Z2961⟩⟩,⟨⟨Z901,Z4354,Z901,Z901⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5500 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3080,(R (R Z7015 u64 64) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u93 Z1076 93),Z4502,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,(R Z5579 u112 112),Z1854,Z1854⟩,⟨Z2666,(R Z6140 u104 104),Z2666,Z2666⟩,⟨Z3301,(R Z7350 u28 28),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3341,(R Z7391 u64 64),(R u65 Z25 65)⟩,⟨Z1137,(R (R Z4536 u96 96) u112 112),Z1137,Z1137⟩,⟨Z1930,(R (R Z5601 u96 96) u106 106),Z1930,Z1930⟩,⟨Z2737,Z6260,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z232 65),Z3633,Z7668,(R u65 Z232 65)⟩,⟨Z1304,(R Z4670 u106 106),Z1304,Z1304⟩,⟨Z2214,(R Z5687 u106 106),Z2214,Z2214⟩,⟨Z2843,(R Z6572 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3830,Z7782,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1485 93),(R Z5443 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R (R Z5769 u106 106) u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3002,(R Z6834 u28 28),Z3002,Z3002⟩⟩,⟨⟨(R Z959 u20 20),(R Z4396 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1760 u106 106),Z5523,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2553 113),(R Z5865 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3100,Z7212,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3439,(R Z7540 u104 104),(R u1 Z42 1)⟩,⟨Z1161,(R Z4564 u106 106),Z1161,Z1161⟩,⟨(R Z1972 u104 104),(R Z5620 u112 112),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2763,Z6396,Z2763,Z2763⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3691,(R Z7691 u28 28),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1347,(R Z4695 u112 112),Z1347,Z1347⟩,⟨Z2241,Z5703,Z2241,Z2241⟩,⟨Z2870,Z6636,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z569 12),Z3877,Z7818,(R u12 Z569 12)⟩,⟨(R u29 Z1509 29),(R Z5461 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2440,Z5787,Z2440,Z2440⟩,⟨Z3030,(R (R Z6862 u64 64) u104 104),Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4442 u106 106),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1818,(R Z5541 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z5996,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3183,Z7285,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3505,(R (R Z7587 u28 28) u64 64),(R u1 Z90 1)⟩,⟨Z1199,Z4588,Z1199,Z1199⟩,⟨(R u103 Z2029 103),(R Z5643 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2782,Z6456,Z2782,Z2782⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3739,(R Z7715 u28 28),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1380,Z4719,Z1380,Z1380⟩,⟨(R u12 Z2261 12),(R Z5721 u96 96),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2927 113),Z6692,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4332,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 Z1568 29),Z5479,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),(R Z5810 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3049,(R Z6970 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1036 84),Z4475,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1834,(R (R Z5567 u106 106) u112 112),Z1834,Z1834⟩,⟨Z2649,Z6076,Z2649,Z2649⟩,⟨Z3242,(R Z7335 u104 104),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R (R Z7642 u28 28) u64 64),(R u65 Z128 65)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z4619,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z2150,(R Z5661 u96 96),Z2150,Z2150⟩,⟨Z2818,(R Z6520 u28 28),Z2818,Z2818⟩⟩,⟨⟨(R Z429 u13 13),Z3794,(R Z7744 u104 104),(R Z429 u13 13)⟩,⟨Z1411,(R Z5426 u112 112),Z1411,Z1411⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5744 u96 96) u112 112),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2965,(R Z6798 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z907 u20 20),Z4364,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5505,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),(R Z5847 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3084,(R Z7042 u28 28),Z3084,Z3084⟩⟩,⟨⟨(R u93 Z1088 93),Z4510,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1865 u104 104),Z5583,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u84 Z2670 84),Z6164,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7355,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,(R Z7372 u104 104),(R u1 Z6 1)⟩,⟨Z1107,(R Z4519 u96 96),Z1107,Z1107⟩,⟨(R Z1870 u104 104),Z5588,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2675,(R Z6192 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3593,Z7647,(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1255 29),(R (R Z4655 u106 106) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z5668,Z2159,Z2159⟩,⟨(R u103 Z2823 103),Z6535,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z447 65),Z3801,Z7751,(R u65 Z447 65)⟩,⟨(R u84 Z1454 84),Z5431,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2318 109),(R Z5749 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2985,Z6820,Z2985,Z2985⟩⟩,⟨⟨(R u84 Z924 84),Z4372,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1723,Z5511,Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R Z5853 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3089,Z7111,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z7504 u104 104),(R u65 Z30 65)⟩,⟨Z1144,(R Z4543 u96 96),Z1144,Z1144⟩,⟨Z1943,(R Z5606 u96 96),Z1943,Z1943⟩,⟨Z2746,Z6352,Z2746,Z2746⟩⟩,⟨⟨Z266,Z3644,Z7673,Z266⟩,⟨(R Z1328 u28 28),(R Z4676 u112 112),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2223,(R Z5692 u106 106),Z2223,Z2223⟩,⟨Z2852,Z6596,Z2852,Z2852⟩⟩,⟨⟨(R u12 Z521 12),Z3857,(R Z7800 u104 104),(R u12 Z521 12)⟩,⟨(R u93 Z1492 93),(R Z5449 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5774 u112 112),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3007,Z6842,Z3007,Z3007⟩⟩,⟨⟨(R u84 Z970 84),Z4406,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1786 u39 39),Z5529,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2558 113),Z5870,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7235,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R (R Z7545 u64 64) u104 104),(R u65 Z63 65)⟩,⟨Z1172,Z4574,Z1172,Z1172⟩,⟨(R u103 Z2015 103),(R Z5632 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2771,Z6416,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z289 72),Z3710,(R Z7699 u28 28),(R u72 Z289 72)⟩,⟨Z1354,(R Z4702 u112 112),Z1354,Z1354⟩,⟨Z2247,(R Z5708 u96 96),Z2247,Z2247⟩,⟨Z2881,Z6656,Z2881,Z2881⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z3882,(R Z7831 u64 64),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1535 93),Z5467,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5799 u106 106),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3035,(R Z6873 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4451 u112 112),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1823,Z5548,Z1823,Z1823⟩,⟨(R u113 Z2605 113),Z6016,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3206,Z7310,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3536,Z7614,(R u1 Z101 1)⟩,⟨Z1210,Z4599,Z1210,Z1210⟩,⟨(R (R Z2053 u8 8) u39 39),Z5649,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2787,Z6476,Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3760,(R Z7727 u28 28),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1385 u28 28),Z4727,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z5733 u96 96) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z2949,(R Z6712 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4344 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5493 u106 106),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2510 113),Z5815,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3055,(R (R Z6984 u28 28) u104 104),Z3055,Z3055⟩⟩,⟨⟨(R u84 Z1041 84),Z4492,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1839,(R Z5572 u112 112),Z1839,Z1839⟩,⟨(R Z2654 u20 20),Z6096,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3259,Z7341,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z7379,(R u1 Z18 1)⟩,⟨Z1117,(R (R Z4528 u96 96) u106 106),Z1117,Z1117⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5593 u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z6228,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3615,Z7658,(R u72 Z180 72)⟩,⟨Z1278,(R Z4660 u106 106),Z1278,Z1278⟩,⟨Z2189,(R Z5673 u106 106),Z2189,Z2189⟩,⟨(R u103 Z2830 103),Z6548,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z473 12),Z3818,(R Z7762 u64 64),(R u12 Z473 12)⟩,⟨(R u29 Z1470 29),(R Z5436 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R Z5754 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,Z6824,Z2994,Z2994⟩⟩,⟨⟨Z928,(R Z4378 u96 96),Z928,Z928⟩,⟨Z1734,(R Z5516 u112 112),Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z5857,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3093,(R Z7145 u104 104),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z35,Z3378,(R Z7515 u28 28),Z35⟩,⟨Z1148,(R Z4548 u96 96),Z1148,Z1148⟩,⟨Z1949,(R Z5612 u112 112),Z1949,Z1949⟩,⟨Z2750,Z6368,Z2750,Z2750⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3656,Z7680,(R (R Z271 u8 8) u14 14)⟩,⟨Z1336,Z4684,Z1336,Z1336⟩,⟨Z2233,Z5696,Z2233,Z2233⟩,⟨(R Z2861 u64 64),(R Z6608 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z558,Z3864,(R Z7804 u104 104),Z558⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5453,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R Z5780 u112 112),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3018,Z6849,Z3018,Z3018⟩⟩,⟨⟨Z980,Z4418,Z980,Z980⟩,⟨(R u103 Z1796 103),(R Z5533 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),Z5960,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7241 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,Z7559,(R u65 Z67 65)⟩,⟨Z1186,Z4579,Z1186,Z1186⟩,⟨(R u103 Z2022 103),(R Z5636 u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2775,Z6432,Z2775,Z2775⟩⟩,⟨⟨Z300,Z3716,(R (R Z7705 u28 28) u104 104),Z300⟩,⟨Z1358,(R Z4706 u112 112),Z1358,Z1358⟩,⟨(R u12 Z2252 12),(R Z5713 u96 96),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2889 u104 104),(R Z6672 u64 64),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3886,Z7844,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u29 Z1555 29),Z5471,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z5803,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3042,Z6920,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z1028 84),Z4462,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1827,Z5553,Z1827,Z1827⟩,⟨(R u113 Z2615 113),Z6048,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3211,(R Z7319 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R Z7633 u28 28),(R u65 Z115 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4603 u112 112),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u45 Z2084 45),(R Z5653 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2802,(R Z6492 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3764,(R Z7733 u104 104),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1396,Z5418,Z1396,Z1396⟩,⟨(R u45 Z2297 45),(R (R Z5737 u96 96) u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2958,Z6766,Z2958,Z2958⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4350 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5497,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R Z5840 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3077 u28 28) u64 64),Z6994,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4496 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1848,Z5576,Z1848,Z1848⟩,⟨Z2662,(R Z6128 u28 28),Z2662,Z2662⟩,⟨Z3291,(R Z7346 u28 28),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R Z7387 u64 64),(R u65 Z22 65)⟩,⟨Z1131,(R (R Z4533 u96 96) u112 112),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5597,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),(R Z6251 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3619,(R Z7662 u104 104),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),(R Z4666 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2209,Z5677,Z2209,Z2209⟩,⟨Z2835,Z6564,Z2835,Z2835⟩⟩,⟨⟨(R u78 Z502 78),Z3826,(R (R Z7775 u64 64) u104 104),(R u78 Z502 78)⟩,⟨(R u29 Z1477 29),Z5440,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z5759,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z2998 u106 106),(R (R Z6831 u28 28) u104 104),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z954,Z4385,Z954,Z954⟩,⟨Z1750,Z5520,Z1750,Z1750⟩,⟨(R u113 Z2550 113),Z5862,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3097,Z7165,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,(R Z7530 u64 64),(R u1 Z39 1)⟩,⟨Z1155,Z4554,Z1155,Z1155⟩,⟨Z1968,Z5616,Z1968,Z1968⟩,⟨Z2755,Z6384,Z2755,Z2755⟩⟩,⟨⟨(R u72 Z277 72),Z3677,(R Z7688 u28 28),(R u72 Z277 72)⟩,⟨Z1343,Z4692,Z1343,Z1343⟩,⟨Z2238,(R Z5700 u112 112),Z2238,Z2238⟩,⟨(R Z2866 u64 64),(R Z6624 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z562 u76 76),Z3874,(R (R Z7811 u64 64) u104 104),(R Z562 u76 76)⟩,⟨(R u29 Z1504 29),(R Z5458 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5784,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3026,(R Z6857 u104 104),Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4427 u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u103 Z1808 103),(R Z5538 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2587 49),Z5984,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3180 u64 64),(R Z7267 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,Z7571,(R u65 Z71 65)⟩,⟨Z1196,Z4584,Z1196,Z1196⟩,⟨(R (R u103 Z2026 103) u104 104),Z5640,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2779,(R Z6448 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z329 72),Z3733,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u72 Z329 72)⟩,⟨Z1375,Z4714,Z1375,Z1375⟩,⟨(R u12 Z2257 12),(R (R Z5718 u96 96) u106 106),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u49 Z2895 49),Z6684,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4326 u96 96),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5476 u112 112),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2498 49),(R Z5807 u112 112),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3046,(R Z6951 u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4471 u96 96),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1831,Z5557,Z1831,Z1831⟩,⟨Z2628,Z6064,Z2628,Z2628⟩,⟨(R Z3234 u64 64),(R Z7332 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R Z7638 u28 28),(R u65 Z125 65)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z4612,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u109 Z2128 109),(R (R Z5658 u96 96) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2815,(R Z6508 u28 28),Z2815,Z2815⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3773,(R Z7741 u104 104),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1408,Z5422,Z1408,Z1408⟩,⟨(R u45 Z2303 45),(R Z5741 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2962,Z6772,Z2962,Z2962⟩⟩,⟨⟨(R Z904 u20 20),Z4356,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5501 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z5844 u106 106) u112 112),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3081,Z7017,Z3081,Z3081⟩⟩,⟨⟨(R u93 Z1077 93),Z4504,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,(R Z5580 u112 112),Z1858,Z1858⟩,⟨(R u84 Z2667 84),Z6148,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨(R Z3311 u112 112),(R (R Z7352 u28 28) u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R Z7394 u64 64),(R u65 Z26 65)⟩,⟨Z1139,(R Z4537 u96 96),Z1139,Z1139⟩,⟨Z1931,(R Z5602 u96 96),Z1931,Z1931⟩,⟨Z2738,Z6272,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z233 65),Z3635,Z7669,(R u65 Z233 65)⟩,⟨Z1307,(R Z4671 u106 106),Z1307,Z1307⟩,⟨Z2217,(R (R Z5688 u106 106) u112 112),Z2217,Z2217⟩,⟨Z2844,Z6580,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z516 12),Z3850,Z7789,(R u12 Z516 12)⟩,⟨(R u93 Z1486 93),Z5444,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R Z5770 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3003,(R (R Z6838 u28 28) u64 64),Z3003,Z3003⟩⟩,⟨⟨(R Z960 u20 20),Z4400,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1761,(R Z5525 u106 106),Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R Z5866 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3102,Z7224,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R Z7541 u104 104),(R u1 Z43 1)⟩,⟨Z1164,Z4568,Z1164,Z1164⟩,⟨(R Z1973 u104 104),Z5621,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2764,(R Z6400 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z285 72),Z3694,(R Z7692 u28 28),(R u72 Z285 72)⟩,⟨Z1348,(R Z4696 u112 112),Z1348,Z1348⟩,⟨Z2242,Z5704,Z2242,Z2242⟩,⟨Z2871,Z6640,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z574 12),Z3878,(R Z7822 u64 64),(R u12 Z574 12)⟩,⟨(R u93 Z1531 93),(R Z5462 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2456 u64 64),Z5788,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3031,Z6863,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1020 84),(R Z4443 u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1819,Z5542,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z6000 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3195,(R Z7286 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3506,(R Z7589 u104 104),(R u1 Z91 1)⟩,⟨Z1200,(R Z4594 u106 106),Z1200,Z1200⟩,⟨Z2041,(R Z5644 u112 112),Z2041,Z2041⟩,⟨Z2783,Z6460,Z2783,Z2783⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3741,(R (R Z7717 u28 28) u64 64),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1381 u28 28),Z4720,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u12 Z2262 12),(R Z5722 u96 96),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u113 Z2928 113),Z6696,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4334,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5480,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2506 113),Z5811,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3050,(R Z6971 u28 28),Z3050,Z3050⟩⟩,⟨⟨(R u84 Z1037 84),Z4476,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1835,(R Z5568 u106 106),Z1835,Z1835⟩,⟨(R Z2650 u20 20),Z6080,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3244,Z7336,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,Z7643,(R u65 Z129 65)⟩,⟨(R u84 Z1240 84),Z4620,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2151,(R Z5662 u96 96),Z2151,Z2151⟩,⟨(R u103 Z2819 103),(R Z6524 u28 28),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z434 65),Z3795,(R Z7746 u104 104),(R u65 Z434 65)⟩,⟨Z1412,Z5427,Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R (R Z5745 u96 96) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2973,(R Z6805 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R u84 Z920 84),Z4366,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5507,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,(R Z5849 u106 106),Z2522,Z2522⟩,⟨Z3085,Z7061,Z3085,Z3085⟩⟩,⟨⟨Z1091,Z4512,Z1091,Z1091⟩,⟨(R Z1866 u104 104),Z5584,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2671,(R Z6168 u64 64),Z2671,Z2671⟩,⟨(R (R Z3315 u96 96) u112 112),Z7359,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3320,(R (R Z7376 u64 64) u104 104),(R u1 Z7 1)⟩,⟨Z1108,(R Z4520 u96 96),Z1108,Z1108⟩,⟨Z1871,Z5589,Z1871,Z1871⟩,⟨Z2681,Z6200,Z2681,Z2681⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z3594,(R Z7651 u64 64),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u29 Z1261 29),(R (R Z4656 u106 106) u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2160,Z5669,Z2160,Z2160⟩,⟨(R u103 Z2827 103),Z6536,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z455 u77 77),Z3803,(R Z7753 u64 64),(R Z455 u77 77)⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5432 u96 96),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2319 109),(R Z5750 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2987,(R Z6821 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u84 Z925 84),Z4373,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1729,Z5512,Z1729,Z1729⟩,⟨(R u49 Z2527 49),(R Z5854 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3090,(R Z7121 u28 28),Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z7505,(R u65 Z31 65)⟩,⟨Z1145,(R Z4544 u96 96),Z1145,Z1145⟩,⟨Z1945,(R Z5607 u96 96),Z1945,Z1945⟩,⟨Z2747,Z6356,Z2747,Z2747⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3645,Z7674,(R (R Z268 u8 8) u14 14)⟩,⟨(R Z1330 u28 28),Z4677,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2224,(R Z5693 u112 112),Z2224,Z2224⟩,⟨Z2853,(R Z6600 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u12 Z522 12),Z3858,(R Z7801 u104 104),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),Z5450,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z5776,Z2382,Z2382⟩,⟨Z3008,Z6843,Z3008,Z3008⟩⟩,⟨⟨(R u84 Z971 84),Z4410,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1788 u39 39),Z5530,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,Z5871,Z2574,Z2574⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7237 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,Z7547,(R u65 Z64 65)⟩,⟨Z1177,Z4575,Z1177,Z1177⟩,⟨(R u103 Z2016 103),(R (R Z5633 u106 106) u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2772,(R Z6420 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z290 78),Z3712,(R Z7700 u28 28),(R u78 Z290 78)⟩,⟨Z1355,(R Z4703 u112 112),Z1355,Z1355⟩,⟨Z2248,(R (R Z5710 u96 96) u106 106),Z2248,Z2248⟩,⟨Z2884,Z6660,Z2884,Z2884⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z3883,Z7833,(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5468 u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5800 u106 106),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3037,Z6876,Z3037,Z3037⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4452 u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1824,Z5549,Z1824,Z1824⟩,⟨(R u113 Z2612 113),Z6020,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3207,(R Z7312 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3538,(R Z7617 u64 64),(R u1 Z102 1)⟩,⟨Z1216,Z4600,Z1216,Z1216⟩,⟨(R (R Z2054 u8 8) u39 39),Z5650,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2791,Z6480,Z2791,Z2791⟩⟩,⟨⟨(R u72 Z382 72),Z3761,(R (R Z7729 u28 28) u64 64),(R u72 Z382 72)⟩,⟨Z1386,Z4728,Z1386,Z1386⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5734 u96 96) u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2950,Z6726,Z2950,Z2950⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4346,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5494 u112 112),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2511 113),Z5816,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3060,(R Z6985 u28 28),Z3060,Z3060⟩⟩,⟨⟨Z1042,(R Z4493 u112 112),Z1042,Z1042⟩,⟨Z1840,Z5573,Z1840,Z1840⟩,⟨Z2659,(R Z6100 u64 64),Z2659,Z2659⟩,⟨Z3260,(R Z7342 u64 64),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,Z7380,(R u65 Z19 65)⟩,⟨Z1119,(R Z4529 u96 96),Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z5594,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R Z6232 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z3616,(R Z7659 u64 64),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u93 Z1281 93),(R Z4662 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,Z5674,Z2197,Z2197⟩,⟨Z2831,Z6552,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z474 12),Z3822,(R Z7769 u104 104),(R u12 Z474 12)⟩,⟨(R u29 Z1472 29),Z5437,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2325 109),(R Z5756 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2995 u106 106),(R Z6828 u64 64),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z929,(R Z4380 u96 96),Z929,Z929⟩,⟨Z1735,Z5517,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z5858,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3094,(R Z7148 u104 104),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R Z7517 u28 28),(R u1 Z36 1)⟩,⟨Z1149,(R Z4550 u96 96),Z1149,Z1149⟩,⟨Z1950,Z5613,Z1950,Z1950⟩,⟨Z2751,(R Z6372 u104 104),Z2751,Z2751⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3671,(R Z7681 u64 64),(R (R Z273 u8 8) u14 14)⟩,⟨Z1337,Z4687,Z1337,Z1337⟩,⟨Z2235,Z5697,Z2235,Z2235⟩,⟨(R Z2862 u64 64),(R Z6612 u104 104),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3866,(R (R Z7807 u64 64) u104 104),(R (R Z559 u76 76) u79 79)⟩,⟨Z1500,(R Z5454 u96 96),Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R Z5781 u112 112),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3022,Z6850,Z3022,Z3022⟩⟩,⟨⟨Z981,Z4420,Z981,Z981⟩,⟨(R u103 Z1797 103),(R (R Z5535 u96 96) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),Z5968,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7242 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R Z7560 u64 64),(R u65 Z68 65)⟩,⟨Z1187,Z4580,Z1187,Z1187⟩,⟨(R u103 Z2023 103),(R Z5637 u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2776,Z6436,Z2776,Z2776⟩⟩,⟨⟨(R u15 Z314 15),Z3718,(R (R Z7706 u28 28) u104 104),(R u15 Z314 15)⟩,⟨Z1359,(R Z4707 u112 112),Z1359,Z1359⟩,⟨Z2253,(R Z5714 u96 96),Z2253,Z2253⟩,⟨(R Z2890 u104 104),Z6676,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4314,Z7846,(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5472,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2494 49),Z5804,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3043,(R Z6921 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R u84 Z1029 84),Z4467,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1828,(R Z5554 u112 112),Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6052,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3229,Z7322,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3555,(R (R Z7635 u28 28) u104 104),(R u65 Z116 65)⟩,⟨(R u84 Z1228 84),(R Z4604 u112 112),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2107,(R Z5654 u96 96),Z2107,Z2107⟩,⟨Z2805,(R Z6496 u28 28),Z2805,Z2805⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3765,Z7734,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1403,Z5419,Z1403,Z1403⟩,⟨(R u45 Z2298 45),(R (R Z5738 u96 96) u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2959,Z6767,Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4351 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5498,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),(R Z5841 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7000 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u29 Z1057 29),Z4498,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1852,(R Z5577 u112 112),Z1852,Z1852⟩,⟨(R u84 Z2663 84),Z6132,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3292,(R Z7347 u28 28),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,Z7389,(R u65 Z23 65)⟩,⟨Z1133,(R (R Z4534 u96 96) u112 112),Z1133,Z1133⟩,⟨Z1924,(R Z5598 u96 96),Z1924,Z1924⟩,⟨Z2731,(R Z6252 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R Z7663 u104 104),(R u65 Z226 65)⟩,⟨(R u93 Z1293 93),(R Z4667 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2211,Z5678,Z2211,Z2211⟩,⟨Z2840,(R Z6567 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3827,Z7776,(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5441,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2331 45),Z5760,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2999,(R Z6832 u28 28),Z2999,Z2999⟩⟩,⟨⟨(R Z957 u20 20),Z4386,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1751,(R Z5521 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R Z5863 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3098,(R Z7166 u64 64),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3434,(R Z7531 u104 104),(R u1 Z40 1)⟩,⟨Z1158,Z4556,Z1158,Z1158⟩,⟨Z1969,(R Z5618 u106 106),Z1969,Z1969⟩,⟨Z2757,Z6388,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z281 78),Z3679,(R (R Z7689 u28 28) u104 104),(R u78 Z281 78)⟩,⟨Z1345,(R Z4693 u112 112),Z1345,Z1345⟩,⟨Z2239,(R Z5701 u112 112),Z2239,Z2239⟩,⟨Z2867,(R (R Z6628 u64 64) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3875,(R (R Z7816 u64 64) u104 104),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1505 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z5785,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3028,(R Z6858 u104 104),Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4428 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u103 Z1809 103),(R Z5539 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2588 49),(R Z5988 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3181 u64 64),Z7275,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3501,Z7575,Z88⟩,⟨Z1197,Z4586,Z1197,Z1197⟩,⟨(R (R u103 Z2027 103) u104 104),Z5641,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2780,(R Z6451 u28 28),Z2780,Z2780⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3735,(R Z7712 u28 28),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1376,Z4715,Z1376,Z1376⟩,⟨(R u12 Z2258 12),(R Z5719 u96 96),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u49 Z2907 49),(R Z6687 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4330,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1566 29),Z5477,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2501 49),(R Z5808 u112 112),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3047,Z6952,Z3047,Z3047⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4472 u96 96),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1832,Z5558,Z1832,Z1832⟩,⟨Z2634,Z6068,Z2634,Z2634⟩,⟨(R Z3235 u64 64),Z7333,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R Z7639 u28 28),(R u65 Z126 65)⟩,⟨(R u84 Z1234 84),Z4614,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2133 u106 106),(R Z5659 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u103 Z2816 103),(R Z6512 u28 28),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3774,(R Z7742 u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1409,(R Z5424 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2304 45),(R Z5742 u96 96),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2963,Z6774,Z2963,Z2963⟩⟩,⟨⟨(R Z905 u20 20),Z4358,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5502 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z5845 u106 106) u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3082,Z7029,Z3082,Z3082⟩⟩,⟨⟨(R u93 Z1082 93),Z4506,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z5581,Z1859,Z1859⟩,⟨Z2668,Z6152,Z2668,Z2668⟩,⟨(R Z3312 u96 96),Z7353,(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R Z7397 u64 64),(R u65 Z27 65)⟩,⟨Z1140,(R Z4538 u96 96),Z1140,Z1140⟩,⟨Z1936,(R (R Z5603 u96 96) u112 112),Z1936,Z1936⟩,⟨Z2742,Z6280,Z2742,Z2742⟩⟩,⟨⟨(R Z244 u77 77),Z3639,Z7670,(R Z244 u77 77)⟩,⟨Z1315,(R Z4672 u106 106),Z1315,Z1315⟩,⟨Z2219,(R Z5689 u106 106),Z2219,Z2219⟩,⟨Z2846,Z6584,Z2846,Z2846⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3852,(R Z7797 u104 104),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1488 93),Z5445,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R Z5771 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3004,Z6839,Z3004,Z3004⟩⟩,⟨⟨(R u84 Z967 84),(R Z4402 u112 112),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1762 u106 106),Z5526,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2555 113),(R Z5867 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3103,(R Z7227 u28 28),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R Z7542 u104 104),(R u1 Z44 1)⟩,⟨Z1167,(R Z4570 u112 112),Z1167,Z1167⟩,⟨(R Z1974 u104 104),Z5622,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2768,Z6404,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z286 72),Z3699,(R (R Z7696 u28 28) u64 64),(R u72 Z286 72)⟩,⟨Z1349,(R Z4698 u112 112),Z1349,Z1349⟩,⟨Z2243,Z5705,Z2243,Z2243⟩,⟨Z2875,Z6644,Z2875,Z2875⟩⟩,⟨⟨(R u12 Z580 12),Z3879,Z7825,(R u12 Z580 12)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5463 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R Z2457 u16 16),(R Z5796 u106 106),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3032,Z6864,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z1021 84),Z4445,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1820,(R Z5544 u106 106),Z1820,Z1820⟩,⟨(R u113 Z2602 113),Z6004,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3196,(R Z7291 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,(R Z7605 u104 104),(R u1 Z92 1)⟩,⟨Z1201,(R Z4595 u106 106),Z1201,Z1201⟩,⟨Z2042,(R Z5645 u112 112),Z2042,Z2042⟩,⟨Z2784,(R Z6464 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u103 Z342 103),Z3756,(R Z7718 u28 28),(R u103 Z342 103)⟩,⟨(R Z1382 u28 28),Z4722,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2276,(R Z5723 u96 96),Z2276,Z2276⟩,⟨(R u113 Z2933 113),(R Z6700 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4336,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1590 93),(R Z5488 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z5812,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3051,Z6975,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4486 u106 106),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1836,(R Z5569 u106 106),Z1836,Z1836⟩,⟨(R Z2651 u20 20),Z6084,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3245,Z7337,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R Z7644 u104 104),(R u65 Z130 65)⟩,⟨(R u72 Z1243 72),(R Z4651 u106 106),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2156,(R Z5665 u106 106),Z2156,Z2156⟩,⟨Z2820,(R Z6527 u28 28),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z3797,(R (R Z7747 u64 64) u104 104),(R u65 Z440 65)⟩,⟨(R u84 Z1441 84),Z5428,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2314 109),(R (R Z5746 u96 96) u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2976,Z6809,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z921 84),Z4367,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5508,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),(R Z5850 u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3086,(R Z7087 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z1095,(R Z4514 u96 96),Z1095,Z1095⟩,⟨(R Z1867 u104 104),Z5585,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u84 Z2672 84),Z6180,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7361 u64 64),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43114 ok43114)
