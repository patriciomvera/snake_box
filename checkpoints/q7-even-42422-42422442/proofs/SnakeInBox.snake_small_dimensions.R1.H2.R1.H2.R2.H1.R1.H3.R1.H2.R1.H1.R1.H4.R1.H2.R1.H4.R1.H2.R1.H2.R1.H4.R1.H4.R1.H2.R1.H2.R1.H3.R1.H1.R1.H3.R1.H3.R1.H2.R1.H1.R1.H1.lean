import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 137998641561608) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 134154378502260) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 972891881875374148) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953460909) (lf 738675560569667598) (lf 12953460909) (lf 12953460909)) (node (lf 1504262753647902734) (lf 1062946276330831880) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 132507057627309)) (node (node (lf 3691175955) (lf 123158724870216) (lf 3691175955) (lf 3691175955)) (node (lf 135801968418967) (lf 1130522263792844822) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881991) (lf 6493929535256949604372) (lf 122610110881991) (lf 122610110881991)) (lf 9224480056519836713138)) (node (node (lf 12886196380) (lf 7896107278036934131756) (lf 12886196380) (lf 12886196380)) (node (lf 4362592287) (lf 1044931880975925296) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 8707755005684329529380) (lf 6241755165) (lf 6241755165)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884133) (lf 16846028808) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906181) (lf 1130534363923857512) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577847527) (lf 1107999870830952518) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750411) (lf 109961632350236) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638464533) (lf 1130531059349127182) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 129756331606024) (lf 16309199059) (lf 16309199059)) (lf 7449960495)) (node (node (lf 963870386419851410) (lf 6420241642551826022428) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639157) (lf 1130511269615927332) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 1062963871201722388) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1103514964915290292)) (node (node (lf 15369281669) (lf 8265042160611307880494) (lf 15369281669) (lf 15369281669)) (node (lf 1441187619047702584) (lf 1130522266074546232) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 936857585284857894) (lf 1843297) (lf 1843297)) (lf 3522835))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 97318524510351) (lf 1130484879725854732) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551710733) (lf 1130538762775740532) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257865) (lf 1108016364176457838) (lf 15638257865) (lf 15638257865))) (node (node (lf 5570207763) (lf 105564659515436) (lf 5570207763) (lf 5570207763)) (node (lf 134702859460773) (lf 1130504671472320532) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307530437) (lf 7305649320498383061004) (lf 119311307530437) (lf 119311307530437)) (lf 62129722695729)) (node (node (lf 237595) (lf 117658213859356) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 1130538757407031332) (lf 1564827) (lf 1564827)) (node (lf 1008925627905638600) (lf 7969786155846221561878) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 1112522164304265398)) (node (node (lf 15503515783) (lf 9298239976024551850036) (lf 15503515783) (lf 15503515783)) (node (lf 11953940565911115726917) (lf 1130531062973005892) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1843409) (lf 936856486444302384) (lf 1843409) (lf 1843409)) (lf 3326245))) (node (node (node (lf 1188989884648439812) (lf 3457393) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8781505959233624260750) (lf 138002669076492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 891795194289242120) (lf 121509793800333) (lf 121509793800333)) (lf 68726792478765)) (node (node (lf 46732801187861) (lf 109963242962996) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 1130538756333289492) (lf 65424633159703) (lf 65424633159703)) (node (lf 9002984002601856041108) (lf 9076861010750892507148) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175177905)) (node (node (lf 8117414155484147122316) (lf 112160789856286) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 1071947981182058534) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 936839992964333604) (lf 2056415) (lf 2056415)) (lf 16980517057)) (node (node (lf 127555161342116) (lf 116561655005256) (lf 127555161342116) (lf 127555161342116)) (node (lf 1026937276696404100) (lf 1130533262130511942) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852630117) (lf 9076861030542101807152) (lf 7852630117) (lf 7852630117)) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 137999715434504) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745221) (lf 1044953871208480856) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 1098992671441977412) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 3539325) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 1130500273023090702) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353737) (lf 114361557778440) (lf 132506252353737) (lf 132506252353737)) (lf 139104127393965)) (node (node (lf 30238650327059) (lf 1671244) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 1130533258909286422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 6493992585651732906004) (lf 135804250415255) (lf 135804250415255)) (lf 13724936101522781798452)) (node (node (lf 15033958558) (lf 112161729380396) (lf 15033958558) (lf 15033958558)) (node (lf 516151) (lf 1071953478740197424) (lf 516151) (lf 516151)) (node (lf 16980386013) (lf 1062963872275464228) (lf 16980386013) (lf 16980386013)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 127553751547912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249747652) (lf 1130538761970434152) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 9076861042636729712710) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448981879698046982) (lf 1277980) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93091568025198314593337364) (lf 1098963530759962638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 1044953867785797640) (lf 16309182611) (lf 16309182611)) (lf 132507192090799)) (node (node (lf 1543675913) (lf 7379481341585722294300) (lf 1543675913) (lf 1543675913)) (node (lf 516157) (lf 114360216412196) (lf 516157) (lf 516157)) (node (lf 48934106603593) (lf 8707908119275567382548) (lf 48934106603593) (lf 48934106603593)) (lf 7986896951)) (node (node (lf 1026919682631049348) (lf 117659421818926) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575609) (lf 1130533261190987832) (lf 12953575609) (lf 12953575609)) (node (lf 23623114844) (lf 1062963872409681958) (lf 23623114844) (lf 23623114844)) (lf 3440925))) (node (node (node (lf 2617434119) (lf 3342691) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 1130493675819008012) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 114358604627976) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080992019110461640) (lf 9076861052532334362712) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161191059) (lf 131952938975276) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1130512368053829652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510599237829) (lf 7305703363693911605260) (lf 121510599237829) (lf 121510599237829)) (lf 16175194349)) (node (node (lf 1302683) (lf 6641602572536254922782) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 882796796832153638) (lf 2056371) (lf 2056371)) (node (lf 123159866687688) (lf 9076626829067826954262) (lf 123159866687688) (lf 123159866687688)) (lf 2072701)) (node (node (lf 11879637157) (lf 8855337975369133785142) (lf 11879637157) (lf 11879637157)) (node (lf 11953940565911115702276) (lf 1130534361507938372) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1892581) (lf 8707755012281399296048) (lf 1892581) (lf 1892581)) (lf 3260711))) (node (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446959) (lf 1130531059214909452) (lf 62126769446959) (lf 62126769446959)) (node (lf 8117504253868195217548) (lf 792723697592205320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68726792233005)) (node (node (lf 99516339626117) (lf 109963377180726) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 1130494776001740822) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 7969732108252646506510) (lf 48934106587207) (lf 48934106587207)) (lf 132506789224625)) (node (node (lf 1288063580369010702) (lf 6641611587432091074604) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12953559213) (lf 1107976778201088038) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 936845490522554404) (lf 1728667) (lf 1728667)) (lf 16913400000)) (node (node (lf 3154485291) (lf 138551887888456) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504451858438) (lf 1130537660177088582) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7852564517) (lf 9076689898154307928120) (lf 7852564517) (lf 7852564517)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307651596) (lf 138000520839176) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614661) (lf 1071975468972752984) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 9076770969544670511172) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1130511268139532302) (lf 12148170899) (lf 12148170899)) (node (lf 131956429430988) (lf 972885277557686280) (lf 131956429430988) (lf 131956429430988)) (lf 9298240007368015970476)) (node (node (lf 118208171532435) (lf 131955757547606) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 1130537656955863062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 6789194534027151147028) (lf 135804653068487) (lf 135804653068487)) (lf 134706483601589)) (node (node (lf 1315106069726666756) (lf 138550008840236) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953575607) (lf 1107982275759226928) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 8707836070477622345764) (lf 14832803997) (lf 14832803997)) (lf 3326217))) (node (node (node (lf 11074183301) (lf 3473755) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 130852286480392) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 1130537662727225452) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 1098997070293794904) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 86871016292486) (lf 100066161770526) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322573477) (lf 1130485979774369812) (lf 134702322573477) (lf 134702322573477)) (node (lf 51133264076869) (lf 1099008059235991560) (lf 51133264076869) (lf 51133264076869)) (lf 1080995317913796782)) (node (node (lf 5972877321) (lf 7379517370382741323804) (lf 5972877321) (lf 5972877321)) (node (lf 11584834534455200006170) (lf 1044925283906158628) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510288981) (lf 936838892513165334) (lf 6510288981) (lf 6510288981)) (lf 13798700558169410289718)) (node (node (lf 1324114368627269638) (lf 7379517383576880857140) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12953559217) (lf 1130538758749208632) (lf 12953559217) (lf 12953559217)) (node (lf 15101321425) (lf 8707836071577133973542) (lf 15101321425) (lf 15101321425)) (lf 3359007))) (node (node (node (lf 11208351879) (lf 3260777) (lf 11208351879) (lf 11208351879)) (node (lf 131404458746023) (lf 1130500272888872972) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 792714901499052040) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 9076897092324469669996) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 100067235512366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1130522263658627092) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 936857583540027404) (lf 119311307415701) (lf 119311307415701)) (lf 132507192074417)) (node (node (lf 10478164998020038606868) (lf 7379481342685233922078) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 114360350629926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1558296054108602394) (lf 972891878788366358) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 16980549869)) (node (node (lf 15637815463) (lf 117659958689846) (lf 15637815463) (lf 15637815463)) (node (lf 125908377215173) (lf 1130538759554515012) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 972891880533196848) (lf 1990887) (lf 1990887)) (lf 3195179))) (node (node (node (lf 13624270987) (lf 3252619) (lf 13624270987) (lf 13624270987)) (node (lf 1369155863667154990) (lf 1130534357749841932) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 8707854109071898083468) (lf 891803990382395400) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057873069)) (node (node (lf 810733704834072708) (lf 138550679928886) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669491) (lf 1130504671606538262) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 936856484162600974) (lf 65426781003847) (lf 65426781003847)) (lf 7986913395)) (node (node (lf 12819095695) (lf 7527082324569524437036) (lf 12819095695) (lf 12819095695)) (node (lf 12685058205) (lf 882802294390292528) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 8781442902787499622436) (lf 6510321749) (lf 6510321749)) (lf 138554573062336)) (node (node (lf 15772000427) (lf 16844546056) (lf 15772000427) (lf 15772000427)) (node (lf 126458200129735) (lf 118761215713368) (lf 126458200129735) (lf 126458200129735)) (node (lf 15638241477) (lf 1071971072872398904) (lf 15638241477) (lf 15638241477)) (lf 3506491)))) (node (node (node (node (lf 872488965) (lf 3375437) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 138001863180296) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035271) (lf 1130538760896692312) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1044949476047650886) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828892453707914) (lf 94568469331996) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308920467) (lf 138002669092878) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 972886377069330440) (lf 5839167571) (lf 5839167571)) (lf 7584211051)) (node (node (lf 118209782210711) (lf 1966192) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655861) (lf 1130500274499485732) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 7969822183543728963604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 134705544077493)) (node (node (lf 11611185285) (lf 7896026214343152943150) (lf 11611185285) (lf 11611185285)) (node (lf 12819292319) (lf 891813891691561016) (lf 12819292319) (lf 12819292319)) (node (lf 9298167940976408625308) (lf 7305703377987562766374) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3162383))) (node (node (node (lf 1105927) (lf 3375457) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 135250333057032) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 1099009161364930670) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551800392) (lf 1108013065641574504) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 783713206178758790) (lf 138549069316126) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 1130494775867523092) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995510293) (lf 7969660049559096819724) (lf 51132995510293) (lf 51132995510293)) (lf 1974385)) (node (node (lf 5973155861) (lf 109961632350236) (lf 5973155861) (lf 5973155861)) (node (lf 1548443) (lf 1130534359360454692) (lf 1548443) (lf 1548443)) (node (lf 123709622509781) (lf 936839992024809494) (lf 123709622509781) (lf 123709622509781)) (lf 135805928259766)) (node (node (lf 11745419399) (lf 105565196386356) (lf 11745419399) (lf 11745419399)) (node (lf 1581241) (lf 138002669535300) (lf 1581241) (lf 1581241)) (node (lf 1843421) (lf 936849889374437424) (lf 1843421) (lf 1843421)) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715651750) (lf 1130511268005314572) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 1062930883167813640) (lf 114912724033677) (lf 114912724033677)) (lf 15772246187)) (node (node (lf 46731190509587) (lf 117659421818926) (lf 46731190509587) (lf 46731190509587)) (node (lf 65425170178103) (lf 1130533258775068692) (lf 65425170178103) (lf 65425170178103)) (node (lf 134704470204565) (lf 1062963870664851468) (lf 134704470204565) (lf 134704470204565)) (lf 16175177961)) (node (node (lf 14832345237) (lf 100066161770526) (lf 14832345237) (lf 14832345237)) (node (lf 8389140541) (lf 1044926383417786406) (lf 8389140541) (lf 8389140541)) (node (lf 2056413) (lf 8707836062781040951318) (lf 2056413) (lf 2056413)) (lf 25636552814)) (node (node (lf 15637880997) (lf 109964048269376) (lf 15637880997) (lf 15637880997)) (node (lf 117111747289221) (lf 1130522267014070342) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 1098992670099800112) (lf 7315726437) (lf 7315726437)) (lf 3457327))) (node (node (node (lf 42333143932939) (lf 3187075) (lf 42333143932939) (lf 42333143932939)) (node (lf 132503030849709) (lf 1130538755796418572) (lf 132503030849709) (lf 132503030849709)) (node (lf 183625824419910) (lf 882802288551657480) (lf 183625824419910) (lf 183625824419910)) (lf 132507057823949)) (node (node (lf 7822230220957683957892) (lf 1572928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 1130512368188047382) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419007622332438) (lf 1071971070053826574) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16443662515)) (node (node (lf 12953313437) (lf 100067101294636) (lf 12953313437) (lf 12953313437)) (node (lf 16980091037) (lf 114361021718576) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 8707691955289546227748) (lf 6241820749) (lf 6241820749)) (lf 3219847)) (node (node (lf 1053937981860438154) (lf 137998104625160) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 126458200121478) (lf 129756331991148) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906676901) (lf 9076861034940148318264) (lf 15906676901) (lf 15906676901)) (lf 3440961))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 85222217662472) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 138005085552756) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1044949475913433156) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136196747268) (lf 3441021) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174686381) (lf 747682759824424974) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 1071953475719790600) (lf 123709085556937) (lf 123709085556937)) (lf 139104127590605)) (node (node (lf 3691241495) (lf 1638472) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 1044920335768289302) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 6789077440436839301140) (lf 122610110881943) (lf 122610110881943)) (lf 2007157)) (node (node (lf 15033680028) (lf 109962706092076) (lf 15033680028) (lf 15033680028)) (node (lf 532543) (lf 1130531061630828592) (lf 532543) (lf 532543)) (node (lf 8389369885) (lf 9076689887159191650340) (lf 8389369885) (lf 8389369885)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 118753161601032) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668971721) (lf 1099005862830047336) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 8560262136579375169606) (lf 16040911047) (lf 16040911047))) (node (node (lf 2080497675) (lf 116558702215196) (lf 2080497675) (lf 2080497675)) (node (lf 64325255864357) (lf 1062934733740933134) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 130855843250184) (lf 14295916691) (lf 14295916691)) (lf 7449960495)) (node (node (lf 963870385950048390) (lf 6641602571436743295004) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526455) (lf 891802896575283236) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 1098992668220751892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298262528114529304756)) (node (node (lf 99517413499013) (lf 8855337970971087274030) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702576) (lf 1044936279022436408) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 193520556802136) (lf 7969885243834116915238) (lf 193520556802136) (lf 193520556802136)) (lf 3424537))) (node (node (node (lf 1543626759) (lf 3162467) (lf 1543626759) (lf 1543626759)) (node (lf 97318524477583) (lf 698140415009931276) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 666609712007053320) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145189) (lf 8707908156658962727000) (lf 16175145189) (lf 16175145189))) (node (node (lf 82814444134824463330082835) (lf 109962706092076) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 882790749048438804) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771155) (lf 936838891842076684) (lf 134704738771155) (lf 134704738771155)) (lf 1657386792662171752)) (node (node (lf 253979) (lf 131951865233436) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 792724804284579878) (lf 2056383) (lf 2056383)) (node (lf 1008925627905638600) (lf 7305739397988488773654) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 2072827)) (node (node (lf 100617059360903) (lf 138550545711156) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953868503918762827780) (lf 1062957274601717828) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 843877) (lf 7969876242132420296752) (lf 843877) (lf 843877)) (lf 3162407))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 972862741059141644) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 114359275798536) (lf 130305886822541) (lf 130305886822541)) (lf 68727060930637)) (node (node (lf 99516339626131) (lf 116560312827956) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 738675561106538518) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 936831195394785294) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507057660081)) (node (node (lf 1302559) (lf 116558836432926) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 1130534359494672422) (lf 8389107757) (lf 8389107757)) (node (lf 1826971) (lf 6789194542823244169252) (lf 1826971) (lf 1826971)) (lf 16980385985)) (node (node (lf 127555698213028) (lf 117661166649416) (lf 127555698213028) (lf 127555698213028)) (node (lf 1026937276964839556) (lf 1071965573368102982) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7315693637) (lf 936856486981173304) (lf 7315693637) (lf 7315693637)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 91269867290632) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933166948361) (lf 1130531064315183192) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 1107999870696734788) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691405331) (lf 828747553117241358) (lf 3691405331) (lf 3691405331)) (node (lf 1080987069898653896) (lf 972878680487821320) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 9298240007368016167116)) (node (node (lf 47832446984211) (lf 138552156323916) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 1071941933532561430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 7231862348601457147924) (lf 135804116164807) (lf 135804116164807)) (lf 13724904574675183108148)) (node (node (lf 15033958556) (lf 116559775957036) (lf 15033958556) (lf 15033958556)) (node (lf 4228243487) (lf 1130534360165761072) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 1071971071530221604) (lf 15101304989) (lf 15101304989)) (lf 3211529))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 138004279394312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044953874296258756) (lf 1071986464089030764) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15503777959) (lf 1044953874765250648) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938911371) (lf 138548935098396) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 1107970730014720014) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771796639890) (lf 1062968266563715080) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 132507192058031)) (node (node (lf 3825393685) (lf 7822203199355556839452) (lf 3825393685) (lf 3825393685)) (node (lf 516147) (lf 138002669273124) (lf 516147) (lf 516147)) (node (lf 5973401685) (lf 9076861015148939018260) (lf 5973401685) (lf 5973401685)) (lf 65428660084791)) (node (node (lf 1368103) (lf 123156980039726) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 1071957876786708536) (lf 12953575601) (lf 12953575601)) (node (lf 23623114840) (lf 1071971071664439334) (lf 23623114840) (lf 23623114840)) (lf 3473693))) (node (node (node (lf 4764917767) (lf 3178857) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 747682759690207244) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 972854491231649800) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 9003074085033454960744) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 1409068) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 114359612375060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007239381) (lf 936845488911941644) (lf 134705007239381) (lf 134705007239381)) (lf 132507192107217)) (node (node (lf 1269907) (lf 7527046288075924013086) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 1130511269750145062) (lf 1400987) (lf 1400987)) (node (lf 123159866671304) (lf 936856484699471894) (lf 123159866671304) (lf 123159866671304)) (lf 1711436585662906428)) (node (node (lf 12416508069) (lf 109963377180726) (lf 12416508069) (lf 12416508069)) (node (lf 117111747322053) (lf 1098986071620747332) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 8781541988576371720240) (lf 1925349) (lf 1925349)) (lf 3309863))) (node (node (node (lf 11476770955) (lf 3342709) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446957) (lf 1062934733606715404) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707800064226900869260) (lf 114360215437320) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 110016824881924623630630956)) (node (node (lf 117108525670533) (lf 116560447045686) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730988573316399126) (lf 792718756635082774) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254343) (lf 936839991487938574) (lf 65426915254343) (lf 65426915254343)) (lf 16174948529)) (node (node (lf 10671546511) (lf 7379481350381815316524) (lf 10671546511) (lf 10671546511)) (node (lf 12953559197) (lf 1130538757541249062) (lf 12953559197) (lf 12953559197)) (node (lf 2056395) (lf 7969786163542802956324) (lf 2056395) (lf 2056395)) (lf 16913268928)) (node (node (lf 10994736874783114616842) (lf 117661971955796) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 127008023060679) (lf 1107994370387132486) (lf 127008023060679) (lf 127008023060679)) (node (lf 6778560549) (lf 972891881070067768) (lf 6778560549) (lf 6778560549)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 101165472088072) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125765) (lf 1130534362850115672) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798663) (lf 8707908145663846449220) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907278172292) (lf 3473791) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308936883) (lf 891797947900542990) (lf 16308936883) (lf 16308936883)) (node (lf 131956429430984) (lf 1044942872669356040) (lf 131956429430984) (lf 131956429430984)) (lf 9298226494919463764140)) (node (node (lf 118209782145171) (lf 1753174) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 1130538756467507222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 7305703368091958116372) (lf 122609976533143) (lf 122609976533143)) (lf 139104664461525)) (node (node (lf 1315106070263537668) (lf 7822230230848925761582) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12953575599) (lf 1130538758212337712) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 9076770951952484466724) (lf 16980353229) (lf 16980353229)) (lf 3178765))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 26941189316623) (lf 138004682096648) (lf 26941189316623) (lf 26941189316623)) (node (lf 630859) (lf 1108015258624950299) (lf 630859) (lf 630859)) (node (lf 1621357445551800420) (lf 1108004269548552280) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 95667109314694) (lf 105563719991326) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573461) (lf 738675560972320788) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 1108015258624950280) (lf 64327403610181) (lf 64327403610181)) (lf 131957436268718)) (node (node (lf 5973155863) (lf 100066027552796) (lf 5973155863) (lf 5973155863)) (node (lf 1564861) (lf 1062939682415673380) (lf 1564861) (lf 1564861)) (node (lf 5973385289) (lf 7969732112650693017622) (lf 5973385289) (lf 5973385289)) (lf 135805995245751)) (node (node (lf 1324114369164140550) (lf 8855256909476329340980) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1581245) (lf 891820488761327684) (lf 1581245) (lf 1581245)) (node (lf 1843423) (lf 9076770953051996094502) (lf 1843423) (lf 1843423)) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 828747552983023628) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 828743699054886920) (lf 130305886871693) (lf 130305886871693)) (lf 15906726059)) (node (node (lf 1220629) (lf 105564793733166) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 1044920335634071572) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771093) (lf 8707754992490189996044) (lf 134704738771093) (lf 134704738771093)) (lf 16175194321)) (node (node (lf 10478164998020038606860) (lf 95668115193886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 138002669289510) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 1062963871335940118) (lf 1827037) (lf 1827037)) (lf 16980549821)) (node (node (lf 15637880999) (lf 123157516910646) (lf 15637880999) (lf 15637880999)) (node (lf 117111478853765) (lf 114362498113606) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1044949474571255856) (lf 1990891) (lf 1990891)) (lf 3375405))) (node (node (node (lf 13624500363) (lf 3277175) (lf 13624500363) (lf 13624500363)) (node (lf 1369155863667154988) (lf 1098963530625744908) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 7449698375) (lf 114360349671432) (lf 7449698375) (lf 7449698375)) (lf 139104127639757)) (node (node (lf 954848892909928580) (lf 109964048269376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 882790749182656534) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 7969876223440722624526) (lf 47834326425623) (lf 47834326425623)) (lf 13651122103080490516530)) (node (node (lf 14966579343) (lf 7822230229749414133804) (lf 14966579343) (lf 14966579343)) (node (lf 16980091061) (lf 1130511270421233712) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 9002803831672416895012) (lf 6510321741) (lf 6510321741)) (lf 3162371)) (node (node (lf 11745452171) (lf 137998641618964) (lf 11745452171) (lf 11745452171)) (node (lf 117661167575174) (lf 138003206504536) (lf 117661167575174) (lf 117661167575174)) (node (lf 15638241445) (lf 1098992670636671032) (lf 15638241445) (lf 15638241445)) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577765) (lf 108862053597192) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906183) (lf 1062977065811017832) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 1062963874557165638) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046286980775231620) (lf 98966515908636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1089971177462849682) (lf 972862741193359374) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5704933395) (lf 1044943972181000200) (lf 5704933395) (lf 5704933395)) (lf 925807)) (node (node (lf 118209782145159) (lf 138554572243056) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543159) (lf 828752501791981604) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 936856484565254164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1135041812513980628)) (node (node (lf 15369347237) (lf 8855256906177794457646) (lf 15369347237) (lf 15369347237)) (node (lf 12819226783) (lf 1130512370469748792) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 936845490656772134) (lf 15101321431) (lf 15101321431)) (lf 3211535))) (node (node (node (lf 1006706695) (lf 3408225) (lf 1006706695) (lf 1006706695)) (node (lf 34637770711055) (lf 138005219033096) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772246155) (lf 1130537662861443182) (lf 15772246155) (lf 15772246155)) (node (lf 1621357445551784008) (lf 1071986467645800556) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1204243) (lf 95669054717996) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 792718756500865044) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 7969669056758351577100) (lf 64327135043605) (lf 64327135043605)) (lf 62129856946281)) (node (node (lf 5973155849) (lf 112160655638556) (lf 5973155849) (lf 5973155849)) (node (lf 2056381) (lf 1098968479434702884) (lf 2056381) (lf 2056381)) (node (lf 119311441764553) (lf 7969741119849947774998) (lf 119311441764553) (lf 119311441764553)) (lf 135805928128694)) (node (node (lf 15503581351) (lf 7896107282434980642868) (lf 15503581351) (lf 15503581351)) (node (lf 1581233) (lf 972885282054144068) (lf 1581233) (lf 1581233)) (node (lf 15101272273) (lf 7969822198936891752496) (lf 15101272273) (lf 15101272273)) (lf 3227941))) (node (node (node (lf 891803995751956615) (lf 3285391) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 8781442908838841073806) (lf 891797947766325260) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301325) (lf 747680004065902600) (lf 121510062301325) (lf 121510062301325)) (lf 9224444023324234301610)) (node (node (lf 3557007381) (lf 131953073193006) (lf 3557007381) (lf 3557007381)) (node (lf 31339772698647) (lf 1071941933398343700) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 1098992667683880972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507057856721)) (node (node (lf 12684861581) (lf 7379562407478526738462) (lf 12684861581) (lf 12684861581)) (node (lf 4094074925) (lf 1130531060959739942) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 8707908120375079010326) (lf 1810587) (lf 1810587)) (lf 25636552766)) (node (node (lf 15637881009) (lf 112163071557696) (lf 15637881009) (lf 15637881009)) (node (lf 1026937276964864197) (lf 1044943975603830854) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7852597349) (lf 1107999869354557488) (lf 7852597349) (lf 7852597349)) (lf 3178801))) (node (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460911) (lf 698139315632504846) (lf 12953460911) (lf 12953460911)) (node (lf 183623408467982) (lf 891809487940616200) (lf 183623408467982) (lf 183623408467982)) (lf 132507057823917)) (node (node (lf 954862087519248516) (lf 138551351017536) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802102669463) (lf 114359612391446) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1098992667818098702) (lf 119311441748167) (lf 119311441748167)) (lf 16577880275)) (node (node (lf 15100797085) (lf 105564659515436) (lf 15100797085) (lf 15100797085)) (node (lf 1564735) (lf 138002669371440) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 936856485638996004) (lf 8389369941) (lf 8389369941)) (lf 3293443)) (node (node (lf 1417261) (lf 85221680726024) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 138004548681836) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 936857587298123844) (lf 16443547845) (lf 16443547845)) (lf 3506497))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 33538393350157) (lf 137998775795720) (lf 33538393350157) (lf 33538393350157)) (node (lf 48933166964745) (lf 135253890130038) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449944167) (lf 1062963874422947908) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 3473789) (lf 95118293049483) (lf 95118293049483)) (node (lf 132504104607917) (lf 1130494775464869902) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579145) (lf 1098975073886666760) (lf 132505178579145) (lf 132505178579145)) (lf 139104127590573)) (node (node (lf 5838725143) (lf 116561923440716) (lf 5838725143) (lf 5838725143)) (node (lf 135802505322663) (lf 1130531059885998102) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 936831195797438484) (lf 135804250415303) (lf 135804250415303)) (lf 68727329169461)) (node (node (lf 123158188507292) (lf 7822338316140471222316) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309039) (lf 1062946279485440048) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 972891879727890468) (lf 15101305045) (lf 15101305045)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 118757658394632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443769540) (lf 1130537662458789992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 8707836089169320017990) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154239499) (lf 123155772080156) (lf 3154239499) (lf 3154239499)) (node (lf 64325255864341) (lf 1071941932995690510) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 134154378182664) (lf 16309215443) (lf 16309215443)) (lf 909415)) (node (node (lf 963870386419851398) (lf 7527046286976412385308) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953526453) (lf 1130512369127571492) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 1107999867475509268) (lf 1777753) (lf 1777753)) (lf 1135041811574325428)) (node (node (lf 125906229502117) (lf 109962840309806) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047669808) (lf 1130531062167699512) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 193520556802136) (lf 8560181054193896308774) (lf 193520556802136) (lf 193520556802136)) (lf 3375389))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221927) (lf 1130485979237498892) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285601153092) (lf 675616911396012040) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15638241481) (lf 8781713147352444665944) (lf 15638241481) (lf 15638241481))) (node (node (lf 10134659219) (lf 112161729380396) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 1130511268542185492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470319301) (lf 7969732107153134878732) (lf 134704470319301) (lf 134704470319301)) (lf 1657386792662171696)) (node (node (lf 221203) (lf 138548935098396) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 1130500274633703462) (lf 1466539) (lf 1466539)) (node (lf 123159866687700) (lf 936849887629606934) (lf 123159866687700) (lf 123159866687700)) (lf 2056435)) (node (node (lf 127005875364007) (lf 105565330604086) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512800755716) (lf 1130533261996294212) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 942181) (lf 936857585955946544) (lf 942181) (lf 942181)) (lf 3211559))) (node (node (node (lf 1006739467) (lf 3424627) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622125) (lf 1130522263121756172) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 972859988789870600) (lf 130306960629901) (lf 130306960629901)) (lf 68727060930605)) (node (node (lf 117108525670547) (lf 131953475846196) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 1130493676490096662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834291348) (lf 6493992582353198022670) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16175145169)) (node (node (lf 1288046537603203086) (lf 123155906297886) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8389107741) (lf 1098969578946330662) (lf 8389107741) (lf 8389107741)) (node (lf 1728715) (lf 7231916400593078714404) (lf 1728715) (lf 1728715)) (lf 16175079617)) (node (node (lf 127555698294950) (lf 9298122893429356281928) (lf 127555698294950) (lf 127555698294950)) (node (lf 1630279) (lf 1130534361642156102) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 936857586492817464) (lf 7315693605) (lf 7315693605)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 137999849668616) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 1062968269717995608) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 8560262135479863541828) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 7717969971) (lf 1130504671069667342) (lf 7717969971) (lf 7717969971)) (node (lf 123159329734856) (lf 891820483057057800) (lf 123159329734856) (lf 123159329734856)) (lf 9298240007368016167084)) (node (node (lf 47832447049751) (lf 1736788) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 1130534358420930582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 936838892378947604) (lf 118211661586583) (lf 118211661586583)) (lf 139104664576213)) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 516143) (lf 1098975076504469552) (lf 516143) (lf 516143)) (node (lf 14832804045) (lf 1098992669294493732) (lf 14832804045) (lf 14832804045)) (lf 3227913))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 129752774836232) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874766045382) (lf 1130534364192292972) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9076870068535266164902) (lf 1062968273274765400) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911367) (lf 94568603549726) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025331) (lf 1130538755930636302) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 1108004263508508680) (lf 1744981) (lf 1744981)) (lf 131957436268774)) (node (node (lf 5972877333) (lf 8855220867485170778140) (lf 5972877333) (lf 5972877333)) (node (lf 516139) (lf 972867689868099620) (lf 516139) (lf 516139)) (node (lf 6510288983) (lf 6493992586751244533782) (lf 6510288983) (lf 6510288983)) (lf 7986798647)) (node (node (lf 1324087980348203014) (lf 131953073193006) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1581247) (lf 1130534360702631992) (lf 1581247) (lf 1581247)) (node (lf 15101321433) (lf 1098992669428711462) (lf 15101321433) (lf 15101321433)) (lf 3490077))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971407) (lf 1130494775330652172) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 792711602964119560) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 9076861061328427384936) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 138550008840236) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 138002669142036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237781) (lf 7969786150348663422988) (lf 121510599237781) (lf 121510599237781)) (lf 16175194345)) (node (node (lf 1269899) (lf 7895981169550786134046) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 891803996086911014) (lf 2056363) (lf 2056363)) (node (lf 761939) (lf 7969876227838769135638) (lf 761939) (lf 761939)) (lf 1711436585126035516)) (node (node (lf 15637733541) (lf 112162400469046) (lf 15637733541) (lf 15637733541)) (node (lf 125907840344261) (lf 1130537660042870852) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 9002902917461288992816) (lf 1990885) (lf 1990885)) (lf 3326247))) (node (node (node (lf 13624254603) (lf 3162487) (lf 13624254603) (lf 13624254603)) (node (lf 1369129474381430828) (lf 1130533258238197772) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854109071898132620) (lf 1062939679260966920) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 110016382146554406048989228)) (node (node (lf 117110136348821) (lf 131953610063926) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957927) (lf 1130500273559961622) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 936845489046159374) (lf 48934106488855) (lf 48934106488855)) (lf 8892402629997261095088)) (node (node (lf 12819095703) (lf 7527055302971760164908) (lf 12819095703) (lf 12819095703)) (node (lf 16980123837) (lf 828759098861748272) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 8560081973902582349860) (lf 1663131) (lf 1663131)) (lf 138554573062336)) (node (node (lf 11745468587) (lf 138552693194836) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 1130538759688732742) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906709733) (lf 1044949475108126776) (lf 15906709733) (lf 15906709733)) (lf 3440955)))) (node (node (node (node (lf 80273610948740) (lf 3293511) (lf 80273610948740) (lf 80273610948740)) (node (lf 95119232770189) (lf 138001057775624) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 1130537661385048152) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798631) (lf 9076861041537218084932) (lf 7986798631) (lf 7986798631))) (node (node (lf 918820095354028164) (lf 3506559) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282388627) (lf 1130512367651176462) (lf 12282388627) (lf 12282388627)) (node (lf 1080987069898653896) (lf 1062957271447273480) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 9298240007367613317292)) (node (node (lf 100615985488007) (lf 1835104) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 747687708499165220) (lf 1515577) (lf 1515577)) (node (lf 135804653068439) (lf 7969786154746709934100) (lf 135804653068439) (lf 135804653068439)) (lf 139104664461493)) (node (node (lf 10773348927599370608644) (lf 8855247898978539700270) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953575583) (lf 882806692436803640) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 8707908128071660404772) (lf 14832738461) (lf 14832738461)) (lf 3195149))) (node (node (node (lf 13221798021) (lf 3539291) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060967) (lf 134150821412872) (lf 61026184060967) (lf 61026184060967)) (node (lf 614411) (lf 1108015261108060268) (lf 614411) (lf 614411)) (node (lf 13282160193960349040712) (lf 1062977069367787624) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95668115988618) (lf 109961766567966) (lf 95668115988618) (lf 95668115988618)) (node (lf 103916265447573) (lf 1130493676355878932) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 5534689831825006821388) (lf 48933972254741) (lf 48933972254741)) (lf 131957436235950)) (node (node (lf 3825377289) (lf 105563585773596) (lf 3825377289) (lf 3825377289)) (node (lf 1548467) (lf 1130533259848810532) (lf 1548467) (lf 1548467)) (node (lf 6510288969) (lf 9076536757075279380502) (lf 6510288969) (lf 6510288969)) (lf 135805189939383)) (node (node (lf 10847144912193109417990) (lf 100067638165556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953526449) (lf 1130512371275055172) (lf 12953526449) (lf 12953526449)) (node (lf 15101305049) (lf 8707908129171172032550) (lf 15101305049) (lf 15101305049)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 131404458745999) (lf 1130504670935449612) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301381) (lf 114359141564424) (lf 121510062301381) (lf 121510062301381)) (lf 16040943819)) (node (node (lf 1946329107) (lf 109962840309806) (lf 1946329107) (lf 1946329107)) (node (lf 65424767508531) (lf 1130531059751780372) (lf 65424767508531) (lf 65424767508531)) (node (lf 134705007206597) (lf 972891878117277708) (lf 134705007206597) (lf 134705007206597)) (lf 16175194289)) (node (node (lf 10537312397) (lf 98966650126366) (lf 10537312397) (lf 10537312397)) (node (lf 4362575917) (lf 972868789379727398) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1098992668354969622) (lf 1810643) (lf 1810643)) (lf 16980484317)) (node (node (lf 12416589989) (lf 131953610063926) (lf 12416589989) (lf 12416589989)) (node (lf 125907571875973) (lf 138002669551686) (lf 125907571875973) (lf 125907571875973)) (node (lf 133056612319460) (lf 1062963873080770608) (lf 133056612319460) (lf 133056612319460)) (lf 3391789))) (node (node (node (lf 7453250302387237781643) (lf 3342711) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702701) (lf 1130537656284774412) (lf 11879702701) (lf 11879702701)) (node (lf 5033746447) (lf 1062940778772611080) (lf 5033746447) (lf 5033746447)) (lf 139104127639725)) (node (node (lf 954862087519248530) (lf 116561118134336) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505339063) (lf 1130511268676403222) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 972891878251495438) (lf 65426780905495) (lf 65426780905495)) (lf 16577896691)) (node (node (lf 122606218043535) (lf 8855247897879028072492) (lf 122606218043535) (lf 122606218043535)) (node (lf 12684992669) (lf 891809493645049904) (lf 12684992669) (lf 12684992669)) (node (lf 8389402717) (lf 9076590807967389319204) (lf 8389402717) (lf 8389402717)) (lf 3187075)) (node (node (lf 15772016811) (lf 138005084799003) (lf 15772016811) (lf 15772016811)) (node (lf 126457260597382) (lf 127557308735592) (lf 126457260597382) (lf 126457260597382)) (node (lf 16443613413) (lf 1107999869891428408) (lf 16443613413) (lf 16443613413)) (lf 3375425)))) (node (node (node (node (lf 2483101701) (lf 3359055) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511117) (lf 138001997414408) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013061) (lf 1130533264412213352) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257863) (lf 1071971073811923014) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828892453707908) (lf 100066027552796) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1482805) (lf 1130522263255973902) (lf 1482805) (lf 1482805)) (node (lf 7718232147) (lf 118761215164424) (lf 7718232147) (lf 7718232147)) (lf 7584210991)) (node (node (lf 819742003734659206) (lf 2064508) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543157) (lf 1130504672546062372) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571222) (lf 936857584076898324) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1135041812513980596)) (node (node (lf 12148056197) (lf 100067235512366) (lf 12148056197) (lf 12148056197)) (node (lf 1581121) (lf 114361558589496) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 936849888703348774) (lf 15101321375) (lf 15101321375)) (lf 3244303))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 698136016963354636) (lf 61026049777679) (lf 61026049777679)) (node (lf 128656552321162) (lf 1108016360619688046) (lf 128656552321162) (lf 128656552321162)) (node (lf 132506789404873) (lf 1099008065410072684) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1543675923) (lf 98967589650476) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 1130500273425743892) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 6493992581253686394892) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129856946225)) (node (node (lf 1261056277933637652) (lf 116558702215196) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564851) (lf 1130537657895387172) (lf 1564851) (lf 1564851)) (node (lf 123709622509769) (lf 7231916392896497319958) (lf 123709622509769) (lf 123709622509769)) (lf 1112522164304265398)) (node (node (lf 12282290311) (lf 109963242962996) (lf 12282290311) (lf 12282290311)) (node (lf 1613893) (lf 1130522266879852612) (lf 1613893) (lf 1613893)) (node (lf 15101272273) (lf 8707691961886615994416) (lf 15101272273) (lf 15101272273)) (lf 3260709))) (node (node (node (lf 4899020807) (lf 3375473) (lf 4899020807) (lf 4899020807)) (node (lf 8781505959783715651726) (lf 1130512367516958732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 792716001010696200) (lf 130306155323533) (lf 130306155323533)) (lf 1941613)) (node (node (lf 5704491029) (lf 1425454) (lf 5704491029) (lf 5704491029)) (node (lf 65424767508519) (lf 1130534358286712852) (lf 65424767508519) (lf 65424767508519)) (node (lf 8117540287063797563540) (lf 8707836057283482812428) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507057856689)) (node (node (lf 14832345229) (lf 105563719991326) (lf 14832345229) (lf 14832345229)) (node (lf 4094074909) (lf 1062940781927301158) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 9076861016248450646038) (lf 1827027) (lf 1827027)) (lf 25636487230)) (node (node (lf 101166882275492) (lf 131954281152576) (lf 101166882275492) (lf 101166882275492)) (node (lf 954875284611965060) (lf 1130531063107223622) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7047258181) (lf 8707836077074692112432) (lf 7047258181) (lf 7047258181)) (lf 3211569))) (node (node (node (lf 9887652997285959254020) (lf 3375485) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16174686383) (lf 1130484879860072462) (lf 16174686383) (lf 16174686383)) (node (lf 183625824419854) (lf 114361020841992) (lf 183625824419854) (lf 183625824419854)) (lf 139104396091597)) (node (node (lf 1237015) (lf 112163608428616) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 138002669158422) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415315) (lf 8707836058382994440206) (lf 135804250415315) (lf 135804250415315)) (lf 16577880243)) (node (node (lf 15101075615) (lf 7527172396562072010796) (lf 15101075615) (lf 15101075615)) (node (lf 4362592311) (lf 972874286937866288) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 936857585150640164) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 26941055131661) (lf 137998238859272) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166964805) (lf 130855843618926) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 7969885260326791331908) (lf 16443547813) (lf 16443547813)) (lf 3522881))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3260741) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 59927477755949) (lf 90170355646472) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259986953) (lf 138005219770486) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 1071971073677705284) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 1080969475564880044) (lf 792718756098211854) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353741) (lf 1107982273275625480) (lf 132506252353741) (lf 132506252353741)) (lf 130307497500845)) (node (node (lf 5838921751) (lf 131955086458956) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 1062934734277804054) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 7969669061156398088212) (lf 119311441649815) (lf 119311441649815)) (lf 13724936101522781798484)) (node (node (lf 123158188507292) (lf 8265060173910305767468) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309023) (lf 1130533260654116912) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 1044949473765949476) (lf 15101305037) (lf 15101305037)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 3490135) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 138003205521416) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 972891882211819716) (lf 1108013062084804712) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16577781959) (lf 8781623065464292442182) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154370575) (lf 131951865233436) (lf 3154370575) (lf 3154370575)) (node (lf 64324987297813) (lf 1130534357884059662) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 135253889826824) (lf 14430134419) (lf 14430134419)) (lf 909359)) (node (node (lf 7896026205551422750854) (lf 94568469331996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897460) (lf 114360215437339) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287348821) (lf 8707836061681529323540) (lf 53332287348821) (lf 53332287348821)) (lf 2023543)) (node (node (lf 125906229436549) (lf 8855401021365870575662) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187618913452080) (lf 1062950677531951160) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 193520556802136) (lf 972891879862108198) (lf 193520556802136) (lf 193520556802136)) (lf 3391773))) (node (node (node (lf 4764852231) (lf 3228003) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221903) (lf 738675560435449868) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124504285601153036) (lf 792710503452475400) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175145161) (lf 9003074076237361938520) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013707411) (lf 116559775957036) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 891797948303196180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 6789194529629104635916) (lf 117112149942421) (lf 117112149942421)) (lf 132507192107241)) (node (node (lf 1286299) (lf 6420241643651337650206) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 1130504672680280102) (lf 1466523) (lf 1466523)) (node (lf 119311374647496) (lf 7969822184643240591382) (lf 119311374647496) (lf 119311374647496)) (lf 2056427)) (node (node (lf 1035927981531652230) (lf 8265042165009354391606) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11953940565910847266820) (lf 1071964473856475204) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1594336947366314084) (lf 7969885249331675054128) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3227943))) (node (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688749) (lf 1044920335097200652) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132676) (lf 1062931982679457800) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129722466349)) (node (node (lf 117110136283283) (lf 1474612) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 747682760361295894) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 936838891976294414) (lf 1761367) (lf 1761367)) (lf 16175145137)) (node (node (lf 1288063580369010710) (lf 138549069316126) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12953559221) (lf 1130537658029604902) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 7305703376888051138596) (lf 2056403) (lf 2056403)) (lf 16913400032)) (node (node (lf 127555698294948) (lf 9298239987019668127816) (lf 127555698294948) (lf 127555698294948)) (node (lf 5839069255) (lf 1098987171132375110) (lf 5839069255) (lf 5839069255)) (node (lf 7852564549) (lf 7969885253729721565240) (lf 7852564549) (lf 7852564549)) (lf 3506487)))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1138823) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 96767425511432) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745161) (lf 1130533263338471512) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927751) (lf 8707836088069808390212) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 882790748645785614) (lf 12282405043) (lf 12282405043)) (node (lf 131955422757064) (lf 114362363183112) (lf 131955422757064) (lf 131955422757064)) (lf 8855504637150434525356)) (node (node (lf 100615985488019) (lf 138552693194836) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 1098963531296833558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164759) (lf 936839991890591764) (lf 135804116164759) (lf 135804116164759)) (lf 139104664576181)) (node (node (lf 1315079681447600132) (lf 131952938975276) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 516127) (lf 1130537658700693552) (lf 516127) (lf 516127)) (node (lf 16980353237) (lf 1107999868549251108) (lf 16980353237) (lf 16980353237)) (lf 3293449))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 138004547862536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044953874766045380) (lf 1099008061853302892) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1908841) (lf 1071975472529522776) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 98966650126366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 698140415546802196) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 1062977062656868360) (lf 46734814781461) (lf 46734814781461)) (lf 1080995317913796782)) (node (node (lf 3825393673) (lf 95667980976156) (lf 3825393673) (lf 3825393673)) (node (lf 516123) (lf 1130522264732368932) (lf 516123) (lf 516123)) (node (lf 5973401673) (lf 7305649325995941199894) (lf 5973401673) (lf 5973401673)) (lf 7986667575)) (node (node (lf 1324114369164197927) (lf 138550143057966) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 12953559225) (lf 1130537659237564472) (lf 12953559225) (lf 12953559225)) (node (lf 15101321433) (lf 1107999868683468838) (lf 15101321433) (lf 15101321433)) (lf 3522845))) (node (node (node (lf 10134610055) (lf 3228009) (lf 10134610055) (lf 10134610055)) (node (lf 105015105872015) (lf 792718755963994124) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 675621309442588680) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 9076870070726705397868) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161436819) (lf 98967723868206) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 972862741596012564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 8707691942095406694412) (lf 134704738771141) (lf 134704738771141)) (lf 132507192074449)) (node (node (lf 1286173) (lf 94568603549726) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 1130512369261789222) (lf 2056347) (lf 2056347)) (node (lf 680011) (lf 936857584211116054) (lf 680011) (lf 680011)) (lf 14020088509751603462204)) (node (node (lf 12416589991) (lf 8855401025763917086774) (lf 12416589991) (lf 12416589991)) (node (lf 112713432342661) (lf 1107993270875504708) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 9076689893756261417008) (lf 1925351) (lf 1925351)) (lf 3162411))) (node (node (node (lf 11476787339) (lf 3211639) (lf 11476787339) (lf 11476787339)) (node (lf 1369155862660497452) (lf 1071941932861472780) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 8707854107422429315212) (lf 792724797103849480) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057873101)) (node (node (lf 117110136283269) (lf 1490998) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957911) (lf 828747553654112278) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 936849887092736014) (lf 65426915254295) (lf 65426915254295)) (lf 1990771)) (node (node (lf 14966579351) (lf 8855220876281263800364) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 1130504673351368752) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956932425629850) (lf 8707655926492527198244) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16107962560)) (node (node (lf 11611234443) (lf 131956428636256) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044231) (lf 118761215164443) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443580645) (lf 1062963873617641528) (lf 16443580645) (lf 16443580645)) (lf 3473723)))) (node (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 107762541953032) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013063) (lf 1108004265991782488) (lf 119311039013063) (lf 119311039013063)) (node (lf 6912794663) (lf 972891882009591878) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 114359612325902) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 114362497417224) (lf 1728595) (lf 1728595)) (lf 1957999)) (node (node (lf 118208171532423) (lf 138553498501216) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 792723704772952100) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 936849887495389204) (lf 135804116066455) (lf 135804116066455)) (lf 139104664330421)) (node (node (lf 12148121765) (lf 7084369475098456277038) (lf 12148121765) (lf 12148121765)) (node (lf 12819292335) (lf 1130511270958104632) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 9076861023945032040484) (lf 16980353181) (lf 16980353181)) (lf 3244301))) (node (node (node (lf 882795696851353733) (lf 3318163) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 61026184060943) (lf 138005084798984) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 1130538762238869612) (lf 15772262603) (lf 15772262603)) (node (lf 1621353597059760200) (lf 1071984268622545000) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95668115988614) (lf 1294366) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702859493557) (lf 747682760227078164) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610133) (lf 6789068428839538032652) (lf 64327403610133) (lf 64327403610133)) (lf 131407344877742)) (node (node (lf 5972860937) (lf 7822320292945868685340) (lf 5972860937) (lf 5972860937)) (node (lf 1548459) (lf 1071946881670430756) (lf 1548459) (lf 1548459)) (node (lf 12691792317210438565960) (lf 7305658333195195957270) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 135805928259798)) (node (node (lf 12282355879) (lf 8855301945472603127860) (lf 12282355879) (lf 12282355879)) (node (lf 12953526449) (lf 114362363895876) (lf 12953526449) (lf 12953526449)) (node (lf 15101305041) (lf 9076861025044543668262) (lf 15101305041) (lf 15101305041)) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 7010555477762724118670) (lf 882790748511567884) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 972858889278226440) (lf 130306155323589) (lf 130306155323589)) (lf 16040943787)) (node (node (lf 29139004465171) (lf 116559910174766) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638441930791) (lf 1062934734143586324) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 1044949472155336716) (lf 121510330671253) (lf 121510330671253)) (lf 132507191877809)) (node (node (lf 12684861589) (lf 7379517371482252951582) (lf 12684861589) (lf 12684861589)) (node (lf 4362575901) (lf 1130522264866586662) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 1107999867609726998) (lf 1810635) (lf 1810635)) (lf 9335178535360133824700)) (node (node (lf 15637815461) (lf 138550679928886) (lf 15637815461) (lf 15637815461)) (node (lf 125908377247941) (lf 972886381565771846) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1071971072335527984) (lf 1876069) (lf 1876069)) (lf 3457325))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 1107970729880502284) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449665551) (lf 828759092217905160) (lf 7449665551) (lf 7449665551)) (lf 130307900154029)) (node (node (lf 954862087049461892) (lf 131954281152576) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 891797948437413910) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788950) (lf 1062963870799069198) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16443662547)) (node (node (lf 8191210140077751713934) (lf 98967589650476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 1130512369932877872) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 936849888569131044) (lf 6510321693) (lf 6510321693)) (lf 3195139)) (node (node (lf 15771984011) (lf 85221546491912) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575462789254) (lf 138004280246376) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15906676933) (lf 9076770962947600744504) (lf 15906676933) (lf 15906676933)) (lf 3408193)))) (node (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 13959913480) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035269) (lf 1071984265065775208) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1098992671576195142) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 105563585773596) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 1044920335231418382) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 127557308317704) (lf 14430150867) (lf 14430150867)) (lf 7584210991)) (node (node (lf 963857191810515078) (lf 7379409283991684235292) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115288719541) (lf 882795697320525860) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076770979996205891734) (lf 972891878654148628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1135041812513849524)) (node (node (lf 15369412773) (lf 7896107279136445759534) (lf 15369412773) (lf 15369412773)) (node (lf 35738222010417) (lf 138002669436984) (lf 35738222010417) (lf 35738222010417)) (node (lf 14967038111) (lf 936856485773213734) (lf 14967038111) (lf 14967038111)) (lf 3424531))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 698139315498287116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 1130538762373087342) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 1108015264664830060) (lf 16175145191) (lf 16175145191))) (node (node (lf 3422724115) (lf 100067101294636) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 828747553519894548) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 6789140486433576091660) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856913457)) (node (node (lf 1269787) (lf 9298113862040845713436) (lf 1269787) (lf 1269787)) (node (lf 1564843) (lf 1107975678689460260) (lf 1564843) (lf 1564843)) (node (lf 123709622493385) (lf 936845489583030294) (lf 123709622493385) (lf 123709622493385)) (lf 135805122822326)) (node (node (lf 15503646887) (lf 112162266251316) (lf 15503646887) (lf 15503646887)) (node (lf 46734412161093) (lf 1044942876092203076) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843417) (lf 7305793455477668479024) (lf 1843417) (lf 1843417)) (lf 3309861))) (node (node (node (lf 4899020805) (lf 3408241) (lf 4899020805) (lf 4899020805)) (node (lf 8781505959783715618958) (lf 114359612309516) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 828744798566531080) (lf 130306960629957) (lf 130306960629957)) (lf 68726792478797)) (node (node (lf 5704687637) (lf 100067638165556) (lf 5704687637) (lf 5704687637)) (node (lf 65424767508503) (lf 1130537656821645332) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 8707908114877520871436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16175177937)) (node (node (lf 121506572181645) (lf 8265042151815214858270) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389107765) (lf 1130533259983028262) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 6494001601647080685604) (lf 1827019) (lf 1827019)) (lf 16980517089)) (node (node (lf 1044936280432230564) (lf 8855392028460266979400) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1026932878649892996) (lf 1062958374113345606) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258149) (lf 9076770958549554233392) (lf 7047258149) (lf 7047258149)) (lf 3244337))) (node (node (node (lf 9887797112474035109892) (lf 3391869) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 132504104607919) (lf 698140415144149006) (lf 132504104607919) (lf 132504104607919)) (node (lf 183625824387086) (lf 972874282441244680) (lf 183625824387086) (lf 183625824387086)) (lf 139104396091565)) (node (node (lf 2080563219) (lf 116561655005256) (lf 2080563219) (lf 2080563219)) (node (lf 135801968418983) (lf 972862741730230294) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 9076861011850404134926) (lf 119311441748119) (lf 119311441748119)) (lf 16309182643)) (node (node (lf 15101075613) (lf 7822320301741961707564) (lf 15101075613) (lf 15101075613)) (node (lf 4362592303) (lf 1130522265537675312) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 7969885242734605287460) (lf 8389369933) (lf 8389369933)) (lf 3416479)) (node (node (lf 24741897609229) (lf 85222083428360) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 138004682899566) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 8560181070686570725444) (lf 15369543845) (lf 15369543845)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p35841 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ac09082fb1b1d145600d8d0d018a007c6bd8fe1002e2cac594815501e6131c26b83cb012a01b42b785151fb53ff611a81b09ff71a347fcc5d30e353fde138826d0d7a07ec6c487510d1a1a442e9843f0e3612b41e14ff58bce12cc1e34ff382d604827f8c13b1b09148634d89188a3f147c2ae85209fdf016476c4fed893e14727f5c6f50bf617527f4c4b5078d3f9e1708fcc9fcb1fcc42a86329fc70fec20986370bba35ea7f0c01d0032330a7efc61309ea0fa27eec02b002601ac7c483509fb705bc7d84311906e1e3a187c30f067a0c427ecc2dd03663dd431c4fd7846606c47eac0a90f8e3f4e438879c9fa3141c1fb4fcf801a002408e4fcd8c1601240d94fcb80a60fd2167c19d01de0b2e167833505951c9628283f0824b107c2f886488243049400881208e3f031407846958e4a173438f46918d2a172c3484fc98906161c23847d790c61f5a7e3c6090c6d3f162ff81a89f870c1c17d81de9f83131c2b74fbf80d2024a7dec6f50e393eee37a85fb0e393ee608780cb059a0c9a7dbc3990736071a7dac5ff0352038c0768015010e0f8a7d9c39706113ec6062811e9ceb39d411f4faf8fe621527d6c021041a06427d5c0c501ed3ea607682c89f4f01a40574fa580d2025a7d1c7430ed51cfe37a87208e771cec2e8873e9f4337546eb86bb1ba53e7e31481c69e970e4c7a54f9d816607bc034822c9f3716142c383e29f3322443f2c8770fc93e5e2e684a907c6164407284de9f2b1ce439b83070a353e4e03480949f2305340a380949f1f12843804f8d90f6219a7c5c06901613e2615580f09f0f07bc00a4f8585ba06ca7c1c04d07d11ef63de886990b621a27c0c28f06a13dfe19c834b04493df601980f29ef718942ea4da5807e01046d24f798d6a1e223dcc0610f7221ec3c5484f909e1f7e43887de9eef18d40d88f758d6a212a7b9c8790fb53dc6030880d10f21e22797c0111e5d3dbe0f682569edb2ebc1508ade904721dc4114f6b8baa1d1437d856e9ed3108432441959d62065243fc53f0ee11dfe43f877f1076169a7b3c87910193d962ad856d08d13d8e12b86b09ec318643244f5d8e8a3d727afc7970f753d7637b856e9eb70a842ef802503253d662ee84090c6d027606280f281330264005809c9e9f3d3c2d34f578b1a0f2c2344f5582860e1c08181668717050c1c580a702d13d4e389870d0ba93d461b186690e993d3e1d18f4d907a20fc3fd4f4b83da09dc12e40f581ea003407d4f4980660f723bcc0070ef21dda7a3c65508793cfe02b8f3e9e8b16a47a1c75d1e83398441c47a390ee1e8a796c5bd0a0e3cb279fc5170c4e0fe279ec5f107b53cee35f8f398c0a18e279bc5df03213cd636b80b689ab14141fb44c5898a13542b74f3380de09240574f318e62171431b4f2f802602c2796c4170a913bb60008eec9e570a5c1a84f29851e0c2a78fc16b1e3e02ba793c03301ed3c960198f2389b203da790c50707f13c7e009811e9e3b21e44254ee5828e3b9278dc0c502453c661dd85c103110ec61d883509e2f00d400a4f15893e15ba789c4151de93c462fb845f07c53c3e286856e9e1b2a9c552856e9e173bfc4264f098bfe00d41ef4f07906e2022782c16b1e070474780c013015d3bfe43d87b89dfb05ac05a4efb8dea1cf277cc29d064d3bde20c8ef58c3a0fd2779c507082e0fda778c0c706a13bbe0628edd80620b0c07b47c182d63b723bec77d0f8101d60a680749ddb177431b8eeb9d560f1a774c85b10513b9e03880b09dcb15bc19d81609dc7188c770c62b04b13b460cc80148f633b443d84edf8d2e097276ec0b11cef004c08e481f9cee207a76dc64f0d593b6631583f49daf032c08e4ed5818a0472769c1ed04ea0972768c88d10713b3e07580e500293b360f6825c9d97163426e4eb79d6e16a2764c62b07f13b1e31581c69d8b161c24184689d87127c2714ec1900a1e5e4388796903b223440e485790e2215a75fc6f50e353af62c384689d7721ec4014eb98f4e20ea3c1c783103d1f5644087d49d6f39ac41d4eb58c8e10ba413c83f104d1e063c088249d67209c41f87e69d63202441b87be9d5f164c2374ead86d23a52755c80310f62132754c149029a02c242ec64f0d191b1642e86c49d4f07b412c4ea58c361922751c5c90e713a862e885d30d593a7e2e485cb0d593a763c288869d3701dc32e8e949117188439c485d9116223442e48618f06218274cc69b0eb13a5e189834504c13a560f6822a9cb31a6c72c4e93887215ba748c74306ee1a243ab4e8f9cfe0e823e7c7f70f4f22043d347758eea1f3c0f54e8d832e0dbc1124e8b889a15ba744c0d30e06137a743c05707e93a161478e8383da0dbc1a84e818282160c0a84e7f9cd61fda73ec0a7116939ee2c1874a9cf317ec1f047fd8f6e1ad643c87c28d671eb41d240b78d66173c35a40b5816a003c05b47878f0e1ff2421c7751086171a73ace750eb939de43188929ceb224c3ecc8630fb139ce1c987689ce3031400a4e6f893e137a736c19d03c539ae440887e9cd31fd4733c88d0f6139960a1869b071e1d740b48e63912a1ed641f87b49cc322344454e5f80ee08aa72ec36f044d396e2e3884b10f2210a72cc3830eba395e1d187ad911622343fa47858f0a1eb21d3c8cb00f624221d2c3a706520e9272ac43708cd394e32d834b0add) (ReplayFast.packedGroup 6 0x1f2c0d88231046a362c829c6c705b140ce020801f0bce01848198d8c9f0b3fc41cfc0410bc2175c2e1902d00c21e443c787f3106e205c3e583e909ce3e146b081b120521bd46c685e71af60e7c7b44f85a0a2175c7c28d8d0bce412e6bd86d91ed13e1637a905f0e7917866c485e31af63c4c6c485e31af617846c685d7165235f47c285d10c3e186c6b0902f0842133c3bb83e11e7a1c6c3908d0d005e164c1b98161127203744f04f85808236242f18d7b0bc236342e18f851b0a410c3c887f3102e407c6c790338dea40ca821c061027604c409b80171fc235dc6988d0d02aa0af438f50338b861e443c787f3106e205c3e583e92052139c27690551ac13e16020902d0842133c03087910fe6205c1f484e70a8d2c9e3f9887490ff21ec42285c690db1d4443f871a90cf21e4436485f89b2206615e87208fa301a405946dd805605540358213012502ee0988d8480cf361c05d8067204e361436e8d8f208e35dc0e98d61007e185482b878f106e1f2c0d88749873e08c430e81db1ad208d416c8d8a8e7f00fc395c6151f091c26327868e8dbb409c6c2861d20a6358401f90570f1621ec401813b1aee1cfc8254699882a192216ac01f078d019e05d8d8700ce0b546b0439f8d8e1b7482c8d8a85b3193c35842d59afa17b416a8017003e3f848168d7b1b0a40bc23183df0262145469842d58c2e0104030878b0f221e3c43d87f3106e211440b87cb07d240ec0d8823105aa363c39585c70c961a8c6c586c70c321ac216ac617036208c48314205a05a3fc20fec4e703d70b4409140679b0e41447f88d870c3e02ec6be80410bda1974593902d00c21e2c3c8878f10f61fcc41b88030fa2219c40b87e120860b440e381d1046235a436c8f691af60f1c1e284ad087e15e43848d8f0c260b5416c83e9086613c42a8882d106620ac440883f111a217c3f88819088e07f4136826f073e1b0c198869900ce07aa0fec20503fa0cc2384c23105a241746c690330ba61bbc347868b03f61d2413683170e11410e6be8041205a01843c887f3102e1e2c43d8803208640b42f6905f139610846bd83c7095a41746c684bb1a1a04bc8308d30a0c7186c81485d30dde171c3518d8b0d8e1ac27fccff90d1541862848f1aa0bf0c1c804505d8dea416e3a8871aa0ab1cf41838d308177361c6c480bb204e36148298d61007e411c6bb90570f1621ec40190551dea10546bd801f078e0f147fa84b50e7e12b42218d8d1a1a363c66182bd05c200ac7d58d30a0b308d46b450578c3a2cac5948061026204dc00b801f1fc234c46868d7b082a17c41f083df07ee127c26b84510a2615ba82ac03f0f161e3c43d883710061f2c0d986151b1e3bd420a8d7b0e7f007c1e38ff5096a1cfc6c682bd1a19414e823905183a635da827c1f506a1413630e83f70e7a105437a8d7b20923632825cd7b082a0fd2824c01f1fe91cfe00f83c71fea12b46c685ef0e7d411e8138ff0a08b185417081b2a04f187420d83f4817736246c38d7d0176409a3bbc0330eed40ee30b81b28177010481680610f221fcc40b80bb1ac240ec821cd8f0c260fa427381d31aee010481680610f1621ec40181351a1a410680a903f895a13441e38d7aa077010481680610f221fcc05d8d61207634c440b903f05f204bc6bb503f8c3e40cc81f860f1b161b34750503f87d240f6273873aa0770c1c81cc5090e7502ee020902d00c202ec81c502d802e007c00d902ca073363c30b878b0f221e3c43d87f3106e211440b87cb07d206cc0d8872b0462171c325864d1b161b4630c86cd0d6102ee30b8041017634c481b878f0da220dc16887cb036540de0308129002e007c816cd0d1af613442f8877788420f82368c61b0c2e1e3c81686d1106e40dc6b440bb8c2e0104284903905f6048409180bb018a343400d80610f161e3c43d88370eee1f2c00381b1014a05ac67350398c2e01046bb903905a206cc3e188790f12018409a8017003e3f846868d7b02aa134404e50399aee142409a8123018a3432368c61b0c2e1e2c3c8878f205a21ec3f988370da2211440b87cb1b1640a432686ef0b8d40de3e581b1046a1b346c55035846606c2819c73d1116139c6c5860f07d140a630b81b307d20b44273873ca04f36248138d7d1b0a40ac6b09029205d40c611880b8a05b185c3c587910f1e21ec3f98837108a205c3e583e90362139c118902d0e7940be6be86171b0a01046c7901f102a203441b88790f961e240d9806105a20b8409b8017003e3f846988d0d1af605540628ed5013a048c0b784c70a3140a6020861b1206191c0ed89191ad21af46c5902f05f640a2817c61711161cec2e984e70d5e0fa41188815200a06c2816c5d30dde1ac42e3864d1b1540ae0e99026a05304c469850279b0a409609d8d76a0470554810c02b0139407e30984eb07d140761dd876e9fcb3f943e6501b801217ec80cc4cf07c1405e26880f2a02b16fc2a2421d843a084c1a850138b7e1522808c1371a19403e0aa818aa01b015c804500b881a007c7e3884d025e04d443d8d311a1a200c0aa83c7095a0272804c12f1a61401e004801109a60af407b5005906e1f2a801c5d30d5d40062ec86369fff18843a08fdb8ba61ada281c50309fe15ba001c0551ac2015c6be8617009e339c001800104663f5c0d881630f9a1fcc40b83e909ce)) (q (ReplayFast.packedGroup 6 0x363a422c511208d16d602b85b48983361c80681db1ad213042f68d890bde363432185d7210600fc0338f0300a6339c11981ad0f8a21ec4228fd71b1e185437885c70c9a42227ebcd87098217c46bd800308163f5c6c2508d8c3a40b2260cd8700ce187400183fb098236140988e879d0e34c2260d083007e42346c7861503661f1443d884500060fec6c380670c3a19248068f0300ae34c40948d0d200e1ddc6c68d7b0de2179c260508d80060fec6c380670c3a421469880bb9fae02ea842c0570a2e0fda7ebcd8700ce18747eb8002a107361c033861d00060fec3ed8d60a0f7197c38350758b1a137a81bc4d907c140b61fd83f4a01b35dc6358067201a3c0a7ebc3fb0e492c9e01f8615164d3c0e033800307f63bd46c347db80b20fd2033c06718d51e761ce81808b5f1b3432444c18b8e1b3436c908280cf019c6be80031b0e10142008d851af61ddc68684c10c32362c0948d31009e11dc67344c19afa000c2008d7b080a361403380091b0e17c41fd83e109820f7c2c687771a1a00e45958b290c921ae4781879d03a635a46b08617025234c40278ce7046640d43e188790fb609bc2d78451089e41d46614f03800635f420290851b09019e6be8003211a41ec3ce806690e321e43cc479d83b6361a336c2090bc6110c336406798d6361c00184011af61ddc68680670c3e35846b481291a62180c02086191b1608d40d887c710e21e742f883fb1e0600bc6618fd702c605ac673806501513f5e00183fb1ad231ac2008d7b1b0e17c4033861f1ac218646c587771a1a04a46988f03001a173c5958b29023e13fc81b800b09920f6421e85ae9e072cac59483df07c2163426085af089e362435e8f0280cf35a463590911b0e000c1fd84011af617c40e98d610c2e192435c902d00823c0c006802f1986019c6738233206a019413887c51fae0e7443d816303121e5408f81810a72053c79e843f00fd019e0058d610d7235a40b58fcf05a240ec3e188790fb6019c05c4f038c2e01045958b2907be0f842c684c10b5e11442278cc31b1208247818ce7046640d4849cf7304dd3c0e0b58f030f8621e43ed8071017208c413745af8a0616bc2b74f038c2e40ec0d882d104623c0a848cd87000610046bd8777211f34340948d30a11b35f4846800320f741ec6c2508d98d642146be508b899e151a3bbc5f10eed422674f8d8a90d71f3438587f310d5421e0b5811ea10b000c1fd84011af640dc6bb84d1210304d4686507b880a31aa3bbc4d10eed40de2df854a8fd322343f483309fef34c428acd77025e31aa033c2310db241d413740039b0e019c0018ff700a6339c63580571a6201646b080390176145420d861d206e1e3c41b87cb206a18543928d8e9fef31ac02b8ff68d33187434c4205887e4162001cd8700ce35f483d8d610c2e31ac10290810a2a013c6738039206a1f0c43c878900c240b40018d84a107362c3268d88a10331ac69881311b0a40b483d8d7d1ac200e403086170f221e3c3f98837102e1f2c83fc3e9020e40ea83dc1d304093fc6276907a840b35dc6358d7d1fe235dc01c80091fee01546b081351a1a185c8168061040a1e2c3c78d8f10f620dc28488030f9640fc81d809d0a8a0b440bd8120a0fb17b432786c70d1d40fe3a4903ea0f7185c7e9907985b640ea033c06718d541de3a8868a964f1cac37884e58e622c9c3e644e189c215542725061809a418283ac2091b113f4e80283e890233f4c40850738b961ac2838c5650abe1462837c34504ad09c60d882711ee73dcc3e1506d866e095a835c5c320d30b6c0d9504b805e412a3a4c4d109a61d246bd5067864a0602832c50905f60482831c4d30e410aae15a82ab06a1418680f90050e5519b6326866ca0bf0af407a505982aa02527e8c155030116d630e8fd0899b16d4266854a9fa3106c7e8505782d602c282ac2e11fbe40ec802d005102941460b58f8aa09b17b401784152097118c1ef446188c211442b746998be21a62823c50b0add3e9e0b58fa6a05f1f1443d8803025e04d46988d0d018a00ac0aa903f01e540ae11880b28b5f16bc2a444d58c36106c26a4ff7a01235da436c15500560252182c1b70e75019e6c3830500cd1f861db886c840b00fc16e81b30f8621e43c4820500c11d262f38d8c8bc3113c2b7439f8082407a182c5c30bc20e7c8138d850fc2363c1828d61007e415c3c788370f9606cc0d882dd0e9235da3f0c5c30bc20e7c8138d85060a358401f90570f161e3c43d883710061f2c0d981b105a21d248268d770a2e4022182d051208e0e7a17fc2ff060a0d421cfc5c31afa01041cf861f0c32186c6b08d8b1b1e40bc81680610f1e20dc3e5903b03620b7411a8d770a2b076c6b4439f9afa0e7c28a902f2056358228acd8f0082178481680610f1e20dc3e585151ac2415481d8d6905ba076c6bb45158bc2175c82581d11ad2010481680610f1e20dc3f0878b10f6200c2f085d70bce363482c81c704621b6428a8ff704da362c0fd864f0ea21a3228ac7510a2941666c78041205a01843c887f3102e3f7c69885c307d2139c2f081b70db2074c6bb82d91b1611dc819cce7026a34347c2c16b1f6114561ce85bf0ee10e7e6be85e1073e36148158d611f0a35dc8198d7b0082175c0ed8d6920aa018409880171fc234c4231851507bd41562e1878f106e) (ReplayFast.packedGroup 6 0x20dc4299015026e36346868fc71eb2175c6bd8033206d1786019800316562ca431b90010bae176c6c48d8d09b20f8c78885e08fc3058c6c280fb1ad231ac00184d70fc2330c6c7860719ce03146c38057039e3c6c6b082d1007e06cc3e687f310aa3c926c3c0031986363c0b18d850c5e35f421684eb13c5339e635816320223612661c7e109ae03ec6b48c6b16562ca417d88091a1a031478d8121001e002401c805700aa05b46be8d6120b63f740aa8f89043a024a404c1631b0a04dc63547e19a621d260b18d85026231aa26bc163204a3612121c1550776062a109c4d71f81058e07d8d6918d6000c109824309ce14142838d8f1a6200f40978d77055a058c84a42ad85c24252121c0fb1ad231ac12182ad007e4252156c243042631ac00187e11a620ab44048d8f0c0e1d248068d0c90eb08f40d8474980ae000c78d82d105ee35840d987cd0fe6215431b8fe30e92151a404c2130fc234c402b824301f635a4313906505f63bec78d8123076e0c9c7dc85bf06e2062a156c2130fc234c402b80030f221e3c15687f3106e358442a87cb0c1606cc1688123001a18dc7f185d70bb617746c690191af51f861098003055a358430587e11b1e3f9c3e687f310aa18dc7f185db0bba36348458d7a8fc30ab46b08c6b042604a468680032026104c6bd85dd003e000c8208809106e1f2c7e682d10e750ab684c824398d635dc1218039007a00ec8198d308487000c6bb82130c5e3fdc121862b03c5090e10980570486363c1568c6b07ee04d42098d0d1af6007c781900a848703ec6b48c6b0fc200fc01e803b1ac234c467382431e611f861098627055a31ac0018135025e34346988057210a031420981231af60b4418385dd003e35847ee860b205e06ca156c21301f635a463580030f220ab43f98039007e00f401d88551ac234c4673862b04860fdc7988d871b1d0ab610980fb1ad2000c3c8878f0fe620dc42a87cb2012015c1568d8f0c0e1cac7f18d61056f18ac1fb42ad8006189c8428fe30c0a182c6c5905d1ac1084e6358d7d008221d400186090fc2139c1f4880d10f21e2440a883710a61f2c07d8d6916562ca466190151b1a0edc0e78d61036606c41688231064e0adc15685bf031205ac0b68ce706a208f47ee82131b161b541434cc39a6231ac6be804110ea000c30487e109ce0fa440a883710a61f2c07d8d69213235840d982d1025234341da8327057a36342ed86350d7216fc3b747e19afa330c69887e118d601047ee8061003e006c6bd8d0d09a2408a3f0d09d1ac235f443a8c6b0082000c30480fb1ad21e443c787f3106e21543e590151f8e400431c81b11b1a175c2ee8d890d7208c434f8d7b1b16133c16c85470ba21f8284ecd7d10ea426607d81cf1ad1330e6618d8f1afa21d4635804101f635a482a9095839e3582661cd7d10ea330c17d873aa0bb09147984cc3998634c282dc0030c121e443c787f3106e21543e581b10462400431c8d890d721a7c6c590438c420b62805d0231fb921d6001862f03c635dc635804101f635a47fb88750fe61e4409a8d0d1fba00ac81184d10e92402c6bd4fdd9fc2018243ac0550006182442a8875202a3f1c80086391b1a175c2ee8d891af6133c7ee81c70ba2416a7eec6b9037e0b6434d8d8a9e6301541838f9e90eb090c1228ce708ee362a3ccc5f520b9058e30581b30f9a1fcc42a88751e6103ee84a8c6b01f6426427390431afa000c20782630c5e2cac59481e100b204c4698851705ee363c7638607046204dc68680c51daa058c0b6816b19ce00ec3cc8061002e3f8400a81551fba0ad438f479980061e443c487f310f221543cc8f59015235ec03180330029410e001840f0c1201041f48815101a20dc43c88530f1240548218d8ca13705540784f259eb218dc6bd85db1b1a0af47925025a04a31aa84cc00318d603ec131862f212a078480881311a62015417b8f1aa12f13b41f4509598d6409407d509180ae0fda07dc0fb1b0920964128877105d42263059034a0134024635508380a60fe281fc5dd0c0a1afc31a485f8dea17ec42f50158bb63f1a661cc6b000618bc0948d0d202610a42689014875f19442b740fb84c6000c31781e101f634c402a83af0c563c821d7c263000618bc0f380fb1a62078402a8c6b16562ca46be8609080e01048418429075e139c29d83e9101a21e43c4903f1a1a0314019809d002a01847f0815f00da140a1d7c04105ee01545958b2902460484009800d018a032c0b18d0d207e1e240b6816b10f2339c3cc84771b1618940e38231049602a41a88065075e330c193815b1d06024a841c003080e240a823c06d002940fe0208003080e403600d806081f7098c001862f03c231ac01e80fb00b218ac1fa83fb082635ec76485051b1e181c7f18fd7803e3ebe42988370f1e0182764c0591d913c0e001860707f640fc404883710a63f8a07dcc6b0252343401e8263000618bc0f38d7d0c12101c781842909a24054273853d07d2203443c8789006613440308fe102aa03ec192818a9e07000c6be84070c12404c27383e9102a20dc4298f03002e007c7f08d7b09a23d241f084630bae019c6c44f03800635f4304840709ce3a1e7b883e89b0f181c7f144c18c9e41da05dc7911f5e18d2033c6c10c69000e6358d8700ce187400183fb1d0e130484182e10176))) (q (q (ReplayFast.packedGroup 6 0x43de21b865aa1eb0a3c18650f3826a32ca878ccb3007e07446db50ef883238a2876c04f20553f067278cb303b637e4097813b1f8235747248cff0b6a43ae23b8e28a19332cc8648401005e3852874c15501251f3602787cc9f8301a4659812f026a3574695816b005605547e050e7826a34aa872c16b1ab9438e0b5804f1f15438611e90df80c243767bc81b0a18f431c6ae50db826e392286cc4191f95435e6598129026e35742da8e48a1ab32cc0e985b51bf2434e09d8e48a1a304a46ae50cf996604bc0948df9057234aa866cef71c7d432e20a83dea19332cc1fd84012149431e0948d2aa18b16f42a446318c620f12861c02104020642860c0270542064a834c04920d142fe2dd8492a17b208c41550bb80520ffc0c98f0b1f8d213e137884f0c7142e62e483f4a16f0dbc74a50b59dfe213431a50b3805217ac7f482a12163202c3be8192a15f013430b8ffca15b177470a50ab90963d9c0f584e707d142a60e98df8a1331afc84c50a788b238fa852ce3f1c2a17c46bd45af8c3216ba851c5eb03223ac41e350a181fe001a84fc33f045542760c98d96a133330c727509785b603ea84ac5bb0929424600980f6a11f1704249480d848e1f42238c029078e064c256880c88d711ac2ab847083d71ad48158e85002607aa819c027206540ae30b804d0d6a40ac0d84527922a149c486508b8d021bb269ac2530c4a071a699cd3309da34d2844c3990619421625486fd01a142061dd8186a0f312b4835c29d01e941960259096a0bb1b2416c505b8b4e1fac41d50558a5a244a825c1f50ba941067558638a07713bc3984d8389b20f8a697cd831a5d18c675586309d83178c03280230412020476083c4a06f136c07b5033896a0f0a817c5a1030540a631183f8a04b0af426d50198b0a1372808c5850add40360aa80f4a017177431b500985a203ea7fdc58708cd3fde3278fea9fe3039c0684fe38bb618da7eec5e7078d3f4e7e981b29fb313441f04fc183020a040494fb98bba1c927d6c3330625364e2f883de9a6b13d46c94d339a6613ac69a4f97852203427cac4b51dd5396626e856508d1360e27684ef1b0518ee1358e588c7318ec2e186389f1f136473c4f89887201d27b4cb23164a15ba74bc3971d2d3cce1a283129e4b05ec4504f1f800e20022d6c5ad0add3c7603684511e8d3bae78185dd004e3baa788c04521113c1630581b09e07177431a43f78c460fda77dd0051d093bce2f686488fc31bd43f04e538bee0f7a686ce9f1ec1339e75087e0964f0b44090488d809a40a2440c6291f2921ee3058fd890f300ac67347258c161c92033c5d900cd0ab630582ac90ef01347f84873801a3e5a432c04f1e09218e0278f1e8f83013c3e0485b8e8e394a404c055101121262019014908f00ec844483f85ba2c9a336c6bd0cd920f601f9034906f01248354835809a4152418c04d20f105a62f88f6882a305040a84143828605a20a9c14102a5059e0a1816682cb050c0b247ff88123432061c7ff01851ebe3ff87ae8fe720fc41e47918fe61e423bdc8370ef5205641b88149037218c40d46f390ee1bca3b9c8770ee51fae44087ea8f3f22043cf47ed911a1fb2417c85b10e51e5643d8794800f21e400346f390ca1bca2e3c8490b8d20b642385c68aa320d42a8482b905e15423f7c8310aa11fb641585508fd720b42a843318fda0cc23d0c7ef06611e7e3f5833081871e8406147738f3e030a003c773000d1dee3bd80069d8f1d442fa8ffa9d23188c1f84e85809a40ea1cfc405073d39ee3a28f8e9b1f17947d64d8d80ae3bca6c5c0511e6503460a580d08e031d143804161828e058232dc7470cb505de0a481768eaf1d0c3ab4d8986ca39ea6c3c6272109361602c8ec69afb164c7484d7b88b20f7a6bbc345067e0c2a6b4c119036e02d26b0c49f0a3134c635c86ac90670a7438f451588121452117c2fb1df503ee30580fb036508a61148337045d1fc62a883310fe220ca595c409165534360138b2a99cf055407880130125330e31183f498d7193c3454b2982da04720fec60903fa3c747e3482987721da2412c5f7209520861cb8e848fe320fc3f84809818a2022406c29d01ed1f360b580ae8f871fcc3e641fd8f8620340d981fd07d120261838122900710e423647e18c421cda392c2350d7e3dda28ac0271eb23aac59544af804e1f143e6887b0fe6200c40b84ae8973009c426884b10f621e4401880d095f0f141e383e9097212bc2198551104a13da156c72b01f73dd431b400398d6000c0b1840d1af6103c6c284071afa0fec07d8d690a2a1c94268803307c217242fd8d8d07e2139c28285071b1e34c430382ad0de21cc4439885b0f923f3484a472598d6000c0b1840f1b0a101c6be83fb0e4a1e3e28390128e4b423c63545e18c4e1c9228acc6b0006058c2068d7b081e36142038d7d07f61784268803307c2172428a8d310e93141c84845e19aee420463544d7910220820b1cc6b1986358401f8003198635843058b2909ae1f8427381631b0a03ec6b48c6b101234343a48d310a1a144c6738d7b0bc22144429885b106e20a43c783b51fba408c0aa84ad0316168429b4ce78006177400f8f59109a214c43d883710061e3c1e384ad2015330e84c84d6965717747f44b298fc2139c0b18d8518d6000c3178d7d085a182402083e9102a) (ReplayFast.packedGroup 6 0x37e418182fd026a087469582870dba0ec222ac4550392365a22ac2050daa08141228cb30c4a177c00e878b1dfe064c14e81cf1bf243f47288f5b1a56081465986b10ba6172c83190d286d7174c2e58720840b08148938cfe840b0dac7268e4f08aa3ce46cb820519c2407478c8de0a03b177c30286bf216a430a78cce3f203a3c646ae512786d6393479c8d970bbe11541028ce11c9e18146599125a246448600c911580760182867c1351bf13ce680e8d5d1966393c79c8db7007e11541028ce121c233fc86787890d6a0dac7268f0504623bf279cc36b1c9a393c79c86bf0392378279cd0cf0622214c22a8e4f06d63ce472650cfa03a357465990cf007e00ec0208db719fe38a488a8e3ea23b141c20982b6a22b18ac6598d8d1c9204ec6fc82f70f81433e22a8cb3040a4452856c01900c13c660b58f18a03b1154659820519c2006401e80611c7e32cc867831110a640746cb911d0d7242b288ec4551c9e0dac72686050c6a3c0c2eb85db1c2a394420e84cf218f00d41f050ad8f163aec2de836b1c9a124c863841d2159431e22a8cb3040a338400c8491092610fc20e83c51c2940761b58e4d1c9e11542ef8605196608146708e3f216218d435f8de10d7204c472485bd203942c601e80191f5d150e05d806088ab150c22a8d5c8a870dac7268cb31c7e101c714840f216111561fd836b1c9a32cc71f84071c52103c724840d1c2a30dc61a81291a5613442de8f490a86112422a85018a0213ec2b7420586d63934659820507f6101c207840d1c7e38a47248e15005e116488b83dd0b9213446c690c6840b0dac72682051b2e177c727860522424474891c31110a618da890ccb3007200f401d8d5d20a233fa88ed11d2233018465950e59aba105c867c1311c9142c67968e48a0b300ac0aa90230e3e12b414e90b1078d0eae6598129026204bc6958e491bf205542de83b50315081688e8cb3075633fc01d8061075633fc1028e291c9e0dac7268605062244844298de10d7e3c0c31a8e150bae44621d5c3ab1a56081471480531f1621e6659812921c90eae1028e29075621e467f4e8b839637e243cc02d08b7014c0348015019230dc61a8e3f1f1601a482c817308b63a2a1d5c02d223a21e41d58de090f332cc01d8e4f06d6393430286bf046e01843c683110fbe214c1378f030c6a07ec70a85db1f8a0b0c72843ab986e30d410c81550dba21e415f82af219e0d446ae83ab02da0602890ccb300760dac7268e4f0f121ad40e48db7223f08f4782511d840a38a4659801d003e365c70a911b8bfe446671f9117882235ea775c155018a12e615c80f0840b32cc0208e4f06d639343028c33040a005c017802d005638546cb8d2b0bba445c31a8eeb096a04a425c511786d6393465980410bba38fc35c91171e0e04dc1e28e49087e16f4248511786d6393472786bf1bc21ae42ee87cb0f7e430479b8df903f60edc14381cf04623c146db42059c9e081423b8cfea21f1774885420580d232cc102801f0036385469590a720b108160348cb3040a385471f8459221e41647249113826e34aa887c41d0b7a1164246420580d2393c1b58e4d0c0a17741028e4922263aec4268635221e1afc71f8d2b1bc216f4121511380d208141b58e4d0bba0f1421f90591a56443e1b58e4d0bba32cc0208e4f0c0a30cc0948d5d097205ac31a86bf1bc23c6471f420586d639342ee8e4f0c0a43c43ff83c5040a34aa878cebb109a3d62852c04f20ad1ba62de848c899317c420f8d7a86d7429465990f11c521ba41fd90c9080a10047248e151c7e1ddc6958cb3025235740b585bd0a96060c0c484c906d60582374ce4f21e238a43078cb300821ba46f0910f1c2a17c48898db7046a06c471f87cb083e0c446bd911580c200646705113a21e38548788e291966010437481cd1c7e17c420f8d7b19c237846598d97003a01843c58eff0402430c0c785e903a639446fc82a11a5644460198f8e9af700bc6bd510f9c9e43c4714860f196601043748de11866007c03084730f161e2475d8eff0d6a3d9c7fe83e91b6e07346cb85eb2186442e1e383c50af21264223881b0fdd43c687890a4a19717c48654ffd8c223ff2877c1551f7d42963748de11c9e32cc67f90ef1bf2429435a910703a636da875c02b012542968778df9221a32cc3748de10076393c3c487930f6e01848528ce100ca442c69590d721d5442e8528ce107f632cc8878e15081638fc72485bd0a96134c72885e72186442a887d10d0be200cc0ec83df1b2e10fc1008080a14b0fec88690c91c52435c695802b03b2365c85290c91c52435c69585eb0326064414e81fb10f14436659801d221707646cb51098eee434a883c611107943f615190fca20b17bc3245101883238fa877ce4f08ee44048778e3ea20732cc030813b025e04d47248d5d1a5616d43bb8e2908023852880ccb32202393a7e0c12f1ab91ba67278cb303b637e47e083fb0dd233fc880c477025e38a46ae90fb80ae3bd2374c6e91c5243c686c8e3e8dd30fec65984051c7e392437490be9f83393c0e88db70c22076c6fc81d71b2e32cc7e08ce1003243c471f86e921c233fc87d8801027604d47248d2b084616f43bb84951c2a10fc87fc5eb078943ee35a81b120d243ea86cc61d21b14386308801921c143f62f48192a1f708c487ccefd1ab9)) (q (ReplayFast.packedGroup 6 0x11f43c187ee810717fc20e8d7a80ff01fc1458cb319fe00ec11d8e15003e01843c486b5043a36dc04190350366378416880a51c9a177405f83b5064d02fe03f828b196633fc01d823b1c2a007c030878b1dfe02fc14e82b92139029610e8db7196633fc01d828b0476385400f80610f121ad404190351bc2076c03f408380fe0a2c6598cff007608ec70a801f00c21e2c77f8ebb017e08746db85c30c160f1c72684ad03b2365c0c9829d01ea076c6f090c302aa338203fc21d1b6e091403f86170c1638a47268057219901fe1458cb319fe00ec11d8e15003e01843c486b5043a36dc0d88231206a378403f878b0f2a02fc1028e3f014a1b5c14381fb0b82062c2488243029e10fc0418ce088e308c479a42e58c163d62122c2451bf101fe6fc82e5051632cc67f803b0476385400f80610f121ad43c58795017e08140a7815502fe3384032807f087e38fc24886d70fb63782172c28b196633fc01d823b1c2a007c030878b1dfe3aec05f82e50062365c2f583c720f2064a172c28b196633fc01d823b1c2a007c030878b1dfe3aec05f82e5025e3574062809d08e212b46cb83c70586179c72842e5851632cc67f803b0476385400f80610f121ad43c58ebb017e08746db80f50e3e12b46ae8837078d0a2e659823b1c2a1034726840b1c9238fc10286cf07f642fa11dc0bf043a36dc6598cff007630cc1458ce105ca39243bb84d11c9a1dcc6cb801d047201841fd90a71e9108e62ef801d0c1600ec3c587891dfe1ad479b8193108e3c140d9828906b608e411d87e90fa608423b9c0bf05ca3924268828b19c2429c89342e5851633841728f231c990b96659840f05ca0a2c67080bf006632cc67f803b00c204c409d801d1aba37e47758d9689d3394416184d903520f8c04880f485cb08746db8cb319fe00ec3c483110d6a214c7c78e4d0c16103c42384e90366378417287731bf13e3e1458ce11e47132471f44e98622214c10e8db71966182c2078636851702fc019821d1b6e33fc659828b1c9a182c2748f8f1ca2176c7918e49081e4492791c28b1c9a02fc01984e91f1e39442ed821d1b6e182c6598cff00ca00ec10284d107c20f742e485cb0bfe10fc6cb8f230f8a06c441e82311bc238fc7f4c6d70d613c8e65980190f2a3bfc03f8193029e41aa274c21d1b6e32cc1458e4d0c1633fc1fd91210f121ad401d81b30622214c3b984e91bf11dce10e8db70c1602fc01982db1aba18dc06285df0bb6365c72882c31e4513a610e8db7196633fc1458e4d0c1644843c486b5107a3784188885305ca18da145c28b0663107c71f428b817e1ddc7248cb31fd238a4202821d1b6e185c2f88cff00ca006401980d3007630cc1ef843f22421e2c3c487950ef21ad47b3808100fe06c4742906507d20d8411c823b051613a43b983309fd302fc20a87771c9232cc77a80570262357205fccb31a5602fc8674fc18036102c7f44ef98542063a3edc21d1b6e33fc1028f110fb502fe05f8d2a9d67392409b8cb2817f32cc05f90da9c9f3be40c940bf996604a405f42e58bbe07546cb40c18bfe431a05fccff1c9e3934659801b007608746db8fc100c21e2435a8f05062a182c29281b3047602fc71482050c46357402b8f20817f006c01d80610f123d9c3c583e9014a1de405e80c1017e0b9475984f69f8332cc10284071c7e38a43118d8d21a1393e659801b043a36dc67f803b040a186486b8e290c2e076c6f090350f960c4403084011c7e38541d9c6cf024908761d98e4d215232cc7e08cb3043a37847278d97003a0ecc7268cff0076440c3c58eff21fa394409d81351c9234ac3bb84d31c2a408c2f590c319c13a2e70a84718bd611c2727c3b3039a39323a9c3510b631be414d43b3996608746f08e4f19fe0814312803b186e30d47458e2900b240b484c8e15003e01843c58ebb1dfe38fc1fc83f5082e39245958ff51a56394488980c50192031c28e85b1016e094412583510ea60ecc3b651138bba32cc00f83c7095a3b746cb912908e200ac67050999d1638a46598cff043a378401d9098a18b00bc1ee5099840a189402c902d19664314030831110a618e484c90d3882238fa862ccb3003a00646cb911b19c13f662098fd89d1732cc7458e4921a63854862801d0032365c67090a72261431665984070c1233fc01d80610f123d9c1f484e71c7e107486250d39d1639243048cb3080e33fc01d801f0bba01843c587891d763d9c71f83c707d212b42738f398b761512745ccb3080e182467f803b1d161e247b390651aba01541f484e71e7237e417b8f1b22253ce609d8cb29c9f32cc67f803b0d72393c8698f391c52101c1d88d97039637e48958cb300760ec46cb80350bfe44cc89783e0a26732cc26890e6a2633c24897c41d1c7d44b628983f89e7308143128059205a434c35c8f39082644ae72486dd1d1732cc030801d02763a2c6cb51298bbe430a893c5ff006a0f8a869c6b919663854206879f803e1e7a831c06d1e8d3ce602c82050c4a0fd278cc41707e9393e10287db8d9a39323cfc0610dbb0c44429863888ab1e7c3fb83a087631824203801d0757177c2a141f98cae07e210ec21d03a23932122cd5d025e32ca10ec2050c4a33fc6598455043a0fec20387db1c51087610282450c4a32cc61b8c352242338471f86d70756357402a81cf038e) (q (ReplayFast.packedGroup 6 0x41ae3d885a6a0a3380c64f84011c311c2636587089cb7396c31a50078ca210f2801c4990a5612fa7a8d0630add0cfe1aa82652005097e2fe81a884b7097c19f825a8eff15cc3bf8f50a00707a41084fdd836e0c3a7e9cd7704b1394613586671ca11eb63d6875a9f33129c0684e4d9b0e0adc18548839c9a220a7c7c69d1f0b0e3c3ae4c3381a630ca791c5d120053c062bf874c9dd70bdc02a8ed49dbf1bf42744eb3813e3b7a745c5fd0bf21d5a738c57f1ea139461c186c58d361b12726c823097d392633d86710ba913de1c1875a86bf0d7c382874a86630cc427b4e3f871e32ca714c1970589385630f86489bf3065c0ee4de1851e0b226dbc55f08d9365e2fb83e09ad306f41844d5d9cfe1d3269bc56508d934ae7cc875a888b10cc2224cff8fca1eca670c5fb07bd32ce34d875c98e30d942c1865d0e9931863a8822698b7065c1634c37893e146a619c703059121e6219847c90c7014400a46c58d8a1d7241bce630285209e31383f0901b1a9c3ae47f181b605423f7c75d103e11f2261c345044d12c619f8226895f0e4c12e445b898615ba223c72f0eb50cc6413889485af10f42b7429f910a206c22342478066394a122c4d30d2908fe07e8727061908ee0db82568417015c1f94205840a082c026804b18b5082e1028c7100923182102c03d007e010469b41ff8bd6430a0bac02921fa3ac47fa407f840a01fc1058247048638a40ff86171b6e07440e98de102ea09120ffc205048e082c65981ff1aba04c43f841ff90c6116c3f7820500fe091c1218e290476082c04f86971866013c43c878b0f123bfc35a8191032605d41ad8de103a2076c4068db71bf2338474281b1053e07fc16b823e82eb081403f8247048638a443c87890d6a12c43c58eff1d7612bc69580c5009e218c41b845b0fde08ec1058cb3186e30d43ed8ce100d200ac05c81751d1600ac2f88f1d066121e641b87ef04764462431c863048e081410586190bae1922431c20510c6082a257c205041612bc431c6cf1c7d12be102807f048e090c714820b21e637e40e98db70c2e20dc11d8619196630cc09b81291c9219240b485d70b96385435884af096120de102807f048e090c714820b196610143f8ce491c7e1b3c85f445b8416365c0ec8df91966439c102807f048e090c714820b039a36dc30b81d91bf21fbc11d8cb30fe23854200911908b61e223f8c20b03b237e48848cb28fdf081403f8247048638a41058cb3002e007400f801b003244346cb8e151a5633846fc81cd0eee01a48648db71c9221dc6ae87e9809e39c2198c21307c1091e1058331048d12c611d807f040a08c41298db7070b185c0d842478416081403f83851bc2091c0ed8df900fe32cc09790f8870b01fc1c2804f09610e161c284b19aba082c65981311c92108c71f4385996608ec1fd8e15003e0e146cb85eb0fb612c467047db8f72430a1c2ce15070a38a4659801f04160fec11d807f039a076488c8db71bf21e2430b845b8d6a3d9c83481b103660fa46ae843584620b4427387a0870b4404105423b841632cc01e803f008235746db90d51c51082e659820b1b2e08ec01f80411b6e0e14714423b886a38a422d8d2b040a188c03f805319660fe411d845b1d6634aa22dc4351c520814311807f00a640b4659845b19c200643ed831122311f6e72687db1c2a177421a8e29040a188c03f8053205a082c6cb88530c6e182c6db838583960e146fc47db886a38a4102807f21a6090a22dc20b1b2e00c422d807e89d3031c14d443599661f6c00b801f0036006470a8d2b19c213a472686091966101c3ed8017003e385400d8d2b003233843f483e910961ad421a44e999663934203860909d11fa66598e4d080e182440a885309d3082c6cb85ff1c9a3f8c27447db99663934203860922321e2435a8f67086a0fa23ecc0511a691e860b5804f1e02049a3b8c04f210d10d6273820b1b2e01fc65987710f42357421a81cb1bf204d47c28d2a886b01fc6db8e8505a2048478d84348f4332cc09781071bf23a140e58db68ee301fc028804f1b6e3574143c1071d09082e03f818d041601440f181e1040a01fc123804f1aba32cc09481311a5639241da90070daa16fc143818b0ee20dd40ac8756886b21e4695420b9966393421a8e29080e1824020807f0f4233843e987d91b6e082c3db86b51ece3a141f484e7020e07ac6ae47d99966010420387d31bc201fc1028d3504a6073c6fc812f1aba35a443147d3803a1ee489447a1831a01fc3d08204886b063403f820500a610d467087a180d220340f0825301651dce69a8253023202e2258d05100fd10d672682050c4601fc029902d196600740c6843504c644a40f381e10f7e34d418882f700c200f46ae4435840a01fc1218cb31bc2091c05a8e3f02d643921c2c07f00a6081431183f9196604ec0978e490a0e3572105ce4d1966007479b81ff041607ec2ef8193040a01fc6f08247031a027c34b8c330356182c0f183850d6a212c31a86b9076a0a1a1c2c60b007e3c140d98289070a08fe11f87d90f410a2e30b801d007e01843c587891d763bfc35a8f67078a0f1c0c881931d0a06c41f48433093212c41ad8289070a07a43f8424380a6330a11dc50721a108760b58126829f12ec7ee40bf89ce0b447e940a59d7600fc00f85dd0ef20f1c1e284350af2) (ReplayFast.packedGroup 6 0x40d23eeca470bca0ece8868191148d02ee0509113002e0ce41a5822b0766248c3ee80bb01aa150e7548a9e81ab010436085d9080e18242a140bb8082082400b8065017625c45df803500662cc45698d8f00fb1edc3dd80070f2e035403e497188023b0205dc6c10bb2101c30480bb22411f7600b897104122f6c36091310f8a1f741378231228a00cc563913915263c445a68129026a18940e38af722a30bdc5cc51458ada156c8a951318bb215b40a585630ab615a40a68ebb1dfe363c7b48f17176625ce221840d078925c62b6855b0c460fd41fd841108de25c47548209228a2a3a4b8cec1177e1b0436ec6dd2241248e1d9820922260ce41a5822b0ada156c236915d22622fd401a86c1000644a43db87bb0fbe09bc1189139152e00ec8b043b384120284889801706720d2c115856d028e156c1a383b3031a179486187b722a225cc236915700821f6c2008bb7180200cc1668acb054e248c4b8807901aa001a8abc56d0ab611b42f290c30f6e082400b8339069608ac8af83fb22ae458600b8147118a226489880790066001c06a8acaa2af00ec8ab515f8bca430c3df83110f761e5c10487db224200140409131152e2f4c20a824292e70ecc2f290c30f7e0c440509113002e05340a48ef712e61f6c8908041007e4536549914d169925ce36791510c320fec4b98401080a457c0928bbaa2bf1b3c2ad86190ada05a4237909492e70ce4104834b045625cc2b6855b02d2454e2379145176525ce5f3818d0672156c1a3856917ae102c5d98033059a2b1c26f82a7096e25ca8a8c5e521861eec3cb86190412005c8a88081000a1f6c1fd915322bb082419c834b045615b42ad846d1189456e5e9840517e145462f2801722a200cc8ad83fb083e10543ed804117a5456e21f8f3d099e45548accacb026e2fc28abca9704862f4a8aac61922a71b3c88251518886179430c91310d9e44141fd84190fb601045d943b3814208248898339069608ac2b6814b0ab605341d98f1700620764237898908862e5409a8ac28767082419c834b04560ecc30c856d0ab6000c3678989024a11ba1d9c61908862c7c1d98002a29f05340a4914d84a602e2245c5c109153b062218ec090b3216478383c4a2971bbc42151499dfe1f728a3ca17006a281a8a2c443118902861a58341014244fe754825ca2132bcc5ca8f7385ee3f3a559cac7026a2e623c6c14b029204d40948b1b15c602be17b811c8143444c19c834b0456442488680a10d7a44fc50380af1ee62c52057d109227e281c19c834b0456444c05086bd221a005c0a68149228a071c8a381d316362acc3c687df227a02ba559c0170ada158c2ad856915660184020803d02763da457185b516592ace09a813b025e2acc5968ae3006616d458f84011645451e00b86bd140e45140f38b3105ee2b8c01e914700c210340948b1f00662aca8a3c6050bb21af42b685630ab615a43c683110fbe214c89e863515020fec2038fcb1ed14516301862b0c3e2c8c59880410bb2101c2a1513fa27e0ce41a5822b22264424050910d0d7a363c3dd87df227a09cc0a68149228a02e454b5145873a450e0a381490b82061a89fc339069608ac8899109014244342ad85630ada15a442d8017148e27dc2f281910f6e1ad489f8a4b228300fc7fe513f8c9a1af452385e5002e064477f884d0f6e0ce41a3913f14ce187c0e98a532282210c37785d50bde190c53982c7054625d28a0c60d0c1e29dc52d84d5223144fe3028635081a101c2078a5714b6298c019911d147e04a4521513d846e09ba057c0af150102868868b370bca29bc6c787bb0f7e1e5c78380a1006628c456d8bfd0296051c0a48135026e04a45d58c11161616f408e896d864606124a5c0b91e19028653780170ada156c0a4846f178e110c4b6894b078a28c42b685630ab615a4200840d01022f8c5fe8c1f014243647865109a2260ce41a5822b0ada052c0a3855b029a3c5c018846f22122f1c5378adb08860824492819d01b625c2884c55b0ada05340a58f1708de444c19c834b04561af4018814d02963c5c00b819d2212082489e8a17158644fc5a48f73846a184401f826f1ee606c289fc14d02963c5c0e58135172944f610481470886178c336896d124a25c442c82351e0e0f141e480e1156e27fc0e6840d15a54426018814d02963c5c52b89f7147e178c89e9109149544f60a68149046a184401f81b10f8a3aec7e08a63017228f423b8a5b0252297c7968a42a21b44f48868a6aa27b08041048b32a27744ec11b823316c144ee2b685630ab615a454182351e1944e60a68149017144de05c8a86a26b3de4030513387020e82898ca5f08862eda897c6b122573aa412b5125882a0782818c1b120622a8a891d12300c1446e85a8f36a23304ec53151138296053400a510d8406291a884c03113ee28fc09a81cb14a505960828164a20701ec0a951018cde19e42ea50f98fca1fe2879c7470caa15ba873c5770fe1439624283cf085d436e08881170029435e242867d0b26127c29d83cb0c7a136c72a8f52a1ab147c291849f0a95434e24f853b09b943460df81e084bf0b0c12f50cf83e60972866c70f0e2a1752864c5d10b921c82863c42f084e18741fc50a9871a1a9c73a50a79d7216a284ec161222211aa31ec63d07d6109284cc08d02c141e62b2855f0a39))))) (q (q (q (ReplayFast.packedGroup 6 0x2aaa07cc0bb01f201f23ecc7d90c4a18845b447d9987a18a45b047738ee6188c3138c3c8f3301041f440f981f21e2c1888ebb10a618e43cc8f5881f303e476085dd0ffe3aec4268639207e3d648188fc70d72180c3058aef0ee6296c5f18beb169a448417c87d915251dce29285630ad205341fc8b0f16d2147461e8a770ee644845554b0f9e7e3b6c0988b0a95df3b6c5d547ff803e17741de814d0ffe0f1c7fa84ad161e294c89081311516415c5774b0f80c22c3c01f814716ca417c55b4b0f8262052c0a681cb161e00dc00a4b0f828e052477580f5057a2c3a819c14b028e00c407940f99d8227dc50980f90c06181c3058a3914160be40e381cb0462281c1009129109e1efc783879881f3008c2ee814b028e18dc28a884d13fe3aec77f83c71fea07fc2568a35140e0af401880f89d8317740a581471d8218dc28a884d1d763bfc09d89f713fe008c0ff83c71fea281c2568a3500620b0c07c4ec18c061814819884d1d8218e4698c64f1a6140ce0a5814d1d763bfc3ff813b13ee27fc0ff8a0700620052760c13b14611e6630386050c06177435c87991db628c23ccc01f20920f141e3843f095a13062608edb187113062fa8799098230f24bfc64f1ef502ee760897f1d8202ec5c0814b029242d408e82d105ee2d0c88990d1206603ec01f8a0ea04b052c0a3855b0ad203cc81280f0a2632dc45bc89898bee262285ad0b51d8143462078a0ea16b2bac0988a0ea10f052c0a48507023d40ce2ee85df16e200d458b50318c0e18da760cb790fba2df25c6c5f7083a262622b83de930f16fc1dc8184817705340a580bb002925fe5b6813b141d05a62f6816892e3173c349496d8082102c3c587891d763d9c824901f171a1bd45c840bb96f202ec5b8896d16fa283c205801700fa293c1a583390db625c40188225162e17ac4bf878b1d7641241e28b8d087e26163a8869092ff2df40a585630ad205248908a87027604c486c8b6d15d6421c76a82fb0a3125c64b68b7d141e04dc55d496d8fba2de242dc5ed0db6108c32440bb80fa17b44b68421017605a636c864881770d2c1a0814d0292186430f861d171209645ba8477226d01f6889807d170a293c05d8b7112da00d40198abb002e05a45bc8b81162e363c3df8311141e216c4b88b750082101c03049719b1a25c24bec6bb0c65216e507814b029204a4868811d15d505a601a8b17170a293c6c787b70d6a00cc55d8a0f02922de44be816916ea187c5a18e8502520b447e78aea82d317c458b8b851b1e1edc2f28abb12fa2dd40b48b850ada158c2ad856910b62e242ea864d0c1e452a4bec5b512e304a4575496d941e00cc4b88aba817701f45278b852226178c221896d041a2c5c0188a0f157602ec4b8c13716f902ee507801701760f1440086b500622aec507814b029204a409a8aeb16da3f3c08f81cb05a2141c5a18e8516e902ee1fd840d080202ec5c0496d8ab615b41de846f00fa293c5c2844306720d2c115898881773bd45ba407d80fa02ec51649258fba30323c9cc0d09371f745fc40bb9d5201f419c834b0456444c05d8bc3002e29ac24d8b3300621e4c60d840d0bba2b5c551803b224204dc3c587890622303475d86b51ece214c1e38f1117f212b45ae903f185624942dd893717be0fa42738544926f105c66149258c0e182461a8bdf0a0a105c15b479397861e4c1fd84011dea2f7a3c9cbc309362ccc56b87930f161e2475d86b512da24dc5ef8925029a052430b883d206124de49b84d500fe07340ec8b5d0e562e9a49bcad71786051c2ad8569181a137481984b517f210644bf807b126d25b601f8925839a2d72491c135174d1e4e09b812900c2303458380410b6a2f7a24dc1ff0f7e0c443c98c1b09362f7c020840100c11e4e0ff87bf062210348908061203a2a8c01f8c2b2272094c5ae449b83fe1efc188908d22422a8c86c8bf8817700cc5168ad7026e30340948b07028e052409a8bf91f9e2e9c2de896c814304dc606407d80fa444c05080bb13ee289450f849b1986286c3c98443228e285c2f280331b1e3bfc426892314521b0430484030c69248e21f855b0ad23cf48aa84de8f2702ec050911306720d2c11589f700fa126c6618a1b144a082400b8793228e363c3dd8797100a3aa44fd480580ca02023c9c56d0ab60ef41fe846f12f9126e88980bb13ee287c2b6855b0f260ef4221846f09351e4e1fd9147142e179420f84111452286c3608609216a363a24dc3fb222602ec19c834b045627dc1048ea913f63b040a38925142e00cc4ff83d301ba261203ec0bb143e02ec19c834b0456444c050852513ee082400b856d027e051c2ad807d077a178c221846f124a16f4754898713f615dc2d280651d8220e404083fb0f261e5c661880514360f244918007093611d43f6407da226028405d89f70412005c8a38a170066363c20e8cc31436248c75489fb00ca01f2491c14d008e012c4fd9057140501f603e89fe8fbb051c0a483b38b7a060a05dc0a12226005c05d87dd14b6188c4918a670d8217644b883b31dfe0fd442683fb0c7125c60188a3f14be188c1fa8417026e298a491c0bb0fba296c77b8a5e8fbb02ec0509113002e3aa451e80d514ce18643ee8401080a295c52f8a6302d31b3c0b447dd802e0354533804100c21e2c3c48eff0d6a1f740e68a4b0c2e) (ReplayFast.packedGroup 6 0x5457d8033048f04a45654185800a0fec05d807d030a122c207840d080e24a45318a5714b6115c123905e92531ffc3178b3a8fff15b42b1855b0ad23da45f185df22521afc3028eff109a18ca245c33906960614112800507f602ec03e834713ee28c450386bf040244a43dd87df227a27ec2a08a1b08060ffc5128a170bee2e3422b803307b627fc2678a35059a0a9c36f8974830b00141fd80bb00fa0d2c0a58341029a3c5c2458a31142e1afc1ff8a1b0a8227ec12e8237029a052c00a803113fe051c36f8184891705340a58f1707f602ec03e840d080e2f1c5d986bf002a150436f848a8a830d2c1a0814d029202e47708fca891700c45618bc70696051c1a0825d151e08dc0c2c92d033a036c4ca40058176052c0a6800515de15043ff8f1715c600642458185126e182402080610f161e241888ebb1ece214c3cc8d3509ce3aa442a8bc70bba0f1c2568f3890ab40fc23b8a8e830b122c57780bb000a15043ff8ae3029a052c78b8185125234d442a87911d522c6a494c0bb0696051c1a0814d0292105c1fa862b04b202e489d85bd1342268c4a889290d360e3c2bb8f449a6b304481f8bba972b00ec01e8a9b1b1a29fa58dc0192242018454d803d210e29fa49bc019029a052c78b814917c62ecc81f85dd109a214c75d8311078e0184256803f007a40cc5a68af7158e047409a9150891700142a087ff09162bbc05d8ae3003201f40c28b1b126e3b6c3128b4d007e3aa40308a930f121ad44234b69803244840308a93007e094c5a64b1b800a06143ff848b029a052c78b862f17ae2da46614aff977624dc5d9448b95de00142a087ff15c600640a6814b1e2e0614304804100c21e247b3879909ce122c0a5814919ce2f3c7ef811f15e5122e57780050a821ffc57180190c12010403087891ece1e64273878b1d760f940a6814b1e2e061431785dd078e0f14256843f1e7210ac2454ae3829a052c78b807d0cba298c52b801f15fe29bc49b8ae314b618240208e8695ff02ec35f90b495c7007c49b8ae314b51ffe2a080bb15de001403e865d06960ce41128aff0d7e1ffc5318a4714de007449b8a5b0c12010403087891ece1e645718a57155717dc5554ae3808204fc030878b1d523aec51e8475221d1ffe05d854115de001400c87ff1a6a182402087d300c22cb43c483111ece214c3cc84e7202610748058b1e8fff02ec3ff8ae295ff150405d8aef000a18bc03e8aff00322c6c69a8b9515c72b8c5964b95882e2cee76c81e09637182402083b100c22cb418888530c6a3c0c2eb85db163e2cec20e8457099e0f6a57fca631d821ffe49b8b948a83297c57780050c5e052c0a680190ffe3c5c57f842917e22f4c5db8609008217742df80610f161e2475d8f67078e1e6425684e70a812bfe3ff8aef000a43445f847ff81762bbc00287ff1a6a000c894901d15c61efc188902517f91ffe02087d30005061605d8aef000a01f435c8aff0ffe061458d8d350762000a69ac62f0ada158c2ad85691ed21f4c80e803f007600f45f18b4d15262bdc69a82f703cd30f65d983b1163d2c6e0a5814d1e2e2edc00c8bd30c12010461e4185800a2bfc0c28bf095c71f4c80e803f007630445aa914f1535061603e80bb000a2bbc3ff86b9028e052478591450b7e421c0c28ae3077204bc58d514595fe434457751379586421c0948af2a1a34344094908715f543460a5814d002a00c4565502580324484030803f007a421c573914f14fd3c2e10091290fa61eec01d803d0fbe09bc1189087227229fa3ffc6b914c63c2c85a8a470bbe0074812831110a6434431a8a570c0a181c2098a6f0ffe14141fb50d1a07e1b24537502580c200f481250b59e16052c0a680150062417e51f8129204b421c5214f0b8296053452d8ec10c12010478b8a57003e30f67d78f0295ff1ae45778005017601f43658aff0fba30f2760ca4714b60ec602083b0987b052c0a68a6318222f5c00c8605203a010459680611e2e0c445dd88531e052bfe03e86cb0d7202ec57780050296053461e8a631822181480e8b2d1e2e00545dd80311e062b3c4298311224204a454d905715fd30f603e86cb172b3aa420b80bb06960ce41a0834704ba235489d862b038e0adc6c68505061a072c191822511e609944614aef800a1dce51280f98fba287a057c04d0e49001605d814b029a03e400289f7142e3c5c5039129203a3bfc518884d029a052c78b8a070bbe3f1c50d80af143d001605d807d000a295c3b986391e761ae45e3864f15de1e247b38b9517662f2e31186ac972b18241cf88490f322f3c5e584e70fc12da603e842b167f188c76d4b0f8a4a04ec09b8b95158600c48124aefa2423aa45474773803221344298eff062244a40308b1f027600fc5ca81cb1691001605d807d0696052c19c8147029a3c5c1128005148e177c00e8773109a3bfc0c9829d026204dc5218a3f00661c7a3b9c14d02963c5c52385df1e763f1c5378a5b14be02be2088cc2800b17dc0578773000902be0a6814b1e2e17dc057831110a63cec59b80031557115c38440af8032052c0a48061027604c401f8b1b15c602bc58a47738bbe44a47859030800b006410091290fa640743dd87bf1dfe0014020803f0f2e0c4442680810c7210fc35c868f0ee6193c5f147ff94ee2cfc3e9901d007e00ec61e8b69229e)) (q (ReplayFast.packedGroup 6 0x1152002c34b068205340a48037017a2f4c5238bfd000a096405c8477152d001601b8a1f017a2f4c56780bb14be00145fa814b029a2b8c00181d3173a150400a80410a8600cc2008bb68a87080403087db0f1617ac77f8bb71df2150a571c037000a07345fa4a4780fa193c002803717ea1b1c30c86b106960d04895807d000a00dc5fa834b0672291c0e68224948f1b1c2f6907d148e3d92567c14b029a149c78b8080957f1d4451a4ab78bda2aa63638f60929715b41a585630682156c2b4814d029209644a54a478c32052c0a68015079e19224c9cea91e1926160e68b4c8c972cdc0ec8baa87873aec3bc80d9078502f6002803717ea02f40e9864a92a32fc42058bb6928f4464529464b8c963bd420d8037173a04ec5f848f7959e04ec55f40bd817a192e01b8a1e830b01847bc8ffc817b02f401b8a5e817b02f484681848a8700cc5654541959604d45ce4185817600dc05e807d0bda15b41a5814b0672156c0a6818508d2150432786c70c961a3a2a0c0190a8200fc03087890d6a3ff45fe45418a8205340a5801500622adc094813715ce16d45aa454196a2006401f80610f161e2477f86b51ffa2cdc0ff8bc6830b3c4c05ec037000a2fd201bc0050176061401b8a67183e28a447b80bd0a822d6401f8ffd0f8a3bfc889803300622efc0ff8b308a83052c0a6862b002a00cc0188bbf166207fc3df83110a8640b489040bd91ee001401b8a29029605344a380bd1e2e2cea05ec0bb000a00dc51488f7030a251c2a08a67153e307c5698bbf017a3b645ac40bd80ca00ec00c90e11ffa102c3e28c090ef23cb405e8b02928f2b4c20b8137181123de0028037030a0d2c1a08bdb227e23da49bc14b028e00c425c49219ee62c0a47bc005006e061460f814d029211dc05c8a9e8f773c5c0f0477596c22d34384c477150500de1a5814d02960ce401b864b9da2089222ac2592271020600c801f14ad00de0c2834b068244fc0c2807d08aa020401b864b0db617b405d91391c2a44ec46a8ef5217e1e52325c07d08aa15b4762848a84cf1c2432588c104ce23da325c26504d22322245c1470292060a01bc07d08aa1b6c2f6818501760d2c0a581470682156c2b4814d0d1e173c00a848b0c96216c26d81d303b2096401b913922761dd419280f48eeb02ec384c8db117609ac469464b80fa1b6c245814d029617b43478015002e173c22a8081030a0d2c1a08709039a00c412c864907f6108c20c91390c961e2c75d87bb0eea2c3c5dd47bb97ce30e423b8aa88c970184325804117311dd60a79049159d1c2603e855b0672122c0a6814b002a11540a383470ad200dc163877508461c223bac07d0db617b434785cf0c911c2626d80f48c970184020813b17ad122e03e86db1309115636d85ed08ae1a3c2e7812481030614518834b0682020412c913913f60a3623b8ef71435020605d818500fa1b6c4fb828d0d22285c1a58341227e10fc0119139039a27ec5038065040217ac8618f5f01010a3650b8a3106960d0414681cd04b207640e68a0b046a1d445098a170ab615a451a9113006206744ff84e309760a944c9428d94621b6c2f68a070e12122c21f868f0c960a34503820103a6284c5038339068e1d4451a82c7054625da146ca070bd60804518834b027e051c1a081491416096411a861103fe251c49087b70f76077403c86b510861f7c18a826d0eea06bc146838106ae1152384ca070c06187c30e8a0b143608d402681ff0ffa06c2245c1ff0bd6008c3df8f0712a20f120c2c0bb00fa193c3658ae3155606142f68709087e24dc0e6848b13ee281c50b820103fe00843dd8797100a453c4fd448b80fa193c36585ed126e073430c8527091625461fd86488f2b1e54202840117751e565d9840b17ad149e00e8019148d122e0a6814900fa17b4384864f0d9624dc05881cd087e2aac05d848b0082149c58f8a5704020184547878b0f2a2012293c48b008201f432786cb0bda1c2449b81cd087e2aac2b6895108463b14030878b0f123aec7b383c50786170c2f584ad0f32149c596495180fa1b2c2f68f60891701f42f68709087e193c3658ef70c322aac5d98a5b0916202c1e285eb12a22c8a245c79116d2448489c8a92830b01f45718aab000a02ec5338a29177e00640c28b3103fe17ac3df831109161f6c890803f153e453c5ac448b87f610046618bda830b28a436585f9030a122c30186230c4a36945ac80610f123aa4577448b8c9e1b2c2458b1b0076453c54f4b1b8bf21c2421f864f0d961a345558bbf00c21e2c75d83c50bce1d44611425f8062097a577c6b5107a2a7a571c34b067208940a6814b1da126860208f71073d265636582d892eb18643564951839a122a49bc61909170d2c1a0912e830b05340a58f1707f6330c0c28f61145106161fd818508023d845ed418587f63d845df400580fa0d2c0a58339029a00140c2848b125a3c5c1128aaa925b0fec661892d081e10342038afe925b286c1ff8a168917287c19c834b029a052c00289291e2e08940c283fb01760524207840717e2297c7f0800317a60804894824307ee1edc54b8507115a019401d90a115f50616002814b029a06142458f171253287c2068bb68917061400280bb143e052c0a6840f081a101c5db8bf114be2ff40018bd30d7e080489487bb0fbe09bc11a8b51223a) (q (ReplayFast.packedGroup 6 0x35e51680a31786008401c8bf902922da45358019224201943c48e7d000d028e0108543145a007c06b8b8500b22f7c051803900120d2c19c8147029a01843c58ebb1dfe1b3c2e18609078a306c21f81cd1666089c0c8809b22191b3e010854300b22f7c0288aa3014628b400f803900c21e247b3847718560c444298055160e2fe48328c0d0b7a124c5fc86b90d9e3c0c60d454381ae028c0108a2d003e150c1d9cbf9170a2d745168bdf076624922a1c0d7170a2d74051802106960d040298aa304ae08cc46a43b38072185c0988b07009e2a8c0c3d1351079035e51680b9181a035c06cc13b174d035e3748bf881732fe40a481470b7a4202051c021145a1034200801f18362f7c02b8b0701462ccc2f580b903b6150a05cc02100122c6c5ae8b3300ae2c1c0298aa300720d2c19c8b85044e08cc05c8a6b00ca430c00387b6817300840048147029a024a051c02100ae1dca010cbf90146306c0108bc30172102449240b9830e29ac0518c1b00422f0c8898ea9154601942ee80230ab615b4237834b0672051c51680b9114208b401881a315ae238407080d7078e00ec78f4021829a052c00a818714d605340a58f171666028c60d8147006628b456b83b307b23aa45518021081e1e4a010c03b00ca008489088a111fe1e2c06c8778876728b41a58187067205340a58f17045a29ac0518c1b028e02e42078c0d030e01f45fc85bd0dd612520c3c0a318362fe40a3814916d22f0c2ee83b317be330c6159113002e00b40158a2d16662b5c20687fd078a2cac21f8c0d01322cb42de8495050a061a3fecbf916d22f0c4058ebb0efa213459d903f174e2e14374c3b522850f0e3fe81908767028c60d8bf916d22f0c2ee8147029a0f0c5dd86e9087e0ecc04981fb04322ccc5ebc02921fe202c3be819087672fe40a38149005628b456b813707663032374cbf9028e053404a802b145a2b5c09b86e918192da60178b689777101c5164b6988b23e421e1c0a318362fe4596845917860ffc5fc8b2d08b22f0c21f80a3183628b42ee801f07860f12596c34b0672051c0a68095013200b411343c3803e0104405879100c1028e5fc814b028e05340a48ef717be28b40208b2d09922f0c200801f1d522a8c23b8c2b0d9e123c21f8061002a228445a878b0056028c1e18ad6965b2fe45168ef717be01040a48a6b00fa07445ae86171d522a8c59688719cfa21c226acbf909922f0c2f5801f028e05340498099005610fc56b90ff1f82100460684d517bd2cee2f58147029a064486081fb21d62b5a596ca2d00fa10142008c0d17861ddc0ed892392462b5a58dc14b029a016400a4987828e05244c347b98bd600a43dc8190961f1ddc0948ad68ee707643b94aef807e0182571c131160d21c686e9120800f21c435a81ad015204240034acf8bb218d2523cb7917fa3ff45a84a13961604c46084a038b060d943a649f79cd20e824cdcb81080e2dd2488c40d081e2eea1d3c3a7115123660a58147202d216e0a38149030109be894914904dd1dce5838543825e2e9a136c0050ee627ec0288a0b009e280c136854303b2284c16d89f7141e216c516820906720d2c115834706820c2445f4543800a1dcc4fd805110b600e451689f700a6286c5058617140e363c3db86b50a85216e13680050ee627ec0298a1b00a2282c30b804f1406283c01c834b068217b448886b9133628c412c823511b2287c30d864910b60fec5128ffd200a41924cdc26d0c3234c4488c26d000a1dcc4fd805314360144505804f140627dc507856306820d1c2b489110402281c0ec8a1306120b6c4cd86c7148e289428d84ed139d266e5058a0f06960d045188259046a1b644cd491184da00143b989fb009e280c0288a0b00a6286c50780390ac615a44a68a310d8e291c512851b09da2442523c26d156e108c50f494d846a424c7fe426d800a1dcc4fd89f704da08c445d426d93f601445078a2904da079246cca031416286c2b18341068e15a451c83130a4613d4170899884db27ec0288a0b0072014c50d861703621f1c3ef894d145a1f1477f9129140e17e40048147029209b40fd9067035109b64fd8051141600e40298a1b0c2e06c43e387df04da0e748a18a1e9177052405a4773941e00143b98a1b00b2282c1198341013e0d2c12b89f7067223641158a2d041222ea46cc8d9148e1b6c50f4a478ee6286c46c8a470832287a523c8d90bda1dcc50d861d0c91236600287731436283c02c8a0b04660d0404f834b04ae27dc01c8147029228a43058f110f8e1f7c4a68a2d11b21ae435f8a310c460b624a6c2090d8209ba46cc79d04e11dce3b98a1f000a291c5058055140613b429285630ad20f9428d89f7141e0d2c19c814911b208c411b8a31132a08ac5168209014e25324cac625132923665238a0b11b206e400248d9800a015450184ed0a4a158c2b483e50a362362523c09f000a06ac1a0834b04ae283c30b8039206a1f2c35a8477102a212c50f8a31148e0fa480f84e714722b3c51488490fc228d2567c6cf016d291e20183fd1452285c47ec6cf0c320492461c8c3148521de20288769187051c0a481310766298a25cc14b028e006c29384b9147d150e0a481b10a8308c405a44558772060205eceb1078902ee2b685630ab615a452d82011ed102e647e88a100f6230a01bc34b0682) (ReplayFast.packedGroup 6 0x2ec0278051048e1e4c3ff883317b62d64581883500fa309a419c24701761e4c002804f0072002441987cb0622205403080810032006c52d8a43147e2364304906514c520ce12380bb0ee61e4c3ff80210c9e0014027805100fa20cc5a68af71fce2faa419c0050176013c0288b5115f620d460247ff800a01441188bd3000a00e43ff8a6716b2006430b90de8fff001401c8a5f16a2006489a8f048f272fd42038bd28ee71b2401044c194ce290c5258a77080e20d2116c6b51ece41fa05dc247017608b45ed8a9316ea296c01086b122421e2435a8f11169a130400280210c4a06e482e46dd9cfa06e446a46b18d622f4a260ca5b152600845f18bd309821ac61fd840d01b22eca260c6bf0db908b601080bb0bf2091c002803900121e4c20386090d620154116801900c21e2c3c483111d763d9c4298773150e29fc8328a9b09822a5c5528b8d10a9130602a8a7f0d2e13023b9c00500aa008423b84c115f62c2c32786250ee513063048039035600847ef90650fb2130441987ff0ffa3042419c1ab0fb218240108bb717fa30143278feb1fc630023ffc1ab0fb200240108b8d178e1ff63658eda898306ac30485dd1e060f141e386b9087e12b43ec80211fc61302116c609080e008409f8a3d148608b43c587891d763d9c1f4906508ea298c52f8b8d0102443c52b422d948608b40978a528d631824203800500720024010834b0682095c35880810032293c51e8a4b108e11dc3e58a6f14be205432786cb171a0fa403e8a6309d629da358c00500b618242038039029201843c486b51ece0fa427386b10ffa2a0a358c4070c12001401c80610f123d9c1f484e70622214c35a878b1d760d041a5825700b600240a484770d622d0c3fecb271d091ac620380211e221dd45a8864f0d961ac43ec901513422d945aa8751171a1a2c5a4843f0fa717741e24793800a00e400480211702299c54f80190dd201843c486b50f262c0c02a8b590c2e20f23c9ca9f000a091c07e805b004211dc60f86250c9e2fd43b9c6cb09ab06e435840bb848e001401c802106960d0429386cf00c21e2c77f80bb09aa06e412b40bb97b62dd405d8f371645135600281e1038200e401082470d9e1dcc3c984d5076212e43e986bf14dd1e4e010864f0d621ae436583b102c51dce00281e10382015401c85270042091c36780610f123d9c3c58eff17022cc45338a9f160607fc3ed84771fbe2efc2f48c1f184e3fdc61146cf9efe0014004899b0d9e101c374c54317e91b3e5ed8a5b081a2f4c5d98aab0ffd150e2038405080230245c68bbe89ab2a0423b8b3689732dd454384771711091e0028059048e0782145c6111ffa06c411e8a86848f0d0400280530696016412b80570072002401081e5048e0ecc1da828b17122dc45a18a871702293c20690e085170a2c25c8aa5153e2a0c7dc8a8e897308b43c483110d6a214c24d8847220e307a24dcb5916c240fc5a443b5882203621d9c64f0c461b2c358428b80420fec06c83b3081a2bcc49b81291585091e002805903ca015c0048b7905160fec01083b31252103c57d8d9717e2134412343b3960624dc0948ad28517002401c805900ae014c003ca9715f6297c5a8822d003201941198006845b018489084b882133adc3a640d988ae3c2205cc75101470edc3b440a188ba3e4203ec6210d61008651681470292008460681830b7a2fe2010cae3004201f4051852508562f7c0208bc301722ccc2f5802907f604fc14589a100c21ee45ae8c350f1607ec02a8ebb03a21354002407d81462f0c05c8b330bd600a401083fb17f2051c0a48417181a028456b813102762c1c5d3818100ae41641da807c81432fe40508020817300845fc80d9006228b456b80b917be028620b80a0817328b401083fb17f202e460684231836182411687891ece1e6427380d900622b5c516800902960524084422d804203645168041002e047e1fd8060821304a408f8b06817303645168031017103660108bf90212306c2118a2d181a076406c4109945a00845fc814b029a04245ef8417002a303402b8ae28213008431780a307ca126c21540d78462150a051cbf907662fe40108a2d083a303405180b9826e2b5a051c0a3166600d45fc8021145a1074606814b028e04ec07882b9174d028e0518ad700662fe40108a2d0032028c56b841f1836177c2088bdf083a30341fd8147017230bc424884d21623bfc5838833032502e60518ad70296051c26c80f281472fe40108a2d083a0282010c02101462f0c05c81091546014c02780d6821304245ae80b901462f0c010800917f20d2c19c8341068e027c3678b0700ae28b45ef8407080a306c60684c90eee406c56b8c2f0dd22ccc11682cd12460a9c0ed8b8504ae08cc88689688dd31ddc264834b06720d1c0eb81d904560b247e246cf945a028c5e18021001204a40988ad711b230321d9cb6914d5042605c80a31786008402c805501af2f7c5168b07080e101460d8b0f181902e601080b900aa2c1c0288aa3145a028c5e1803917f205245b48a6b0032448403288b50f1606f43bc810911d102e651680a3178600845fc80d71546014c0278b69160e29ac00c8131076602e460640d796ba28b40a480a31786008401c8bf901ae2c1c02b8bdf0c2e2da44388a6a8a871ad40d840d781ae2d72003c0070f11)))) (q (q (ReplayFast.packedGroup 6 0x245a68b61006e1c2224dc3b100120014017807d004206ac01f849b0f2a12e42a1803722761ba43c486b51ffa06c430b8be28dd3005c03045438db61ac225cc009000a00bc1d8849b0f2a008403e85ed0a86109c554449b8762008403e84b90936150c367c6c70d63186476d4543802e13ce01f81ab00c21e2435a8a46893700240028423093512e60048005005e0fec24d8bb708022f4a24dc6db08ba123a1d8c009000a01f401080bb204e00ac8ac43ab8d16023c34642478bd64302085c0df01ba226a05dc61d0bda1b6c04dc4190c9101f6010807d01360fec41280bb080e1034494891117661304004802b226d02ee04d807d00420fec4128bbf17ea02842058c0908022f6c004802b15a604a48438b028137026c03e80bb0012042a05dc09b00fa052c0a680bb166206160168014817701f40c2809b16b200fc05d8bbf003e01843c58eff1d7617ac08583c7032600ac06f8ad2830b026c03e8149048e2c6c0158ad3026a06145d1803d1241061604d807d01762efc1238b1b005a2cc42f5802b15a6016400f80610f163aec77f8185078d091e0108147029a2f6c1238b31044600b4049424781762efc085802b15a617ac020801f0042052403081350f161e245d18ebb1dfe3d9c1e3814f032612b4611829d0bea1c8437a8c271fbe2482085c02101422fd205dc021005e02962318f90813701f40108147029a02941238017003e007400d8b1b0176042c04d85410446058a123c0a500fa00841d583b1048e13cc1d883e5163600bc0158bb7158604dc57f424780fa02941d5849b163600bc015802d16e22f1c35f8246893701f405283ab076200840a5814d09363c5c2a0800317fa2de45a885df0971126e5a48ea9007e126c03045418bee445a24dcb712276126a1d8c021017600247c843ab814a01f401083ab0762002401c805301422de42a18b5087630eac0528021076213ce1d98b51007e13cc2a08ea90a872a5c89a88468a8300841d9c34b06820eca279c02106960d045bc83b3a2560eca1d8c3ab0bba0ef403e83b116f2130401681e08983028401043b19d5244ec1d8803b00c2126e3c483110d6a214c782849a87632a0c1d884b9807e1c921d5c07d014a2c6c016802b0c56177401083ab09722aec565903f0ffa2b6a25cc0a500fa177425c878b1d763bfc1e38059163600b42ee818489732c6c015802d0bba0eac3158059029a0184094803b026e12e48a783b1207e415c57544b980762e5454b43b18ada158c2ad856913250eae0048149109a214c75d8eff06220f1c030803d030a2abc7b9908711ed06160c2878c848f052458f8ac30bbe2f1c3028635109a3bfc7ad8129221104fe0a48f8a82172c7c56185f9044606a415c81e4814b01f4052810b002e007c1d88020821700840a3814d027e02540508093048e07ec111880b0216058a123c43f075508e61118092827f0084004813f047210fc1238ebb07571f4c05d413f805a00bc00480770ada158c2ad856903f6091c75d8eff1e6e3da409f8b1e848f091c3c58060848f05340a48041007e00ec8a64239828e02620c2c0df032504fe09f80410c1201843c48f6709820fa2085c77d1e6d029603e814b028e052405281850472091c5f186050d7e042c81f85dd109a214c75d8311078e01842568039007a2bdc08e82f7173204d48108ac6821700840a5814d176600bc00a810b00720eaa123c077004204fc0a3814d00821824030878b0f120c4475d8eff1ece214c1f484b909e613045e3824708c63cdc0fd809a8983177426083c489e701dc09f802f005a2f1c59b85dd21fe1306219910a8973008435f903f076200bc0168c3c876302ec7c842398042052c0a68017003e0074123810b08ee218c11c410b8ada051c2b1855b0ad205347b4810b1765091e0a3814d178e042c59b4239828e0534547810b1501061605284b900a23aa2052c34b068209640528b75171211dc45d8a868217118c06bc22301350296052803f00fa01dc09f80d70216002400b802d00c22cdc11c894a821700840508bfd01af00fc0108147029a1afc7fe8725129a1f2c2ee81fb0622018400b809b017711742318bb6814b01f40108147029a2d0c5a68b610d7e0ec458a8223005a026c22e8b5080fb008400280090072091c05d8051009e01f405280d702162d0c5258b4d15ce0064304806116a21e241888f6710a6419424d8b8d16a9042e00280bb00a201f40108247014a035c027810b0102006400d8a4f14b6290c2608a6f147e02bc09785db14a6217c539410b8c160014027803900120084030878906221ad44298f05021608d4575813116f21a7c5be8b8d1e062dc2085c005009e2c2c509812f130e2eaa06bc00500722e045338b59183e00640c240a5800a002436780a50dd22f6a052c4070d6101f61238005001200843c9807d0d9e150c3588bda80fb02ec3b980210c9e00140278051048e00e406b80a514b62d3457b801900c21e2435a8f051fce08c403e8bea814b001401c82470176014402780210c9e1dcc3c980d70012230c04f8149003201843c587890d6a3d9c0528ae70a823c12052c60907d200843278697027e3f7c83284f30fb23c147428231021601f460b80a5171a2f3a3ecc69700421f6476d40d797b6299c5ac8b030032185c41a8061184e1e2406b807c8f271dcc010864f000a) (ReplayFast.packedGroup 6 0x1c261b08708888f0e2422342d986ca0b623c9c02921fd0e16026838486bf15ec1af414f88164122013c027029d1e36311912c8f1700cc7ec477d80963f7a143c5f9050d031e15980c681f317ec07c42b780b20ada3bbc0351f891dd67a085a88ee715cc2d447098b02440a374c1bd03c11b7607581608d9f0e3c3ad46c786ca160c3d38e6b02a230cc6c446b18af603741b281508c9706dc7d945c39cce39840b382df0eb5156e6e881311a7d15462a185d50e8a0a4c741454383761aac75345418aee169a293ca6514c615ba26ac10502cd130e29685aa898316a47a288390d2e399c7a5809f028512d62d3849b9e821d6a11dc39704750ece21985790aa10ec67a685a886570d1419a8197044d0ba612c825d00d2218a173c36f09860b1a16cc58302a50a360288f9e8517065c14181e6850f00b411181a884db113c22f856e847317d44bf41ff8c1217747e3801f109a212c75d8f67078e14ac3cc416385d20cac17340c7818e16c209fc03f1e0903e60198d8281af052c0a681848177141439d40a58ea202862dd8766810300241fa407d83aa0b2200bc4570d15001e0038a1f014a02040038a2504da00841a581470682117406b80bb04ae097407c8a2900fa286c58d8541002e00ac0168a17125a27fc5038099096a07ec851407d800e03e45148021014a0d2c1a080bb04ba1b2c0408a2504da100c050802f00f903e601080a506960d0405d825d0d96193c12b80d7000e09b422e8081144a17b40e684c91dee41f43458a07142e286c0fd802907fa428c2598abe8177035c0528007004202ec07c861f20ba27ec1468a3081f302ec00380a513f602045128a0f04da008451480f914621afc302847714362c6c2a0802b142e27fc2048f9481f302ec4ca80208177035c00380a513f602045128a0f0042282c11980450176286c1c287cb102a03e4514840308ee407c5188a390d96410a07cc0070042020451280d7014a27ec50580450176286c36d84771462186416c40bb941609b450785410766285c51880f9017628a207cc5dd08121c9206bc00704da008400480a0814b001c1368021014a00240508007143d0296003813f04d9026e2f58bd68103001c07c407d942e008422e81470142026400b802b005a07ec4ff8a07006e428c3df84bb1e0e28d42fa8751005217ac87f83c7087e12b47fc4037805217ac0c84007804201f436c8021000e01f401b861f07f63bca01bc02100fa001c1fd8ab7004200dc003808100fa026c3ca84b922b5026e0108037000e020404d834b068209643ee8149016a2a5c23b8bd281372f8c2008405178e2ff45c68c1081030ec401b807d00420d2c1a08b1b01020014029825702c644ec1a0834b04ae2372040c00707f601f487d800707f60084412808112a22bec09789871739020601080370141001e010807d0bda001c36d80810c3a026a040c02100fa00dc00380d70db602041d884c1000a00e403087890d6a02940288b4d1ffa1ac45f140a58ac602042ad856d0ad2008403e8037000e12e45d984c114b60ec406b8005007201843c58eff03fe3da43c486b509362f8c1458984800f02045e980372226001c03e8021209a00dc58d834b068200e40298257014a058e30e9052814b2edc523801f2269001e04083b1006e001401c8bd31636015c0298afb000e04bc5ce408180fa058c00c801b014a02042938a3f0eee07644a340a5804200dc0b1801d003e08e40528b1e8473008401b8147029a08e206bc01d003e051c0a684b901022c7c22e80d682c700dc01082870142058c14384d50a862a5c23b8bfc8a870524279c0511f1513562798b5082c70a1c010807d0bda193c36384d50d161a3422e81fb0446058c010846308ba150a26ac021050e00dc26a454380821ee45db44d5828e053404a868901250a1e010807d0d9e0a1a24dc6190c9e1b1c1a583411ec61864363864f09aa0012143c49b008201843c486b5000a0ec403e82870a86015436e85c30c1e29bc58587db025e192a36ec04100c21e247b383e90dba2c2c2768bfd0846304236ec477152e29fc21184ed15350a1e02080610f123d9c35a800500a2013c36e83e9050e3ff45a88ae7084613b45aa4287808201843c48f67000a014436e83e9009e1ad45b0828716151b76307861716c1126e02080610f121ad400283b100fa008455b849b0dba014452346dd800a05242a186dd152d126e010807d156e010403087890d6a0ec42f686db093638542a1c3e50eea44ec1c2449b800a0d2c1a0814900a21ba21d8cb79004200dc24d8b75076201f425c8b710a86108c0508b7d003e2dd402085630ad2001403089a10f1225b45c886b51ece186c4468b43037a015428d873c8a87008403e803709722dc400f849b16ea0ec4020834b068205242a1843f00c21e2c75d8ab721fe2e2458b8477039a2a1c374c2590169150e010803709362dd41d8807d09722dc436d85ed0a862df400f89a11d4a2e422a1c6db212912e620f898887630fec2009130806f0ec401b8b75093701f401080bb16f100de004800500560ec455d802100fa04d45b681d30d9e2e2401b8477150d0ec60048005005601f41d8849b0972150c0e98ab30dd204d4004800500562b6c23b8a7a8dd32eac23b8a8a8a87002409f8004897301f424d861f00421b1c76d449b89360ec4010807d0d9e)) (q (ReplayFast.packedGroup 6 0x32726c1c5f707b524862fb89209aef0cf419982cc8f631ec40b34d69a0d6059a69ac16b01a134c62fd871a9a2b14c429a89e09a2316840c54cff809e014454b4ccd86e2051c663c98706a12aee1ac8abb14d5330e7358e7098ef33341068d6a828716a43d8814298b7006406a4c3d986631fc09a8d14959f0b2437a8a1b959e286a61ccd4118fe04a468a4c358fe616aa4f5c52d0a6227aa2adc55b18f930ce6dd8c77026e3442617c35506b22332488c00f122130ae38487cf0f65306e0a48c1b02ed0aa638182a8984f17f438e4c238bfa1c8a60fc5f90351306e606835094ef066453b4c1785f60c9a606c30118192d960058b649823002c00480b0981b032c604c6fd053525a61ba89688dbb16441ba808b0db9301602a8ed69803167c7f6423f872e08fa5fec39d03112fe6018822497d70d643a64be7894a15ba5f1c6271ed52f7e34088d497b717447ed42a981a60aa25ebc00b2121293e1cb81b7071e192c527830a90bb21743278b7485c70a241be8b5521f20b8a5d9c19917652f4e1bb8350979f066c1144bc78336077a549c64315252f0e112864f0bf21a2a5dfc07108792eee009801101652ede2c6856f08a2138a5d9c08f04492eae37f84a705352e9e14b830a974709d40db839714fd2e7613a81b7072e3a9a57dc38315f52e662548700972b0c9c0ef4b918e8a0a641a84b898026003404a4b85802602525c0c19903c12df618e8aab0fb52de60cc808f04512dd62e486ae96e30a541864b6d8dea1ce25b4c61d0ba92d9600480b295670e645594b238dea432439c4895872e06dc13d832316461ed444a86cf1f0a1c9c34b8fd296470c8c13d838f1646059c04f80fd16c308ec1a2864a80df09340374b5d84f6290e0db8d771fba05ac11d423f9cce398411f834514852d662f9822894171214505460187ae1802070c35d0afa03840a84b5586fa0e825a8c3650b061e9c7358b5094870e3c5214b5185b23a6c3a64b4d871232ca5a4c5ef0e391d3e2c183650e9e0b625a1c383196501f603e82cc9677189435640bd8bd602f259bc00901e52cce1648031058d25d64ba81e49663003c004809696570e3c0b34b2786e61c5c2c7875696470e3c0a14b1f87b203bc76542618c42098400a4b1587d610b2587c1f3010e3e22585c5f50d252c1e29d849f16070f2c7654aff8bea1a320d3c1a705952bee470875c95ef36f46b1820d198d20de7c2838f106d13ce12e84f304b12bce0dd81e495d717e43464ae78376096a571c747209d045624f853b0b1a0f2c26d410f822a043c00a4adb8c8a124a496c74512592b5e015802d0595295e0158a56817b02f40c941f98b1a3c52037c06f03f128c62ca83711461281e253856e81d30dc40748a568f670d541d147a38e2e281a09ec7b30f4604f2569c70301a6400a11fc38f1cce398411f4acf858a17f41644acb80ae048a53dc39914f5230e14788c28f57164c33e875684231eac1084ac787060e8a107c1e9041d2b0e0178fbe957f167c0bb4abb9cfe0e8a55bc58d08cd2ace2cf811902ed2abe31387388f5f18a439c474f8f5e1d3a555c7cf07412aa60f68275044d2a8e2be8aa2954b15f41ab8aa381ba05420d1c36f034629da527c72701fa293a54fc3651d01292e1c78a4b1f092a6e1ff8c9694ff0e3c53f4a97851e0c223c2c0770f0928fe1b28583147d1d3e444874e952718fc2ea488d8b222232547c61b0e7112ae255856e95171ed444a86ce821b0e3c223810d14950abe15783508f0b1e1416c4a8786de068c07482c495071f940b14a7f83da095c753809f0d2e29fc0a14a8187f618da53fce631f0929ee08a8d68834b19ec0d24a7781160892539c09114c523fe2c888fe8e5b1ca43968e5a94df0df418d83a08f7b1ef43854a6b86b21d2a533c1bb04b1298e0cb82830451297e340822894b700bc0494a57833a0b12529c751059523864708896949f1b3c525ce6302cd08fe367823f02cd291e2aa856508dd290e7c28eb3028528fe3a68e9d05b128f62a98db694731d1c0f883508b87170c4704969812225a2173c1970cba1c0c1734a3582960a4474147d78b060d943eb8150932b02b44ca4a3181d242623ebce9d1b110cfe19f87ab8fae1eaa516c485211528a60d18f92944b05740488f5094371c6c1644a1781c603a400a4a138f9e0e8a505c3cb08d5281e1b88fa893ff0dbc1a282af044927ee2e4907293430f34217499b868a0cdc1634995815600524c9c2930e012626237841d08d9261e1488014930b3a0c14985d492db16341e5889b09b525a62ca816092a306e4056825a84c307cc130494d805e10ba4a5c02d1f7d251e67f8162926f065c0f0492d85260d42494c5cd0b921cf2492c9f71ea9248e7ce80530859248601783e29223004c09148ff81da058247bc4a109b523a60f890f691c31e1c1d048d98c8e09f437648d586ea024411548c387320d4245dc283032e0cac16248b583e2196a450c36f032e0a0c19582cc91371594233488d86de03b4048816090e3198c7804863833e079a42fc28f211121560cb81e6834b0dbc13c81a5108f07b411348338d521aac2ea480b8b2a42720ffc3ff03fd02e637080b88fff182c56747fd8bd642ea3f8c0331f69150e13c85428fbb176c81847db86ba1fc23ecc36f18b51ee601f911e8f2b00a48514145808a40d2061c1450185) (q (ReplayFast.packedGroup 6 0x2e845cb8b9b1fee1ddc77c80c0a00b1f745d7825f02522b025e5c7450e8610343ee8c27175d25ce34e81d705b62e945a38af11fce1ad4425860b142a0a0c10d8ba912e6101c5cd8bcb12fa2eb24b9c5d9168e2bc47f386b510961c9c30590050c6a2f2c36bc6bb1759171600c85d912e50b6e34e81d705b6171436b9024a037133c38d46d78d3a0b6c2e286d72036407480186070b8a1cfc35a884b12fa2c2280ec5c50d72408431c83fb081a40743758bb8a03b0304097901ca043212c35a873f20351b5e16d869d0b8a40840978b0d0dae2bf2810d021200640b42ec8b09825e2c22816c6070c66212c35a902d0e7e40cc5b1502da03600fc15650218c0e1ae4801902116be2ba45b185d9206618dc4258f670efa40b2819c407205b2f2c5a750218d72400c303803f0e561ad4425812f161a2c24800840717962be2801c7470e8640825e5c747179526665ec8bbd1826188c7e245c583ae28ac5068a05200617148138a330c46287441a89990806289a2e2cfe70d6a212c3e4882f00920b74305887b0c660fec2e285dd0bb61cc450c8a3709de03042678a26a04f1d1c3a186b90d7628bc810c21b15d5400e7f386b51096182c3a387451f8a28642ee86330d7217542fc8a2f0d761ab451942db8d3a075c1a4834306121d1416d9003155e28ea801d01b2042189c8015021807e1d1c3a28fc50baa175c8109025205a1d042829026a05b425c58950278e8a15842b387390a3940960978b04a0431d148108c2917821d042058505181540863a2840f081a2f445de85050e810b6e1a4834306120b6c3a290210e7228ea810c12f0e8a1ce458942db85b6283480dc12f15d10b6e16d86211476400e0978b1285b7081434e81d706920d0c184862d20060b6c5028b0520361cea80ec13b026a2c042688ab0a0372be420385c90c061d142b087430ace139c28d83e9101e205475d88531fc62c4438d84cf095a2bd42ee82d4a007180c0eb85610ace06cc3e588150e76139c28d900315f204bc50e500387d20fec4cc8407160a3ea409580c113a3134456a499987f628ac50283ff0256286450084d1018125f62ec897c90ef302c2038a268d3b0d241a183090ac2159c0f28a8f203618fc30c861d0a461a7451d8bb116d62c4c5f688772016306234ec34306920c244cc869d069a0d0c12c8b77169e2f944e7c2dd20051a761a6834304b227445748b6305be13d44ce869d139d274616e89d1161a267411a8aec93a30b7427a89d093330d341a1825906920c245b78b4715e22e6c5d682e109ea266280dc1e5202f17cc809c7470e8a1752805c7430b7e1d9a802cb4715e22e6c41a8bb0951f1d145474ff99ff22fca7edcb47175a3f6c7fe5003846a26727fcc4091771266611a89989fef17fc3c549dd8e861da24d6c98f135a09944ee4ff1890e3e8a7ecc7471fb13f8631385170e813f7e4328a8c9fb72e6c0268b469fb3188c35b4fd38c421ada7e2c7470e8a17fc2ea4fc1985a40fc5e24fb980ce3f8c6184fb58b821d9a7d9c6090c162d3a542c6390d7202da057cfb3152a2a140578aa69f671ad47888b6308ee2d3a7d4cbdd178210045154f9d8bba176c5e64f8384060642662c00f0879246e1018cc4921717ec73749079216246c33489069217199c332890a9eef17741ff8fc68e17186431281e08bcf12cc2f3870a96ab182c31b48058c163dda3e3c5a71e9a2d521b1c69d1e8904261b18665021106562f581948a2314444134797828a20143cb87c690b3185c7c1466d8886008c42c866c9f2b0a8c7044f9187061eb473f48e191c213da3bac77509ed155e2b2855709b53e162cd8c369eff163426d4195832a0f2259bc011166d3de608183871ad13dce2c581609cdf161429c8e6e875f1d1c1d74f718aee22a261acc350ff53dae1ce8d109ecb18741f84f638ce643da7b0c6830e261d5a441c35f0e0a220a5aec32316b9029636f80a4901b0e344064f5f86ba439a5ccc29917311e3602b878c9ea30d2c003865d067208aa7a1c01d000507f602681fc89830e3c26041eb809e07aa084c5750211393602b8e4c9e830dc450b89870599265e1c489969e0b0d5c7824b9182962e4279ccf430b4d3c7e1b1874a9e2b004c0794f1386c2054a786c33306193c2e31387409e0b2aac0a94e238be2388a780cdc118fa10046e24ef9899e0b2274ece9d1ce13bce1c084d49cbf1b1c16c83451cbd3b86007800901251ec63d885a89db318ac2ea4e87805e0f7a490c463124132a60fb865a992338346488e8719510dce1b987568937126c2d440978026003404b4ecb819203ca514c36f044e28a41154ec58b2e1d5a760d12708513ace1c18f449d6336140f248ff86e223fa754c535120536962518da4824f128c093497b852625ea74dc40d1c01230e0a488c29d0319fc5934271846a09c2711c02f07c138367408e0d0802388a743c3ff19313a06203840d1bf939fe1ac8ac6920b15cc2b8890499b3080c1008cd894cb2f645328a27181e316c6054e7d8c7e071a72dc5ef0be60b1a138c61104e134ae2f883e085d734ac1754e1586e643343ab44ab85220d2414984aa9b770dc44c38a17059136de79885189b4b0a447f849718b9225c24edc719058d25ee3888e7a899715d42b9890a88b7132c22d493f8aea15dc2b8893e926b276c4bd87091269365e70b8e2b080e) (ReplayFast.packedGroup 6 0x175c3a083fb201103ee238822d0bba103410c843501f63aec426863716aa3ecc79f8b6a81f708b42388219086a103437181fd01f62d9c0138ab881f710342ee8745007e03ec16881350d3a2b242848f0a8dc7177400f840d078a10fc16a84ad045a11c410c84350e8e1d0c01880c50dc600fc09d80fb05a203dc079819f032e1a4c4028be102aa171452e48058e8e15ac1a785610ab22b2c5f1850718311b8e06280310e8e15ac1a785610ab22d3c5b58be3033e03da21ac40d0bba0d0c1a487270c0e0c2c31b884d10963aec35a873f169e2d9c02b814f004e2d5c55c85071e35086620685dd0e8a1d0c2fe82190c0e18dc426884b1d761ad416a873f095a1c8c1618434843317f420685dd0e8e15ac3a2834f0ac215643a182190baa2f8c3018637109a3aec16a81fd043712b41618722843310342ee87450e862d3c5aa884d1d760b54256871a83fb04d457041eb8e8e15ac1a785610ab22f445f18bb480fb11c410d807d03d61b8c116869d018a2f2c10c81fd0bb604ec60a41fd880e2d54429813b062207f4890804f15391b8e34e84d90dc50866238862f03ca086c03e81eb0d3a2f2c11680c5080e00d42b585610ab2159c402813b03fa149c007821921d120167e287430bb2176c53a8c310432118c4b846e38bfe1d143a1872305861a7609d813515a107ae03e847103d62d4c20e80c109a210d609a8ab883d701f410d8fc50bfe11c411687450e8610d4310850920363f14301869d03d61b8a36bc019003629020f5c40708ee1b5c7f1884b03d604d453e46d7826a2b7a34ec407018a1344060841d17fe300c23b85db1532013c0fe4435843601f4203804107ca3f14301862f03ca11c431684350d3a31047f1884b0d6a06c41188f35180d1a762ff87450e86406a21ac40700820ab443d85d90bb61ae480180b7186209d412f869c80fb086c2ff862f03ca11c411687450e86283421a901b009a3f1419d8349146e176c36b80c1095a1344500807d054a1ddc1418281100a28ec39586f110d5201613187430e4e1884519902713823e444db46d7883a288221ac04d1f8a180c513840320c228ec3108a33204e11dc31c89fd10961ad47b38e85036210d41f4421b9f8a180c2ff862f03ca11c43a3856b069e15841a185590692086c5068a1d17c6188c1858a3b14660b7481386d7144e20144b99003145e25f442586b50d4e06ba4b9c28304be04e45004805947628dc2ed86f113aa18cc13e884d133a1a8443f46d786760d247fb8413140203042678a3700fa0a943bb82831365086e31781e512e6086c4028be0843725cc238862f03ca1b5c2ff87470ad60d3c2b0855917c6086c4028b5f00fe303c01f840f10f5086e19d83491fee104c06084cf00fa1ddc10d869c92e711c431781e50dae08b456c8057151a3f142b085ff0ab21d1c2b5834f17c617643018b4712e62f2e09d8b56968f04ec60c4ad98bb211c431781e50dae3f14301822d169e00fc4b98bed15b2212c35a81b305a240e456ec13b17b12b667e286030bb225cc5f6862112fa2f924b9cfe50e7d1b5e7e283bd0d72400c36b8b4f17c200fc2ec86bb17ca18845f682ad07f6103c060899909a204d456446d79f8a17fc3a3856b069e15842ac8be30c461b5c61f86bb00fd1b5e7e28623077a1b5c6168b630bb200fc156840f13323fdc371c13515b91b5e35d813b181e3fdc34ec13515b111c61168343069228545a386d7172e11c45cd869d06163f143118bad0c3a2e94301803f12e61b8a546c50708260fca371cfc50c462eb430e8ba50c062e7c1da897d175111c636b8b971f8a28541f28471174a075c31f861b0c322dbc5d88fdb0f9620541cf900b174111c636b8b971f8a180c50a8b47007e08b4317840703ca11c43718b9e900b1b8480146e3880e1d1c3a188050ffe2ea410d86e315d52016203803f10961ad47b381b107d208c42738f35175a11dc0f58a8c88e3180c35c900317521aec5d68b9f2002212c35a847103611b5e5a38a15045a1b5c5cd861708022f2c0f28ba5100a2eb423b8a8d1df2013c2008617007e42aa402c5dd142a100401f8fdf100a08c479a8b9e9fbf28540ff8ba10e861ae45cf85bb0eda09ec05b4bcb942a1b5c5cd8401168e0d341a181d70be62dbc809863f0c82186412c8bad046a268e34d89a28daf1d1c3a286d7174a17cc5b446d7968e08b450a869d176218541a48343061618bc20681e50dae188c5d68bcb1df33c0c35c86bb20062ea25e5c03f12e7212c35a81b10f7208c47ef46d78bba185450a803f0e8e1d142ea85f90bfa067c5d48baf17961bc4426884b10fe1ad432681b1175a2e7c1188fe88d3b1d1428b82db8c4e1cda116c74506860d24184869d03ae0b6c50a8b47174a2bc4305897317623be48028b970dae08b45cd862702621d042828ba08daf1d1478186b92006222c36b8ba8845b182c01f822ca00b28540eb8ba51df2182c01f87470ad60d3c2b085590bfe2f8c5cd9005045b08b442550059f8a18845d685610ab21d1c2b5834f0bfe2f8c5cd8035142a075c5d28ef90e8a1d0c80e8baf200a065c613501d8c16176c424863517422e7c35d8b8d175140163bb833b0e860d2412f81311742133c5674ef9881a101c5cb8b9b0c4e3f124b9c2db142a2d1c578869d03ae2e9419d83491fce1ad44258973200a0fec207840d080e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f8c5c987dd03fa2e3a1d9c21b0c162ddc23883b3171d11c63a185db109218d45bf86b90ece16ec5bd43b38bfe1d143a182bb0e4613642678abd026e2dfa10dcfc50c1600fc0d982d11096214c7b3831107662e2c311862116ee2e4c7f3839f15da2dfc10d8a8922422dec0418a5087671ee4544884b1ece17fc305803f03660b4409f82310e8e15ac1a785610ab221945768fe7020e2e4c3cc8be316ed08b602980b283af00fc7fe81d717fe075c0c38fc5027e08c401f80630e8a1d0c31083b3215a301c116821d0fba10d42388287184e29d2238c7450e86309c61844358bfe1d1c3a182bb032e30c453a84630d2508b60c3860b007e06cc78881d71f8a1884116813f0462301c7f382d110963d9c42c84e715fa1e8454c43b38622214c542422d9f8a188c5ea41fd8576309a0ebc03f1ffa061c7888fc5027e08c430581fd1096214c18890ad045a188c31081d7152a2fb452e8fe700d21f3457c41d79f8a061c3058f11007e3ff40fe884b10a60c44856822d0c42188c7b381b305a204fc118806303b2216405b86cb03ae0ecc041872f14f10ece7888c1914ca2a747f3806921da2c020ebc85909ce182c8328137073e2c4c57081d7155908b67b385ff154e29c4041911700d2304c5f2902b20ca013c58641fd807e3ff47e285ff006a061c03181d903aa1d1c2b58745069e15842ac8743043a07f43108be3185a2f945c6845718261a4c4248937184e30ea0fec21d007e3ff47e2822d0c4607f2116cfc50c5a0ed4616421d8d821ffa0fecfc5027e08c431686d3016d061e03181d903aa2e0c5158b5b03fa0ecc10e81871f8a180c311862117ba30a441a8b05045a1f2c41e8435154108b601f8311102a42b41cf8a690106302a0c3c21d03fa018c0ec8a2b16b600fc0ea8b830e8e0d341a18bc1003e08b412b8aa10d6e180c0c3422d80c60764515821d03fa2d6c01f822d086a1f2c18890ad21c629a221ac03f086a30a430a81b305a21f02116c21d03fa018c0ec8a2b16b600fc582822d14d242b43c486b5086a411461444358e8e1d14310888b0d6e0b4421a422d80c607641d98a2b077208b45824435846206b210ec3b303fa018c0ec8a2b16b600fc0ea8b8318423ff43e58311043a2f041fbc01f15dd08765ad803f170630847fe87cb062242b453488150c2217fc041911718162f74832821d16090ece03181d917ed0c2e15c877685cb0ee47d141fd80c607645158b5b03aa2e0c1a6834307f607f45e08fa908162fdc60582db04b2308411a8b5b06860d2479685e1160a0c4c61482e113390b6e3a3834d0686188c12182570d6d07f61fd806303b228ac5ad81d517060d3419d85ff1f8a03047848603087e0b6c0fe8bdd080a302c5fb84d11af6036453486d7183a08ac10487970eee2a8419087c083fb030403181d903aa15642b381fd0eee0aec15c878f09bd0b6e03181d91456075458282e517ba07f43bb82b905b50b961fd80c103b228ac2028c0b09a20b6e0948ad485a7020c5c6822a845b04c40948c0b15aa16f4807421d96b600fc5c1834d068609646108ffd08ee1f2c5508311009e42b43e88a6884373d9c42c84e71fe507f62ff81fd14d2445c5fb41fd869a0cec03b822b076a2fda0ebc04f018a087207dc4ad1f55018e0eb80fb00c611c411687470e8a086c0fe85d50bae17e42fe819b183a309416985170e6d0b4e5ad83430e860d241858c290c2a0b7439f86f10f86275c4bc86610b8d07f60eb806304363f145ad8bdd1f5202fc0fe421b81f6018c0eb8471045a07f4313862117ba308410d8477154205ac7978770855b2f7403083fb1f52101409a80c113a2302a10dc509043304ec60541fd80c6075c5ad81e508e20d0c1a4830b18520b740fe827d0daa3084353899c83fb400c60e874313aa275c332897905021da20ebc22d0ac20d0c1a485670be601f480b863f0c360c2c0eb87430ece1da40be812083d71d0c80587670b822fca0ebd00b0a3103ee03184711456075c2f99013141a28441a683430692186c30c830b147609644e78a32817f185c02687450e6e02fc39c40c38dca192203ec7470e8a2da2031c471045a0d0c1a4862f03ca01f407d8a0d1432182c2ee8063143a030c000804513fa3cfc1858a3b05ba07ac5aa863307f6409c1218a3283d728ec2ee860b0e8a1d0c426884b1d761ad443381af04621e8427385070e62289c37884090a2a28dc1e38a010bfa086a061c063143a182c3a280c310961ad439581b314760b447f040c380c6287402b85dd0c160b945138507018628ec156863307f6409c1fb8a3281871d1416d40638bba182c02683ff055a28ec03182e51e063f8c5139027146e14243f08a3280c717741ff804d055a28ec30589f101fa213442588531d761ad47b381b103660fa411882d105a6139c7ff8a3308ee11cc35189fd10fe013c3e8902b093a27e403180230ef60f1c1e28579076620ac06180270de503ee03e862f03ca11c411680fb0082101c0f5801f1f5e3dda0f5c407008218245a581eb17a208640fe86388433101c020860910961ad47b381b103660fa411882d109ce3ffc5e484770f422a420f5c73f1eea086207dc07d0c5e0794238822d01f62d2c5da803f03d61cfc35a884b0432103c5dc8f2d17790866305887b03fb400435c9003178907ae5da874517a207ac28b86271b0e) (ReplayFast.packedGroup 6 0x5c61640d98e8e1d0c5c3801716f5035606a8063015e3f1431481c1037e101c304884b1ece1e642738853062204ec02080610032006c0c380fd02460364062869d01062b320c3c18714f21df45224187830e1df460c8083180d061e580808315f903665208f1b1489035603180af1f8a18a43a387450bfe3dec01a8407039607245b78bad17621afc31c884b1ece0e7c5d08b9f01062e3452a8c5b175102be20386090082018c0e580af172e07fc7eb8f030d7207aa057c0af080e182406a801f03fe03644fa8135030d036606c82c303fe007c2038609026a27cc0c3cf77109a212c75d8f6705aa1f4c3cc8579093212fc21990bc81b31d143a18c2681ab02bc5e6813b026a04bc5de8ac515ea134c77740bf8e8a18a41838740815f101c3048063039607240578fe310963d9c3cc84e7172e1d1c09a812f158a2bd44048055018a3ec40918771148606fc54886b708ee2f22057c4070082007c7d7901481431d14314873680c7018c0ea8187017e2d1450680af1696103406c8fb3169e07fc5ab80a1109a3aec06a40a18e863c0c5a986b90141035605f8187141a02bc5a5840d00c6086c5b382d5095a214c18880d481b3103406c8b5704362d9c0d78b6b0fba21344298ebb06220b5425680d4835f1d140eb40d9881a1d1c2b5834f0ac2156406c8b6b17c617e42fe8b5f16ce1b04820814e81b310342ee801f0e8a1d0c30390310a2a213455c8ebb05720b547fa84ad18462d9a06ac01f004e2ae401882b901ee0314574803d00c102be05f806303aa2d140c3834d06760d0c2ff8fc5015e2d3c311825916c61afc5a983b50822445c784822b0eee0c947f889ac815f02fc5a980bf00c6061c0ea8b45141a03645ab840707ca3f14301834d0686035400c801b149a2ae422c80f916ce176c424884b1ece1e641cf906509ce2dac574862105f609643d080ae81ab02fc031818703aa2d1450680d916ae101c0208fc503b21d143a1806101aa0c445af885308ae21244b88b67126e309a06cc5ff16a610746bd80d9149a316c5af40bf830e182c05f806303aa28440fe884b0d6a06bc1688f67109a086c51b85db050e289c1d98a1d05b60fec2048a191442036418542db946e0b441fb8a3b0de2289c75d87470e8a15643a1856705b63f142ea8a1909b617e42598a2f10fe27b432f83c085b70b441fb8a3b14220d341a1862304b228cc16d823507d626921fbc745155d0ece0268403203e216481e8a3a850f061c05f80630c16075450881fd10961ad478889fd035e0b441438a3b1fce1f0450242db94220d341a18259146608d439789a8835f06bc7428231046a28747ec8a32850f0a1c16882fb1f9a2812143c7450176222c50e90af146508763a387430d721b045108017145d07f605f81fd143217fc0c3860b0e8e1d0c10e90010c7228bc35c868b08ae288210ec0bf03fa286403181d51422061c30583fb043a18cc2ed821b146d08763608a2101b228ba0fec06303aa02fc50881870c1617747bb86370c6628741fd86bf05b628ca0ebc6270a0a1cda05fc0630436061c0eb86b5109607f4203806303aa0ecc1fb821d0f960c4401f90ad0c161d1c3a18f9d0c6a1ae405f87dd14ea10d461840bf830e075c35a884b03fa101c30586350d7200fc03181d507660fdc392821d0f960c44856881510b2139c05f84710e7618841908fc1050e29c2238c7470e8601fc53c843584462baa05fc7470d5a02fc61f43f79eee2dca1d9c18703fa101c0eb86b51096182c03181d504360ecc2388b8e8767018c0c381d70f960c4435a884b03fa101c10d803f215a08741d9884914ea10d41438c308767061c03181d51f8e176c60a843505a6300a0fec1d70d6a212c3e28ebb030e182c03181d50e8a1d0c239849d0cc207f47e283f70765127624e8661843619845b98b7f029e2e3a330cf9d0c162d54319840f081a1afc4cc42d58bba103416a449d8e8a1d0c24e81fd07ed12763a2874303fa182c330830b093a10445bb46619502036224ec30b07f6104410e8be0861717fc1a6833b0ab2159c0608d7b09be08ac185447383ae1ad442581870c16018c0ea821b08e63f141fb83b305a61074192866487672dec5ea862307662ffa239c0630436075c35a884b030e07547ce8473093a10345dc449d8c1618d435c803f16f62f54392821d17fe2cfc5fd447380c6086c0eb86b510961f2c18887c51d7600fc0c3860b03aa1d1c3a1847307f6105c5bb8bb5215a087400f87d314ba2f8421f85f904461a4a239cf9d08e6103416a84ad0b7a152a239cf9d16e62ed416d8bc907671afc31941d7807e061c03181d503ae0fec207840d080e0ecc330832508e62dcc5da8ffd093911ce01f866516f63c447fe84728ccb3c247f889dc8cc319845b982d316f519867888ffd08e60b4c5da849d85b62f22169c2d30eed11ce5ff8bd504862a62169c035069a0cec16943f78bb2176c6188c03076a2fa21d9cb7f1ffa26620ebc0630e8a1d0c0fe818703ae11cc1fb803f00c607540c381d70766214c18890ad10963ff4788813f04622f245488a5900d212747f38af5009e3f648158bb4893b2f243a38fd317a10fde0c381d708e6214c18883f688e73e745aa43b38c1600fc5b985dd1fae18da10dc7450e8607f20ebc18700c607543a3856b0e8a0d3c2b085590e8617fc0eb821b0766)) (q (ReplayFast.packedGroup 6 0x371a1e3c59b0a350f066e48d67041a33221dac3931edd0ece3089068870f080466e434f9c1a1014207840b1bfd0c2e1fe8403192506560148194860f102464d42e58802385a16dc3870f610b4e2068a9a85733a7438442ad84f242da143c367051e0c7c363421d8f52208c25e421b87060e8210cc70301a61f5a0fec077147d07ae6ef84f51a81075e66a8003040237420eac64f0ca609720d7c5df0c6906862fa87511f79061e26e8ce109bd03ee2f28f8281b3193c5ba868a81ab00a41e340af8dd63ed2052c3eb0a3102861b28e8f1405020e5f28c3f09d6304a033c5bf05c9018e2d08766807b1d0c01e40618e861d9a025d0f11fe900f61dd876880771d1431482f90e7100e63a183b90b821db2013ca21080e2f52011c6f105c2171c3e181b4802f018c01183fb1fde008c00b8063039a28745ee840f081a2f545ec80831769008e00b80630396073401180d5007a2e6c5ee8067007217e42fe81a1033e2f845f480d90c72213475d82d5004e12b47d58ac88073035403181cd002e00f45ee85dd17aa07245bb81cb1736008c00f80a5015e03ec0ce818701422f9481f884d10a63aec18887d300c204bc21f803900762be40258fa7152902863a386250141061e5f087470e8a29743368f7b17c903ee05280af007a005c5f080d500c607345ee85dd03922ddc3a3874503521754016862514ba19b45f240af80ce018c0e48017007a07345ee81cb17360354011834d067608ac31c884d1d760b5409784ad026a2be48118ac8814b018c0e68017007a2f740e58b9b0046035400f81c90e8e1d0c052884d1d760b543e9812f095a10fc09a8af90d262b2442a81991f5502960338017007a018c0e6863917b9019e00b803d00c607245bb81cd17ba1d1c35c86bf16762f9201ec06300ce067c0d085fd0bf218ac06a80af0046072c0e481cd0ab2159c01e8b8316de2e3c5c38b7b014a03646c684db01f502963a386b90d761ab45c5403d80c6019c0cf81a10bfa17e402c862b01aa02bc01181cb039a1d1c05281af030e00f20d7c063039a072c01180670bf217f405780d50c5601640d0819f014a40945d2403d807a06bc584403d95e200f43cf41af81b204bc58840d98c72213475d82d5004e171409784ad1562403452240a581b22fdc6018bfb014a1b0456686391d56009a06cc7470ab2159c6c684db01b203ec0c3c6b90d821afc3568c2c81b303645d240fb803e03645d78ba120823fd206ccfab0d3903560578023002e018c0e58bb517722e5c315812f02762bd46c68bbc815f008c00b8063039617fc0338b9b17aa020c56e40a58ab2159c0628f21206d019e3a387451db1008e00b8063039607240e687470e8a28ac50e862b00b23f142ea85d70bf217f40cd81a1145e008c78c8a208047285451b8a110d8218e44268ebb143218ac51384b31fea28841e08023087e27e40528a330c0a019a052c74701431b4c35640678d2e193443f86f11476012c79881331409012e1a683431f4a097200bc063039207343a387450ac2159c1f280171456284430480af0096289c033884b1ece419450280a1143217fc7e28f7b037606fc3148a330a320362050c0a100c6005c0258a27015e0734515860903922844033884b1ece4194502805507ca15642b383bd0a2a10ac5008031014a17e42fe8a2f146e136c25980d513bd029600b8063039a28ac304804b144e1454500803114420f941de842b0bba028405781c91422019c4258f6720ca281402a884d1d761d1c3a280a5145e03547bd85d5146606fc314864d13921cb451d40d5944e28ac3048a1100ce212c7b39065140a145450080c5144217743698a3308ee19b44fe89f900d20052052c6df0e8e1d0c575868b044610fc4fc80230fa5028600b8063039a28ac0e48a110e8e1ae435f8b3b1465019e7e38f770c72175c10e8a18809702bc03181cd002e28ac30481c914222884025881510a6019c7f18a2f014a28da025c7450e8e03540318017039a28ac057804b140a02842ea81bb037e189451980d988ee1e844fe40a18c121d1c3a284e707d2011c4fe85d5037e1f02025c0af00c6073400b8a2b0c12012c3be83e91476139c05040d580c6073400b8a2b01aa28642ee80af0c12072450885f90bfa06840cf8a2f146e3ee44268ebb004e280406c83e909ce03ec502877d014228ea07dcebb004e28047c680bf018a28ec07b86f1095a1c1c1e0865f10fd0366304804b1dda03ec50240d5802e2884041c0630396072419d8349083a020a057c063039a005c51581cb03920cec1a483fb07fe100c50c8a21144e020e05780c0802f0f9403181cb0392073419d8349002e020c1fd84051f5203046058bf7015f133c26882c905a5020e03181cd002e072c5d2804107ca02bc06c88170f22035400c8a690432020c5fb40d9802e018c0e680af1f8a18a461487470e8a17fc7bd8c21037e06ec301879908ee1df42738aa10f422c12057c0630392073400b804107ca2f0400f80af01ab018c0e681cb055a2e92057c7891ece02bc614877d160a015406a8c2108ee2a845fb80d9073e302a06ccb8320161b7c60e85e30cda05ac7c58a6881ab1d1c31286ad0da62fda057c7470e8a18a4050873909ce06dc3cc860f0d6e308200bc06303921d1c3a28609080e02bc2ff8f7b01aa1d1c3a190010c721ae406c8f3b17fe) (q (ReplayFast.packedGroup 6 0x2e842ef84db17b23f1c4268eff1eb62b448888c1521fa007451340d5876e0a9401c802702ea2ef47f78017165e177c3a2874317b21ff47e3829d01b2213475d8eff01aa1e4c01b84ad0e4617d460782030cce19a45bf868d17e505d61db82a50072009c26d860502ea2e5c09d8a1882eb05d45cd81ff142905d62ef87450ac2159c0ba863503fe2fa431880290bbe1d143a18ebb1dfe03543c98037032612b414e87230bea2f8410186670cd22ddc5ea868d8dd6279a31ac5df0e86287451b87fd1f8e0a744268ebb0ffe0352318c84d206222045f64605802e15ac2b085590ace2c847b4801703fe282226dcfef05490ede01c82a5076e3fbc317887717b10ede20784031fde2872152c0390c5e009c00b81e2827f1d142ac87430ace1c7434a85fb09b903665d082a3182900f65f482a3173500e601c80d90dce00f206cc0390e8e1d1406c8a93201503663a18745004e04fc5a48017069a15ac19d85590ace03642f885ed09b6089c32187690ece17040bf846701ea026405780a312ed036600b87470e8a036209fc0170e8e1d1419d83491cb603662ea80b98c3e0772057c017015e2c7459e82a5156902be7b682a3054e2b0204dc5ed0135028e00b80d9163229441068b8681371b643464067802e2d041508ae08073009c36b8743015e2fda013c027077217047d14027802e009c40a80390bbe17643488b1901722cd201cca21004e026c01c881501462d4c1688017027e019c426884b1dfe3d9c1dc8605076e2d02302c01707ee1cec2738859164a0ede00e8e4e80cf182c3a180670c6904fe40a809b00722d4c09f884d16a906be1db81e0827f06bc40a809b16a6182c09f887e835f1ca4051413f804e026c36a8039102a28845a9860b0c6e212c35a813f0d422ffa051ca21102a00e4013809b0daa005c3a180a317162ce45b183b70c1600fc0d986b50ed2212c35c81ae8147288440a8039004e005c302803f0146000a302c09b16a5028e30281b30d6a212c3a181af00cf1ae40518b7a807300e403386308dab2dec3a183b70daa1da2348c0170bbe176c59e463197ee28842078bf28137009c0e78b7a8107330c3fb403b8b063c12013c03b0072005c31886910106000c5fb80270136213477f8f37003a288204dcbfb17aa1b0430481ae81071a44131809b0e8e1d0c2fb88250d1a1a4c3648bf701061ae413180170e8a009c88081e10c0606ec0d7896b109a1a9c77f912914e11a4600b8691104a000c1008a608d23098c34846d18e8e1b2e31282530d6d18c601c86308d231b2c5fd463184c6005c7f781e081b3005c06c86d116690366101820114d9026e00b834d06760894412866c807700e45fb87d3002e1d1c3a18003177217ac01d8bff0c0a1afc04d80d9207e18c4426843f0d2617d43e78c0281b320145dc409b802e000c5dc802903f63cdc77f884d100a40fa01dcbb9002e000c3a387430d922884206809b03f61a4442e8aff087e08c4601879310023aec35a884d027e00ea04dc40d0d92005c00180290e8e1d0c04d8f37087e1edc77f80d90d161ad442682310bea04fc601803b8fba00ea3e9c2630072005c1a6833b044e1f4c5908bc50406260c5e080671ff11f4e5fd88150fa6181c305803b980e00ec5a9481580722fda3e9c7d3100b103451047d3802e1f4c00147ff895a1a523e9c6c10bc600a4101911a8f9f1f3c4f4403983a600e2368c2091491020e00b800280731d1c1a683430e86020c3e980390da11f4e30e82430d9a1abc3b4827b04ad1b4600b834d06760d0c3a181db0ffe096411387d317fe005c0018b5317f6080c11a86bd0da225ba3e9c1db16f51b46321807c8107019c3a180830d9a20a201cc6e50071020e3e986d103b61d0c2b0834d0ffe020c1a182590ace146440a882307ce20aa041c017069a0cec11385670ac214645c58a331826020c4028405130120ae353869b134d208e35389a2902b1d1c3a28a92900b005c59c820318591b463e98b4f17da185400b8b250e8e1d0c0ed8a1d16ee007401f87ff17c2179410181910f6e1ad40d88ffd04621b445f247ff8db220a23e9c5610ace2a3c3e982fb00ce146a3e9c7450c361cda3e7c0291d763bfc06a870503251f3618e86528f8f127c29c84da8f7308ac11380691da117e61a28337058909be100826e81af17e44bf400581ae00123d8cdef194204d469047a99c5a33542218e008f430d4c18b87c68f3f2034731838a8f2f16843b5477d8b421dba2bcc3530af11db61ab821a85d70a24175472587221c921b1c38d06c51cb61c982771d4d0b6e08182da8e4b0c7c87a470787760ee40f346f3841a08046ea46e38c8e10a236bc01703cd1b2e00b800304062dea336c34d0cd91b1e5ff84771531037e2bd849901be220a35dc33b069a005c11246a387123d1234ec203013518c62ee80290c6111be049846e8cdb005c113436186c208240a94665802e0d3419d8277044d19867198e171b4e20d46a843b584ee0ed232fc1351a0d16962bb85a48ca73bcc73491328c7316845fe4407880e323a319c52d020a35a22e3c3150fb117167a683a08b4b169475c8f5e853f10cc14f413d9de6041409e4579863a0e82267c67f108d12fe1bc8160897b163c26e41518f9e054224ec35914dd11ce147831f07220c22238c383096910d613b8eac883b166c28c41eb83d6) (ReplayFast.packedGroup 6 0x40ea3dec7bd03252176024904490b304b409b8c5c9093166c1fc4847871a39d219fc07b067e1c2241ec49f0a721472415c19b155120a62c9875686070c0c17e835090470a547cc481584f23a52402c483156d20061bc8ec48fff003400481228a8315047af47fd9a3204a464546f38de6332a171c35305c5085e00b82168f9b0d4c3e6430b880a0c2a05fc539017d18c62cf86308f8f16143e344db8056136a3eec5931ec11f4e2f78fbc80cf114c033466d867619b23e7c67711d1154600b8b18856b0ad40ab80f4895706942a842618c52098218bc14714490b8e18b82e2868f0d1c2554793852e1c023a7c1ed17bd17162e285a68e5b1d0c5e947298afe2faa359c2690d663e3a267c377099d15063d3883b0a811bf638186fc8e3b0e743b4445b8642116a38dc57514d50ede1ab83b68dfb034c7374237847a08dc6cd40d58a62035236ac3711ee512fe2ba8aba8687165c25f43418b1a0d0c1a0849f0f8e166c136468b9af236f41008cce8beb0e0c2fa835e8cc334cc6978d7e86bb0d745be45f591121e1c2bc44cf84f2133a2b4c39703da09740a3837506a20a5414b80d70ac70214045801485cb380433082e51939116e0db8f28858f241c46288c90cc62332086c10d06ce0d1c1638e288473158c2b485190b7e122a086c23907263a0c086832a87570eac6318d45026a34121d5c3ab18aa04bc68b43ab825604a4644410d8dfa0e4c1638223059617d408686710aa104361c98367058e1bf411182cb0ea207b449685f5047204342d0870b075628d4174808f0e3612b401786d503f61a2c2e7865110aa44141fd8f8b02d605cc248845b0e3a000c3ca8d1b0252323a38ec5a10922000c6a88d451a0a42cc6a543ab84460b2c2fa8751146a193c36483ab0d16265404881828e1709744bf8256821b1bf4163810d0e16088c529470b872608e41958e82821b0e4c11c8e8306561bf41c981ed04720b1c51a8223059617d4086808f0cee0ba43858984821b0b1c37e8223059617d4381865d0e3a01dc1c98239104207b41b3892d146a1a2c2e7864f05d2022c0178855220a1c6c394817d0b72434c454874f11e2043445c4729922e1d3c452471d8dfa01dc1c981ed06ce24b411c8a350ec21d940d288331e960ba4045808f15ae28a448b88a50e0619743a746fd83da3a3236bc6890ecd043608689128dab3d2c028872c858f07b411c836707260b1c4ff8f5106a10b1e0f682c7032e397226cc30b19190b1e163839303da00ac11c8a3505d21b2474f42c7872608e432e800703da0d9c496802b146a0ba4111864f130a3dec30c81de84730d9c1a487430e8a005c16382390cda17d438d83670692005c1628393069a08e41128a57058e19b42fa80010e8e1d143a184d309b2039c17486d50ece17042ea80d90c32109211cc3670692005c16280d3058e1c0c3a3834d0e8a1d0c1c9823902fe1d9457f86d70e3603bc07386fd0146249c3eb88cc8daf0d241b38017058e08e42e085bf000217ec72d842e84730d9c1a48017058a0b1c3a3834d0ad61d142ac874307261b5c0aa80270132097412b8f7b047217ec23386d30ecd1b5e3a1876706ce0d2400b82c5058e1d143a186d701de1c6c72d81e68daf0d9c1a48017058a0b1c3a287430dae039c38d8e5b10c51b5e1c983670692005c163834d0e8a1d0c36b871b11fe060c38e8723932a097236bc3670692396c36b471d802e1d1c3a28f7b0d9a077a37ec02705d23dec12b46d5802e0d3433682250d920ba2350c00f001202520b3c9f702cd1a4634488d48d1b07d47b146058cd2181231bc5ef1d7d18d629685a68c63129c088851c8a8314b42a0460586b235741d140eb86f2165c07590988c070e0c2bc40d783da095c74a80d7044905461ab81510ed9177e1c183530b062df21e1c7a71cd62a7c744874a876f2aac55142eb803a00fc1e181b2842f085c1108350854b186c37e85d4854343f437887b710ce1cc20ffc439016505d602983f281b3193c31185d481ab15c42d340bf8b363582057c02f12420f8c2fd875680cf1944036843c807b0fd42e7843c80733bdc00490ca804f00ac8774001800200e431780270dad000600085bf07763e8a000c2a51fde0a9406c80010ace15ac00b85610ab23da401e83b700ce1c9c28c89e280cf0a940008567002e15843a28881168100f600b84e709d613b45a080bf15c900060138039054a03541db80170e8e1d1419d85610692159c2ef803d0bf644442ea82c50c0618a431b8519109a3bfc00089bb032606fc01289b10e5e2b82000c0390bbe009c15283b70e8a1d1c06a803d0bf61754301863710a23ba44258f67109a3bfc3a1801706920cec88882c50e4612b42b385610c52146438180d900ce02bc80f84eb0002279429b8f37037615d478f899f10fa398440640af97360a84564406780ce2ec201ec0390bbe009c15280d901aa0edc0d580170e8e1d1419d85610692159c16380af0bee175430186290c6e146442589e3137a3d9c0df803d20ca272c275838905d502be00b83490676009c16383b7015e2ea461882a3137902be00b83490676009c16380390bbe036406a83b702ea00f405786091f8e00cc426884b1dfe3d9c6c7906503fe295457884db818a426a0ffc2a3027628da0bac01706920cec01382c7076e26f206cc0d5076e00e40138017165e)))) (q (q (ReplayFast.packedGroup 6 0x29b600a856300e929a62528bab14cb28e42ea49f58c8627d2530c40f0812323a52fc6df0c7a392252ec0f30755289e8668a269137155444d411b8236044c2694a59899e22da52ac92d0ba9294e05b87ce91770dbc45d46eb8e321baa528c49f0a32015c7f64a4f8b263852524c3d9011e11aa50cc5f30c91281e0168f9293cb292448649e38296281a4e2c4a50ced238e39086f70a3102160428d1089a7134c044801481b7042c45180db11c526d60f8822a92df0244344846a880f2d94203842681ab247448680d511cd20567048d9f191e20fc6f147a18cea0dac40047978caa2efa116c22d12de2712116c96f0459170e08d811300290ec60cb82831cb908b618e89b483ff08a411581cb1e65068e18d89d6830b04a46aa408b8a46147c86a8565131102160ff879711f2068c2d08a19030a062429284e3010a1e841d8408586ea165c0a3867f0116021440a822c830b1e5c0d184e311f207fc0c287a107063ce42e1869711de1a9c5ce88dc830b07fc0c287a18ae624220c2c1a30f2e138c36e849f11f2169c1d888410cfe1e1c52788ef13ca2acc08c88dd015602b44ca82791d9e061406843b187620e0c4f1857911c9068e51a81a28b87169c16887a111ce0d4c2e144cf8f3e23720d1c5a1031207fc48285a7107239842d087970346133c5214a4f870625bc1d0835311cd068e47c81ff120a0e0c79c85210346279446e45c3870620e42e18840949b0dd40a38351147207b435b4a49923a1c144734a43901a237251ac53112191a1e14783128cef1a1c33b85d489a7134c00a41ff8b4228d40ff8796947f1cd451dc7330ba928de0f682750449269614189a4946b02442d087970d12298c3b749978e6a18b2491cf8700a6147a203c3e3224e17c42fb8922855f005c15742d3a0a20b4c2038dfa92e30e0c1c6899685d30e6c4b840858dba0dd4088811721b63e1c04282830455022e042808b21b6165c3a1859f06ea051c24f8c0113061c4c386822d062e189c2ea8739073607b413c82e9147108b63a1859f093e30044c1870d0ade189c39c8f53156610ec11649ff807a15ba462d0f30f9d1bae1eb8f7e89a73e1c7c441ff92d202442ca81890b3e1a246be84d3140a1bac3b789ff03fe28d42a58989090a1594462846a83ff43241b58b231fd62acc0ff8eae946b167c318851d1e4e291a375c9690312134c6be86890122044476e8f27045211ac375876e89a735f43a189690b2a167c0a3849f0dba134c2b78439086e436c7678f5307de260a519c49f0b3e260c29185250e4e12d22bec1ed04ea15f2515cfef04863a9a514c0f7002a02141a14a27894a1c02512c013094e0b5a2bec37514ed133e0f6839b0b3e051c3a185971432133c39685b10532004c25387210afa15ba3d0c9550f422562267c375028e07b41cb89f10ede19fc26788010bfa1c82510c2950e59287621e85d30b9e1ce250cc8010cfe1dba50ac1ed04f20892509c053002928360cb85f918c20b2a504c1971d1a08a43a8899a940b004400480f6940318640f240cb8196095a45cc357117127fe6be84cf0bfa07b40a4839b0e5a150c37c88330f9e1752072c4a301c927f60668aca91871a1433a85d481c70c840cb828f118617e453d8a8703de038c00a49f9950622424fbc7a71cbd27d61418bc693e31d1479542ad873605da0d2c39b02921a041b781ed04f20694156892d0cda023c4198a350e451d3e13c874e8d4b0a544ca46138d4a1d643098478834709e40f68375073605240d2892d034620cc12e872301c628d414885671a6926960488a5e924b0c6c492474b934a1d2a412c6a7104919a67248184867f19a419f40cb819627c24f9c38306aa20341328e5693e3015409149e7906609724f2c6a71d65278e34d8eb285cf0c5417347a5851e0c8452743618b061e9443e83611405277e0f682750d2103960728b0293bb0f3c86349d186ae29ba4e7c5fb07b5272641d85a893832ccc08749bd8b3e436c0bb49bb83e207bc16b49b9810e023400a48478bde17b440043d38b22045c86d8ecf07a520960f4884689c7127c2c889b90e2e2c9c07688ff104a138a4dcc597093e1c5c076853b09bd207e253811101c63e5a240c81f090102be1bc8597015e0d0c01980f907c617dc40041af835e078a4dbc11b061d1bf673587a7153e1bf46c4483d8b3620f24d9c7171af926c6000856e935b0fc41f985c900120f7a4d4c3df0f8d0d762c0835c934f189c7e5496d87ba0f6c00490b88afb172c21e43d387a6434a10ec57d01ba0874552435f87960d7c381896d0aae19740fe8f56934b1c0c3a6865d12d91fbe34d87ee934703b4737499f826604bc62b49998cc6280a4c1c59f186d26061b38f8092ff0b84175497d82aa2fe407b49738506066c32181e692e326540bb488791fe03b41478371064203a41628017118601ac443810f1b49221e147832101d229ec00a47d7864237820c2c1ed066a0a54113818510291e1617b82f920f10d7e2c687d71b12034c44387851cb103561af88870fe603524b7c319063626e24b5c5890ead1bce66c86f2922f09d411d49078db63a92474c4571b05231620985229173284c0a948a5871a1a9c7a248898d0210d2174c29505d1220e1dc810c910313bc2758d4290ef04e4628486b9a8635242758d4690cf08cc02281ac8f7b0a9c3de48638de2) (ReplayFast.packedGroup 6 0x23720f8c38b11b9070663889f683370e34468411b9b0a36da05cc56302aa3e62045c08b017202142d080b5077207c4152408b8172022c042828106460e442d0811b136a1d9a045c0b90c4a02142d0808b05020ee456880b70f9e1b5c3b38d7d0472066c0cb8a4f03822b2a0cdcd7d0336432410a423987961d4a10ac1c7001e2a1a0cdcd7d050225a434881ef0336070476790c88337071c7a98a04811702e431280850b420a041b483b9075a2b440ee81e5002e066c32080b70dae1d9c3e78d7d1ea617545b686f90116085411c835103de2a1a10ac3ed08321054269846b042a2e42045c59301222b3435f851f0116157c4c446bf883210544b74625901602e42d086250c3e20fa312c80b0172021414085a10dae189424986af8d7e2462312c28106d2189455a86ae907f4414558480b810a0a0454681dd0332168424980b906d22ad436b8767045635f40f7880b150d101e3998ba6851b211c32440b9817229620d0c61512fd02e6042828d02320c8c05c85a10342101c51a854b092a2832146c5a1010a167c05c8a8d072a05ac14681790342124454e8a5c851b0a04568828c817302141ca828106d2168455983b902f226dc05c84910ece02dc0a4872d107e065c195892d10aa077430f88c2907f052439687430b3e05dc08b81111566139c38f8c1b0b620a6c2e881c714322abc06d8d171a1e3154692883f1a4526de04283950b3e05dc08b811107722acc7c380b995a202e2462cfbb21a50bc6399873505e1119e233851e8e43346c0948d4a8cd30c9442a4005838619a400283508bfb023c1c981ed06d2122c55a81830d4a0d421d5c7671afa164c2fe8721118a2c1c2ea8a2b21aa3a945794301810a16840f68369072627c455681830ece1cb414a849104ee0ee421a84f3136e055418083aa8ad309dc1da81c30ad12ab61dc81791566046433a830d1c922b82186c1c50619281e0f681b91056158c5c88f7a89d33a8427483aa8eab19ec33886d90eaa088c3834755872607b41b48a15033226545c885430ba919d613b81ed06d2281a16bc7550cea0b5a360c39304ee0da47a58ab502ee045c36049b787722ab40c18563038626da556cab30232094c18746d78d021b5a532c65d165919a614b81c50cd10bc61788a64897b127c25e4a7b8bda2d62534c3eb0c36147a529c4a504d9283664e8deb124704bc6a848658b9a3a8a3a9c53b15a90c3639a830e842f014c6c28ef503c907c6245849f05020da42cf817902d607c429d81151506146c37a862717762d940298677154d07c614681f1157a43520d0c48b093e0eb414083690b3e05e40b587530a76146c541805317762d945538f871f260894746821701e2068460484e1082a0c323a9c16b0b3e122c1d6828106d20a3418681f1158a1d9a0f8c00103e21d9a186c16b02f20eb414083690e0e07940cc819b037e3e4c186428d955a0a3486a45998a3e146c31f8467894a1ce2152c0b508ce1664140836902322eec5b28767016e1a243e78aa700a22a4453d830f0c8a0a92233c59908ce2b640c14467850204643b3868916f2124c2334599816a0a042cc8ad110ca122c1d683690b3e05e45dd80f30ea62b243b38d7d141a16c48648b6d0e5a148c7c38a690c8a2a423a9c7671afa283459189230ea516662a58a52880f122c1d6828106d2167c0bc811909222d947c98407201616643208645061b0c344f88ae1045516665b28bbb075a0a041b48a91157202cc7c384fb07d601c43dc89f10ade230c2cc440796ca2eec248840700a60fac7c387b913e22b86461876695bb1b6431f830d04552b660bc80b494a72ab4432851f051b0a340f2861b1431265e1f589968ea704fc3a941bd83de01d208dc7671afa1a245bc811b037a1cd45298f5295ab3d4c1f58641085507c62c787330e6a230c50c875705fe07c47a94aaf8b1e14ec24f84df09ba1d44557842d0c823d4c5b681f120e2196a557cd850d320792504c281001206643838e7d03b902e6140800903322abc05c8706936b0a043448b791afa2acc1d68ab5030625a450487a1045243244da819b14752b46140800903322b2a566c28102f225a47e78ed51f5601546fc430d868a07c451d830c8f2712943c94acb8e0e077432081c6837b0c3c0de830c88cf0a043b38d7d0b261a2473c84671caa15942af8abd0a461ccc39a85d5220a066c38341bd852a06f42694aad9b0a2ab2564c41b1d612b16187830d0c3e07341a282971186089a560c7a705b224e255ecfef15592ae67608706956b023c55a4ab78ac60554411c11310452ad60448091150d2ac66be8766955f071c50c4aad943218740f247938e661e4a50cc1e514320772555c1e503ba17cc2d74aa79f0e1ee254dcfcf0d422a6a3cac40b0f292a8628f84a51115281e21a8a07044d2a76009800d177626f254dcb8502392a6687d8518952301440f24a8f802e1c1a43bcc3d186604ec43b4a8d8772021235fc6bf1f411b060f68a3701ae3e240cc8b9100291afe3608e350d7e38ea360c6bd0d8238da544c14b1de12a1e0c183ad13792a160cb899b1d192a0e0c1816b180129f66c28f9f0a3d29e62cf817703ca167c7988fef0a3129de5718f7a94e3347c64e81291aa126d607b811b16e11abe79186af0cee26d2537cb910ced28e61c983690f823d2c1da8ea11d3e01547bd8ed71471)) (q (ReplayFast.packedGroup 6 0x10cc34d8e99196611e4278832f0fd50e061c7863286c31a9c4a9432d8fea0d843d9426b8d36292a11bc381124902160428908846b0ebc349407b8cce09ac03d421b873a1df206bc4970fd9021611a80510ae602142d488410f0e232c1aa821b01ab0c6c4774085865a035c11b823501aa01442b98119010a116c0d1c35506a622f206ac05108e630bc2b985a910762104735878701aa086c73881a288e7014461785730232116e3ba85a90e4e21043c3821b062a3f72196cf6b046b08d4196823702f21df2196c32d046a08dc2b980d708b615cc2d4883b0f4e1c24454445b8e86014446488c10b5220e441d8e610f4e102420a8b4d117d10560a48ab30232101e180824908e50cb60318235880e08d402885730ec20cb2204c8990fb622f211ac0510469101e11b83ad82f223e20e1c797075a10f2042c379156602b405581190b3e0e6c0a4881f051e070c0428a170d0e0ba4571802d0e6a4334166432da14e24d203dc35518560cb403d439584fa1aac57342378ee622dc2d08189046e20e47338f551cc2035c1ca8e3f11d90e561dc83bb047d08de3b985a1031208dc41d8e6b0ec201441ca42378b4208dc0c443b5872e3e0211bc8391cce3d543b080d704fe20ec735883900a208dc1dc823e875b07d412c4005802e00120e1c743028e0de41cb828f06a207cc57181c50386433450b87d68757270c7388976872b259c738894e84230c7c086407b8e1201ec108439182321c9206bc0d712110e2e2d5883b0f4e0e2a1c6c8bf0efe23c21c5c7090efe22aa11bc91d1ce222fa11ac8cb123a0ae44544233846608dc676823519d50c8e191843c834f1c6407781a686d7039c07780148687229c38488c8865743344c943238cb20d42119cdd71b5608cc67c42bf9f0e29b2071c37501c5008e0248022855f0afc15743018722260217fc3550c750bf62f68906854b0f2c40240df8a56037a14ac2fd18090a2e0288912850307b448b4277872e116a086c2770219059e1c0816680471854011427384fa12aa11cc39b0e45012e204804a842f15d41ac85c4828714c449e40e186fe09943d940d78ae616a441c8e6114850356466849d117d023e21d8ca8810b285c1a14031835200c40168342800b07b40024051810a014413b88830b42021402880d701c2050c13b836903da1a0411386651112023c3b0839301aa085c279825314fe22da10bc49f0292167c4ca835105322a246138bb682872ad444440e1810a01442d080e1028609dc08d839306d207b44f88aac8287225445b40e1810a014406b80e1013e1d840a181790eaa19d20a1c4cb116e0e3c0a140e184ee1d841c983691e960ed435486c9086a1a5c50384cb0b521a8c41d88f116a2227206bc08500a209dc44185a10ece1d0c042805101ae03840c182170ad1066e29d8fec81c30e4c0f68369029205e44f88767155a1d0c344819a81af0214028827703da168406b80e10ece1a440c140e1810a014406b85a10ece1d0c248839303da0da41dc848b14720d440708217813e246473288b681c313a47a540d781c2127c0428051072609dc0f683690b4205242cf80d70ece2a3436b872d1afa10d45548b790e1a031c360808921b60eaa06bc0850b3e03840bc8149093e01441c9827706d216843b387430b1e15bc06b8f4b01560b5c33a40d79d421e5c83180d68237001c5328f5081c30214028827711060214028821701aa038408d8d7d06d643243568b9c8237085c2d08183010a014410b80d501c21d0c1c981ed06d2051c2b489f118223cbc51483b90602013c18688c281c328d413b81ed01c21a44482811a842f28d40428051072609dc0f683690b42052406a81790e5a038455989f1052a2ab45d9899481c33dc448c85a7107220ec73087a7169a237c47580e11139066e2fe84348237130445b408b8f3e233a028ca5900a20214045821702350146042808b077205e41ca828506d21684028808501160a1411c811b02f23dc40cd827302d628cc0298ef50cd109ce042859f01160a1408d83b9072a05dc08b819703ba071c31f8854838339ac0e042178772191c1454215842a22da08dca590b4202141b4808b050a08e41ca817902360ee4559811900a214ec323898318022a4454e8b6507d61ccc7248aa680a32acc08c859f0292000454e8b65042e3fbc02890d51f0e0bfa10bc973061e101c0f28aab0e6a2a4c7248add0f9e1a84553411b810a022c11c859f02f2066c7b8849f050a2a3414084b50e4e085c29d86470235085e5468085011608e40bc819b1ee20a14139816b042e28ca139c5a1010a022c1428239072a167c0bc8a8d06d23dc40cd8281096a1c9c79c82a500022a742d3883b0292139c0bb81170a0e09cc0e385d105360d445048f8684e70a140f28a090dca134c4fa80010c1a0a141b486b9073a07ec0f28a090db20f7c0788f8706a208ac2d8829b00ee20543d886ef0bc6193441688570fbe19ac1398f0115810a962cf849f1506294428c8ef514f10a06042808b050a2a3411c859f02f2066c7b8849f0a4a3aa4323849b0e4e046e28e811b03c9066e1c4819a847308e4042808b050a16841dc81830502215436c8a6302aa22ea140c08b010a1d8406a4239810a022c1ca8a9d0ec20a141b483b902f208e436c80d514c622ec1958a5701e508e61dc8761050a215406a4215814e) (q (ReplayFast.packedGroup 6 0x20e440e812f02d60ee41dd836b08423bd428f861b08cd10860b5841b8c5a3fbc0f2436b82d6167c14e83ad013e164c3a1836b14d2119c1f2869908fe11ec34b84310d1a278c23490cd15ae26521b5c29d09260eb2097c1490b3e0a741d68625082e0a1405580ad04ca1684097854a84cb1d0c1b58264840b039c00a412f8a4a0a741d686250516105c14287430b260d9c0bc839b029208c41fd85ab1072207422e83b90776124c20d84210c8a1904097825304921a3452a412f813e0774102894b08d210c423d847d0c1e0fa440b87c3036234e46ce812f18e5124e056865888bb189420b816b050b05242cf8743053a0eb41cd8abf082a05e42d083b90776117424984e91a2a33d414290fb1c2e11dc6868e2e850b07947f7828489d31d0c24f81f90e2e2c9c2278f7e850b345467a85ab17de385c41c847508ee38bc750888b0a32125c14287ec89272afc2c987430b3e0524281854b0872099407789bc88bb0ee414e83ad02f213a422e8493146a0e6c55f84270b2e04d664e8deb026a347a249c59f07760ee41cd8abf0b261d0c0a4850d07d615bc21c8437137a1ab4866819d133612ba22ec39b157e164c3a181490a0e140c28484ff087210dc4de83cf08521914320832b0ba9105e2d084170925108e52786830ba9105e20b862507760ee4211829d075a0e6c55f811706ce10fc1fd84e9146a199c77b841f08ba190433486750cd6199233ac7510ce6266c356825c8cd716ac41c881d1cc2108c14e83ad073618942c9836702f2167c21f814906e6385432f868d21e62b8c23a849705663dc433a866b0036007400f8d0a8ceb288c82d466b88ea44543c48f670c261e62334cc7f1b8635ac00f80bc8ccf18941b3829d075a105c22e87068ccb33f4679869d19d1197e6fe8e250d3a35fa22ec5930e860e6c0a4819d137a07cc7c4835108ba13f6158837288470a741d6839b082e2afc31287430b2605242d08503087210dc2258493137a385421183b909f90ca67b88f450d460ca444e8aa311d513f60dd8e6c882f18943a1841706ce0a741d6841507720eec14e83ad015642942cf829d075a02b42d0849309fa1966055839b029207940f38249033a331a316c59f0a36147c25287af03c913f65348ef708cf119c28d4417853a0eb42d084930846164c1dc83bb03ca094c34684170376385220bc68d0b42124c21184170b261d0c2cf81490d06112c2b784a509fa17540dd862c8c47095c7508e9f0c46412a31dcfd5036918ce0f98f888c4b0a741d685a1122602142fe818a8c0b127c58f45fd8736207c5188995161e26f22f4c65f18c9041e0838958875b133c1d645e381da2c1a2e8cb070566045226bd0f70ba90eb645b80e181c223721d5c3ab137d0a6e37f829a86ff067c4ed40e186fe03841d688a886ff15dc45242658b261c5c593849f04da3b0a107c35504ca083a0e0c1ef1f11038646e88e703820e741bf8f6b097e232c61a80e0897f28d4271905486ff16843b78f6b01c619fc53942858aee15c449e41c19ed60dfc028891306e224742ba80e30c6a0a14446883b11de243426b81c086ff30bc1bf891d119615d413280e3097e3d3c3818a351d52045482a45c7820e275a1bec5350b550a1618d837d06b215d414245c58b5232722d8c3351f5916a6530849c8807327c6cb8403192d168e01983de8b2f03147be457f98722164680813118a115ce3ff871e8ad31a1438988008a9b19547bd44f39ea61eaa22dc45b07e913a638b811489b31a0c70a44cba0de0c4a018c3790b2e3a2c01844c3868a0a4c38544c18b0222e20f4c1e904ca42a225ad12722490f0e2c284de84330d941e14197832e3a3454282190bf1124624883f0881315fc20444ab8b8237b21bbc3770d0a17bc3ab449d9c0638ac2058c9e89370ddc342882a892305d422d447383da0e5c510447199220d3c26c445b8c463fbc12d440984ca0dfc30242e786de0b9a1d7c5e90f79041e29683890e5e041c2a684b481c7038c48442878c061fec3f984c2820f111c0838286871b07cc00a438b942e05821c0c321152d0416083810511610d8e0f983b4850b14b42e241c1851e0c840cb82c515a61f62071c285038215cc071838f0a5a11c439788ef0ae614b42d388410f0e11c439388cb01c209dc46e40e3838215cc04280e3122614b423883438e5e23ba173c197146d038e173828503820214489821b0ae60e043a1834301c622da1a1ce810ae614b42d3883b0f4e0cc6486832f954a22a2173c28503820e0c2b98085122614b423885a70e5e20ec4208e6b0f0e0cbc47883591cfe1c6c3a685c504c60b9a197c9130a5a0a3c48e85730b4e20ec1c18e6b06b21c6c2e287030b8d0a160e088e70c061fec3f98772838323e414281c0850f1cbc1984285810a244c2b98381042305e445b41c184220e3c0e085730a5a169c41c8e6110761e9c40e8761065e0d0a108c38f0ae614b42d388391cc2111c0e085730b4e20ec3d3838d0716102444c8287119907061c781c10a5a15cc2d188391cc2111c40e883b050a084419788ec842314b42b985a310722074730883b04220d8c2d2832f114d0d8e19788e4850b24641b188dc83831d841c781c10a5a15cc2d188391cc2111c47741c1871e0a1429685730b4620ec1b483af063e24740e088a8875f14b445485a511cd0e3e0428912865f) (ReplayFast.packedGroup 6 0x51c51880270ece164c79781a70f820c941c981e503ba081412c868d068a07cc00a805300c61c9c2d588391cc20902031c51f0a96018c51380e684833a643ad838913a908161c98367049a18641a88edb09f9069e1c98367063e33fc1c683b48197009c8174085853a0eb42d0802703062c3c51883250ece0e4c1b38085105236ec0ea81b9019502162d08767053a0eb438a870f010a12bc12d81bb209502162d087670e1e1c54013829d075a060c19280610726069c1028084834f092c0dc8ccc810b095c042834503be0b0c7cc81a70029081638787150b420a741d6848b004e0c941c98367033e0a5453b419f8e2a0a741d6870f033d069e0dc819f810a079209acc9108e20d3c1858306825f07b41d8867104e503be6568c6509ea3262052c5551a6d021612d82570c32412a013c02701c501260fa825c8087354427a8e16804f021414e83ad04fa010c0248887051e009c273829d075a16840c583b90c9605ac05240498086021414e83ad004e139c2d08049031628c447f812f132a438c6d2404987360ee439d897b009205ac6d2899501de069c0ce88330bf209640dd910109ad01261b383950092440409a825704ba1aa47bd8719033e180209ac34506fe412a024c3670d9a12bc12d834503ea187c72d85d48087021414e83ad0736168402180ab015a012413f82411f46048c0c54049853a0eb4021839b015a02ac0248a310b4205e47d18ccd049202140a48371130e2b8c4ca816b142e03442548595026a1dac33e87ab1c2a0aec31f81e0826b28c44c38a1706e236ec50d90cd0c7e0792024c29d075a010c2d0818b077202141b3839d02d6009c35c839b029204d41028049049206ec49691010dda43dc549404989ce27ac2d085451ba235447178da7009209c2102c6cd034b094c0f24135853a0eb404280430b42062c37282648087010c14e83ad010a09f414e83ad0b420214097c371073605e43b587ab0e2a1c3c028c83304ba0e5482540438b42021414e83ad008609fc0c54043810a0a741d680270b42062c1dc8051025e2d8427385a1031627ac1dc85450e761ae42738cf51bd63544719804309ea385c76484911b4e0fec323887b1c5504be14e83ad073601440bb855f0aa616840c583b9010a069424286df0dca1b4c86781e7033a03042374051804e139c04285a103161d841dc829d075a0d9c1cd80a500a21ffc04e82c90e0627ac49f85a7107639ac4548d891239048e5188ccc80b706e402d410d84ee06dc673825a81cf190432285d4817b3b24311825a810b038c2d0876f0776021405e85a1053a0eb419280e71b4a265416787170ecd039e01384e713d616842a28085053a0eb40b9832502f204340a48061017a101c04f836707361d9c39d85930b5620e440e80e7125a0d441a38431086e11f434b8259037613642ea40e78b26027c0a4834503ea092407389951f7e048c1b982c91d9615bc218844b08f6369c6a88e3307ce20d2091cec70e2a433409180d105860772091ca4700c60f82073c19d03b902f60b5808586ce009c273829d075a0e6c2d0832504f602140bb8b610ece1cec2ae80bd0e2e2c9c3ee89930ce617540dd8a0104b502f614e83ad073602140bb8553004e139c192827b16c21cec2d0876706ce10fc2a289eb01ce0d14149825704ba3b240dd8e9f0e160dcc15882b30cc207ac383864907f604d420f865f024600a405e41239c2213d46a640e7853a0eb41cd81770ac2154c2ae802709ce2d8439d85a10ece0524571835101ce06ec70a832b0d06412a073c29d075a032e4ba825a810b0c9414e83ad04f60d9c01384e7073616840528051010a0dfc1cd81490ece1cec3a1871706a20b2473d80e72096048c03181bb15562542052c27b064a0d9c1478b5d036e08ec12d81f30fc22702042c02709ce0a741d6832504f605e41b3839b0ffe0274028802709ce27ac14e83ad0b421d9c04281bb04b61a5c2d5883b0f4e0ca2042c39b02922b8c86682c880c706ec32081e480a30d1406540279226009c042859f0c4a0a741d6806304fe0e6c0a48051015602b4097800103f210dc192816b1b4a2654077819d059e17e438c87111066299c2ea4051810a009c2c6862500c60a741d683670b3e0e6c0a480a5000207e421c8437137a03bc1ec8ec30e321c441ca85d4804f018c14e83ad010a1894028859f04fe16841928261040a02b40b5802704de152c20d8ef50b3109be14e83ad0c4a018c102827f0c8e09961928367151e124a102c62500c60a741d6808506ce05e4559839b157e045c1ca85a104c20c9451a8761127e167c13f8149040a152c1fa8bef19ea385c23a847720b638bc24b86cd0a32079439c824b125908163b0893f0b4e20ec3d3839b00a209fc35c82310c8e09946e88e2b1152081403b826f0c66000c0ce89bc84cb191c1cd8abf0b3e052428384ff0dc60f3c38389bd002e11843194261864a167c13f839b090a1b94369854b0002254420a81e51fde06ec233816b0222433c00a819d0e0d081616c8f131199009e3b08367051e0c7c1c88119082a0c343998acf0ab215ac880802708d9018e1c78063122504be29d8b070c0a0812052c49f07362afc08881170b3e052429d85d1022a18143758ae30e22175413080a480c7018c0a4859f053a0eb43128417050a02ac05682650e8610541b38a350b56))))) (q (q (q (ReplayFast.packedGroup 6 0x33428c859b00590d9e7f78306817b3b241b381d3085a0bdc0d580fd062a272c05e891286cf074c18343639cf217ec7f584c5086e0f7a028c39b00a10d6e223891286ab014c814429f8b060a7a1a7c07306a109e613c8ecc868f07cc867807504ae3a7c750854c866b071457b432b872e132a194c329026e04b46224329996a04c4621431f863e26a2192c61110e90c7e3e380331cdd0c666f18de50802322206ac0d511f10c3629c80bf181a30da041c35501060e82185cd45191204c46f543078806365c20784051c310bd66d18db309ea34ea178c8811bd10b6e2c483768537449c16685f705350a7e331829f13310b5e2fd896a859f0d2c4dd40d78b0605043fa80d70fed0b261c188e08587127c25380f6857700bc6c942b38a1e28742b742b1a02615ba09cc2b10bd204ec09c8c4e8563317c6a381371a050a6e01983e2804f009c29b428b804e271a144c02712bd09fe013898c84f7009c48a40c9804e26aa055c02713dd00b60138900800b06dc5ce8275000a00b413f827b06ea0da419d8f5103da3a341408797051602ac4ca810f0b620a2407a80c902e705cc808818a850f10b4143842884ff066413f428b800a2e7413a802d04f60dd41b4818084ff09fc11442898c4242144118736805b2e74364802c850f14fc893402d84ea00141148199072e3d440f68b9d005a20cc4f883690a86404c14b8a4d05021e5c3b58181132a167425482858b7215ba016c67b179d001613a828100d200b40a38375050a0a1c4158004850b00b43b4817f0ecd00b601683690ed22e74016821f04ea06dc36681e080770e0c01d402d850201a413a81ed050a0a1c113802d01290a1e32e867b000e0012142c275173a0a040db81ed0d422e247c987b9033209fe63585ed03c109ee0f68bc31d29097670b820b1aa108fe419904b04b9086e199909e842f0a0c3408b78838b098c3458203041232fa0a1ca8b165504262e2823f1d361272075d0e304b5038e1ba8f870ac60892070c8b50ba90216013896480b7009c4e940318e5e2562013c02711ce02140758525006215dc071852d122628d42c6849f123a08644e440318a4a00c40a1852d0516038c493835b00b6251429a81091272250c2428eb70e95021607080eb010a1d840e28577214e3d7a108c11d08cd071601881430a5a0a2c0718941124e0d6c29a893912660a2418c82110fc609fa042c0e106da1d0c0758525038a038c2c98913146a1f7424f8085029204642cf856f1fda10dc51f40eb8b4a03aa108c3891cc21d7434d8942838b1504075c031115103860188d10810b40bc018c031004e239a018c0e301c2084418e827b05360aa41c186030fea1fdc3fd8e611cd61fcc27b8727006215d410b8a6b0c6a149438189131802127c08b8ecf20e900c610886030ff61fcc3fa8e6109ee1c9c07080e305360aa413d8031050e244c15880850b5500c607080e304361d3c1088353063a0e7401385a10062180c57d87f50d2e398434684f70e4e09ec07582850566244c86b829b07360aa42cf89bd21b6071405690d5064e3fbc77a81e285670a1c10841c58736043c0e28e970d4a0c4a13dca3504f60842158c59f07a6066a154c0ab161d0a6e31c82108437086c108428586f213ca108c8f904220a6c142857505b623ba14dc8f9112a0382142c8f9050a1d8448e428591f205e407088b70a42292c081889511dd09fe58382a9022900160f6839713e220cc13c81ed072e27c413081c5000a392411340e181c2237213dcc350c0503860708f711149038613d8a5901c2203444b87870c0623e213dc17914b109de1ba85631d2909ce4618aa884e326e4505426fa2021214236426588c63e22130c2791d4d083e19a8f0c831b0634107424d8a9e11e2120cf5d173102f639780bc847f14942d441c1829611ca067c0cf0535022604481c0840b0dd44b481610b22449c11241f58e860b5a0d3c97d01e9067e17a82f08313052c5124025804a0eba0c1c6f3000505960b28c770412246a0b2cd91070e377206bc0d7043104366ab8e3309da3882083c6a70d36236a065d04b0cb502f64fc8446810f1e944774063829a0d8a030c27d13cd016e2ba85771289009e07180610196009c2968913146a03b45838ea8804f018c2ba805b053a0eb413f80270b4e20e4043831f047d021e03180270aea3de44774027804e22da031c05b0ec2032c031852d0a62021448985e313d9018e02d80630196021c14e83ad0b560c7c13f823f1071021e3b0808713da03b42e38913160e23c47aa8e6713d220e41be40878ae214c43b08f7911e1021629a89e880c7016c3b0802712cd01862d080270311016e071805b0b42009c0c1829d075a06241c9836707720eec3b388ff010e28c40768b270e2e1f7427187a30ce6118c2708dbb0526130c2a480e71521016e01385a103120eec2d0806100b6018c013829d075a060c2458a31021a3cbc0d3405b877616843b38061053a0eb41c98027064a060c2458a3100b606e40dd8205161e048c6dd81f52199016e031891313d6016c04f80270b5620e47338165020d016e01380630b420a741d6818314620c943b3812107262c3c05e819f00b636ea031c3bb0b421d9c06584bf053a0eb401380850b421d9c065814700c608161c983671b16094c0dd892d0d1a108a031c29d075a02142d080610196) (ReplayFast.packedGroup 6 0x18479f8b9117320b0434a428b802e17fc01a81cd03923fbc0e58221036e09843c68251049608c420983fb0c5601641f1827b12323e6c03086a907f23cfc4bd8189035209dc0fd80f110ee0a2c3b2822c8517213c25542618822095a110cfef082207240e682a904a6088412bc6ed0d5d0886315908304ae449c22f82a90492093c00b803516363fbc20981cb0bfe18ac14582d70aba098414881a9044229ba148c291055e3e6216bc45f089e005c2b784a50cee1ddc157812a85a70fe409c89e28553095c89381cb002e00d458d862b0bfe3614154828905a6113c16b8845016a167c42f856f138a06a216bc62b21050b4e2ff8fef04ae449c15482890822104c31590831b0a18ac02c87d1059b029451e846d0a3a10dc51d42a99b0a18ac154811321050aa601a8b1b04ae449c00b8fef082218ac02c801500d20a24401908305171434289826c8513161c13d4257802e00d40f58257098e0a24062826085133fbc2088413039606f2130cb1b00b20054038827b027215ba0dec1bd0615095e7f78413039604ac00b8035163618ac7f7841303d601640b5826104ad07ae2c2827a825704ac0f5427984420c0a12bc4df225a095a130c49f2105095e77384c482c30dc41578160827318ac02c8848825704ac09c420191f20c7447341eb82721ff4096813118a5075638688f6839f04c43ca8d4a837b06f409d8922838b29c40e2812d026e318a0e2cd1f1a0a04c462a4109821210bc481412b8256267a0decc9d0266318a0d2ce5305ae0f7a0cec565094e06f400a418f889207e20c5c01f0bba1034891417d9d92420c12b412f87ce240a046c34312250076097808d08c61a0400e8903090a05f413d817b1dc2431a0bec285011a19f42df876a825f0a14046846308a6119433e801d120612140a4859f015a18f429e876a815b19e40c79100811b05f40468ec9003a240c242839b04f61674041812f02ee02b41aa82611f7e16fc4ee412f873604bc02b87c1205209e2046c01d120612141cd827d0c8e1bb4142818b055202342fe89bd064e06920c5c17d003a240c323828503160074481853d0b0e12140a4819d085e0fdc2288844833b0fac2cf81490b0e14f4318894d085e0ba41e684510a1a0ac20c7d01317cd05f600e890304f6191c24285bf038d04be48887ff0125045e29f827a81df0f040778cc10406334a077c20104123602028ca532201007613d85bf04f6045c243817d064e167413e8051015a0fec0b5801d01de3bd47f78fcb0c4e18c44ca819d03c103be28f84670c360c1a00ec05104f605ac243817b022e05f41cd8327053a0524097827d015a0fec11883f312261cec18381d303b21b6436686610a5e03bc17a81c503d600745618165031e1edc35a9141070a389a0e2c73b05c9045e08b827b02fa035208bc11100a205ac13d85bf06150446243827a80a301441fd827d0922244c13d84870e760d0c1f38e2080a309f40ea827b02fa03542438587072a0e6c55f811707f6116c088859f0292073c3218051202612942b78439002a085c18c8db908c20f64060826d038a232a142c17d04f507561cd8abf022e0fec22d827b039e074c366825a839f121c2df8306838f10b4183890282cf09b472941638de200920aec42905a6240a09ac1351205056e1df890281b701c450940bd86e20e2a051c4510aad025608c8ab31306269c6004055870615e43fa8e61063a1f34367805502cd01d61ec90da80ab03f4393883d122501261948cb8805b02f40e982f700aa0dcc0e381cf039600b4216842f0a26143402483490e86156419d856b069a404c2fb83cd07a20f542fd866d00ea3b5408e82cd012e3b9405180db118e233445e870515bd01d608890db132a01d404c808382f609ea036c92100ce1314737404985ee01540368ed504f6074c016842d02c602f42868513085e012423083b903021b54193404983a600b421680bd00da0bdc02a811d1e5e3b5413d851306e6072c0e781c701061154009858b1ee6278c199804881072a6c0ae809702b6278c0338aa880db09ec17b81d3005a10b40b180bd0a1a144c217817b0512020c4a6809500da0a12041c0bd005a074c217842d0a26143417b816304f60a2402a8373038e3edc0e780830bee05ac0be81d505162cfc769868e851717dc0ea875f0d2626141934083817a00b40e9842f085a144c28682f702c609ec144805506e6071c7db81cf0106002c0b580490509020e17b805506e6072c0e78229017a00b40e9842f085a144c286816304f60a240e3817b02223edc18a90db132a0d1c867817d0ebe1a5c484808311f20d5c57d4083924e22ac44f838301050a261e7858708c209b440190da82c705247e78b1a809310f432a8048805b074c1b3802c82870f7c48583dc805b3fbc01680bd02860c540b180bf02fa0db20b1c143051206ac07e83150e4e0a2c0b187e50ff205f44e888f285170bdc4e5414385120bdc02a80bd035603f41b587270516050c4ab428b862a058c3f387e50f6a1fe459583b913a2256a144c2f700aa0dcc0e580bd035603f418a83791f9e04741b580130e4e0a24145891f06fa24c2145c17f064e2db47a0428985120a2c1bec9471ea90de6792802c86e702f40e982f700aa0c5458a862b0c520c1c1b5859f0a32127c1dc836d805a05ec4ec893907060edc4f0436b823a)) (q (ReplayFast.packedGroup 6 0x13ac24a80bf1225012e0208265004e08e463c84c9003632041148265047231e42648c47041a17c447e8c830c1e012c4c786490c3e31bc6c7804d0f6e1ad434f81b0809723f4641827f0992311c2f8848707be0e9c005800908ee05ec0588c4c8083009c00d8c7b055236fc2648cc90082186c17e88fd03a637240778dcb1b1e36642f2864d0f6e1844175884305a21bbc39c4041855236fc2f8801b1b9e012c36d88e9097212b40198d130c92173c02081631b99012e1548dbf099208a407785c104fd010622b9076804f31f41328dc4803f18743728124803731a400d8d2d05d204c46b5401b98d20ba46b58137027634246b1801b004e007a00dcc6900d6359c0258d65003635b41748d6b09ce13ac6ba861b045e35cc0a7880710d20c1c090873d0dde179c14e857302f2305a013c06b1ace006c6b681d31abe185c634804105d235ac0258d6505520abc40788131d763ba40a780271ae612b415e8a04803f0ba46b58c6900d6359c00d8d6d03a6357c30b80410096359400f82a90aa22c5c02b8cbd013a110c6b785ed018e3c6c27382af102e1e4408f40c780d6359c00d8d6d03a6357c30b8c6900820ba46b5804b1aca0aa4168830705f60abc6ba880f10263aec774882f029e009c3988d73095a1bbc40c40c59df60aba04ec2e91ad631a40258d65055201ac2138073121101ae1748d6b18d2012c6b282a9003635b420c800280af031401584db002a01ac15582e51651012e00d8d6d18d20ba46b5804b003635b420f80028097099487d8d668037015c02580c710a6006c04e40c780ae031c63482e91ad608ac0258a810bb235bc22b8002818f31a41748d6b045618bc304860b1ace357c208802d03cd006e63482e91ad608ac1e5801b00320c34684409d8622012c63482e91ad608ac04e8d5f18d20ba46b5813b1ac601cc016409d98d20ba46b5822b007e047a02bc04b087e31a41748d6b0456359418c801f0bba3d6475582c0809731a41748d6b045618bc04e8d650856007c18c8f59009614544268d731a123aec16a84ad00ae357c01f818a80af31a41748d6b02de015c2a88b1705ee3bac15e8f1b1b0a031c2cf839b17ae03d428682b502b201b218cc62f05d231a46b5822b0856181c79f8d74813b31a41748d6b013a03e409b8d08813b31a41748d6b1ae6176c04e816f8276358a04ec16f1ace015c63482e91ad608ac208802d1abe00fc3058a811096214435a8ee9036604dc1688d0900663c6c76a84e7004e12b4041809c82df31a41748d6b0456154458b80410c1204dc09d8d091ac62a0442588530d6a3d9c188839f055e35d427383070f822024488812119ca357c0b780451ae23d1c08f821300320c368118cbc860f0ba46b584eb09da0c1c6ba430b8b3607e2183c2fb1a590c0e2de827a8603217417084e485d30ba413d42f582aa2cda178c00907c10ba62de800285cb0bcc15542e390d60b8c6f384f51bed0b8e27682f085af1d9413d425d8b8216fc12e42d3a0320f0c3108fea859f193401141878b0a061a160c3fb0789009e1fd8026855f0fec1f4405f80be240a154c40b12050a46206890280bb0174481428b8a5e240a13cc52912050996202890284c31004481425787fe240a11cc3fd120508ae207890282fb3b8c0be4221869a0b3a10fc59b061907562c781d4808b011419242198ebe09ea0ffc21b03fd07de2c1821883eb1a240fa41c380e2070a0e4cf65021105867f6849f153104e6299890280e7120c13d406d864615ba030c5c1038d016649b8326806b18ac2ff8035039a2c6c0e480171fde10440b0825700b2088413d8f9b0272104c0308d8503ee0f8c03686510baa0fe421e87930e6601cc388907904f206a2036c06d0add07de7cd83f90356175421b89e3002a07dc132808e83571e4c3998f5d20f210e42e141618c56058403086b682c3058413d81390bfe00d47cd801716363fbc20880611b0a08843158059086e193c32b90f308da0fe42538ab309a626e43bb83010301058613d81390bfe00d47cd8b1b00c218ac02c83e30d6e43cc036c49f07f10186030806d0d922cfa036c017006a2c6c110806102c218ac02c827b027206ac11180990fe201b41fc41ab8bfe00d400b81c9044201840b083e3036e18ac02c81ab043e004c0f98239095e0fe411588ff030108ae0f984af006a004c11c827b0bfe0f8c08e883d0e4e23e447782e311cd087e13d81390bfe00d47cd801716360884030816107c6016400a84a3200e15ba0b0c62b00b2118c227845f0c6609ec169801480c309ec03086b90bfe00d40e68b1b03923fbc130862b00b23e6c09c816107c60fe424f90f30d5905867f781cd039208841308251049601640b0801711aa2c3c091877682c318ac02c83f9027217fc01a8f9b002e2c6c7f7841300c21ae40e681c9039608841308251049605843bb82af043e15bc286812a843f10dc35641618112134c4de89e308a210d40c040618bfe00d40e68b1b03923fbc110826104a2092c030821f04f624647cd81390eca05dc0c0816103520dd4115421f80c2005c2ff8035039a2c6c0e48fef03960984128824b0826016409582af0352087c544856301e1018600b8035039a2c6c0e48fef036e09843c6828b00c2118428689fc80c300d47f783cb0bfe07340e4822104c2094412580591f1209ec48c80150ebe) (q (ReplayFast.packedGroup 6 0x11e484836510e22214430881b10fa207473086630b0205042198e3f0d360a7c74c8613101a21e422287ed0d8611e403c825709e2011c0548811055d03ee2de815c816308a446540ab825232ea036c28b027901160588eb4807f001c2d74039824a01b2014c5871005008e6f18deb05523222003c5f10bda190c3228213000e07447f78137032e05a468680230d7a16fc0554023829e328a003c5f30426000c00385f10bda17bc32186450b92008c6f78e051c7a36a401490fd0f6e1ad401c8fcb19ee3a7c0224039842617b401185f10c8a05a2011c6431d3e17cc1098003000e17c42f786450b92175c01c8fcb1eca0fd487d811f09ce008c01f80fb008a33bc67c83b319c503ee6ce8dad18e636ac69c82a91b4e17846d7860d05be0a82022c045194637c439f82a91c821784717403f9b3e381c0228cf080471f1477f8193028a1f1477f819103f6064c6c7803f1be636746448df119de3514154864d047a008c6f585e11be900fe151824719b6348c0aa8ee0807317cc00385f10bde191401c87c51dfe046a01cc0070be2191401f803901f500fe0fc8c728073065c0c28c971c3a00fc39f8611036600e483482d102f2353a0c2c197009a20c4742872b05a200e4494850918c609846a541798a1224a20a2cf951bc504de0bc8dc08237000c08f813721fa03ee6f18de504c23222025c333096100de30a8300800f001c2e081fd000f012c0e985f30be217b432186450006047c003816901f61edc35a818a800f046c00385f10b6a00dc07ac721191d00de08d83e5000e14942f686450b92051401b80f50252348201bc1d3023616d40a280070be617c408f8003009617bc32285d701f6080c3df8f07006e0f2425685470a0a065425d8184832b343c68281a11a49051608d80070be6000c02585ed0bde32846528c5504060a9c25d80370329046e2f985f1023e000c02581d30bda17bc32285cd0bae06b408d81451942327407d84b30f7e3c1c1e48037806e09ea0a2c1ad032e0aa46d38e2d01f61edc35a91411c5e090c67a8867028a0b4430a888b1c6506b60cb8e011c0a323c6cf80fb04061edc35a91411c0e090c67881450c2a04e47058d87039d065e0cb8e01191e09946fd4197832e0aa41308e16832f325c11c8c9c800f001c2f98003009617c408f86450bda05a407d87b70d6a065a0b4c1691c09065e02581d30be2190c322818b8316191432185f10096074c02e81f92282053c4fd8231036206b430a82d1032e00e20fccd9f04c236820cbc5cd2282222c0a7c14f1c0d062e6478c9718e6062c1c2823113f5001e32284cd0b6a17c42f686450b92001c2358f6507ea178413d883d05e9001e3228001032e17cc0ed85ed0bde190c19c834b000e1d5c11382c6832f19142e585c9032d012e2f881db0c8a084c0258dd11b8217bc6ec81790b6a34fc2eb86430bda074c6ea85c90bc23f2c6ed8d0d03f1084e3228643211d07f63218ada83f3366c11982cf1bad063e422882682df23e446e82691231046e65282a91c6100de21f81d303b617cc2f686430c8a123c001816f03f619b408d8a7b006e1edc35a82db031e07e40fe818b13f620ac002836906de0c9a0fec5cb0b923d941fa90fb001e10f4280886d038907e62f885cb0b92012c6e88c7d04c237140cbcf6507ea3314280418f8c8a190c0ed81d302de0b6c53d843f091e17242c585850d420fd40bc86450c8610fc24785ef0be217240ed8a7b0d420fd409b85f3000607ec01b87b70d6a074c2f6818b13f620ac1b789e48317062c64b8c73215e328a0c5c261029e45046d0416f8be610fc247815b0be217b42f785c902de110c0c58763108e25ac04c8333066e3a7c665825904cd062e21f82c682f331f41308dc482df05a47b283f50f8e2cc40c188c682d3386c1308ca082c7168c109810d8b92043400783f48137042404d846a82bf34741538e1e82b3378c64482911bd9026e75e86510135053e1308e1c827716fc08441379c3e32941308e08824f049c707822b1c25049e14882a91c8504961a7856e823f000c7a18029191d04362e583d7087903d67168e1b0e92354a077c04b1ba103860fe819681b7120c29f80c987960422063c33320d9030e72480e08163122413d409d893e0882042c5c1021101ae2c288c51cdd010e086804309de13ac6a7401d80d202cc00e80b080af118c02b405b99aa31241158cd680af1b6408440419cde049c1e140399c1638841308ca6803f161424f8c3701b615ba00dc0411eca01040358057003643ec00f857f0c3a030c02d861d07ea00246958c790bd600a47f78c6f21f631746408a11141e003c2e585ef190a12cc0428039013a321c422815f166d027625982e10c2a1bc4431886f1d763e3443f907b079102166408a7b188e08344c5405b8c3a0fd40048d2b21f6016a01cc44d0879007e020806b007243ec00f805b855204c469e40398c3a3fbc87d90d9141e284402d85110072021404e8ab302ee2db439c83a90f8e07543b5409da1b22844507861d07ea003c7f7809d108a1614246409d989a3d1c12d8214810b127c7bf81f90bde1bd421b8a931d4900e60c7803880b731bc62e8c4d1802321c41e82e1010a016c053832b019101ae02090fb0ab5015e020861d02d1012e63e82a91b810106013804104ca08e463c804b0db623a422b82fd190e) (ReplayFast.packedGroup 6 0x49c1818e04823738e41158ca6822304440bc404f933a27cc4bc4041825607ac24f856f00e2013c2e183630fd20102080c9a7030903fe3788036815302a407f81010c7502a63bd87790f961e6c0da8103015104366bb8326807f06440ca89090f52062c784803f0322065464e8e1719aa000c7178e2d041a179430788cb04521b9c0e8811b1b4e38cc0ed82eb05ba37aa03cc079029e3bd203cc1fb135a000424f812b03d601e42b7810d07be168c004818683f73cf41ed83dd0b9202040e341f9851604bc70b41b9954206e2065c5d51066032a0fac12b0a1e18dc1659127029a3c5a0c3c1eb030e01e400589fe83cf07d40d481e5850600d20a6c289029a3a4a0d9c49f036500d60f2803503cd07d60f181e704fa36120f6c12b098900a6014827a8137026c13d41cf85a609ea0e0cf8504f5036e06d827a8377097413d41b9878e09ea0c3c18704f506ce80c827a83630c2c13d4041808209ea035c06b04f5015602a827a835b3fec13d4143828609ea0d3c31f04f506964d1827a83431bf413d4185907a09ea0bec2a504f505ee36a827a82bb0d0413d40bf817e09ea0acc7c704f50506737827a826f3dcc13d41359f9209ea095c59b04f5048629c827a820b14f413d40fb8b3a09ea07bc76304f503ae2dc827a81c716dc13d40d98b6609ea067c58b04f5033613d85c3026d02ee5f182408173107413d40af8b920f8200fc7470e862c2a002c27b000a162c2be81b70372007c3a780af0b3602e43d785d30e8a02ec0668539031203da066c27b000a06e40db817b003e02bc05c87af01763b5425281bb16da09d42be83c7019a038c07b80350f8d033613d8005036e007c05780b90f5e1d142e9859b0e9e162c0c440bb84f61d142e9859b0e9e0dd42c58f730312158a05cc27b015e166c00f874f000a06e40db857d06ea05ec05c80bb1ee6158c2538519019a09ec0dd82751c9219b418b8fef09122362066c27b06ea3dcc2b1859b0b16174c3a28188817709ec2cd8ed5030902e613d80af003e1d7c00281b90afa0dd429c80bb0d2a2e642b180f71ee502be13d801f000a06dc0bf837502f60c140578a1503960484489822d020902be13d8005003e0c140bd81b7024206e40bf83750ac602e419380ae817309ec3af80b9017706ec13a8e4915520734415827b106616ec37640b989520a64380824501a102be7e8812a803f09ec00281bb037206dc2be817f06ea07b40bd8147045a0c9c05780b90aca159c1a8824f057e129c06684a90e82007a05cc27b02f605fc13a8005036e06ec0dc857d019e1cec43280b9017614e429e83e102f203ea05cc27b000a06dc0bd817f04ea06e40dd80cf0f5e1d1439d859b0ba6162c05c851b1daa04744b48188817300140db873b02fe09d4057832703720dd428b8135032202e451b81cd0211033e13d8327045a0dd406781211daa04742cd8f7312d2036428c813501d61da209ac0350d32079a075c27b0e8625a42cd858b097a1e840c440d984f614e429e85070b7a43140bc815c819f09ec00f859b0a3a148c29e8abc815f09ec00281b702fe0c9c11681bb037209d41ba81ed02f6162c0a3833d0692033c14a80af15123b7c0a08563034e0d1c41e80711d9216b409a40af84f60dd40bd8f7312d2158c14c8739003e166c28e883d0b7a14f4057817902b1007e0828912800b00140bf832701b203ac323817f003e1da2075c27b000a05fc19380d904ea007c1ba81ed02f603ac55582591ce61b640be40eb84f600140ca817f064e04ac13a83751ee62aac075414584f6166c2c58147078e05142b74185858614720becfd11d2902be49091271551007e0ca827b003e00140bf8327045a277c1ba817b0b16051c09a859b015e0ddc2be827503ba05f40c280bf093e186c39c8b6d03aa21cc4b5811d001e07d20c2c27b0b360dd47d58f730446200459188e282fb09ec2cd8137025630dc07b41359226048439d82e2815f09ec2cd87430b16051c09a80af017e3e14159800f1ced007e13d800502fe0c9c3af801f0d32036200fc00502fe0c9c00f861d01b1007e13d801f000a05fc4ef817b032a15f4193822d02fa244c090873b020b0d0c0828d4882fb09ec3a1858b0b360fb40be87a1031228a209dc13b04f505f613d859b0e86162c0a38569093e0754869856f0baa10ec76740d984ea079200fc27b000a05fc193822d13be1d7c00f80d9051a061206cc27b003e0c9c116875f0c3a061200fc27b06ea02bc36e81a4800b09ec00281c1072e051c0f6872d13be0dd44f88b9d0afa0a0413a849b01b2007c3d080af145216fc2ea80530c3204d200fc27b038215f41408b9d13be09d41ba875f0e86051c0f6839713e2007c0be8ce7061e06c40d68375034106c60ec861904e5068613d81a10dd106b613d837501c607640d0c5c104f6057414381a481b309ec1ba804f0ee21ee451480d9043d04ee2e0813a832b16fc13d4135885604d20c8c5c104f50216042827a800b05fc002874f0ed1062e13d85bf00c3018413d401f84f6166c29c801e830b123c0ac417f82fe09ea0bcc0070c91009e63e8dd10456009c7b28dd282d307846c281c6829f00246c9414580a63b9a0a0c57d0372005209ec4990a56087209bc4a7078d047e1158c7c811f00fc36c808f1525046e0038ea480f32fc45fa822b143d011e02382d71231)))) (q (q (ReplayFast.packedGroup 6 0x2477a810b01fa016c0b1891304f206ea02dc0d9095a003c79e8d2b1c460b5c42d8217018218fc32190130322014402d81db0306232a02dc0d9095a003c79e80071a56042c16b81810232016c10c863f0c86404c42d805100660024006819103ea06540a1405b85ae0c9c116805a82170b5c256800f1e7a388c085807f832210dc337807e82170364003818110b612b40078d2b0066388c0608f3d0c7e190c80981911526042c149810d058a0b2c19986f702ee09b45b2827d01090436256800f1e7a34ac10b8e23018206440ed88cb027206540eb410b81b2003c54980070302216c2568e2301823cf431f86432026064408581db03a60c9c1cc829706261bec1368084821703640038181095a003c695805b045a0e6414b81770c962d9202dc4ad001e34ac01980070322042c68b400f83163fbc256813b018206bc0f1814f03c2003c2e483e1005e0a0c0c886e1032a0064001805b041a232a007c007030212b406083f51f96003c0048b37156639e408689bc800f08640034105820a297a088c07306bd015e1cb805680eb127c03a4101820201b207fc27d047d0316144826e809b013406240cd8026033207dc19111b10256090809481d3041458a40e58c8e28b2067c64721c902e608b80e481530a2472a408783221bb203ec121036501b609081c080c71a0409a4057836e0dc41c08321051e018c07485c2800f001c04188b6800f001c0bf84cf008f243447c891d0bea0d644738237010d01060c88196800f03640678147032201b4090849f043226c403e800700ae1a04227809a800f03640368041028e000403e8121019e127c4d8843702fe020c023800721f6058451f80fa808f03640c8849f024205fc0a3804707ae0f64230814b11fe0c9c0f3407d80da04840c8807900da048402080cf093e086400381a700fa055408884dc80fb036409088ff0fa60582020c1910242062c095863f000e1b3437386d9008201f4054404181b204840e0849f01720644000817f0106051c1ec84610296010447f80d5064e03fa036c1911226058c145819500da385a01fc18b0db2064401f4129832204a4084406d83220654489817f0106082c0e280d301da23e4100806d116d059e2fa87cd12c5047e65b8cb5026632e2081c28b1c6503ee0c080ef01da0c9c0c881bc81df06440e240d78dc200d2065c8ef020622da029d0fb1dea014c02e40bd841605d402e40a78aca032a04bc0cf017900ee0c8821911f222a448e8383076e1db4050803b121a07ac1af80d7121101d607d814d00e9019645980a711a5017e2b5856d0aca118404b802f208d006e00d819101dd006e07d814900663fbc08f8d9321f63bd47b2861d1a5617c40c2828500a62acc24f901302ce019423080d5003607646dc401b83ba006c02f411f8322047a0a5c289100611b42e182cd0e6a41e205dc14b1c9219ec33880ba818b185c0624179924e07a449740ff9bca03fc6f8412585de0492015c02b1e2a024a0b2c109006a071a01fc07d007d058e0978912828702fc05c8e23014904c614485d5086e09ba08fc11f1ba504b680983cd000104ae2138196823f047c6e841299e120782065c4a5019501e60848079038d049e0958210822300bc86540ff88ee33ba071c8f51212232c46e890f067e228a055c283129d012619480490156312a018c0310591035e22080d6816307ac0fb405f8452017a054cf09010b060c058408199aa33441328c4880ff0a24236407d832e0aec0e3405f82ca232a02ec0fb02ed011e0908084807b10dc21c85d507de005201bc28f056e393454b40259152011c48e40218ca21a4a00cc0190322008413281951c59006600c81911c3500860c88ca0803300640c8819519420aa47164019807a009402e803700be01f47f78db5004202043c785e11ab601fc42e87c51dfe02a409584fb024204a423080c11a52337c6ca878b0032175c2e4819307ea0a7450240a981021e3c6ad814f09a204a469440819fde36d414480211c8638d4224806500fe0204105891309de356a040c615004204ac2b7850d1ab60b8442e87c9105e04a44318d292222392a03ec05f007a009402e803700423d9477a90fb001234ac09081b1089238b40988d5280bf0094709861d007a0444702403d804a0174010803d1c263814372848e807b26b409580a90286002c00483f5007a17241ed84c5034d017660e8bc50be201f201bc025192a32bc2f8861d006e02041ef40378be228bc0108f651dea00241f081b108923282012c021006e3254517805d195632840128cb12222316407182890892019403f805f025615bc286812d18cd038e2fd89cf07be002c00489ad007a07b2012cca1145e0084012807f0a220194313882701520fd4004814280cb0a24224818e804b01746558ca1145e00843788025051211247f78c7500be139c095856f0a1a03fc633405f9226082c2778c66804b28bc0108f0918da25b4256802518b226b409580a880bb0c0c6504037832a049c115805d00be38b4032812b181e00847f78db1006e02a40a18d2700160024094803d01c63c3c6ac40a982c63d2201bc12b09ce08ac7168c0f00420a24224856f108a143403f8d59006e04a43788d272222391a032c2b71b62182c10589ad02ea3a446ac845919fa391466e823d00ca02a20a7c3f307e2172417841278c5e) (ReplayFast.packedGroup 6 0x191c24f80210ade006c0ac86d1003e021a019c0d905ae216c0ca80eb000206ac06240238022000c05a801100060064034800d032a000432381910046127c2528033007f00e401ec109007712d40004039832a00043238060806700043238191005203143648996804f004400c8013001603c40ca80ee80470364041801100060064009800b02e205ac1c080f100d2003416b885b032a03ac10c80010ade146c28e8745027e1aec1f5806b018a0e9c0718527148212dc53a4019806e02ca006c03700e202ca001c011006e06dc0018071001a006400a400d81b2000c2b28431036e0e5c008809f032a0004323800d019a044c1f283eb0a3a070c39387332202021c34b84810eb1000e06c81b701d60004323800313c6005c0f04003836e0e5c008803705ae065400086470322006400a899503e6060412c86970d921aac013827702120044034819100520b4404f84e70432000432380210bf6449c89281df06422f5c0c180030046057c02689e51b59008e41b89488033065400086470322002c3dd810880230654000864703220424008839500320084011808304320b5c01e402781b20b5c42d80eb014e0ac2010c0d905ae216c075800107a2127c158401981b2004401086a90046020c01b819501d60b5c00086470aca15ac01d8039003210f40c4800b023a009c28e803307c600d40e780ed064d00f602388b6807303642b585650022008401182d710b6065407582190002191c0c88057072e06dc11d80c7068a00e406d86950f262684419403b81b215ac2b2801100460654000864703221094838851b0076015c14087771f8500ee06c856b0022008435483950046020c01b819501d600640c48126806f0654000864703220fb40e340198002191c0088023161e1d3c01081950322006408482d70002191c78e83cf079a025c0d48b9480332c3c3a7856b0d920b5c128824b02460c9c0198f1d0eee0062019c195008a0002010c0110046065400086470322021c08480d9072a0b5c42d80eb0bee404c02880210ade127c25283e3124203fc0198333026d008610c8067004200be1738004802300040c88647032a04240008647032203a406c80110d2e000432380870bee008c0418215006e00bc16b885b01d608640c88051007615bc24f84a5124234c40bd89e519f500ee2fb8067200e00840f78204806f00040c890130d8e0fac54a402f81b2000432380110d2e021c2fb802301060b5c42d80eb03223f440198157005e00dc01d83e3089e03a4056403b81b217dc16b885b01d6086400083cb093e08d201bc0d90002191c04385f701d60394112809d07c500be000864700221a5c0438023005e036400b803305ae216c00086470322097c60f81a5224e03a4028402d81b2005c16b885b01d6017c4f1856f1372127c8934027832a0474432907880230364011819501d60004323819101d2071c08483ed006a009c1ba802d005e26940f0816905f20bb43c28ab71fda07fc05d8011026d00be06c802306ea00b40008647032a06440e38109006a0fb416b885b0332072c2ff8059156e067c0ce851c805b03640008647032a06440e38109006a0b5c42d80eb0a1a00b40f08b8100b2005c17981250b85009e01180830002191c0ca8191038e042401a83150432009c6178afa804f0b5c4598065106d008e16b81950002191c0c881c7021200d418a803a803700043a281050cd9006616b88cb01aa0cd2008c0f905363c9a007c0d9055900261cc805c800f0eec13e828312ba253c4a9840912cd000616b800101aa06540c88009062a001c0c08095122608041cc803703f100060ca80110036062c06c8011003600642b281910012216c0038181000202544898399001e1b640118041029a10dc1ec84611526043c042829703b207341844023851600fa00dc009000e060404a8399017900660048007030202541cc80bd01b200240f5885b136212840038181012a003c0c8812b0316190c31f86d90d9a023c00c80c314b6232c01382090101004606c80090002001c0c0800f0322065400888650e76006c61b812b031601d436c8f091d0e021200dc0d90002216c00481eb00221cec24f856f10ca1c9c0ca8219000e06040078d870c4e04045b6805d0282069c0ae80a306f6086c00d80191196081c3ad82c9111e227c0d088fa8023036400481950002001c0c08011017e29440c28ef5001e06440848075006a00b4094401183220654489808d0022010c0c88f65023638ca008c08d02c60644003818102da02f4710400980122432007c3bb001e001c0c0400f8dce062c0ca800f104e02f41cc891303220234081400f81060a0c00780991dc203641dd885b032a1b9c0008061027611841fa802f093e02ba007c0d901060eec42d827d0506064400881eb0242127c10c89b1001e026c2b5809500ea25c428e872704320eec141826311961eb43d9889f11f61d6c058888e802309f41dd82830012232c46b89f311e9003e0c881210dce01e2004c00900b606440ca81968013016c0c88009032a0722004c00900b6003c00384ad03223bd487d8b371212056c07a400981b2016c0078643000e12b40c882891dea43ec0088009166e0304235889b035a3b842b6803d0506086416b8195030214740d580531d7e012c45081d9045a008a060c6d9001d016e00784ad1a56)) (q (ReplayFast.packedGroup 5 0x1a5c3fb8e6b11ce177c06f893d0022197439480c912750046006800b0002191c07d8087125e0a0c0088927081224ea009c2d70401001e16b82010106002c00683590006244c1c180010c8e194c57d83a112aa1a5c3fb81671cd6001c06d8960800f003400582190002191c00387290cba021a006c2191239000e001800b85ae23e2001c003001609f41418219135e27cc4c8400b8006098c1ac800b07060e8c3fa8e6704fa08540f8827d04c602ac41289528017003400b831506b2000c13e828304c60b5c041800b002600645598971045a0e8c55d87f50fee1c0c73087a70faa005403b802b05b20b2c493818d125d005600082d7000609f400c8ab312e21b8401b8195032204d401483cf002a18c4393875a8033000c370827d006e064400d400b8106003400b8315000609f4141819504320b5c04c831b01c60e9c00e8ab302320e6404f8019153a002c079817901ba047a00ec283074e09f413182d7003d003600b800304fa0a0c13182d7003a020c008831b074e003400fc971139a1304499400d81b2000c14180830022026424f827d05ae216c0ca80eb1566046400681730a4e04cc522401d802e0c541ac800304fa0a0c131803704320b5c0c08383003a0e8c3fb831b063a39ac02783ab01da23fc147837100fa00b4162401d80061b8401b8001017209c200dc7d10052006200bc00304c60e943fa8e6104fa290a009c27d0506160c2bd892713e624aa008c6e1050606540008647032205f45058439129a024a001c01100061f0406c80170106004c24f800300220654000806d03360fdc0a2401781b2004c24f800300220b5c42d8001030205ac036819b07d60fdc5b6873902e604542e98bbe8027036400b8011006e000c009801d0f820b5c42d81950002191c0c880e9038e042401a80cf025a0f3419380510262021c01480a517b60a4c12a806f002a0aac06840178026004401b8003003a01fc3e0819505ae000432380e500c61b2c0dc805903c9004e00180110f8200dc0ca80010c8e06440098a7d007d004e00880030f82065400086470322004c129803d0371004e00180110f820b5c42d81950002191c0c8808700720fac08480d7007617dc1938249049e404c15581c480070044001800d0032002c0348023037e00cc00980371dfa02d401c8083002e1294285801b074e392455382290396083a00dc00300220064005801b00d2004c05a808301e63bf40ca8048802f036400880030032004c00d800b016a020c0798efd001a008c16b885b032a03ac2b7851d06920cec00b82f9058a009a00dc0d90022000c0068019001601a401181bf00660b5c42d80eb0002) (q (ReplayFast.packedGroup 4 0x1a6c3a181490026002c04f8001000a004c003839d119626cc344808903222924001800f001202dc11683271be1000e07e90db021e244c046800280170e0c00587ef122610c40d84005801a000400980071232005c17f8001003200140838015063a022c4574019834622b402a88bc802f001c44680168027004c00380178002246417f88ca802b000448c80150d662bec1a988ce802b22bc1a98afa802700040098015020e22dc10a8836802b001c1ce8181012200ba009c001000e020c48c8b43111e1e9c198800680231c74003400d8f3a001a005c12f16861a6c449878308fd001e00388f9050a22dc44a84ce800f23e40008919050a22dc065826a800704bc12684f88003002c00683590006244c1c1801101060004131827d158e1fd47338e6109aa0d843ae4001800e0654000864703220592003c0110106001c005800d06b2000c48983150642194c018401180160e0c003800d0002191c45480110d2e004c4658283010e1974050831501c1004e00688a90016000c48981950002191c0c882b912120444486813d077a10ba008c00d1152160c00583590706001c0ca80010eba223c73087a71cd60cb43588a9f02a6362450180d30e06197445083a70222262a003c00b001a0d640018913032a000432381910706001c0098afb0742) (ReplayFast.packedGroup 3 0x1000605fc07b8024800323e400080070012243400588e7010622a40028b270cba05241c1839d0e86000c484891900f6232c00688ef104205bc362400d800e0024486800b11ce020c4548003121216040028717063627440a887f501a639840a0835a8017001c1c180031212020c1ae88a8800f0004003400980020024003c003121224640038001123222dc52c826b1746032a004c083000224645a1888f0f4e0cba003ce5111950016000871c80070004008800100260654003891905fe000c03983cb1196075434480a901ce10ba001c001000a246400382ff1686224c3c188910f02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35841 : (runProg 6 (evenMask 217) (s35841,get4 s35841 0) p35841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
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
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h40 h60 h64 h68 h72 h76 h80 h84 h103 h124 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124) u127 127)
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,(R Z5964 u68 68),Z1107,Z1107⟩,⟨Z1822,(R Z6618 u40 40),Z1822,Z1822⟩,⟨Z2574,(R Z7741 u40 40),Z2574,Z2574⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1238 84),Z6114,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6824 u68 68),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,Z2776⟩,⟨⟨(R u12 Z515 12),(R (R Z4863 u8 8) u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1402,Z6268,Z1402,Z1402⟩,⟨Z2220,Z7176,Z2220,Z2220⟩,Z2942⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5467,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),Z6470,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),Z7534,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1139,(R (R Z6000 u40 40) u68 68),Z1139,Z1139⟩,⟨Z1858,Z6660,Z1858,Z1858⟩,⟨(R u113 Z2612 113),(R Z7774 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z314,(R (R Z4758 u8 8) u72 72),Z314,Z314⟩,⟨Z1321,Z6148,Z1321,Z1321⟩,⟨(R u109 Z2115 109),(R (R Z6858 u40 40) u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u63 Z2802 63)⟩,⟨⟨(R Z561 u76 76),Z5088,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u84 Z1441 84),Z6364,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2240,(R Z7267 u40 40),Z2240,Z2240⟩,(R Z2996 u124 124)⟩,⟨⟨(R u84 Z925 84),Z5546,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6508,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,(R Z7597 u40 40),Z2435,Z2435⟩,Z3410⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1177,Z6036,Z1177,Z1177⟩,⟨Z1934,Z6704,Z1934,Z1934⟩,⟨(R u84 Z2664 84),(R Z7813 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4802 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1351,Z6192,Z1351,Z1351⟩,⟨Z2164,Z6950,Z2164,Z2164⟩,Z2853⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5180 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),Z6396,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2289 u124 124),Z7336,(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u84 Z972 84),Z5648,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1733 u33 33),Z6548,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7644 u40 40),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3829,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1200,(R Z6072 u40 40),Z1200,Z1200⟩,⟨Z1968,(R Z6770 u68 68),Z1968,Z1968⟩,Z2743⟩,⟨⟨Z478,(R (R Z4828 u8 8) u72 72),Z478,Z478⟩,⟨Z1380,Z6228,Z1380,Z1380⟩,⟨Z2186,Z7029,Z2186,Z2186⟩,(R u128 Z2881 128)⟩,⟨⟨Z722,(R (R Z5282 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1508 29),Z6434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),(R Z7493 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3305 128)⟩,⟨⟨(R u84 (R Z1038 u68 68) 84),(R (R Z5771 u60 60) u124 124),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R Z1762 u97 97),Z6584,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2527 49),Z7680,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,(R Z5976 u68 68),Z1111,Z1111⟩,⟨Z1832,Z6630,Z1832,Z1832⟩,⟨(R u49 Z2578 49),(R Z7745 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z3879,Z283,Z283⟩,⟨(R u29 Z1255 29),Z6124,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2073,(R (R Z6831 u40 40) u68 68),Z2073,Z2073⟩,Z2780⟩,⟨⟨Z524,(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),Z524,Z524⟩,⟨Z1407,Z6276,Z1407,Z1407⟩,⟨Z2225,Z7203,Z2225,Z2225⟩,(R Z2968 u60 60)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z5478 u60 60) u124 124),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6478,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2358 109),(R Z7541 u40 40),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1144,(R Z6006 u68 68),Z1144,Z1144⟩,⟨(R Z1867 u68 68),Z6668,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2616 113),Z7789,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1330,Z6158,Z1330,Z1330⟩,⟨(R u109 Z2128 109),(R Z6863 u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2817⟩,⟨⟨(R u12 Z567 12),Z5105,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),(R Z6370 u40 40),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2244,Z7278,Z2244,Z2244⟩,(R u63 Z3012 63)⟩,⟨⟨(R Z934 u81 81),(R (R Z5574 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u80 Z1638 80),Z6516,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R Z7607 u40 40),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1186,Z6048,Z1186,Z1186⟩,⟨Z1951,(R (R Z6723 u40 40) u68 68),Z1951,Z1951⟩,⟨(R Z2675 u124 124),Z7825,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4809 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z6200,Z1356,Z1356⟩,⟨Z2173,Z6973,Z2173,Z2173⟩,(R u128 Z2868 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5209,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z6410,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z7351,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3158⟩,⟨⟨(R u84 Z1016 84),Z5668,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1737 u33 33),Z6556,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2506 113),Z7655,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1210,Z6080,Z1210,Z1210⟩,⟨Z1972,(R Z6794 u68 68),Z1972,Z1972⟩,Z2754⟩,⟨⟨Z502,(R (R Z4839 u8 8) u72 72),Z502,Z502⟩,⟨Z1385,Z6244,Z1385,Z1385⟩,⟨Z2191,Z7088,Z2191,Z2191⟩,Z2885⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z5418,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1528 93),Z6442,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),(R Z7504 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5786 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1789 u33 33),Z6592,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2531 49),Z7703,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1119,(R Z5984 u68 68),Z1119,Z1119⟩,⟨Z1845,Z6638,Z1845,Z1845⟩,⟨(R u49 Z2588 49),Z7752,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z293,Z3883,Z293,Z293⟩,⟨(R u93 Z1286 93),Z6132,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6841 u68 68),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2784⟩,⟨⟨Z551,(R (R Z4890 u8 8) u72 72),Z551,Z551⟩,⟨Z1411,Z6284,Z1411,Z1411⟩,⟨Z2232,Z7227,Z2232,Z2232⟩,Z2982⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5506 u60 60) u124 124),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1580 93),Z6486,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),Z7547,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,(R Z6014 u68 68),Z1148,Z1148⟩,⟨Z1871,Z6680,Z1871,Z1871⟩,⟨(R Z2649 u60 60),(R Z7800 u40 40),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4772 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1342,Z6172,Z1342,Z1342⟩,⟨Z2147,(R Z6875 u68 68),Z2147,Z2147⟩,(R Z2836 u103 103)⟩,⟨⟨(R u12 Z574 12),Z5128,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6378,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u12 Z2255 12),(R Z7312 u40 40),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5588,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u80 Z1646 80),Z6528,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u128 Z2469 128),Z7613,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1192,Z6056,Z1192,Z1192⟩,⟨Z1957,(R Z6752 u68 68),Z1957,Z1957⟩,⟨(R u113 Z2713 113),Z7846,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,(R (R Z4814 u8 8) u72 72),Z455,Z455⟩,⟨Z1360,Z6208,Z1360,Z1360⟩,⟨Z2177,(R Z7001 u40 40),Z2177,Z2177⟩,Z2873⟩,⟨⟨(R Z694 u16 16),Z5225,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),(R Z6418 u40 40),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7370 u40 40),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u84 Z1022 84),(R (R Z5695 u60 60) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1752,Z6564,Z1752,Z1752⟩,⟨(R u113 Z2512 113),(R Z7660 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3854,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z6088,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1976,(R Z6809 u68 68),Z1976,Z1976⟩,Z2764⟩,⟨⟨(R Z506 u76 76),(R (R Z4847 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1390,Z6252,Z1390,Z1390⟩,⟨Z2203,(R Z7129 u40 40),Z2203,Z2203⟩,(R u49 Z2895 49)⟩,⟨⟨(R u80 Z758 80),Z5434,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1532 93),Z6454,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z7508,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u93 Z1077 93),(R Z5874 u68 68),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6602 u40 40),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2551 113),(R Z7708 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3671,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1133,(R Z5992 u68 68),Z1133,Z1133⟩,⟨Z1850,Z6648,Z1850,Z1850⟩,⟨(R u113 Z2602 113),(R Z7770 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4753 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1299 93),(R Z6140 u40 40),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),(R Z6849 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u39 Z2790 39)⟩,⟨⟨Z557,(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),Z557,Z557⟩,⟨(R u12 Z1416 12),Z6356,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2236,Z7241,Z2236,Z2236⟩,Z2992⟩,⟨⟨(R u84 Z921 84),Z5526,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1591 93),Z6498,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2381,Z7569,Z2381,Z2381⟩,Z3382⟩⟩,⟨⟨⟨Z88,Z3758,Z88,Z88⟩,⟨Z1160,(R Z6022 u68 68),Z1160,Z1160⟩,⟨(R u109 Z1906 109),Z6690,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7806 u40 40),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4782 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,Z6184,Z1347,Z1347⟩,⟨Z2154,Z6910,Z2154,Z2154⟩,Z2840⟩,⟨⟨(R u12 Z581 12),(R (R Z5154 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1487 93),Z6388,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2269,(R Z7324 u40 40),Z2269,Z2269⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u84 Z968 84),(R (R Z5605 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z6540 u40 40),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7635 u40 40),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1196,Z6064,Z1196,Z1196⟩,⟨Z1963,(R Z6759 u68 68),Z1963,Z1963⟩,(R u113 Z2726 113)⟩,⟨⟨Z466,(R (R Z4820 u8 8) u72 72),Z466,Z466⟩,⟨Z1367,Z6216,Z1367,Z1367⟩,⟨Z2182,(R Z7011 u40 40),Z2182,Z2182⟩,(R u128 Z2877 128)⟩,⟨⟨(R u80 Z710 80),(R (R Z5255 u60 60) u124 124),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1504 29),Z6426,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2316 109),Z7378,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u84 Z1030 84),(R (R Z5714 u60 60) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1756,Z6576,Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z7664 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3540⟩⟩,⟨⟨⟨Z256,Z3866,Z256,Z256⟩,⟨Z1231,Z6096,Z1231,Z1231⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),(R Z6819 u68 68),(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,Z2772⟩,⟨⟨Z510,(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),Z510,Z510⟩,⟨Z1395,Z6260,Z1395,Z1395⟩,⟨(R Z2215 u47 47),(R Z7148 u40 40),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 Z806 80),(R (R Z5451 u60 60) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1536 93),(R Z6462 u40 40),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2334 45),Z7517,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3320⟩,⟨⟨(R Z1091 u81 81),(R Z5956 u68 68),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6610 u40 40),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2555 113),Z7725,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,(R Z5966 u68 68),Z1108,Z1108⟩,⟨Z1826,(R Z6620 u40 40),Z1826,Z1826⟩,⟨Z2575,(R Z7742 u40 40),Z2575,Z2575⟩⟩,⟨⟨Z272,Z3876,Z272,Z272⟩,⟨(R u84 Z1240 84),Z6118,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2067,(R Z6825 u68 68),Z2067,Z2067⟩,Z2777⟩,⟨⟨(R u12 Z518 12),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1403,Z6270,Z1403,Z1403⟩,⟨Z2222,Z7177,Z2222,Z2222⟩,Z2946⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z5470 u60 60) u124 124),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6472,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2339 45),Z7537,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,(R Z6001 u68 68),Z1140,Z1140⟩,⟨Z1861,Z6662,Z1861,Z1861⟩,⟨(R u113 Z2613 113),Z7776,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4761 u8 8) u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1322,Z6150,Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R (R Z6859 u40 40) u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u39 Z2803 39)⟩,⟨⟨(R Z562 u76 76),Z5089,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1444 84),Z6366,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2241,(R Z7269 u40 40),Z2241,Z2241⟩,Z2997⟩,⟨⟨Z926,Z5547,Z926,Z926⟩,⟨(R (R Z1630 u16 16) u64 64),Z6510,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z7598,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1180,Z6038,Z1180,Z1180⟩,⟨Z1943,(R Z6714 u68 68),Z1943,Z1943⟩,⟨(R u84 Z2667 84),Z7818,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z429,(R (R Z4803 u8 8) u72 72),Z429,Z429⟩,⟨Z1353,Z6194,Z1353,Z1353⟩,⟨Z2165,(R Z6951 u40 40),Z2165,Z2165⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5187 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),Z6402,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2290 u76 76),Z7344,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z979,(R (R Z5650 u60 60) u124 124),Z979,Z979⟩,⟨(R Z1734 u33 33),Z6550,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2490 49),Z7645,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3498⟩⟩,⟨⟨⟨Z194,Z3830,Z194,Z194⟩,⟨Z1201,Z6074,Z1201,Z1201⟩,⟨Z1969,(R (R Z6771 u40 40) u68 68),Z1969,Z1969⟩,Z2748⟩,⟨⟨Z491,(R (R Z4831 u8 8) u72 72),Z491,Z491⟩,⟨Z1382,Z6238,Z1382,Z1382⟩,⟨Z2187,(R Z7060 u40 40),Z2187,Z2187⟩,Z2882⟩,⟨⟨Z724,(R (R Z5295 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1509 29),Z6436,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2321 109),Z7501,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),(R (R Z5776 u60 60) u124 124),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z1763 u97 97),Z6586,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2528 49),(R Z7689 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,(R Z5978 u68 68),Z1112,Z1112⟩,⟨Z1833,Z6632,Z1833,Z1833⟩,⟨(R u49 Z2579 49),(R Z7746 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨(R u29 Z1266 29),Z6126,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2077 u103 103),(R Z6832 u68 68),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2781⟩,⟨⟨Z528,(R (R Z4874 u8 8) u72 72),Z528,Z528⟩,⟨Z1408,Z6278,Z1408,Z1408⟩,⟨Z2229,Z7205,Z2229,Z2229⟩,(R Z2970 u60 60)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5491 u60 60) u124 124),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1567 29),Z6480,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),(R Z7542 u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1145,(R Z6008 u68 68),Z1145,Z1145⟩,⟨(R Z1868 u68 68),Z6674,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2617 113),(R Z7797 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z340,(R (R Z4766 u8 8) u72 72),Z340,Z340⟩,⟨Z1336,Z6162,Z1336,Z1336⟩,⟨(R Z2133 u97 97),(R Z6864 u68 68),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2820⟩,⟨⟨(R u12 Z568 12),Z5108,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1473 29),(R Z6372 u40 40),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2246 12),Z7285,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3015⟩,⟨⟨Z936,(R (R Z5578 u60 60) u124 124),Z936,Z936⟩,⟨(R u80 Z1640 80),Z6518,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R Z7608 u40 40),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,Z6050,Z1187,Z1187⟩,⟨Z1953,(R Z6724 u68 68),Z1953,Z1953⟩,⟨Z2681,Z7834,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R Z6202 u40 40),Z1357,Z1357⟩,⟨Z2174,(R Z6974 u40 40),Z2174,Z2174⟩,Z2869⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5213,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z6412,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z7354 u40 40),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u84 Z1017 84),(R (R Z5669 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1749,Z6558,Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z7656,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3849,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1216,Z6082,Z1216,Z1216⟩,⟨Z1973,(R (R Z6798 u40 40) u68 68),Z1973,Z1973⟩,Z2756⟩,⟨⟨Z503,(R (R Z4842 u8 8) u72 72),Z503,Z503⟩,⟨Z1386,Z6246,Z1386,Z1386⟩,⟨Z2197,(R Z7099 u40 40),Z2197,Z2197⟩,(R u128 Z2886 128)⟩,⟨⟨(R u80 Z755 80),Z5421,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1529 93),Z6444,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2325 109),Z7505,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R Z1065 u17 17),(R (R Z5840 u60 60) u124 124),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1799,Z6594,Z1799,Z1799⟩,⟨(R u49 Z2532 49),(R Z7705 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1124,(R Z5986 u68 68),Z1124,Z1124⟩,⟨Z1846,Z6640,Z1846,Z1846⟩,⟨(R u49 Z2589 49),Z7754,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3884,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1287 93),Z6134,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6842 u68 68),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z2785⟩,⟨⟨Z554,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z554,Z554⟩,⟨Z1412,Z6288,Z1412,Z1412⟩,⟨Z2233,Z7229,Z2233,Z2233⟩,Z2989⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5514,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1581 93),Z6488,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),Z7550,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1154,(R Z6016 u68 68),Z1154,Z1154⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6681,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7801 u40 40),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4773 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1343,Z6178,Z1343,Z1343⟩,⟨Z2150,(R Z6876 u68 68),Z2150,Z2150⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R u12 Z575 12),(R (R Z5135 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1484 93),Z6382,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2257 12),Z7313,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3041⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5594,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6534,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7616,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z6058,Z1193,Z1193⟩,⟨Z1960,(R Z6753 u68 68),Z1960,Z1960⟩,(R u113 Z2714 113)⟩,⟨⟨Z459,(R (R Z4815 u8 8) u72 72),Z459,Z459⟩,⟨Z1362,Z6210,Z1362,Z1362⟩,⟨Z2178,Z7004,Z2178,Z2178⟩,(R u128 Z2874 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z5232 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),(R Z6420 u40 40),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),(R Z7372 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u84 Z1024 84),(R (R Z5699 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1753,(R Z6570 u40 40),Z1753,Z1753⟩,⟨(R u113 Z2515 113),(R Z7661 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3855,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z6090,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u39 Z1989 39),(R (R Z6810 u40 40) u68 68),(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z2768⟩,⟨⟨(R Z507 u76 76),(R (R Z4849 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1392,Z6254,Z1392,Z1392⟩,⟨Z2204,Z7130,Z2204,Z2204⟩,(R Z2916 u61 61)⟩,⟨⟨(R u80 Z759 80),Z5436,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1533 93),Z6456,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z7509,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3317⟩,⟨⟨(R u93 Z1082 93),Z5886,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6604 u40 40),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2552 113),(R Z7709 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1134,(R Z5994 u68 68),Z1134,Z1134⟩,⟨Z1852,Z6654,Z1852,Z1852⟩,⟨(R u113 Z2603 113),(R Z7771 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z298,(R (R Z4755 u8 8) u72 72),Z298,Z298⟩,⟨(R Z1304 u81 81),Z6142,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 Z2090 45),(R Z6850 u68 68),(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u63 (R u39 Z2795 39) 63)⟩,⟨⟨Z558,(R (R Z4899 u8 8) u72 72),Z558,Z558⟩,⟨(R u12 Z1419 12),Z6358,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2237,(R Z7249 u40 40),Z2237,Z2237⟩,(R Z2993 u124 124)⟩,⟨⟨(R u84 Z922 84),Z5528,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1593 93),Z6500,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),(R Z7570 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1165,(R Z6024 u68 68),Z1165,Z1165⟩,⟨(R u109 Z1917 109),Z6692,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7808 u40 40),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z406,(R (R Z4799 u8 8) u72 72),Z406,Z406⟩,⟨Z1348,Z6186,Z1348,Z1348⟩,⟨Z2156,Z6925,Z2156,Z2156⟩,Z2841⟩,⟨⟨(R u12 Z585 12),(R (R Z5162 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1488 93),Z6390,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2270,Z7325,Z2270,Z2270⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u84 Z969 84),Z5611,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6542,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u128 Z2478 128),Z7636,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3491⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3823,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1197,Z6066,Z1197,Z1197⟩,⟨Z1965,(R Z6766 u68 68),Z1965,Z1965⟩,Z2731⟩,⟨⟨(R u12 Z471 12),(R (R Z4822 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1368,Z6218,Z1368,Z1368⟩,⟨Z2183,(R Z7013 u40 40),Z2183,Z2183⟩,Z2878⟩,⟨⟨(R u80 Z711 80),Z5258,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1505 29),Z6428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z7383,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u84 Z1033 84),(R (R Z5722 u60 60) u124 124),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1759 u97 97),Z6578,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2524 49),(R Z7665 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3545⟩⟩,⟨⟨⟨Z267,Z3868,Z267,Z267⟩,⟨(R u84 Z1232 84),Z6102,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R Z6820 u68 68),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,Z2773⟩,⟨⟨(R Z511 u76 76),(R (R Z4857 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1396,(R Z6262 u40 40),Z1396,Z1396⟩,⟨Z2217,(R Z7149 u40 40),Z2217,Z2217⟩,(R u113 Z2933 113)⟩,⟨⟨(R u80 Z807 80),(R (R Z5461 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1553,(R Z6464 u40 40),Z1553,Z1553⟩,⟨(R u45 Z2335 45),(R Z7523 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3325⟩,⟨⟨Z1095,(R Z5958 u68 68),Z1095,Z1095⟩,⟨Z1818,(R Z6612 u40 40),Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R Z7733 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1109,(R Z5968 u68 68),Z1109,Z1109⟩,⟨Z1827,(R Z6622 u40 40),Z1827,Z1827⟩,⟨(R u49 Z2576 49),(R Z7743 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨Z1242,Z6120,Z1242,Z1242⟩,⟨Z2068,(R Z6826 u68 68),Z2068,Z2068⟩,Z2778⟩,⟨⟨(R u12 Z519 12),(R (R Z4869 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1404,Z6272,Z1404,Z1404⟩,⟨Z2223,(R Z7180 u40 40),Z2223,Z2223⟩,Z2965⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5474,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1564 29),Z6474,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),(R Z7539 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1142,(R Z6002 u68 68),Z1142,Z1142⟩,⟨Z1865,Z6664,Z1865,Z1865⟩,⟨(R u113 Z2614 113),Z7777,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4763 u8 8) u72 72),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1323,Z6154,Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R (R Z6860 u40 40) u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u63 (R u39 Z2804 39) 63)⟩,⟨⟨(R Z563 u76 76),Z5093,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u84 Z1450 84),Z6368,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2242,(R Z7270 u40 40),Z2242,Z2242⟩,(R Z2998 u124 124)⟩,⟨⟨Z927,(R (R Z5548 u60 60) u124 124),Z927,Z927⟩,⟨(R (R Z1631 u16 16) u64 64),Z6512,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),Z7599,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,Z6040,Z1181,Z1181⟩,⟨(R Z1945 u40 40),(R Z6715 u68 68),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u84 Z2670 84),Z7823,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4804 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1354,Z6196,Z1354,Z1354⟩,⟨Z2170,Z6952,Z2170,Z2170⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5190 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),Z6404,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7345 u40 40),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z980,(R (R Z5660 u60 60) u124 124),Z980,Z980⟩,⟨(R Z1735 u33 33),Z6552,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2492 49),(R Z7652 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3837,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1203,Z6076,Z1203,Z1203⟩,⟨Z1970,(R Z6772 u68 68),Z1970,Z1970⟩,Z2749⟩,⟨⟨Z492,(R (R Z4834 u8 8) u72 72),Z492,Z492⟩,⟨Z1383,Z6240,Z1383,Z1383⟩,⟨Z2188,Z7083,Z2188,Z2188⟩,(R u128 Z2883 128)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5304 u60 60) u124 124),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u29 Z1510 29),Z6438,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2322 109),Z7502,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3310 128)⟩,⟨⟨(R u84 (R Z1040 u68 68) 84),Z5777,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1765,Z6588,Z1765,Z1765⟩,⟨(R u49 Z2529 49),(R Z7697 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z5980 u68 68),Z1114,Z1114⟩,⟨Z1834,Z6634,Z1834,Z1834⟩,⟨(R u49 Z2586 49),Z7748,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨(R u29 Z1267 29),Z6128,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6839 u68 68),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2782⟩,⟨⟨Z531,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z531,Z531⟩,⟨Z1409,Z6280,Z1409,Z1409⟩,⟨Z2230,(R Z7207 u40 40),Z2230,Z2230⟩,Z2978⟩,⟨⟨Z883,(R (R Z5500 u60 60) u124 124),Z883,Z883⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6482,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2360 109),(R Z7543 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,(R Z6010 u68 68),Z1146,Z1146⟩,⟨(R Z1869 u68 68),Z6676,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2626,(R Z7798 u40 40),Z2626,Z2626⟩⟩,⟨⟨Z343,(R (R Z4769 u8 8) u72 72),Z343,Z343⟩,⟨Z1337,Z6164,Z1337,Z1337⟩,⟨Z2136,(R Z6867 u68 68),Z2136,Z2136⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R u12 Z569 12),Z5111,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1474 29),Z6374,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2249 12),Z7308,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u63 Z3017 63)⟩,⟨⟨(R (R Z957 u17 17) u20 20),(R (R Z5581 u60 60) u124 124),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6520,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u128 Z2467 128),(R Z7609 u40 40),(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1190,Z6052,Z1190,Z1190⟩,⟨Z1954,(R Z6736 u68 68),Z1954,Z1954⟩,⟨(R u49 Z2682 49),Z7835,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4811 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,(R Z6204 u40 40),Z1358,Z1358⟩,⟨Z2175,Z6975,Z2175,Z2175⟩,(R u128 Z2871 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5216,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z6414,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2298 45),Z7355,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u84 Z1019 84),(R (R Z5677 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1750,Z6560,Z1750,Z1750⟩,⟨(R u113 Z2508 113),Z7657,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3850,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z6084,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1974,(R Z6801 u68 68),Z1974,Z1974⟩,Z2757⟩,⟨⟨Z504,(R (R Z4845 u8 8) u72 72),Z504,Z504⟩,⟨Z1388,Z6248,Z1388,Z1388⟩,⟨Z2198,(R Z7110 u40 40),Z2198,Z2198⟩,Z2889⟩,⟨⟨(R u80 Z756 80),Z5422,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1530 93),Z6450,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2326 109),Z7506,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5850 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,Z6596,Z1800,Z1800⟩,⟨(R u113 Z2549 113),(R Z7706 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3649,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1127,(R Z5988 u68 68),Z1127,Z1127⟩,⟨Z1847,Z6644,Z1847,Z1847⟩,⟨(R u49 Z2590 49),Z7761,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3885,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),Z6136,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2082 u72 72),(R Z6843 u68 68),(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2786⟩,⟨⟨Z555,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z555,Z555⟩,⟨Z1413,Z6350,Z1413,Z1413⟩,⟨Z2234,Z7231,Z2234,Z2234⟩,Z2990⟩,⟨⟨(R Z908 u17 17),Z5517,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1582 93),Z6494,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),Z7552,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1155,(R Z6018 u68 68),Z1155,Z1155⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6682,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z2651 u20 20),(R Z7803 u40 40),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4774 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1345,Z6180,Z1345,Z1345⟩,⟨Z2151,Z6901,Z2151,Z2151⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R u12 Z579 12),(R (R Z5145 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1485 93),Z6384,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u12 Z2260 12),Z7318,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3045⟩,⟨⟨(R Z962 u17 17),(R (R Z5595 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u80 Z1649 80),Z6536,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u80 Z2474 80),Z7618,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1194,Z6060,Z1194,Z1194⟩,⟨Z1961,(R (R Z6756 u40 40) u68 68),Z1961,Z1961⟩,(R u113 Z2719 113)⟩,⟨⟨(R u12 Z460 12),(R (R Z4816 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1364,Z6212,Z1364,Z1364⟩,⟨Z2179,(R Z7009 u40 40),Z2179,Z2179⟩,(R u128 Z2875 128)⟩,⟨⟨(R u80 Z708 80),(R (R Z5244 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1502 29),Z6422,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),(R Z7374 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u84 Z1026 84),(R (R Z5702 u60 60) u124 124),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1754,(R Z6572 u40 40),Z1754,Z1754⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7662 u40 40),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3528⟩⟩,⟨⟨⟨Z244,Z3857,Z244,Z244⟩,⟨(R u84 Z1228 84),Z6092,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u39 Z1990 39),(R Z6813 u68 68),(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z2769⟩,⟨⟨(R Z508 u76 76),(R (R Z4852 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1393,Z6256,Z1393,Z1393⟩,⟨Z2209,(R Z7145 u40 40),Z2209,Z2209⟩,(R u113 Z2921 113)⟩,⟨⟨Z768,Z5439,Z768,Z768⟩,⟨(R u93 Z1534 93),Z6458,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2332 45),Z7510,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3318⟩,⟨⟨(R u93 Z1083 93),Z5942,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6606 u40 40),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2553 113),(R Z7710 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1135,(R Z5996 u68 68),Z1135,Z1135⟩,⟨Z1855,Z6656,Z1855,Z1855⟩,⟨(R u113 Z2604 113),(R Z7772 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4756 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1307,Z6144,Z1307,Z1307⟩,⟨(R u45 Z2095 45),(R (R Z6856 u40 40) u68 68),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u63 Z2796 63)⟩,⟨⟨(R Z559 u76 76),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u12 Z1425 12),Z6360,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2238,(R Z7257 u40 40),Z2238,Z2238⟩,(R Z2994 u124 124)⟩,⟨⟨(R u84 Z923 84),(R (R Z5529 u60 60) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1606,(R Z6502 u40 40),Z1606,Z1606⟩,⟨(R u109 Z2412 109),(R Z7580 u40 40),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z6030,Z1167,Z1167⟩,⟨(R (R Z1920 u97 97) u103 103),Z6694,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2660,(R Z7809 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4800 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z6188,Z1349,Z1349⟩,⟨Z2158,Z6947,Z2158,Z2158⟩,Z2844⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5175 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1489 93),Z6392,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2273,Z7333,Z2273,Z2273⟩,(R Z3049 u124 124)⟩,⟨⟨(R u84 Z970 84),(R (R Z5614 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1712,Z6544,Z1712,Z1712⟩,⟨(R u80 Z2479 80),Z7638,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3493⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3826,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1198,Z6068,Z1198,Z1198⟩,⟨Z1966,(R Z6767 u68 68),Z1966,Z1966⟩,Z2734⟩,⟨⟨(R u12 Z472 12),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1369,Z6220,Z1369,Z1369⟩,⟨Z2184,Z7017,Z2184,Z2184⟩,Z2879⟩,⟨⟨(R u80 Z712 80),(R (R Z5265 u60 60) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1506 29),Z6430,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z7390,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R u84 (R Z1036 u68 68) 84),(R (R Z5747 u60 60) u124 124),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨(R Z1760 u97 97),Z6580,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2525 49),Z7668,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3546⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3873,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1234 84),Z6104,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R Z6821 u40 40) u68 68),(R (R (R u39 Z2001 39) u40 40) u47 47),(R (R (R u39 Z2001 39) u40 40) u47 47)⟩,Z2774⟩,⟨⟨Z512,(R (R Z4859 u8 8) u72 72),Z512,Z512⟩,⟨Z1400,(R Z6264 u40 40),Z1400,Z1400⟩,⟨Z2218,Z7153,Z2218,Z2218⟩,(R u113 Z2934 113)⟩,⟨⟨(R u80 Z813 80),Z5464,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1554 29),Z6466,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),(R Z7531 u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3328⟩,⟨⟨Z1098,(R Z5960 u68 68),Z1098,Z1098⟩,⟨Z1820,(R Z6614 u40 40),Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z7734,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3637,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1110,(R Z5974 u68 68),Z1110,Z1110⟩,⟨Z1828,(R Z6624 u40 40),Z1828,Z1828⟩,⟨(R u49 Z2577 49),(R Z7744 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z282,Z3878,Z282,Z282⟩,⟨(R Z1251 u72 72),Z6122,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2070,(R Z6827 u68 68),Z2070,Z2070⟩,Z2779⟩,⟨⟨(R u12 Z522 12),(R (R Z4872 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1406,Z6274,Z1406,Z1406⟩,⟨Z2224,Z7181,Z2224,Z2224⟩,(R Z2967 u60 60)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5476,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1565 29),Z6476,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),(R Z7540 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1143,(R Z6004 u68 68),Z1143,Z1143⟩,⟨(R Z1866 u68 68),Z6666,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2615 113),Z7778,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4764 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1327,Z6156,Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R (R Z6861 u40 40) u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u63 (R u39 Z2807 39) 63)⟩,⟨⟨Z564,(R (R Z5099 u60 60) u124 124),Z564,Z564⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6369 u40 40),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2243,Z7273,Z2243,Z2243⟩,Z2999⟩,⟨⟨Z929,Z5573,Z929,Z929⟩,⟨(R (R Z1632 u16 16) u64 64),Z6514,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7605 u40 40),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1184,Z6046,Z1184,Z1184⟩,⟨(R Z1948 u40 40),(R Z6719 u68 68),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u84 Z2673 84),Z7824,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4806 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,Z6198,Z1355,Z1355⟩,⟨Z2171,Z6971,Z2171,Z2171⟩,Z2867⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5208,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z6408,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z7346,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z988 u81 81),Z5667,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1736 u33 33),Z6554,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7653,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1205,Z6078,Z1205,Z1205⟩,⟨Z1971,(R Z6774 u68 68),Z1971,Z1971⟩,Z2750⟩,⟨⟨Z495,(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),Z495,Z495⟩,⟨Z1384,Z6242,Z1384,Z1384⟩,⟨Z2189,(R Z7087 u40 40),Z2189,Z2189⟩,(R u128 Z2884 128)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5310 u60 60) u124 124),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1527 93),Z6440,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z7503,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨(R u84 (R Z1041 u68 68) 84),Z5784,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R u39 Z1770 39),Z6590,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2530 49),Z7698,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1116,(R Z5982 u68 68),Z1116,Z1116⟩,⟨Z1838,Z6636,Z1838,Z1838⟩,⟨(R u49 Z2587 49),Z7749,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨(R u93 Z1281 93),Z6130,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z6840 u40 40) u68 68),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2783⟩,⟨⟨Z550,(R (R Z4887 u8 8) u72 72),Z550,Z550⟩,⟨Z1410,Z6282,Z1410,Z1410⟩,⟨Z2231,(R Z7219 u40 40),Z2231,Z2231⟩,Z2979⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5503 u60 60) u124 124),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6484,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2361 109),(R Z7544 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,(R Z6012 u68 68),Z1147,Z1147⟩,⟨(R Z1870 u68 68),Z6678,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2628,(R Z7799 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4771 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1341,Z6170,Z1341,Z1341⟩,⟨Z2145,(R Z6869 u68 68),Z2145,Z2145⟩,(R Z2835 u127 127)⟩,⟨⟨(R u12 Z573 12),(R (R Z5112 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1475 29),Z6376,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u12 Z2251 12),Z7311,(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u63 Z3018 63)⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z5584 u60 60) u124 124),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u80 Z1644 80),Z6524,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u80 Z2468 80),(R Z7610 u40 40),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1191,Z6054,Z1191,Z1191⟩,⟨Z1956,(R Z6748 u68 68),Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z7844,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4813 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1359,Z6206,Z1359,Z1359⟩,⟨Z2176,Z6987,Z2176,Z2176⟩,Z2872⟩,⟨⟨Z671,(R (R Z5219 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1498 93),Z6416,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2306 45),(R Z7362 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u84 Z1020 84),Z5694,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1751,Z6562,Z1751,Z1751⟩,⟨(R u113 Z2511 113),Z7658,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3852,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6086,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1975,(R Z6806 u68 68),Z1975,Z1975⟩,Z2763⟩,⟨⟨Z505,(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),Z505,Z505⟩,⟨Z1389,Z6250,Z1389,Z1389⟩,⟨Z2199,(R Z7120 u40 40),Z2199,Z2199⟩,Z2893⟩,⟨⟨(R u80 Z757 80),Z5427,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1531 93),Z6452,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2328 109),Z7507,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1811,(R Z6601 u40 40),Z1811,Z1811⟩,⟨(R u113 Z2550 113),(R Z7707 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨Z1128,(R Z5990 u68 68),Z1128,Z1128⟩,⟨Z1849,Z6646,Z1849,Z1849⟩,⟨(R u49 Z2591 49),(R Z7769 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3886,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),(R Z6138 u40 40),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R (R Z6848 u40 40) u68 68),Z2083,Z2083⟩,Z2787⟩,⟨⟨Z556,(R (R Z4896 u8 8) u72 72),Z556,Z556⟩,⟨Z1414,Z6354,Z1414,Z1414⟩,⟨Z2235,(R Z7240 u40 40),Z2235,Z2235⟩,Z2991⟩,⟨⟨(R u84 Z920 84),Z5521,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1590 93),Z6496,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2365 109),Z7559,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3375⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3756,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1158,(R Z6020 u68 68),Z1158,Z1158⟩,⟨(R u109 Z1905 109),Z6684,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7804 u40 40),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1346,Z6182,Z1346,Z1346⟩,⟨Z2152,Z6906,Z2152,Z2152⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u12 Z580 12),Z5150,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1486 93),Z6386,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2263 u60 60),Z7323,(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u84 Z967 84),Z5604,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u128 Z1650 128),(R Z6538 u40 40),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u80 Z2476 80),Z7625,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1195,Z6062,Z1195,Z1195⟩,⟨Z1962,(R Z6757 u68 68),Z1962,Z1962⟩,(R u113 Z2720 113)⟩,⟨⟨Z465,(R (R Z4819 u8 8) u72 72),Z465,Z465⟩,⟨Z1365,Z6214,Z1365,Z1365⟩,⟨Z2180,(R Z7010 u40 40),Z2180,Z2180⟩,Z2876⟩,⟨⟨(R u80 Z709 80),Z5248,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1503 29),Z6424,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),(R Z7375 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3209⟩,⟨⟨(R u84 Z1028 84),(R (R Z5705 u60 60) u124 124),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1755,Z6574,Z1755,Z1755⟩,⟨Z2522,(R Z7663 u40 40),Z2522,Z2522⟩,Z3531⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,⟨Z1229,Z6094,Z1229,Z1229⟩,⟨(R u39 Z1996 39),(R Z6818 u68 68),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2770⟩,⟨⟨(R Z509 u76 76),(R (R Z4855 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1394,Z6258,Z1394,Z1394⟩,⟨(R Z2212 u47 47),(R Z7147 u40 40),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u113 Z2927 113)⟩,⟨⟨Z776,(R (R Z5440 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1535 93),Z6460,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),(R Z7514 u40 40),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3319⟩,⟨⟨(R u93 Z1088 93),(R Z5954 u68 68),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1815 u97 97),(R Z6608 u40 40),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2554 113),Z7716,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,(R (R Z5998 u40 40) u68 68),Z1138,Z1138⟩,⟨Z1856,Z6658,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R Z7773 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,(R (R Z4757 u8 8) u72 72),Z300,Z300⟩,⟨Z1309,Z6146,Z1309,Z1309⟩,⟨(R u109 Z2110 109),(R (R Z6857 u40 40) u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u39 Z2797 39)⟩,⟨⟨(R Z560 u76 76),Z5063,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1440,Z6362,Z1440,Z1440⟩,⟨Z2239,(R Z7265 u40 40),Z2239,Z2239⟩,(R Z2995 u124 124)⟩,⟨⟨(R u84 Z924 84),Z5545,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1617,(R Z6504 u40 40),Z1617,Z1617⟩,⟨(R u109 Z2421 109),(R Z7589 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3405⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1172,Z6034,Z1172,Z1172⟩,⟨Z1924,Z6696,Z1924,Z1924⟩,⟨(R u84 Z2661 84),(R Z7810 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4801 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,Z6190,Z1350,Z1350⟩,⟨Z2159,Z6948,Z2159,Z2159⟩,Z2847⟩,⟨⟨Z618,Z5176,Z618,Z618⟩,⟨(R u93 Z1490 93),Z6394,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2279,(R Z7335 u40 40),Z2279,Z2279⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u84 Z971 84),(R (R Z5622 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1723,Z6546,Z1723,Z1723⟩,⟨(R u128 (R u80 Z2480 80) 128),Z7643,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3495⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3827,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1199,(R Z6070 u40 40),Z1199,Z1199⟩,⟨Z1967,(R Z6768 u68 68),Z1967,Z1967⟩,Z2742⟩,⟨⟨(R u12 Z475 12),(R (R Z4826 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1370,Z6224,Z1370,Z1370⟩,⟨Z2185,Z7022,Z2185,Z2185⟩,(R u128 Z2880 128)⟩,⟨⟨Z715,Z5272,Z715,Z715⟩,⟨(R u29 Z1507 29),Z6432,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),Z7489,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u84 Z1037 84),Z5770,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1761 u97 97),Z6582,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2526 49),Z7671,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3547⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3874,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1236,Z6106,Z1236,Z1236⟩,⟨(R (R (R u39 Z2002 39) u40 40) u47 47),(R Z6822 u68 68),(R (R (R u39 Z2002 39) u40 40) u47 47),(R (R (R u39 Z2002 39) u40 40) u47 47)⟩,Z2775⟩,⟨⟨(R u12 Z513 12),(R (R Z4861 u8 8) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1401,Z6266,Z1401,Z1401⟩,⟨Z2219,Z7165,Z2219,Z2219⟩,(R u113 Z2939 113)⟩,⟨⟨(R u80 Z819 80),Z5466,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1555 29),Z6468,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z7532,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3331⟩,⟨⟨Z1101,(R Z5962 u68 68),Z1101,Z1101⟩,⟨Z1821,(R Z6616 u40 40),Z1821,Z1821⟩,⟨(R u113 Z2558 113),Z7735,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35841 ok35841)
