import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s17555 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 16107044942) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16308953267) (lf 1925349) (lf 3359007)) (node (node (lf 112711552835723) (lf 9298077843139431333934) (lf 112711552835723) (lf 112711552835723)) (lf 136351858475188) (lf 68727060930637) (lf 3285391)) (node (node (lf 1351843) (lf 129751499767816) (lf 1351843) (lf 1351843)) (lf 57729259970569) (lf 132507057856721) (lf 131954482479144)) (node (node (lf 26941055082509) (lf 96768163708966) (lf 26941055082509) (lf 26941055082509)) (lf 1098999269653364932) (lf 140204310421719) (lf 16643981352))) (node (node (node (lf 872488965) (lf 16643981408) (lf 872488965) (lf 872488965)) (lf 101716973625493) (lf 15906709733) (lf 3178801)) (node (node (lf 12013707411) (lf 9150666024534118629430) (lf 12013707411) (lf 12013707411)) (lf 516151) (lf 139104396091565) (lf 3506557)) (node (node (lf 1026919682161262724) (lf 101164599672846) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 15772246155) (lf 2007157) (lf 95668451147822)) (node (node (lf 792728653582860428) (lf 1441840) (lf 792728653582860428) (lf 792728653582860428)) (lf 999917328870719638) (lf 66528306077753) (lf 100067235512366))) (node (node (node (lf 9597689991) (lf 1144014369366392872) (lf 9597689991) (lf 9597689991)) (lf 93696104730989123407757334) (lf 16040927463) (lf 3227975)) (node (node (lf 188423) (lf 117654187327566) (lf 188423) (lf 188423)) (lf 581699) (lf 69826438324303) (lf 12080930868)) (node (node (lf 31338833174565) (lf 90170020102166) (lf 31338833174565) (lf 31338833174565)) (lf 43435743043599) (lf 139104933028069) (lf 954873085252239432)) (node (node (lf 131403519221931) (lf 7674737355146901635140) (lf 131403519221931) (lf 131403519221931)) (lf 1810525) (lf 1711436585126035516) (lf 117659824472116))) (node (node (node (lf 109960357789828) (lf 9150404810258172526636) (lf 109960357789828) (lf 109960357789828)) (lf 9076653869361651826838) (lf 136904835915977) (lf 3359067)) (node (node (lf 153935386165256) (lf 96766150443016) (lf 153935386165256) (lf 153935386165256)) (lf 47834058006599) (lf 1144046262788341934) (lf 16107044899)) (node (node (lf 57728186064937) (lf 91270471270436) (lf 57728186064937) (lf 57728186064937)) (lf 16107839692) (lf 2023543) (lf 1135039060579942512)) (node (node (lf 62125695688745) (lf 129756331606096) (lf 62125695688745) (lf 62125695688745)) (lf 794719) (lf 140203706269886) (lf 13422411848)))) (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 64325255864341) (lf 1990887) (lf 3490079)) (node (node (lf 918828891447050372) (lf 9371900848231422787630) (lf 918828891447050372) (lf 918828891447050372)) (lf 516139) (lf 68726792429613) (lf 3277175)) (node (node (lf 1351717) (lf 101164465455116) (lf 1351717) (lf 1351717)) (lf 114912455598217) (lf 1085498367919587504) (lf 810742501865848876)) (node (node (lf 90673421238059478307651620) (lf 101166210285606) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9003002017000365523092) (lf 140204310323383) (lf 98967589650476))) (node (node (node (lf 10000343173) (lf 138554572243056) (lf 10000343173) (lf 10000343173)) (lf 828761849185206420) (lf 15906676933) (lf 3391797)) (node (node (lf 3556941843) (lf 1080973869248528456) (lf 3556941843) (lf 3556941843)) (lf 1040447) (lf 139104127393965) (lf 3441023)) (node (node (lf 88859811084653856798556166) (lf 1163278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 100344237589254090412032012) (lf 68727597867093) (lf 819754099167117364)) (node (node (lf 1062946280693858444) (lf 135251742343216) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 778333) (lf 136905775554793) (lf 116559910174766))) (node (node (node (lf 10134610055) (lf 1144046255204073512) (lf 10134610055) (lf 10134610055)) (lf 105015777091751) (lf 16577847527) (lf 3457357)) (node (node (lf 5838921751) (lf 82472499068936) (lf 5838921751) (lf 5838921751)) (lf 1630403) (lf 69826438094895) (lf 13087719478)) (node (node (lf 26940786663433) (lf 6789194535126662774806) (lf 26940786663433) (lf 26940786663433)) (lf 100949364644900102929465358) (lf 136905641205941) (lf 954875284275494988)) (node (node (lf 131403519221903) (lf 1605700) (lf 131403519221903) (lf 131403519221903)) (lf 8389369941) (lf 16980541660) (lf 138550545711156))) (node (node (node (lf 1006739467) (lf 9298113870836938735660) (lf 1006739467) (lf 1006739467)) (lf 3825655861) (lf 1080992019110461640) (lf 3375457)) (node (node (lf 1810573) (lf 101164197019656) (lf 1810573) (lf 1810573)) (lf 127008023060679) (lf 62129856946225) (lf 16644333688)) (node (node (lf 1400875) (lf 96768029491236) (lf 1400875) (lf 1400875)) (lf 7718232147) (lf 66528440148023) (lf 1144052854756982908)) (node (node (lf 11879702701) (lf 1933420) (lf 11879702701) (lf 11879702701)) (lf 8523604047) (lf 3326211) (lf 139651399532616)))) (node (node (node (node (lf 1335431) (lf 138552693194836) (lf 1335431) (lf 1335431)) (lf 93091568025198314593337364) (lf 1925315) (lf 3309863)) (node (node (lf 5301985295) (lf 9298077846437966217268) (lf 5301985295) (lf 5301985295)) (lf 1564843) (lf 132507057873069) (lf 3539321)) (node (node (lf 88255274378863047984037892) (lf 82472901722126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 936859236700815496) (lf 1990771) (lf 1116987276527599660)) (node (node (lf 97318390292645) (lf 130853024677926) (lf 97318390292645) (lf 97318390292645)) (lf 65426780905495) (lf 9372063017957968363702) (lf 116559775957036))) (node (node (node (lf 11074183301) (lf 139654889193596) (lf 11074183301) (lf 11074183301)) (lf 1098979476296204436) (lf 15369543845) (lf 3424567)) (node (node (lf 14295408787) (lf 8855392030659290234956) (lf 14295408787) (lf 14295408787)) (lf 12819292335) (lf 9298226494919463764140) (lf 100066497421366)) (node (node (lf 127005875364007) (lf 96766955749396) (lf 127005875364007) (lf 127005875364007)) (lf 130305886822541) (lf 68727329300533) (lf 1144013272338382900)) (node (node (lf 61027123601455) (lf 127555697705016) (lf 61027123601455) (lf 61027123601455)) (lf 1558297154291384394) (lf 136905708437736) (lf 136351119769646))) (node (node (node (lf 13355901063) (lf 9150368781461153497132) (lf 13355901063) (lf 13355901063)) (lf 135802102669463) (lf 16577781927) (lf 3293523)) (node (node (lf 117657878806662) (lf 90169080578056) (lf 117657878806662) (lf 117657878806662)) (lf 55531042086981) (lf 132507192058031) (lf 639043)) (node (node (lf 57727112241161) (lf 108861718052886) (lf 57727112241161) (lf 57727112241161)) (lf 62127843434573) (lf 139104664330421) (lf 1080980471888609364)) (node (node (lf 8781505959783715651750) (lf 8707800060372300988486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1810645) (lf 1720444884563640414) (lf 116560447045686))) (node (node (node (lf 13624254603) (lf 7822239238048180518958) (lf 13624254603) (lf 13624254603)) (lf 3825639465) (lf 16040960235) (lf 3490145)) (node (node (lf 157236471513110) (lf 108860778528776) (lf 157236471513110) (lf 157236471513110)) (lf 1035945575395639430) (lf 13577312605488510795824) (lf 16913031292)) (node (node (lf 11611234443) (lf 101166076067876) (lf 11611234443) (lf 11611234443)) (lf 14295916691) (lf 136905775538391) (lf 12214255656)) (node (node (lf 131953275027628) (lf 129757942218856) (lf 131953275027628) (lf 131953275027628)) (lf 1585320401457348688) (lf 3547567) (lf 13690994764)))) (node (node (node (node (lf 1597579) (lf 136353804124246) (lf 1597579) (lf 1597579)) (lf 134702591025331) (lf 7315726437) (lf 3457325)) (node (node (lf 95667109314694) (lf 9298077847537477845046) (lf 95667109314694) (lf 95667109314694)) (lf 8389107765) (lf 139104396091621) (lf 3391869)) (node (node (lf 125906229436549) (lf 96766553096206) (lf 125906229436549) (lf 125906229436549)) (lf 1044949476249731208) (lf 16443662515) (lf 1144021519279570988)) (node (node (lf 97318390243469) (lf 8560118009296671146032) (lf 97318390243469) (lf 97318390243469)) (lf 135804116164759) (lf 2039929) (lf 136350985551916))) (node (node (node (lf 1543626759) (lf 918829986595848232) (lf 1543626759) (lf 1543626759)) (lf 65424633159703) (lf 7449927751) (lf 3522875)) (node (node (lf 14295670933) (lf 9298239989218691383372) (lf 14295670933) (lf 14295670933)) (lf 1564849) (lf 62129856897103) (lf 13087637548)) (node (node (lf 1035923583015338118) (lf 129752305074196) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8707854109071898132620) (lf 136905641320629) (lf 1116992774085738550)) (node (node (lf 91277957943850287122169870) (lf 129754720993336) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1827027) (lf 136905574121656) (lf 109963242962996))) (node (node (node (lf 2751537159) (lf 9297969755648862617644) (lf 2751537159) (lf 2751537159)) (lf 7010591510958326464662) (lf 66528037642281) (lf 3359063)) (node (node (lf 3825393685) (lf 91268592222216) (lf 3825393685) (lf 3825393685)) (lf 125907840344261) (lf 1144046262788374758) (lf 786467)) (node (node (lf 31338833158153) (lf 127553416003606) (lf 31338833158153) (lf 31338833158153)) (lf 62128917192781) (lf 9298276040563618382004) (lf 136350381572192)) (node (node (lf 8781505959233624260750) (lf 127557308317776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1826911) (lf 140204310388959) (lf 136351656640566))) (node (node (node (lf 42334217674757) (lf 900815588220796974) (lf 42334217674757) (lf 42334217674757)) (lf 12416639157) (lf 1071986469458493610) (lf 3309923)) (node (node (lf 303139) (lf 114358336749576) (lf 303139) (lf 303139)) (lf 44535120453641) (lf 132507192107217) (lf 17047249022)) (node (node (lf 8633859947400709554314) (lf 127554355527716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12544308438262509879316) (lf 140204444672183) (lf 14227767336)) (node (node (lf 12282405043) (lf 134156391448686) (lf 12282405043) (lf 12282405043)) (lf 193520556818512) (lf 3244301) (lf 139651667968076))))) (node (node (node (node (node (lf 1106053) (lf 16643981390) (lf 1106053) (lf 1106053)) (lf 8929043885775664726162) (lf 1990885) (lf 3408159)) (node (node (lf 11610988677) (lf 8855392014166615818286) (lf 11610988677) (lf 11610988677)) (lf 516157) (lf 68727060930605) (lf 3457393)) (node (node (lf 1368227) (lf 135249057988616) (lf 1368227) (lf 1368227)) (lf 57729796874249) (lf 132507057660081) (lf 136350381572136)) (node (node (lf 59926672416805) (lf 8560081975002093977638) (lf 59926672416805) (lf 59926672416805)) (lf 990909030104334484) (lf 140204310421687) (lf 16912449576))) (node (node (node (lf 2483134469) (lf 16912449632) (lf 2483134469) (lf 2483134469)) (lf 134702591025317) (lf 16443580645) (lf 3244337)) (node (node (lf 12013723795) (lf 9298276005921082507318) (lf 12013723795) (lf 12013723795)) (lf 8523341879) (lf 132507057627309) (lf 3359103)) (node (node (lf 8412526040113556504708) (lf 8781587005880947834894) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1053954476615417994) (lf 66528306159669) (lf 1116988376039227438)) (node (node (lf 1062946280693907620) (lf 127555160834096) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1108007568553951382) (lf 1693419988264583224) (lf 109962840309806))) (node (node (node (lf 10134560903) (lf 116553870327848) (lf 10134560903) (lf 10134560903)) (lf 101717107957927) (lf 16577798375) (lf 3293511)) (node (node (lf 450583) (lf 9298239993616737894484) (lf 450583) (lf 450583)) (lf 614467) (lf 69826438324271) (lf 13087703092)) (node (node (lf 22542605918217) (lf 6494001593950499291158) (lf 22542605918217) (lf 22542605918217)) (lf 61028197556239) (lf 139104933028053) (lf 1080973874818842696)) (node (node (lf 105015240155303) (lf 8560226106682844512324) (lf 105015240155303) (lf 105015240155303)) (lf 6510321749) (lf 14020088509751603462204) (lf 12080382004))) (node (node (node (lf 109960357789828) (lf 9371765739143089799212) (lf 109960357789828) (lf 109960357789828)) (lf 9076653868811560468630) (lf 136904835899593) (lf 3391835)) (node (node (lf 153935386148872) (lf 8560081958509419560968) (lf 153935386148872) (lf 153935386148872)) (lf 56630687948871) (lf 1144045712696983726) (lf 16107044931)) (node (node (lf 57727649128457) (lf 8560036937906308562980) (lf 57727649128457) (lf 57727649128457)) (lf 16107839688) (lf 69827109511283) (lf 1135043456478969976)) (node (node (lf 62125695672361) (lf 130855843250256) (lf 62125695672361) (lf 62125695672361)) (lf 6376054863) (lf 1148553160883421374) (lf 13422559304)))) (node (node (node (node (lf 1597573) (lf 14227865684) (lf 1597573) (lf 1597573)) (lf 64324987297813) (lf 1892547) (lf 3522847)) (node (node (lf 1171471) (lf 9298276001523035996206) (lf 1171471) (lf 1171471)) (lf 417835) (lf 68726792233005) (lf 3408249)) (node (node (lf 29140078370853) (lf 1146892) (lf 29140078370853) (lf 29140078370853)) (lf 128106595131529) (lf 1085498367919390896) (lf 819749701120606252)) (node (node (lf 90673421184014633310388236) (lf 114360350015526) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1098999269653250196) (lf 140204310192311) (lf 100067101294636))) (node (node (node (lf 11074084997) (lf 139654083887216) (lf 11074084997) (lf 11074084997)) (lf 1098979476296319140) (lf 15906676901) (lf 3424565)) (node (node (lf 3556941829) (lf 1144024264971239496) (lf 3556941829) (lf 3556941829)) (lf 1564855) (lf 9298240007368016167084) (lf 3473791)) (node (node (lf 88859811120682653817520134) (lf 130851414065166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 100344827939109294114947084) (lf 68727597867061) (lf 98966986031156)) (node (node (lf 1433647) (lf 108863999754296) (lf 1433647) (lf 1433647)) (lf 761939) (lf 136905775554745) (lf 117659421818926))) (node (node (node (lf 11208351879) (lf 1144052852273938472) (lf 11208351879) (lf 11208351879)) (lf 135802505339063) (lf 16040911047) (lf 3359055)) (node (node (lf 118209782145171) (lf 6125057697579801018376) (lf 118209782145171) (lf 118209782145171)) (lf 1663171) (lf 140203907735787) (lf 13423370312)) (node (node (lf 57727649128487) (lf 9076590800270807924758) (lf 57727649128487) (lf 57727649128487)) (lf 100949364644899552838074382) (lf 136905641074869) (lf 1135019269370642508)) (node (node (lf 96218744414351) (lf 127556503011396) (lf 96218744414351) (lf 96218744414351)) (lf 8389369933) (lf 16980476124) (lf 139650057355316))) (node (node (node (lf 9814001136676590682123) (lf 9371900847131911159852) (lf 9814001136676590682123) (lf 9814001136676590682123)) (lf 66524279136309) (lf 1117020816129425608) (lf 3408225)) (node (node (lf 14765162636) (lf 7674728314962298044424) (lf 14765162636) (lf 14765162636)) (lf 118210990497927) (lf 62129856913457) (lf 16644595832)) (node (node (lf 3154485291) (lf 8560081973902582349860) (lf 3154485291) (lf 3154485291)) (lf 102158438002440724053245970) (lf 69826975031351) (lf 1144052856904466556)) (node (node (lf 132503030849709) (lf 1949806) (lf 132503030849709) (lf 132503030849709)) (lf 778319) (lf 3416479) (lf 13690847308)))) (node (node (node (node (lf 1597575) (lf 139652204838996) (lf 1597575) (lf 1597575)) (lf 93091568007182266614972436) (lf 1925283) (lf 3326247)) (node (node (lf 9961593105863866925062) (lf 9298239976024551850036) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1466539) (lf 139104127639757) (lf 3187075)) (node (node (lf 99517413499013) (lf 90169483231246) (lf 99517413499013) (lf 99517413499013)) (lf 8560226109437932765320) (lf 7986913395) (lf 1135001675037114412)) (node (node (lf 130304007577771) (lf 1359910) (lf 130304007577771) (lf 130304007577771)) (lf 12617996332616565440534) (lf 9372063017957968232630) (lf 117659287601196))) (node (node (node (lf 13221666949) (lf 954857684640038952) (lf 13221666949) (lf 13221666949)) (lf 31339772698647) (lf 7986815079) (lf 3359035)) (node (node (lf 117110136283283) (lf 9150539935839179931724) (lf 117110136283283) (lf 117110136283283)) (lf 17114325175) (lf 9298240007367613317292) (lf 1335336)) (node (node (lf 127005338427527) (lf 101165002326036) (lf 127005338427527) (lf 127005338427527)) (lf 8707854109071898132676) (lf 68727329169461) (lf 1144021519816441908)) (node (node (lf 61026184060943) (lf 135252279214136) (lf 61026184060943) (lf 61026184060943)) (lf 1827037) (lf 1121531563521933496) (lf 138550143057966))) (node (node (node (lf 13356032135) (lf 9371729710346070769708) (lf 13356032135) (lf 13356032135)) (lf 100617327796375) (lf 15503777959) (lf 3375445)) (node (node (lf 117659959222418) (lf 90169080578056) (lf 117659959222418) (lf 117659959222418)) (lf 46734412128261) (lf 140203907735727) (lf 1597518)) (node (node (lf 31339370061861) (lf 114359276273686) (lf 31339370061861) (lf 31339370061861)) (lf 53331750412361) (lf 134705544077493) (lf 1135023667417153620)) (node (node (lf 8781442908838841073806) (lf 114362497499206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 16980353229) (lf 1720444884563509310) (lf 117659958689846))) (node (node (node (lf 11476787339) (lf 8855256906177794457646) (lf 11476787339) (lf 11476787339)) (lf 66524279119913) (lf 15906726059) (lf 3514795)) (node (node (lf 157236471513102) (lf 114358336749576) (lf 157236471513102) (lf 157236471513102)) (lf 1646665) (lf 13577312605488242360368) (lf 17046683683)) (node (node (lf 15772000427) (lf 114360215797796) (lf 15772000427) (lf 15772000427)) (lf 16309215443) (lf 136905775538359) (lf 13422362664)) (node (node (lf 1466419) (lf 134155988795496) (lf 1466419) (lf 1466419)) (lf 1585320401457348688) (lf 3227913) (lf 131955086458956)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 99517816152213) (lf 7047258181) (lf 3440943)) (node (node (lf 11678113930) (lf 1135007169977630774) (lf 11678113930) (lf 11678113930)) (lf 8389107757) (lf 132507057823949) (lf 3416479)) (node (node (lf 810742502000967812) (lf 8560081961807954444302) (lf 810742502000967812) (lf 810742502000967812)) (lf 5302231115) (lf 16577880243) (lf 810743601377476654)) (node (node (lf 130304007577765) (lf 108863462883376) (lf 130304007577765) (lf 130304007577765)) (lf 122609976533143) (lf 66528440393833) (lf 138550008840236))) (node (node (node (lf 4764852231) (lf 1135002771930857512) (lf 4764852231) (lf 4764852231)) (lf 93694038668630720082395158) (lf 7986798663) (lf 3350935)) (node (node (lf 954862087049461892) (lf 9298276018015710412876) (lf 954862087049461892) (lf 954862087049461892)) (lf 1515697) (lf 69826572574799) (lf 11677319203)) (node (node (lf 1035927981061849222) (lf 134150351650836) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 8707854107422429315212) (lf 139104664576213) (lf 1135007172595253302)) (node (node (lf 91277957943849737030778894) (lf 130854232637496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 1827019) (lf 2072701) (lf 112162266251316))) (node (node (node (lf 4899282953) (lf 7527091331768779194412) (lf 4899282953) (lf 4899282953)) (lf 9076653869361651925158) (lf 108807456308923179341512744) (lf 3408215)) (node (node (lf 3825377289) (lf 8560036922513145774088) (lf 3825377289) (lf 3825377289)) (lf 125908377247941) (lf 9372026984762366017710) (lf 1335392)) (node (node (lf 57728185999397) (lf 129752439291926) (lf 57728185999397) (lf 57728185999397)) (lf 62128917192777) (lf 9150688575524852891828) (lf 138549404860512)) (node (node (lf 1450033) (lf 135253889826896) (lf 1450033) (lf 1450033)) (lf 6510338135) (lf 140204243271902) (lf 138550679928886))) (node (node (node (lf 1207006482449645572) (lf 8855337970971087274030) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 136901614297269) (lf 1941613) (lf 3342691)) (node (node (lf 319523) (lf 127552476479496) (lf 319523) (lf 319523)) (lf 57729259986953) (lf 132507192107185) (lf 107213926793256)) (node (node (lf 1417261) (lf 129753378816036) (lf 1417261) (lf 1417261)) (lf 12544308434414017740820) (lf 136905775440087) (lf 14362001448)) (node (node (lf 12148170899) (lf 135256305746036) (lf 12148170899) (lf 12148170899)) (lf 193520556802128) (lf 3244303) (lf 14227767374))))) (node (node (node (node (node (lf 1138821) (lf 16912449614) (lf 1138821) (lf 1138821)) (lf 1482805) (lf 1876163) (lf 3440927)) (node (node (lf 13758472325) (lf 9150539919346505515054) (lf 13758472325) (lf 13758472325)) (lf 499755) (lf 62129722466349) (lf 3482023)) (node (node (lf 1400995) (lf 82472767504396) (lf 1400995) (lf 1400995)) (lf 114912455614661) (lf 132506789224625) (lf 138551552344104)) (node (node (lf 59926672416781) (lf 96768163708966) (lf 59926672416781) (lf 59926672416781)) (lf 1098999269653364884) (lf 135805995245751) (lf 17046683688))) (node (node (node (lf 4630814725) (lf 17046683744) (lf 4630814725) (lf 4630814725)) (lf 134702591025301) (lf 15638241445) (lf 3277107)) (node (node (lf 945853788350218387) (lf 9372062982216054931510) (lf 945853788350218387) (lf 945853788350218387)) (lf 516143) (lf 139104127590605) (lf 3383707)) (node (node (lf 1368103) (lf 114358739402766) (lf 1368103) (lf 1368103)) (lf 1679437) (lf 68727329415221) (lf 1135002774548742190)) (node (node (lf 1062946280693907596) (lf 130853695766576) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1108003719927611542) (lf 1693419988264484920) (lf 112161863598126))) (node (node (node (lf 11208302727) (lf 1080980466318344232) (lf 11208302727) (lf 11208302727)) (lf 101717107957911) (lf 15638257863) (lf 3342663)) (node (node (lf 712727) (lf 9372026969911710318676) (lf 712727) (lf 712727)) (lf 680003) (lf 69826438291535) (lf 12214255651)) (node (node (lf 57727112241189) (lf 9076545764274534137878) (lf 57727112241189) (lf 57727112241189)) (lf 61028197523471) (lf 139104933028021) (lf 1117002671837872200)) (node (node (lf 97318524477583) (lf 8707800059272789360708) (lf 97318524477583) (lf 97318524477583)) (lf 6510321741) (lf 139104597410012) (lf 131953475846196))) (node (node (node (lf 13422895238) (lf 9150503889449974857772) (lf 13422895238) (lf 13422895238)) (lf 1515577) (lf 136905372803273) (lf 3539291)) (node (node (lf 1220749) (lf 96766150443016) (lf 1220749) (lf 1220749)) (lf 47834057990151) (lf 1974385) (lf 16107724912)) (node (node (lf 57728185999369) (lf 91270471270436) (lf 57728185999369) (lf 57728185999369)) (lf 131955422757064) (lf 69827109511255) (lf 1135043458626453624)) (node (node (lf 1369121227842879528) (lf 135253889826896) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 8523604055) (lf 3260675) (lf 131954818023496)))) (node (node (node (node (lf 1138823) (lf 131955623329876) (lf 1138823) (lf 1138823)) (lf 93089501971846011145191444) (lf 1892515) (lf 3227941)) (node (node (lf 5301723147) (lf 9372062977818008420398) (lf 5301723147) (lf 5301723147)) (lf 1414164371881738282) (lf 139104396091627) (lf 3424633)) (node (node (lf 29140078338053) (lf 6051207674188580175886) (lf 29140078338053) (lf 29140078338053)) (lf 128107132035209) (lf 1085498367650955440) (lf 900827139401121836)) (node (node (lf 90673421238057828838834188) (lf 114360350015526) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1761367) (lf 135805189939383) (lf 112161729380396))) (node (node (node (lf 11074117765) (lf 138555109113976) (lf 11074117765) (lf 11074117765)) (lf 1098979476296319124) (lf 16443547845) (lf 3522869)) (node (node (lf 5704687637) (lf 9372026963314640552008) (lf 5704687637) (lf 5704687637)) (lf 1564847) (lf 8855504637150434525356) (lf 3506559)) (node (node (lf 88859811120685952352403462) (lf 134149948997646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 112713566560397) (lf 66528306044981) (lf 1116991674574110772)) (node (node (lf 26941189316623) (lf 114361557975096) (lf 26941189316623) (lf 26941189316623)) (lf 761931) (lf 136905775456441) (lf 11677728814))) (node (node (node (lf 13355835527) (lf 6715398563727063498796) (lf 13355835527) (lf 13355835527)) (lf 101717107859607) (lf 16040911015) (lf 3457359)) (node (node (lf 118209782145159) (lf 6789140484234552836104) (lf 118209782145159) (lf 118209782145159)) (lf 1728707) (lf 132507192090799) (lf 13690830915)) (node (node (lf 31338833174537) (lf 96767089967126) (lf 31338833174537) (lf 31338833174537)) (lf 1712209) (lf 139104664461525) (lf 1144026468625399884)) (node (node (lf 131403384971431) (lf 114362497499206) (lf 131403384971431) (lf 131403384971431)) (lf 14832804045) (lf 139104597410012) (lf 112162400469046))) (node (node (node (lf 9597722763) (lf 7527082325669036064814) (lf 9597722763) (lf 9597722763)) (lf 3825655849) (lf 1117024664621465800) (lf 3440993)) (node (node (lf 157234323701774) (lf 107761266884616) (lf 157234323701774) (lf 157234323701774)) (lf 127008023044231) (lf 62129722695729) (lf 16912769148)) (node (node (lf 3154468875) (lf 96768029491236) (lf 3154468875) (lf 3154468875)) (lf 14430150867) (lf 113038991888536552793096246) (lf 11543085096)) (node (node (lf 16174686383) (lf 1998964) (lf 16174686383) (lf 16174686383)) (lf 1040479) (lf 3449251) (lf 116561923440716)))) (node (node (node (node (lf 1204363) (lf 14362083414) (lf 1204363) (lf 1204363)) (lf 93091568025198314593222676) (lf 1990819) (lf 3457321)) (node (node (lf 95667109314694) (lf 918834384776822838) (lf 95667109314694) (lf 95667109314694)) (lf 12752142506) (lf 139104127639725) (lf 3219847)) (node (node (lf 125906229502117) (lf 91268994875406) (lf 125906229502117) (lf 125906229502117)) (lf 1044945627757707400) (lf 7986896979) (lf 1135014320024813612)) (node (node (lf 95119232770189) (lf 127554489745446) (lf 95119232770189) (lf 95119232770189)) (lf 12618104422856248672278) (lf 9150697582724241866934) (lf 11543511084))) (node (node (node (lf 13221798021) (lf 1135001672419213352) (lf 13221798021) (lf 13221798021)) (lf 30239992635415) (lf 7047274567) (lf 3391803)) (node (node (lf 12147925125) (lf 9298113888429124780108) (lf 12147925125) (lf 12147925125)) (lf 17114325167) (lf 1957999) (lf 1597480)) (node (node (lf 819750800901554310) (lf 114359142055956) (lf 819750800901554310) (lf 819750800901554310)) (lf 8117504253868195217548) (lf 139104933028083) (lf 954863187500105782)) (node (node (lf 61026049777679) (lf 1507384) (lf 61026049777679) (lf 61026049777679)) (lf 1810643) (lf 136905708437688) (lf 139649654702126))) (node (node (node (lf 7305658333200028598407) (lf 7527082324569524437036) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 135801968418967) (lf 9076870068535266164902) (lf 3391829)) (node (node (lf 117659959222406) (lf 6494001586253917896712) (lf 117659959222406) (lf 117659959222406)) (lf 97926681079912863791333380) (lf 140203773485231) (lf 14362001475)) (node (node (lf 26940786647049) (lf 135249997512726) (lf 26940786647049) (lf 26940786647049)) (lf 62128917192783) (lf 9298276040563618513108) (lf 1144030864524427348)) (node (node (lf 8781505959783715651726) (lf 1622086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1810637) (lf 1720444884026638398) (lf 12214599734))) (node (node (node (lf 909820592747806859) (lf 9150404811357684154414) (lf 909820592747806859) (lf 909820592747806859)) (lf 8120639541) (lf 16040943819) (lf 3539297)) (node (node (lf 1288081174635397134) (lf 8560226073697495678984) (lf 1288081174635397134) (lf 1288081174635397134)) (lf 57729259987013) (lf 13577312604388730732592) (lf 17046986878)) (node (node (lf 11745452171) (lf 127554355527716) (lf 11745452171) (lf 11745452171)) (lf 14430134419) (lf 140204444672231) (lf 13690830888)) (node (node (lf 3691421747) (lf 135255500439656) (lf 3691421747) (lf 3691421747)) (lf 193520556818524) (lf 3326217) (lf 136353133035596)))) (node (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 134702322573477) (lf 7047258149) (lf 3457327)) (node (node (lf 11678113926) (lf 9371900852629469298742) (lf 11678113926) (lf 11678113926)) (lf 1564735) (lf 132507057823917) (lf 3441021)) (node (node (lf 1026919682631049378) (lf 8781442890692871716878) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 15772262603) (lf 16309182643) (lf 819750800632234030)) (node (node (lf 130304007577741) (lf 114361021104176) (lf 130304007577741) (lf 130304007577741)) (lf 135804653068439) (lf 66528440393785) (lf 139649520484396))) (node (node (node (lf 2617434119) (lf 100060793061416) (lf 2617434119) (lf 2617434119)) (lf 93696104730989123407855638) (lf 7986798631) (lf 3547567)) (node (node (lf 1237015) (lf 1080980466318344270) (lf 1237015) (lf 1237015)) (lf 12752191664) (lf 69826572574767) (lf 11678277678)) (node (node (lf 8486322024707295297670) (lf 9002749780780306956310) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8707854109071898083468) (lf 139104664576181) (lf 1144014371850010678)) (node (node (lf 97318524510375) (lf 134152767569976) (lf 97318524510375) (lf 97318524510375)) (lf 1728715) (lf 1711436585663037500) (lf 12080234548))) (node (node (node (lf 9740205152082650513412) (lf 819749695416352812) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 9076653869361651925142) (lf 136905372803303) (lf 3424599)) (node (node (lf 1261038683465875464) (lf 91268592222216) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 8412670170696942895236) (lf 1080995317913796782) (lf 786499)) (node (node (lf 57727112224777) (lf 6494001601647080685604) (lf 57727112224777) (lf 57727112224777)) (lf 132505178579145) (lf 9298262528114529304756) (lf 139648916504672)) (node (node (lf 26941189365801) (lf 1704016) (lf 26941189365801) (lf 26941189365801)) (lf 6510338127) (lf 140204243271870) (lf 139650191573046))) (node (node (node (lf 11610988683) (lf 9371846805035894243374) (lf 11610988683) (lf 11610988683)) (lf 16711622839) (lf 68726792478797) (lf 3211625)) (node (node (lf 352291) (lf 1114120) (lf 352291) (lf 352291)) (lf 57729796874309) (lf 132507192074449) (lf 95668450738216)) (node (node (lf 26941055131685) (lf 134151425392676) (lf 26941055131685) (lf 26941055131685)) (lf 12544308438262509764628) (lf 136905775440055) (lf 786472)) (node (lf 16308936883) (lf 106994141370981130044981282) (lf 3375385) (lf 14362001486))))) (node (node (node (node (node (lf 1204357) (lf 17046683726) (lf 1204357) (lf 1204357)) (lf 29140480991253) (lf 1925351) (lf 3473695)) (node (node (lf 13758734477) (lf 9298113871936450363438) (lf 13758734477) (lf 13758734477)) (lf 516147) (lf 68726792429645) (lf 3252619)) (node (node (lf 1466531) (lf 90169349013516) (lf 1466531) (lf 1466531)) (lf 128106595147913) (lf 1085498367919587536) (lf 783720904101576748)) (node (node (lf 90671650296583557193433100) (lf 8560118003799113007142) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1098995421161226388) (lf 140204310323415) (lf 95669054717996))) (node (node (node (lf 9463472261) (lf 136355548954736) (lf 9463472261) (lf 9463472261)) (lf 134702322458773) (lf 16443613413) (lf 3375413)) (node (node (lf 1220629) (lf 9372080996614564446262) (lf 1220629) (lf 1220629)) (lf 8523341871) (lf 139104127590573) (lf 3408255)) (node (node (lf 30239724216359) (lf 130851414065166) (lf 30239724216359) (lf 30239724216359)) (lf 100344827939109294114947140) (lf 68727597867109) (lf 1144009973803499566)) (node (node (lf 1062944631225090188) (lf 134152230699056) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1108007568553853078) (lf 1693419988130267192) (lf 11677581358))) (node (node (node (lf 13355786375) (lf 1135023662652096552) (lf 13355786375) (lf 13355786375)) (lf 135802102669491) (lf 15638257831) (lf 3391821)) (node (node (lf 5838921751) (lf 9372081013107238862932) (lf 5838921751) (lf 5838921751)) (lf 1614019) (lf 61029808201775) (lf 12215148598)) (node (node (lf 31339370061863) (lf 91269531746326) (lf 31339370061863) (lf 31339370061863)) (lf 100949364644900102929465414) (lf 136905641205973) (lf 1135017070347386952)) (node (node (lf 131403519221927) (lf 114362363281476) (lf 131403519221927) (lf 131403519221927)) (lf 8389402717) (lf 16980541676) (lf 136351522422836))) (node (node (node (lf 13422895236) (lf 9298077842039919706156) (lf 13422895236) (lf 13422895236)) (lf 31339772813353) (lf 1117024664621465828) (lf 3318163)) (node (node (lf 1810581) (lf 8560117987306438590472) (lf 1810581) (lf 1810581)) (lf 98531217785703672605851654) (lf 62129856946257) (lf 16643981347)) (node (node (lf 89464347826477860678582308) (lf 6789194542823244169252) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5839167571) (lf 69827109511223) (lf 1144050655733727352)) (node (node (lf 11216124826914795126824) (lf 1900648) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 778327) (lf 3293443) (lf 138551887888456)))) (node (node (node (node (lf 1204359) (lf 136353669906516) (lf 1204359) (lf 1204359)) (lf 93091568025198314593337380) (lf 1990891) (lf 3162407)) (node (node (lf 5301723143) (lf 8855355988668131672116) (lf 5301723143) (lf 5301723143)) (lf 1564851) (lf 132507057873101) (lf 3449251)) (node (node (lf 55528894341157) (lf 6789077437138304417806) (lf 55528894341157) (lf 55528894341157)) (lf 1044949476249747652) (lf 1085497268139327664) (lf 94568939520044)) (node (node (lf 90673421238059478307602444) (lf 127554489745446) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 65426781003847) (lf 9372063017957968363734) (lf 11543363628))) (node (node (node (lf 13221601413) (lf 139654620758136) (lf 13221601413) (lf 13221601413)) (lf 1098977826827436180) (lf 16443547813) (lf 3359031)) (node (node (lf 12147925139) (lf 1144026463994495052) (lf 12147925139) (lf 12147925139)) (lf 2089151) (lf 9298240007368015970476) (lf 3539327)) (node (node (lf 100617059360903) (lf 90169885884436) (lf 100617059360903) (lf 100617059360903)) (lf 130306155323533) (lf 66528305913909) (lf 1135006073083625524)) (node (node (lf 61026184060967) (lf 114361557975096) (lf 61026184060967) (lf 61026184060967)) (lf 778323) (lf 136905641238713) (lf 131953073193006))) (node (node (node (lf 11208417415) (lf 7822203208151649861676) (lf 11208417415) (lf 11208417415)) (lf 135802102669479) (lf 16577781959) (lf 3277139)) (node (node (lf 100065692762246) (lf 7305649318299359805448) (lf 100065692762246) (lf 100065692762246)) (lf 46734412161093) (lf 140203907735783) (lf 13691805772)) (node (node (lf 57728185999399) (lf 101165136543766) (lf 57728185999399) (lf 57728185999399)) (lf 53331750412365) (lf 139104664461493) (lf 136350381572174)) (node (node (lf 7010555477762724118670) (lf 8560226107782356140102) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16980353237) (lf 2089087) (lf 12214452278))) (node (node (node (lf 11476770955) (lf 9297969756748374245422) (lf 11476770955) (lf 11476770955)) (lf 8120639543) (lf 1117024664621449416) (lf 3473761)) (node (node (lf 157236471185422) (lf 7674737322161552801800) (lf 157236471185422) (lf 157236471185422)) (lf 1035945575462789314) (lf 13577312605488510992464) (lf 16912449603)) (node (node (lf 11745468587) (lf 8560118002699601379364) (lf 11745468587) (lf 11745468587)) (lf 16309199059) (lf 140204444672243) (lf 11677319208)) (node (node (lf 16174686381) (lf 2015350) (lf 16174686381) (lf 16174686381)) (lf 17114587351) (lf 3482023) (lf 117661435084876)))) (node (node (node (node (lf 1335435) (lf 131955757547606) (lf 1335435) (lf 1335435)) (lf 101716973740197) (lf 8929278100447367282850) (lf 3391789)) (node (node (lf 9597698182) (lf 7822338321638029361206) (lf 9597698182) (lf 9597698182)) (lf 4094074925) (lf 130307900154029) (lf 3375485)) (node (node (lf 125905692565637) (lf 91268994875406) (lf 125905692565637) (lf 125905692565637)) (lf 1044949476249747592) (lf 16577896691) (lf 1144008874291871788)) (node (node (lf 130303739125925) (lf 101166881374256) (lf 130303739125925) (lf 130303739125925)) (lf 12618104422856248573974) (lf 9372063017957162926262) (lf 131952938975276))) (node (node (node (lf 1006706695) (lf 1144008871808172072) (lf 1006706695) (lf 1006706695)) (lf 65424633258007) (lf 7986864231) (lf 3506491)) (node (node (lf 14295408773) (lf 9150666036628746534988) (lf 14295408773) (lf 14295408773)) (lf 1564857) (lf 62129856929871) (lf 11544059948)) (node (node (lf 1035927981531652258) (lf 1212436) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 8707800064226900869260) (lf 136905641320661) (lf 100066497658934)) (node (node (lf 91276186993368266130636814) (lf 127555697705016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1810635) (lf 136905708339384) (lf 100067638165556))) (node (node (node (lf 1122313) (lf 8855247897879028072492) (lf 1122313) (lf 1122313)) (lf 105015642742935) (lf 1908841) (lf 3424597)) (node (node (lf 1543675913) (lf 6789149491433807593480) (lf 1543675913) (lf 1543675913)) (lf 117111747322053) (lf 140203773452463) (lf 14362894422)) (node (node (lf 57727649128485) (lf 1228822) (lf 57727649128485) (lf 57727649128485)) (lf 53331750395977) (lf 9298276040563618513076) (lf 1144030866671910996)) (node (node (lf 8781505959783715618958) (lf 127556637229126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 2072797) (lf 14093884494345342271550) (lf 131953610063926))) (node (node (node (lf 1155085) (lf 9297978763947629002798) (lf 1155085) (lf 1155085)) (lf 8120639529) (lf 16040943787) (lf 3260771)) (node (node (lf 1335331) (lf 8707800026287440527368) (lf 1335331) (lf 1335331)) (lf 40136939708425) (lf 132507192107241) (lf 17046683715)) (node (node (lf 15772016811) (lf 1343524) (lf 15772016811) (lf 15772016811)) (lf 1744981) (lf 140204444672215) (lf 639016)) (node (node (lf 92487031301390908245950482) (lf 134156257230956) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1585320401457348688) (lf 3391755) (lf 138552156323916)))) (node (node (node (node (lf 7158066364012550996100) (lf 16107044960) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 134702322573461) (lf 6778560549) (lf 3506479)) (node (node (lf 10134659219) (lf 963870382258569270) (lf 10134659219) (lf 10134659219)) (lf 4228309039) (lf 139104396091597) (lf 3473789)) (node (node (lf 1026915284114751620) (lf 96766553096206) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 13758980235) (lf 1108019665060905138) (lf 954858789453594670)) (node (node (lf 130303739076749) (lf 130853695766576) (lf 130303739076749) (lf 130303739076749)) (lf 135804116066455) (lf 66528440295481) (lf 98967723868206))) (node (node (node (lf 4765048839) (lf 954863182198259752) (lf 4765048839) (lf 4765048839)) (lf 93696104703966975552176150) (lf 6912794663) (lf 3195205)) (node (node (lf 188435) (lf 1135023662652096590) (lf 188435) (lf 188435)) (lf 565315) (lf 62129856700463) (lf 13087653934)) (node (node (lf 26940786663461) (lf 9076536757075279380502) (lf 26940786663461) (lf 26940786663461)) (lf 61028331806735) (lf 134706483601589) (lf 918844288233209928)) (node (node (lf 97318524510351) (lf 135252279214136) (lf 97318524510351) (lf 97318524510351)) (lf 122060556353738) (lf 1711436585662906428) (lf 116560312827956))) (node (node (node (lf 9195012228) (lf 7822239236948668891180) (lf 9195012228) (lf 9195012228)) (lf 9076626847213796245654) (lf 132506789404873) (lf 3539287)) (node (node (lf 153935386165268) (lf 6789194527430081380360) (lf 153935386165268) (lf 153935386165268)) (lf 8412670172895966150788) (lf 1144046262788374702) (lf 1597536)) (node (node (lf 31339370061833) (lf 6789149506826970382372) (lf 31339370061833) (lf 31339370061833)) (lf 14027423944) (lf 9298276040562678857908) (lf 1117024662070427760)) (node (node (lf 62125695688749) (lf 127557308317776) (lf 62125695688749) (lf 62125695688749)) (lf 8523620447) (lf 140204243140798) (lf 112163608428616))) (node (node (node (lf 13758472331) (lf 9150503890549486485550) (lf 13758472331) (lf 13758472331)) (lf 16711622837) (lf 68726792478765) (lf 3342697)) (node (node (lf 417827) (lf 127552476479496) (lf 417827) (lf 417827)) (lf 44535120437257) (lf 132507192074417) (lf 112163272884264)) (node (node (lf 24741897609229) (lf 6789194543922755797030) (lf 24741897609229) (lf 24741897609229)) (lf 134704470204565) (lf 136905775308983) (lf 16107044904)) (node (lf 12282388627) (lf 1892581) (lf 3424537) (lf 786510))))))
set_option maxRecDepth 524288 in
private def p17555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169a54ac03102352a4e05e856104b92a46212811c951f0ac450681d8951b2a3414a4a57805a047a16ec43105b910760188a56873714641014227806210bc113812086470e6c5124023883a008a038c0710645188e10184030241079e31181e6951b11dc0bc405d804200dc02e42dd806a0b7252fc5f500b9295e2128a178442048231fc31d08f1116e0fc825c88a7114c09c42bf81861f3a088c2bf0c7e116a011c02303020442501c42f024125be0fc82b104b90e8e1d983a292d7109408f4967886204824b1c431023d1a960cc811e867b00ac02f4337866e0edc19e469b8a6a105a347c2ab05791a261fa86350cd51a160fc82288d03114409c467b82ee105a1bfc37f05bd01be23b806f02f119e650c868c8883110421084f708cd19de21184430b52119a339c2b3052902ce05980a488d7110c2d6846a8ccb19944b7895f0296259a338c31f00e9199e1588a168ccb19944b5814712c519960a7816112b9198e2138a5e874f11241d344398566295a094c439025118f60248a028653010402f4261858e0982096c34f065103ee07d812c8c1718f4305463b8ce619c22f4c63b0bd10dae333836a8bcf199c2f346498d0a192230ac6850c2918ae347862a8c6b1a6c31a45e58d361792035c69b00d5191e34d86468c6f1a9431b462f8d4a18ba312c6810c4907de34081f68cc31a0434443fd8cf60ff2328c67907f9193e33b83fc876319941d846378cc20ec231ac66307610dae328836a8c4b193c1b5428d8c6e0a322f2c635051907de31281f68003179400045e78bce00022f4c5e9000129de0808a76936700fc4d9432385960c8a529c3eb14a50936027824c8397012c0e54179820a05e209cc103027104de08181368247040409141218202048208ec1010239047e080811e826b040c09a42df858e0b7a101c1070405046e080811a94b30acc52c4a2180a62882508c3d314212a2e149829104b52a2600f840b02712a1e022805e950b010c02f4a0585622812309c63b0c25283612182948133017c00280988cff283402f46438206190a32ac66b05cf1a6c32a412981f60b9c0da81288c23184432a464388a2190a2fac5f50cfe116a520c3df148118ce35286330519024e1a2809305cf10e41a282e68d2b040c34a438b8afe097a1c3c387076a0e2a320c57f051d0b7616382dc8bf700a402f4093812617ec320462188021372013c02700bd183e310860e950715bc20b4a5f94be12b209dc10302751a1e23884ac8c87093c09d45f788e2137221ec177052904ae07d843d047204aa035c5f700d5184634d866b07e504a632181290cce18421d3c59109aa105a1d2c803104e12ec417428f874a0ee41d342618a2e10b420b425f84be0a3c13045fb8d0e17ea540c0070006033a53fc00301a129f620a8409038a012c09c42ef85920bba53dc6a301e11a56029869481ab0ecc15985de801b009c02f800d0111034e06a800f01a5157e2bc8a3a8ab30404016811a8967157c2018558895f12cc20084ae8c331a1430c4a7982d606e253bc4310245092e28b8556848f092c1238294813f027c068467f8c7619fa2cbc0b90459164e2c984090b2d292e1568a4a94eb1abc31cc28d0c7a18e2539c23d0d5218c6347863094e30dbc28f4a6f80da025a536c10502e2007a535c011082d26ce21f82e785820b9a2d0c5a1136529a60fc829494cf040c22684168d271a4c3e485290f7d1a4e295852f1021188e34386228c431a4c3104a6582de073a34cc3550eed195e34786568d1b110423345eb8d3217ac33583f48bdb1a742d182d58bda1a3215fc2bf05a9044607c811094c70a642de4a6189c2137252fc193052901ce0b78073012929762a885c886530c6c1e2832894b70f3416b833494b30fbc2c585de94af177412781d694ab0a8406180f094a70a9404880f294a311941ae850e949f153429d8416949b0a6c24585c0949705bc0f481d494930abc2f04395872a19743024a4787a6172a522c5c90b96145c213841680cf07b4284406580ce000c0324a43802a003c04b432388ea0c8a178c05105e129061fb8a3f8baa17fe1fd8668873f1a3c2ff42f185920e7c22782f0947b0ad42f1424d8206093409d4a3b8566177251cc103088e04e20e5c0730396025251bc201052928d60fc825a93b726b44ec859f13b528ae1b683be8387070c0de82948c0328ac3004a33896a0752518c5ef0c0d280e04b8015019d1936501864c827b040c09e4a2f8146033a516c09f019d28ae3528668945302dc058801e944f0f341c14a2585920bc2511c67d07ed288608184530279192e1b683888bf31a1c2fc462d8d4a192a2f8c5f10c591a56229813a8cb31a9432c45ef8bde193230bc69b0c2d19f64ff866a8cbb17b432e463f8c7e1a5433e4a1f8a560a642df4a1d88b2042c4b54a1b8c561a3c34e446f82de0742236c46d07fe11ba207c409081e136250cc3ff08021362341c5ef0d05285e131829303b1285608281070529284e0b781a4942312a42e64a0f88b213ca506c005012d18a634d862894170b2c16683be94130d9c1bc4a0786ce0e52502c1f909c305bc14a44df81221f8204ec4df080e138204dc09b001a0272501c6850d551876342861c94030db41c249ff8d361a624fec6a50c011a8e35686098ce618221fdc6a50d450fe61aa83dd07ed0ea61fd83a907f1) (ReplayFast.packedGroup 6 0x16da5cdc6ad0c122c0a5ccc57904b906e625f81b8972f0abc15e4b9582b6260a465c8d71196056c46d4b9389422bba5c8c5690c9b0d9c1cac3e707290fa61f4864c808b010402281ce971f04ec0e7421791ca26140a1896c832f085c0cb4b8d855a07a415e4b6782262d9a5c5c40b082213625c4c54f094e171a5c3c44708cd057e0af81630292261a5c2c4b50ba92e0e1b985710a72147a53dc2a907da29ec2ea4b8191fe055c4694b7f88e22ca2477c2f511dd2da61548b689263239449880d712992df64fe8a20832f065c14a4b1387a22c4a5bdc4670d1a110c2ee4b5d896a2d725bcc3e705520f940648a7a96ef26dc5bacb73029e053447f421b84360a525b9c98911ba05644b24b71822602d4114409980820262039c1f90af2096a024c04900e52dbe15682bc96d305bc0e7846f011612d45b4845296db2ae457385dc96d707540e7844d008a04ea5b4c6a30ba92cae4728b2b13092a065408a84960f12745834b67810606825b2c0c304792c961e88b2494430fb452a413595ce288409a804f051d162e2c585e296c715145864b618ac22a92550c4a11541069e0d3822896bf128c0d44b5d8ac2178a24fc49f148d2a6e1f48a9a96b71a541474a93954a2a4c0784b59820e2d025abc1eb02de0ad42698a6b166a11442374a338baa28cc2294b5582e60a5259ec08716792d4e0f9863291db07ec27040e9816a23b2038c0e9010e01c25a8c04f02712d3e2aa822c969b02bc05a801e866f0b5c19b4b4b8a42165a5a4c471034518861ff8620968f0a4c33d4b45852608aa44fc0c5113d147e0fe851e968708ac1168031023d2d060fd801e962b0f3416b8b15070106e652982a503712cfe29485a2967b0f540754b3b833e08ba58fc589163d2cd60e88b3503a92ce60fc8b37856a16242c1867b942a19ec14a4b35809604ea599c1fd05292cc620183ff0b292cbe01782de965b0cbc1b04a2586320c3c0238a249657011409a4b2983462c9e10b8294964b02e40754b2387aa021c075822103512c8626b8416963f160c20b4b1d82e618fa58dc08703492c6626a863e8d4b00b43524b1781920f9c0784b15877a0cca589c0b9010e03aa56bc48115ad2c4605c82d7070d15f620b857d0262096a0d3c293034d15f62b9857d082d2c1e0f5811502de068a266c4cd09a2105a0bec3d1160d024e14b817c807700ec0494afd8a962bf255fc2a7157d2c3e1ed8a0695ff111c57f4af7869e2bda52ec3e714b90dae162836a8c4b0b1431241f781fe07da552c3ed15490f9615183e4823b10bc08e4ac387922b0a191c44b06452b3614d8acc8143087c050437f885a0dfa4b1c03512c52c361eb85c894ef00d453b4b0b958217fc1fc4b09878a0d641fb4acf959e061a583c19f08560484582c0b701d52bf60fc80b915f92a9615485d287cb0f945524395872a03c2581c3e7018a03c2557c3f50bfe174a550c5450b8d01b60e881d500da2aba541c4a9148d29ae15a84d30bb90e6e2ba8a828483109c2fa423f84820a1c11f40a181420e6a1bfc03306fd04a601f81289447012c53747a3802629aa306ca230b81067e016842b033e047a015c02b0be517e622484dc8be7066c56c407b80f617e42f941c98392026a229c3ed01e5014e029845289bf0fb455086a314a9079e26f87a28047008c0f3860c960314d42e44aff8b5e119a57ec27b0459008e0ab80228beb11c453344ed858e0b2418a441989da10640b182fb086a17d402e428587c20a1252ec0c501dd088e1e78a5c823b088c08e448f891e126c20b4afb87ae17242e5853515e92be61b6838295ef0f141954af58932123420b4af38a7a153c20b4af187be272c2ff83f4953f0c6418884451449272e1518a9e938718041d448f588be0ba418748ed810a03aa142c0f3031f18041fa418b831e0a140c54687938623d417b89ce85ff13e434342fd85fe0bf447f4303938e23b418189ca8a870f442a185c880e301c41df4aef87ae172a091c42f024515de2bb81d787de177a0e9c1d70522074a526c3c514462932576c49f06652bae2698ae9856a1782573c451026d2b961e38a1e814b0dd40524ae3809604d232bc6570d392b8625e85d585520fb42ea4adf88b2078c4d146918d22169a56ec3ef14912b6e14b810b04e6085256cc42b023d286e15284bf07d60c6c0488a1a95af0f2c2e04a1d83c6287253ac56703ea29d42e94ad5825e0a0249dc0ad1275175e2eb86a301e928ce0458a328373187c0dc4ad388560472568c5790bbd187e304861e836f049c0db4acf8516083a54fc3df153d2b3624583cb0b852b2e1e58a4c82fb0a2c0be820e9593134c2af432b86360caa563c5450b911a462f886908caf195c1bc4ac58bce1942248c49d0922105a2b2c3e50ac92ade1f48ab695870a6429985be95830fac1548ab6957f12f42ea4abd83f208b2550c3ed15410c9e18d832684230a6410885be957718c43024ab9889a04da55bc4bb0ba915962b285d2956b0fac04880f495670684215812095630db41d0434986360d22557c04b003d2ab65188348953713242ea4a1b95360d22108ca1b04212aae4ff8a1e8c9b17543268348955308bc14981a2954f0f2429485be872f0ab40ea42e185c20e5a552c56b0ba52a8e063823c95430a8c54fc5670ba52a7609281d0953728c407a4a99885e047254bc69d05aa)) (q (ReplayFast.packedGroup 6 0x30ea61ec3ef077d30ee16382c9120130e637286f109061ae261bc3e105421802477c30111dd285e17980ff8026002c03040fd81fa03fc2f24a0d858e0b2418880130016017a2fbc44909f617da456c30d0a0a11b2124c249141922ae1ff8407095900ee034803a91530a6c24183c70b8121f60188a168c27184c25f84c91159184e45584bd115103ee30980fa90f721f425d887a986b09fc5ef4c3386b212043064c31986220a424587f29863121424187f68b5316a41254c2f897a29025d3c091174d30b614d84830c1930ae1f083c7183530a60618a5504d22eba480c90113a90be647e89d505f227725b9c8fd01b624da4e4cb73029a0504469490191fa0bdc4e4415982b22402613c5ad136930961b189dc98471f941ab87f298430f341c04c1d86b61f7a308c3c307b618445044bc181860a844664ba583ea0f925bbc4f116eb1a0c3374b59856a1772597c5ff075118fe249863e8acb0aa42b24b1981222ab2588c3db07e906e604881b88caf2b0c299865695ff012c51c40f5855203d2039c27b00e52b3e2a58b10953705dc58c4a75854e2a6a191c42315fd0146028832280db2f040364a3f852e2b3a4cfc2a314e918361e3860c924f2d345ac822e91a3234410b491987be28fc1fa4915933e245449381af1231267e60e8981933e2602557c29b0b7d2a260818a8894e329543ee49d9809e11524e6c04f013d180630083f691c70cc44714015802a001c0444969820225a24cbc3d70b991a06025868091c3234447040b386e202ca4afc1fd12bd235636783570d95051e0a388d492d304140d148e1932e23840ac89688ea70f1c1e18752930719842b6468195c61a0422d4961878a0f0c3f6495595e21f32473c423084a08aa46dc56912a9235e1e28af082c32bcc2e6415f87be2aba0a3c15f028e052c0b088d6828f057c46d814711cd23665ac822d045604045a648d192c2236409f88d092c305540a4896086670f5419941fb974a19a2059c1fb0165063e1f0818f01dd25d63d089670f55257e29f8a7091f70f1c1e287f691e727344ec82fb11e5238e2148b2e8c03180407848cd87c2063c078467383f219ca465cb7716ea23340a2815d11952336466815112bd237e46f88e3028a057446c48e391a205444b048df92ea23ec0a1898e91ab237c4bf898302ca235246fcc2111c6053c46f4c2182a205344cc446b884a11aa60fc9fd14a92d0650a8b41052930760d98991835a26424cfc1b5133d155620483ff0aa9306e1fb860101e522d61e383c5078622d25a7c22d0a2e2ea45a74b218a6e2c8260cc10b03c625b260bc3cf149e172260ac0c5175e2c0a121c2950486073a44fc0c3113d2fde1508bf6951b00540ff8a8c8cff0f441c140a384aa028a020c0410cfd280e50181210856171a609c0050006025a608c42516f5303e5218202981b080c14a4c0b894e15042e34c0995322b4c2e24c07855e2dec21184210b8d028e051851b04052aee1508aba81db030c0764b0587a2020c5824a2f809e28ba5f1c2b117c52f3e54a8bce980b09c44b84c0393fa2c0a600ca9915a6171a5ffc5fb0052003c05d4b9f85460fb40618b9f01e12fa61558be88b6314842d84bfd8ae215ec2484bfb815a28225fcca210ace2fde3028b658c622d925fac16b052e17925cdc4a316352d960fa826916c90ce61548b9b0ac902561e6833b17ea0ce200bc017002202525fac2d706c51476134823c87130f341df832d07110dd628e8375040500b6250802d0b8d2fce053820c97e3080412d4bef91f224d406b8952946727f41fd8a32842314cc1e480ad042115ae28c856a97db0a6456b4beb947216da5f4c27d05790f9606383e497cf031406f4a7393fa0fec22985d5011629ca317c3d30c5d29ce25a81d88d37145c2c8462f894a162e2a085c48a5b0acc2c5452387a6291c2e48493094a1a6a1fec5230a5a0ff22b5c3cf0ab503b6150862f13fa08ec07681250116073a1f2c2a30ad629cc1f24be5884a0482545c1bd15152f8e4fe83fb15260a4c51945578846119c204855697c310940d4433786ba0cda1dec119077a296a58bc5470a6e1352519c2a91465259e1508b16806b00d44b34abb81920f9c11e8abb01e12f7e0f68b6e97bb042c4b84bdb800e003c02f4b218a8e105a016c1a5034600b450144d589aa2c825ecc0c312992d0e5a185cc97af1a8c5104bd581ca2eb25e9c3ed055203c25e8c551079e1732229c2a908a52f3e1e6833b077a0e2254bc459152e2a9a46ec14f11b92a5e2948a96979b071c2af4bcb82ea01fc3384bc980ee029c0754bc7896a022c0e94bc586da046616b8a26816b02d408c823097872ba42ee83ef08a216525e0c105020607422f1c3ef0bc52efe59280b917592ef655d823a9447075451181d0977708a45d4811e977310ac255453983f2152429c857c976f0db41e682d707012ed61fd8b85054227f41fd8453046e022c319816903a908de15183ed154a08dc0784bb383aa073c226813a94570f3451540e987aa03a25d8c5fb004e03aa551c56915452ebe302839f01bd2e8e2a583d117452eb65d48a5704512eae34b85c095270fb415489fd07f62a4a568c2b315a12ea6114842f04592e9e0b581b8974b27f452e410984560a54084816903112e8e05c8a00968708ac2158b4297430a6c5534b9f8c0a0e7c06e4b9d88ca) (ReplayFast.packedGroup 6 0x17d2003c00714fd03e628b8bf081a329d43518a52812f03e420f8025158901860fc8a92803315845874013897627aa005c0610dca002c36f80d100260b2c163801911d61b4c04b8a4b0d7e0bd425f82a512460d841ea8087067630ac25486f0827b0aa44e18b02803b0aac00e413b84f228d2088c3df157d02261538c2e80c7260448f40618112018436f800b188a0f84031866913fa002c06880130032025c5258c4680c71b3c1fb406180161b7c622874a80b717fc4e5401d84f2116a005c06101120564030808900c60d8c03083d70b96018c19780610016016c00e83d701d602ec5b180890591018617b8111059a016c031840b003a004c00583d506ba018409d832f0a02140c0758be9017630d413f813d028e1ad209dc00b00260444031835d00c20344202801d003204ec28480671512047c276413b802604440318c5d07b20b3436f805b0ea60d34068840b003214145f4809707ee04ec33481d318bd0bde20884050962044416686df00b61d4c031834d01a20f841fb866913fa0d7c2328067188d0b3636f811100b6018c1a68a17075219ac4ff82cd06ba1bac35c86f105362b2c5538748859b1c343a3874517421d02088c1110d721b7c031834d00b60b341d4866b13fe102c20282f708ce1c5217bc8a905361d44553875e859b0b34156806300b61b7c343815918ba034416582c707aa104420284ab06760d341ec875307ee044451182931876074c33589ff0cd203942058013001604ec13e8bbb15260cca088cc3902210b360ac806300b61b7c62e83d90ea60d34630415986c2018a088c6df082210142558063069a004c00582bb1372047c02f811102b225ea02dc05b06220f4450586df00c61d2c1ec834d058e0b341fb866b13fe0e0429082f6866b0aa4581431180b6018c044836080b7018c02d83630622150c02d82c988161014164801300160b1c02f846706290c4602d83d10822101416582c709560cec072867e80b7018c36f80890016004c1ae806100b602e433f42f78d721bc4121c3c7155d016e0058405023e0d7462a834d05921ae435a86f90d961b4c36186f10552016c08583c714820a141a288ce82a71994121815302ae04fc4c34243848605045ca41118df61c041f08c2d0e0903fe15785dc80c7018c16582c701fe0f5419a40ff86222992031c6df141a235450682c90026002c16380ff022227444e2806311ee0bdc3654111882210142568089096103fe50680d108f6044428380ff09c1044623d80d10222142c5068c3e82232834205840508d202240058405023e25cc0098a0d00c610d408844e18e1a1cfc2428742886b07b451c88f902862632188c2c900260b1c013831085f717ac2e042f581221afa068c0d10dbd090e4bf81451331044637f870509161bea068c2f501a207b415682fb086a0f7c0888c55096a004c00c809701121d2c5ef83f7048613842ec42fb82221b3a07fc0ff05f510d60688c550df1052e4bc814b12c90cce3b5873315861d5a17ac0d118aa104420584e28223168419280d109ca0b2416582c709ee0f543b28333066a13ec4e389d3133a277c17a84350222067c4b947658b42034427c8aef18aa12d41f08765078e1bc23b2c3f70cd20fec6204111883600940ab81108b430b2c163834d06660344251847b069a2bb462a86f90de22e1435389ff078e170414d86b88b3f167c2d089f50b3a26da2d0c59b0b41167e4de89fb0b3e27ca3b0c36113c113b615d84ec8e2b1d8438a876515be1c12121c40b00260a4c1218b8e93832ca415e471996ee0ea2322c2a9123103ee07d864485eb0b2416389c713a60bd44ef42fd85fa0c0a36bc0c512ad0346208840b01a213622ecc6690cd60fec4ff85d50e321daa068c9c105920074009836118ba0fbc2ec80d113aa27bc4ab83910dad270636f840b080a0b241638b8b0d0e2994233830e91df0d541d446c983d2183a343ca9f18aa007400982af0aee034436b86870d92270c4b348eb8dca0d5436946878822102c2bc855f04fa2fa412f81c709b913f6611835918390bee16482c709fa1a1c17a82fb11d513f616482c7138223bc4e744f785960b1c27e84f70665319e06288cc989f0ad46274c65869e0fda555caab0cd51d2e1e383c50e95318e0568c2898ab2a7c62a80890de1315662a8b9703da0f1c36983dd18c30fdc3348c5f93fa311a62ac6d307ba315415d86eb078e0fc4334866b13fa27fc50f86c318b229543644c558026002c02f8a1718aa1b2a54fc6cf069a2a7c1f78c5d87aa282a54fc2c70026002c02f8a17153e1b2a62dc3c71781315e13f82bc8d9f315c3674c5984f22e5a62bc34f0da5232e33483a889db232c35a408995de0f5c04480eb002629942fd82c9058e0c4428084ec95db0f4c5764c5588ca13b2622c2cb058e128c622432b86a20caa629c3cf18a312842e54c4f89a60752044c00b0032127c5c980888cff0b1c166867e989b09e43474ac787a62b1a5ccc1f905662e62135c1f504d615a455d422d83f209e41164c4b83f209e415582589893022c0774c478da6294c35f4c4587aa021c19d4073856601ca2ffc5ff07e12bb616582c715d9310e048892a9883175437c4c3f88161014234474d83d2284a38cc74d15961c62532ca170d95263e0ab813f131d183e1568a6483cb183c0f24c3b8026006404b4a17942e))) (q (q (ReplayFast.packedGroup 6 0x18d218cc46506ba0c62164cac305921a841d7863b0b41002615783d3001103ee0188be4807f00fc07d89b2882705044bb40098012104a250c0090941136e00484da8a2f002428e45078012175a282c0090d0d140600485d889ef00242c342f580120bd2224c0090891075600481d4882f002420b44ed801214e20b0c00902c11386004851689ab002428344918012141220fc0090a01104600484f6881700242764405801213521d3c00909c10e6e0048490868b00241cd433b8012107a199c00908210c0e004840a85ef002420242cd80120e9a130c0090689085e004833a82570024199410780120982082c00905ed040600482cc803f002400f403d807a04aa008c10b147d0026083800902f604043598011042d04060838105020206840044301897e310a17ec30305fa277c18088f88d8f27244c48971028623a2361c14113291ad64db8989028a25c2083c105020e1ad2360c96300620e1a35fc3d30b99176e55c8ae70bb515ce28684710a1d095e12b8253052902960ff80a4840315cc100825c87630f2c18d83b08d7b07ac50945ed878e14ac2f68a1e89db09ec2764239854208e235cc1df174d1ade1348ba4805300a4542413b855604ea358c27b173116a621185a881eb0fb407a44ab852212aa24bc497163918e615a8bc289db0ac4276460f85422fe2300c26f1545175e1f78a3d0c26161a28ec3ef0b0e177a26dc3ef09430abc209c601149110361e3878282070abc2bb401782de2e6a008c6b70826103408181db002225a42eb851d0942136c35e801700c7076c0318991125514760ed89690a3a175c36d847b0dda1b0437a8299059514760ed810502020684072851d056e28522ebc105020e0abc14a40118d6e040c08280110202076c3078a6f0341174e15a82948b23114c0d985d4842f040c0088101004e085a2b3c091097e0d44491451d820e04041144513878e319a261c67d162110561f08a548473030c5c841ad88a62f1c2ea40cf87c2024e1e383f480370f5c07540098036024c13f80090022017c35f86b28037285415786f5082a285415782ab081a164411c82ad053a040c008801b019e130c1f685130dfa1c0c2b380c3128a06b40d785d68a27040c08085130ace030c49f813f1289144e38881dd0e45130e08185130986159c39181270186250a289c7030ace130e061894a81ef042c4b640938126285415786f4812703dc50a82ad012608e435b86b3020604040ee812712ba042c3604239942a0aac36340938e0e0aac156871d0e36004400d80cf0186024c3018bd281270aac156871d04d207d414b829d0c52179404982b7129103de50a82ad05560abc14e86af01ee1c4c3b4872f0e7618e439240f78d72285415682ab055e0a741f080f70e621c5c39e8727053205ac0fa85e50c06295207bca15055a03dc38d82ab055a1c74008801b019e030c13482b7129d03de35c83e1078e14742cc8a1505560a7407b801100361b0c2e985d50a2610dc26186c10a62033c11c86b10c9e319c4c1423982061b2c4c2823912991b2e08181af0186251a031c4b500c606cc0d789168d8728541558bd70d8d1ae650a82ad05560abc14e870f0eba1cdc39086390e551abe2908b0c8c7307d45fa86031441147650a82ab055e0a7428e87170e121c44385870f0ace272c5b286a88a3b147450a86e90a420ab415582af053a18e42e483c1079e1abc1ef86b90e52159c0af46b9852e14bc38f86c30e691abe398852f0ea918e63ae87370e421b2c395451d942a147415782ab055a1b3c35c86af0c721cc429587668d5f1ce429587288c730f1c14d82ad0d5e14ac391816b0c711abe578872c8c730a7429581f50c721abc53a874e8d9f1da43b1872f0e761c94365c29707da1b0e0b5899e8d7f040c08088e08d731d64395852b0eb51ad615c82948d4707d4108451d8e221c24295871288f307d428e43b7891a0edc2f083b30b950ede14885cb076e11e2343c49114750756158816f03aa0a540ff8201028e01f4041801e86930d441a4467f8cf61f941aa87e08cf70d6c1a988008ccb208441285670fa9195e618878d0f2e12043cd464d878e290231fc4a91635184e0bb863e8c030bd42ef45878b0e160416645ff87be0f0c2f58ac28beb0a5428c85c8828f05bc0e78a13028e06822f1cbaf01e101ee58c8a5280d30314326405d80d201ec02e4417880e09ec0fc840907fe105a224cb011816172c24a82cc85eb11242e5847105e91766238844b059916861e183f48b2b0d9c1ed83928b1f0f84300457d8b2a19cc2c7442d805e238c16f842d0b99002e00588d88a73002c493416180160582291c00b1681145e0058c168a0f002c5a6450580162c82280c00b17f913de005852289db002c29c44d580161352270c00b162d1336005867a8957002c5a3449180162c7a247c00b166d10d60058b3880db002c036439b80160e6a120c00b0481107e0058490882f002c2be441180161332205c00b15f510160058af4874f002c247434580162bca19dc00b14510cce00583a68623002c53642fb8016299a17bc00b149d0bd60058a44859b002c20b401f8016007a165c3c707be0bea164c3c90cad0b1e16382c910aa120442b42c98916120c44742c79122216424288928317184c43d887883030abc2f1402382ae060401141598216062a0a3c00b0856) (ReplayFast.packedGroup 6 0x1405d801a80fb01f404146a383fe0a52331c16f03d606822fac127047516be55c8ae703010fc61e383dd097e0fc45ba8a0e86130c241c0458b84d21a8a0e8c249146e0ccc0e84541961a0c0c2d784d10a1913361cd8a6a892b003c00180ba868b0d1426780fe8893035c499401587ae005210fc1f117d1064e1eb85cb161a109c24a81930cc617d410f855a876f14bc2d3419d825e199a087c19d0035043626983b715d60ecc53585750ade043417b858a821b0d145ac40838106007a050c10d021e1b3a00ac449056a2d8c3718b0d15de14d42a088ab080a13342af80a10406005400d46e3961a18bc20885350dc51126605844916021b8e202857516b10dc61b886e2894f129c24a8100869312fc1a446e9881e080a372c40f18191b3e2f386508cc3116413985a682cb059446e456d83220a52018c03102410b062b686610c9d025e160809687fb0b041fe4001858200022f4c2c10bd1194616086508c9f0b0432745e78582179a2e8c1ef0d9d113e0f78b9688770c3c2278a2486330b5c18c401783d6005a1a3c4c50ba210ec1a346df810e2d7a36ec0a715b503de0f480f68bf719f41d445ed84ea17b20d3c0270bf6069a36dc1ef18ad18ee31d85be8dab0fac46046d1810e1d32367c4a314a11b361e38aab019d13d622c84f48d23116456d82730d211b2e5e5801e8d83158435ec01d139a04ea359c09112211a861fd8b608c7f0fac25f809114a628c41a4460d87be0d3c18d8a5301221324556457197ee295228dc67304f20e6c08a8b4489e317ac50f4435954e19f42d040f784fe2dba076c3551859024e40a83e1102a03b40498aef092a129c23d8a830fde2c3407b8b93102e0f5c584866b0c8e10d43d582b502de0a542fa87fd080a2bdc28280770142006a21ac4350cd103b640a80ed103510d64fe8a530ff903b621a80ed0f550fe60b782b509a607ac535846f1446146c228833b0d7903b607b82b5012605bc14a81f30ffa0f1c0f48b8d04ca13c440b83f90cd219ac07689ff0fa628145f487c1143e2062278c2b5052a29ac62785710a36091c6074435878e0a943fe823781220a1208dc2a506aa024461540938f2603dc049881702360f5c5868aef0942205421383d90ffa1ae41aa87ab046e1fbc1b084ad161211c40bb866901fe27f452a87d3086a157c12387c1103209d44d74237902a024c40b87fd06aa0ea407b811b102a024c40b83d709421ff41aa8aef09260f64586842708f61e4c334866f13fa1a0c52a87d30a0a12d435084f0823720541f08093102e1e4c40d8483053618341aa87fc812703dc3fe83eb0126206c24f8aef102a1fbc23d8499091a0f1463286690cd627f43238a5315ee1eac03b84d303da006c2828237014e1f4c61487c0812703dc04987ab03da2f7c535881504ca15841e385710f82046c2f688188ae320540f68c5917821f4a049c7fd07d6294c4fe86690126205211bcc5914aa1f4a07bc81d01ee1eac06887fc84230aa44fe83fb046e18ca07bc81d01ee08442b887c10f261dec600859b821625da2b8cb93102e18fc40a42118ae2205207bc81d01ee206c2cd87930422205c350c1e30ef5084635981db0f8220541e386a102371f043c98be917be1dec06987d304ca042c0fa80c304222504404811b15321b02359c6cb102e1b4440a459b9036207407b81db0d9a1f0414c859b102e05bc1568a330d2e2b5c3f786df078e20522cdc81b103a1b5440a41678216059c2cd8adb179228fa07bc6b3103a03dc367463f855a0fb40b781e90c7e28cc3f78669161103de3e086db0f2603dc3bd8c0102160aec60240f78db61e4c3e0877b180203da36dc2ad02de07a45b48b8d04921b6a367c8150d66206c40e83c70dba1b3c40b46e38162046236fc2ad02de07a458d8a3308f62eaa36ec3c703da1f045ef86db04fa1a8640c8a1f13fe1a8236dc7d301a62f6236ac1ed078e0ab41f6816f002e28cc3f7866918ca1ff2369c10b18320aec4b846cf96161ff2359c815103a1b3c40d857196c61b3440c86b309be15c43e983c303f22efc40446cf8d9e205c368c6cd0f2622a434b89ff13fa171451087d28d9f0f1c61a857110311b2e61a86cb17bd15c61548af1119a057c2b887d28d6709e435946cd83d22dbc13f86cb84f22064359c4df0fa51a8633580cf1029171630186a7154a2f4c2b8c561017a00722a8c1ef17d10186155827900c1147e1e781050b89130e2bd8571020110b61e785c886e70dcc28f42c589960eda161c07f010a007a160c6dd05860b0436e86ef058a127c37186d106aa0b7e5978ac0858b1b341e282c485831b7416082c507820b7c26d86f686ff0f5c1b6855101720e12160c2c10da90b161f0837e85870f8416182c5078e18d433580928583031416043af878e130c50f437f858a0b0c34442df878e1bba160c6dd05820b141ed83930cba19b41d783c5078e1b34377849f0dc623bc368403387ae10b400d803306fe0b7c21489968d0f049c11f437b815a0dea1d7c2c505820eba1bdc52f06f5197e23d8521132d196e2b08aba87d30d441f443af875e196c1c9463b8a42170423d8b148bb3197c305896686f70dec1d5837c8297263c0a54195964a02e45df81950451175e3fb834f100916465e885511675161e0fc8a57045d14e64db88ff029a265228ec9fd07f616421d7c2c3058a)) (q (ReplayFast.packedGroup 6 0x157459181e1032e2cac4d1806382ba25b2024c013013203e41558be90afe03340258aff0092018a066c0f90afe0aac04c810300261b0c30680cd01d2100207cc13500250266009827d02690126340804904ad018e53e8139062216ca009c013150600a637f836113b9004e01480f900260af415782ab013a026c48a863e8027018c07c8029056e03ec04e842f0322044c04c89150f5e1e9c00987b482270db410e8119176e0894113855711bd03ee1f78a5902e61782031c0f90052064c37783b5134207fc626809902e62b744f580630d6a198c25d87a6812b2bc43da404397821f5a014c0f905720aec0148a8302260d8437f897302821e042178a59135e09bc3b8402981f2076c15c8043029e0aec07d80650132069c04e80290336066419e838307760254180402985e60db418288ad06160c1c09486ff023230840148518834f2f6c1f78a590bbe17841c182030bee0cf40d340fb8ad603ea0a7c77f0ede1ddc37487830d3212fc1f785e10e32114424084750e29010e07c8193057613f40d482a3062e264c4da833d029e010c25489e683271dfc3b7877702361e0a087ca8305722bbc0c9810e854723f44c9814d136906a61da8993136a045420940f9820603e4151854303510a8e081809d17d20be404c89150f5e1e843d387b50f660a8c1aa84bb0c990be608181ff085d08761b086ff07010646032867f06c60e0201ac03511bd03e608180f91506183207cc103013a0aec15c80f901f6019419d83210c1903ee21786c702ca03ec2128191178a0d8437f88f90e2226ba0c8c67f06c611a422282f881f3040c217809d05760ae40c8806501f2118c1868307043a125c37684c30ae62a04147421d8dfe27720c8c103085e1b1c0b280fb0322109414a821d0b6a2dcc613442f8dd22a0c38740f98b720c1407c842f043a2d5238bc27710051c5651587748e1f1dfc3b787750f0a0f1438747139002294c3d741a983521bfc4b0845483532cf404381a886770ba4230833a8dd31dfc3b78785081a1a6404446c38dde15741f0867f075219a44fe83fb14a6200455f88068d6b1ed40f0882a8cef2f043ee46638fae20ac57888268c7f1e843d884df0f690c0604e86ff060118362d586ff08a90ed637e84b307690c0622a83c50fe61e9418087ea8b5725842a188fa88ab157422a8089100218343f9458590522b8441845738b0a2fc22aec7af0f4e2c2c3da44559056201c31f87f8867715ec22a41478666288c33140b19496134415681e902de02c40a3833b16520a02100c16302aa25e2058ca3716660a02022cb3d010e0802013c16f008a05bc01380b08997132c2ae456b94b216bc0b28c110d8d03ee0b280fb0d8d1126224894e8407177c10185e08a2f030c3eb43818e26267208bc0e517dd044e0cd81910702172c2e38295022e044c2b54381833606441c08a028953124423343818702171a211c2af172e132c28b84a9084a108c14080e5155105ce04e82af057a1144140817316fd157615785168a7305cc5a4452d855628da228c09d0bf2075a0a3c2ad03d2292c3648147025e052a0eac1e90d9204bc0ea425f8262097a083c28f08a219dc08345198cee0a3a271c3c5078622ca254c42117c112461748443051d06a62548a11044e06a2207c3ef0a591006029813501760a3a12fc58d04bd0e0e02180471561052e03e80e5014b032c052414582960512090c4010241054e07c8152828b26144d1814512d903e62db80f90b71087628c821d0ab90c1635a8305029e056c4b241658a720594474815113110e0610e829486432edc24b849081f703ec0c8821a825304a44b94141935a05044c54129935e26340a08128862f264c20989b4860b1b0c4bc42f985f2062a175c1e902de2acc3a640b1867a068203acb0507a20db417582e9060a0e041c18491016201d217dc465062e0ba417d430986da1194542805f008e0a3c20f85ab0612143a17dc50d0ae6138a0ffc9a111fa05244c940f9885e130a007c2ad14961b24007840f143210f417d40cd8afe03e42da85b7160a14dc3768b5503fe01d406682eb0c8101d60b9801f064201d2007c2ad02de2ecc525800f0dd10bb617686ed13b20a3a215c4c30b6d08060d081a510f903e62bf80f8804f011401341a5834a10ac0d040f98b6a16dc211855d081203e45a882008e2726340a488f88e2305344c6438b825e03341c5437586ea0a5203ac01f00fa01d233ac3c7078a22022f8c0ad07e608342f886748e1f0d64044470d87de2baa385c50d0a16117419d40bb819a032c05d469b88861a6a384c7f9069e201a383c3d302c11c161aa87c48e07101428347018f720d4c3de40db935e24d406d88f8817702ec040801e8dff1bfc1aa834f0fe51bfe40083590fd5174e0b785d28dfb20b440786eb0f8d100e3bf87770ede18fc3ba42038b02100c1018b5509ed13f633f8c2488070ffc2018401040629821b2c36509fa277237dc3e118351be606680cb003d1bde3d980d110090ed634989ec87470ed41d146f5900a1ef437587fa8593204c3e580ad1062204c16487ca820f041c18a40bb8176007a378c06500a91bbe1e383c3102114a618f8216806b00d418a416582ca14e21bcc52906f104a649289e313a604a44c6418b813a062c4f146ed88c2118c08046eb815a0b22188c3ff0ab902ee18886708107) (ReplayFast.packedGroup 6 0x1344019420397e6006a0f2c297021609c40c4828b0be106d61eb8aef1156045a0b0c2b103f20a540ba843d07ae04c4097816104c2004c26a84990b0d009613a80ad004a030406f41b384f625ba0d1c1a310c506c62b180b1869e02c20d7c3e118c506a633489fd14aa1f5a0d3c1e309e9068e585885c83370f841e283f4833305bc0d281d0832f02b456d407581861f6a01ac26d0d0d000600087a5000201d401a41958576248203ac3c111f6136c03a87f883270a6c1ef87f5086a0fd409c87ed0cd627fc1218ae50a421eec05c822c8323048407687f281f30a6c21a403580020a9403a8237006901d606887ea806b22bc5e080748003064407c8001006a0d3c402880715961a5c52c89fd082a1f3a01ac19102f603e41a78001100a00d414d82ca832303e41a7818b801e1e3a0b9c82915961e5a07cc00f000203e40b3c7b30f0e29341ee87a682bb1e2c52687da82a7041c565878a822320c4565879c81f3000400783a90cd227f452983e1011f1e3c526880480f31124474403d85761b1a000c001007a0d5c1a787e0807b00041af89dc8067117c2864001829e0f14000834d069e00cc37f84650e121e9c153891902be12d42b0850d05762e72019c001069e053c1e2800f0e121e9c1f088030f1e0a9414288cd007a0fd448c815f036a02f4335866f0366158400e86170c5218543de827507ae059c07c4001829e00042a1800f031611941eb8aef161a00cc181848d093214d4174857b11ea0bfc18a82ed176100060a783c5071a003c577847b02e601e41b08503011e0f141ef83f70cd227f43c3800108a5023e1e283df02220fda03cc3c5029e003c5778173013611ec1c689250316054c3c38001878a0f7c1fb866b05ce191c334862d07f627f43d387b10d760c6c57b85d517a62a94046808f0ac61a241a38079017e02c4312800082a72bbc0b983df07ee19a41fd82a714ea290425a8153057605744d7418b878a11520b9c09b00a624941b0850309f2247c49587b503621bea0aec7170eed054e4f1899d035e06cc286898d15fe24920a7c3d709b504361e28c6480bb008402e4015821a00520a3c407068903b61ee80ec807f10fc01f41418526065209bc2ab14d104d61298a2e825b003c04941298562105a090c00f0f19045e13085c881630f1404684c101620c9c096847b00ee265c00d8521014e0df2058c2d305a21b3a012c29704ea14bc056837b0b46169c10a80e315b6009416882cf0866297a044c8770d6221ba03aca59112901c606183c3186d016e1b58650809b153c2e3404987be016a022c8010f4e12f4403403d8f9e1fac46b8802806b1fac245878e8027135400d400f8026003c016c1e9055a0af4013c16f0089003e00981e9055a0af40b7800f0e1a009c2a88c4d005a012405840278026003c0f482ad057a05bc0138b07164e2ccc0a34027804e01d400940278026003c61a80270c7a290c60982eb14de013401a841f051d00d615681e902de068c3118294804f004c00785ab0e1a07a415682bd02de292c36484d100e20f6433b803507e9003e00981e9055a0af40b781ab02f6003c01383610dfe267414a8249048e09144c6838113ca254c0f2803c801f004c0f482ad057a05bc1b086ff001e18f40448b27004e045c0d040898112004a007c013001e0d840f482ad057a05bc52586c9089a022459389c11666009c5d984410d2a14e43d1842906260d92044c00f00eb07a415682810579003e0f482ad057a05bc081827f001e290c60982eb0dca01b2038c2ad04fe0dd412686950741012615681e90226304c5b4812f14de0baa01aca330cd1004e009804918a607bc01a8c4d174604dc1b683ef149201c4592403580260124629803500ea044c09483e1026901d60f78b9714b20a0201ac0490112004c0a0810303de00d2029c7b50122201a01acb0507a2119404d8053006a0c240a98121060900d623282fb00ea00d20a0c103002607bc044806503fe014a09cc9550fe904de31f8107078e19dc5e080d10f9d04d61fa86690cd627f44ff8115013203444028ae50f7904a61e386f6822b1ec43d98ae50f3d044e41788310d9a1f2a083c8310fb6137c41640f98ede13243bb40498092004c0f780f9189a044c5c981068227004c0f7827f0db60a445cd8aa10dde0a745c18c4d009219dc48c815f096a15843858b9d06bd03e60098b93002607bc377804907c20b2407c83f5022319a428e89a0820f1bbc1f083f50cd20fec31f867714ea03ee5e087ce81f31ecc3d486eb0f3d03363d880911005012600983ef1492132c24e8a5903de2e5c081804905022e2408a86ef084605145e08770817726844c9813f12ed02663d88a531005014e3b7877701a21e12024c3ef14b2176a009c0491506004c1e784db01360c02009c04915061bfc0098961026a296422a40498136004c024813500a6022452c8099013a0c045db8497160a2a1c05d8106813311b4032867f06c623cc0c5408980a604d4320857f04fa013c5f540498dde01240c9808914b20aac04c82bd03b60f842ae83f50cd227f41fd871302221614403882f06aa0fc204cc09d0dde0aec13c84b30dfa1a4c4d389f9013615740d9892c811301240c986ef00262b9c2d781370cc6155422380990b3e1ec4417880306aa022204cc013026e111c2d78ae3024a0aec15b82810602)))) (q (q (q (ReplayFast.packedGroup 6 0xf6c1e28c6717820a0c61987da82c304a40008093078a0f6c1fa866913fa054e04789748253054c5028153001a09e4086844f02520562005c2b303f20a540b88b5504f22dc428d800b003a013c51a415987b60f14633808f05061ecc61987ae82a70f14000815303aa024c04583db03f60fd20a9c00102b2024c1e281530aa2100c138808f0f3d054e1e2815282b305642a8827d06c21bfc4d74159878a0004049815387b60fd433589ff022a04a65c98028822b023c08a411183ee193a086c0010125016e28a805a801b04a40b0800101260f6c1e2800d021a1f2c5b185eb0221043600681610002024c1ed83c507ea19ac17389ff03260442006c161078a003441783c50cee09e40c88784801b20bc3e582750f3a000404983db07ea0ebc335866d1062185c1cf82d507ae054c2e58b0d00ee00342ac847b0a421e142d3810b021a05620cbc26d0be9064e2a18b0d102614845fd419184ee26d20c5c0c501c105861e28001012619dc1ed83f50cd227f40478a5d0f6a022c0ea4153803604e60538be68253000404983c5018104861a785d715961e3a086c16311a5032e14b81e304e2042c065818900ee0a2c10140cb83c60562060c2a918cd02d62db825d04b611745a8408f854a319a024c57f056209ec09481f9170606cc1c5843d0202032c2058ba9016a007c1158175043500ce25d8a7a804327fc45440018042000401987f90fd606440a787f680670aa401080010dfe1fcc1d4866907f62adc3f54025819e008e33e88a88003009401180010e1a1c22012c023000207b4010802517d22f7c1328c3507be0aa409087cd02a61fac3dd87750186180c30283530c5218c43ef8465011d00960128001004200cc5ef816112c204e2019c021024223ec0864025804600040f68021004a2c34577848d00921fac1a6835312c200cc3ef40498046008402487ea804b23ec000802103da003c086802480930aa4024403380660412024c919067e0a12012c8670182033a011c0010e1a00843fc8023000207b45f480210b560f7c1fb866913fa054a011c0010e1a00843fc800117be008402483c3004600940b084e309be225a0b0c37f0501009600080210092008c0008aef09322f7c15681ed03a20a4c465848d07be00044fe802512c1008e1e381ed055a0ea445a88bb0cd228cc26f89fd07f605d444c8023035901261ef802107ee19a44fe804902a729543e640498092054c577849900022f7c15681ed03a20a4c626848d161a14841ef83f70cd618a433489fd004200943fa87bb0eea065c3f6415380420482024c3df07ee003c0108153021a01220a9c00f000207b4010810d01810126432804910b504360c987f6818319ac4ff866910ce21945728be304f2215204bc0ad0a5e2b6a047c29708f207d408585610b62083a010c0210002025c1ac83e107de0f14575808f07e9025e01083e1078a0fdc33489fd14aa025c526814f14b21f6a04bc00f14b21e2a047ca590351008601086ff012e0084047800f07c20f141fb866913fa295433589ff0c2e20ac08887dd0f3a12142a18be916c6204c0ed87cb03ca1e12047c3c507c20fdc33483fb13fa00841b08a55012e003c0608ac10f9e000400783e1078a0fdc3348361018227f4086848507f62b04552856117a602f413e81b317c6076c1e283f70cd6185c04787770f7a150c0f287fa821b0f141f083f70cd20fec560818a818319ac4ff817303522d8c13e87c5135e09c43bf40978336008437f80970cd219bc341800f018220ac417879d090a069c3c240c193fa0f8452a83fb001e000406087d715821f3a060c3fb154a15842ea84b513fa114c0458bd3017a199c5868aef084e12b45c38177151e0d844ed83a4812f0f8433589ff0cd20fec007811102e62b041ac808e8043008400783c507c2025c08683f70f1e0d341f08001055a07b45f48bdf0a82175c565869713fa29c4565869705362ed43e74097804200041f0866913fa29541fd81ed17d2025a058c3fb13fa2f4c0d680bd16b5025e3ee8bd3154a06b405e856116b50086010819a805f0ac45344021800200841a6834f005e0f5c2e48bdf0a421c2413281ed055a19b416a866907f627f40d68a33039a143422b85a7100500be00081ed055a19ac4ff866907f627f40078111035a28cc0e681770a16143421084b0804b07b415684e1043a13442c6826303a602f46244023825e00ba010c00103da19a44fe83e114aa003c0a983d70b9600843ee879d189a1e14569859b0f9500861eb85cb091a00045ef81ed0cd227f41f08a550cd60b9c32383fb001e2f4c22981ad0baa2a9406080bf086e087401087cf0fb21f4436281b080432f7c1eb85cb091a07b433483fb13fa06b410e85d5154a10dc5e980bf0182114c13285c90a42126423d866d05aa19ac32384e5035605840978ad30ab62ec428880b10042169c01288e511a6008c57b40218cd20fec2ea8aa5086e12d44fe8bd3017e0304229866d05aa19ac32384e5078a02c42d384570a1a0d7c179802515ee0c9c260808d0042106c04b8a5f02c625b2012c66d05aa0e7c33582e70c521e3c3fd80250f7902c6173864710061b9c058880e843b088c27081310501054e00081ed055a19ac4ff866907f627f4007815302222f8c0d68a3304f204bc0ba83b5005f0f4410b80a501d6007c0178af88067) (ReplayFast.packedGroup 6 0x3406783c7178205e212bc0c10f6905e61f083c707ea19a44fe87b50552057c5e98561017a00743d0410d821a0f1c5e080950f41043600680cf958e1eca04ac10d026d0186030866880170034005849f012a222c1e380cf10a207bc09684a316462e5c060888c819f127c44583c707c2316c43a81f904f2033c33486970b422abc5a58884819f0aac4fe8a93111a29640bc8092812b0254067866913fa095c0f7812d09462c8c5cb833900a6297212bc095019e19ac4ff866907c2095c15581f904f22a4c12d86730f0e050414d84350f51096e1e3885305362abc21a85210b2e222212bc09501330f1c5e087a0812b127c3d9400b801a02543d88099025a2c4c59e83db04b6029c1fa86690cd619b44fe83fb0cb20b9c4ff839f12ce159412b825b018a319c5f3828304ba14842ce800b161e222212eca090b7e221a12bc877036621c204cc0990f6a137c12b82ab03f209e45498669019e1eca04cc25d01720264049805104ae08b4290827b078e1eca13dc3e107ea319c335828313fe16fc3d94051818a014204cc25d017202645e282570cfe098e4e1841484bb0f8412d8bc107ea095c33489fd0132024c58182830f6610d444183e1004a10d442740998132103a12dc3c70786221a12bc877109a0094439409584460f8404a85a10f51025612b866913fa105404a83c31112018443840958cd2095c3da82a904b609e404a425b850a025415581f91526014a12bc3d309b617240498a470a9e0314249895701a6026428240958f6202543d0407996e601e212ac94d13360e444d442538d8e2a440b24099813211dc09b424b868216520b8c1710ce109261aa8804848f0d54403424596a62a4a121c2a5156906ee2d4824b084e1422093cad315221422064c1f5024e259c0648bbc81eb0aa40b584c90122179407a81ba82a305442d2423784f207e44738467170e110c09d4235818a29ea113c227085a124c252853b080a141206ac2b50a9e0352113ca9b085a147c2a684d70a09087610e8493094a1c0c27b853d06e508761e985cd15361c1c2a784d70a0d086e30f8a7881ab14f406a8405146a184c098826084070f9c36a40d587a60bd4309839a809b124c252839a805f0b1401780d50b120132058c6a1016107ee14783a30a02172a0fbc091069107962028ae8836b12e425b83fc83670d9c1bc41b1863612ec1f440f5846a03d20cdc4d314d615d459a41678c160ec20acca4b1446059a03ec16f02b214b4098812f00fa129c3a6416798260baa0acc16f05621a8a08ac255091d01be577849917260f5c16282b3005e0564037410f8c3618c401a400d80020034051c109012501460cd83ab178100be162811700530ffc0d8400d805209e40cb867300a20434006802f0146043c5cb400d832e00a43398051001a043613c857917d2157c545847701310036028800d032e00a413c810d02ce045433489fd16060a941418a5d011619ac4ff83db0ce606cc0a081b50fee00943c641b5917210d4458411580162814290811482cf23ec58841158cd219ac4fe89ff16060a0c15286750b7e2202028c02904f2065c339800d016a2f7c2278141021a028c45a89b50fea09dc04788388053065c028802907ae05640b34051832e00340008115012623ec0da8ad10af22fa42af81c90dfe0d844f286ff06c224941ed80c512a601444e9838f0d120d043f541b5962219ac4ff866913fa319c0478a5d0506022c0d987f70b820ebc16381d510d906ce45d88b710fe22a40ea8864822b065c086808311f62c4433589ff0cd227f452e808b02ae0452026c58307360bdc02641b1899e14120d4c2e305ca1b3a0d3c2a51805065e00687f9021a03042d5800d032d066e15085690729065e19c87f4832707b4626419190262fec3e54179819a29720b9c0c50552163a0b3caef09320b145c982af00dd054e0fa8152810715e42af827d17d213fc2db406f8a0a133c54684e105ee28dc037808302f102d60fc82b30af209ec53580b482bb14cc5fd4159858a133424c85ca8243134c2af8b56813317e426e844d027501b61fc85d2805f07e405c859116490036006809900da0004086802f0146042606986d681472c342a78aef0ce6313423981b509f61412017c00d01460f141ed83f50cde1a0c33589ff0c2e0abc63382830cae05cc0ac85c106b20644017879b03f209e40bb8783034e078c416840b0211028e1e283db07ea19a44fe808f14ba259c0458120813301b400682af078a0004049815d07ae2bbc2e4842701320d8437f84ad08e611c414a80ff014603144a9409995de0f5c2e484270a420004162816101322f7c266828082c32bbc1eb85c9084e051c181409981260f6c1fa866b0c5219a44fe8c67011e026414182870f0e1e7c13a820f02161dba0aec3c507b60fd433589ff0cd227f40478a5d1782022c090817306b212bc32b876082430f141fa866b13fe04840ae816702af07b4269843917bd04a60aa897680db04a4036816082a70a7c0cb406d801a00041e2815301260f6c1fa866f0d0619ac323866913fa0abc0218359011e25d40b788ed03d22e345938b2916ce068423d806d00ee2cb425a8af712e613bc38c81570eed054e04983db07ea19a44fe8b5702a505260a4894682c304a40068161021a174c0c983c507f20644021419383d200541408b968323)) (q (ReplayFast.packedGroup 6 0x88c05c8b250076013c51182930096074c19481fe8097257c626869500962a1c12a82b90aa608bc2128200809f19e450c811f028a2a1c031403d978a0d8c33f806508da26741d489df11f219a40b18054804b0f341b683ef187a0e2418e85530a7e13dc2028180803703a410280530036009427e803d009e015c11b825d012a2a1408a82f105b20c5202bc2bb136a024c1028053056a00ec02b8b5916622dec08f89e702b625da02bc2b50382071c26b8b330afa046c0a6404f80360aec01e89b5012603a41028053004a0ad45238b0d01aa12942f985210a7a034c5bd8977080a255c4f3863902b6264c151823301b2184441f403d840a014c0128a59043a1bbc13d8bc1009d006e1028053004a0ad415e84fd00363134099803d1341006e15a8a47029e2c34252853d044a2dec202801b16b20cbc198843a809f1f5c3ed803f81da1f3a01ec6ef04f6078c021403b87b6103409483f4804b0094192820500a600ec0fc8279189a059c11b813704ba070c0df8007150a05945ea805d125100ee0518025840a014c01282ad007607e413c8bd507aa03a407580af007a096409d86f907320e7418f83be807b071409786ca807703a41028053004a0ab401d808b038a06fc194803f05222c9c01e403f87c20a8c1d4866913fa29cc07780c3108100ee1028053179613f417980e9004a06ac15d803f038e2a1c34a8057009e017c1d480cd058a01e4488895101ca00ec482405f89fa0bcc33589ff01f601e407282a704ee09b443088a11152228a027c04f026a28b45dd4057837a03a415680f30a4500fe01282bb09fa0bcc07483d5040a014c0d581491502017c02381cb00ae0a8c06682c5129e24444a8803f128d015e02f80471502081402983a90cda0e7c07d80570256029c08b412b855a2eec14981fd03b20a3c50c812a83972a0452385c90be6124c1308491060a04ca02ac9fd07c201520a4c025057603a4148813387c20a8c1d481298cd227f402a40f3855a071c0de813301e500fe19f826d007d045e071827704da1f6202aca550ee100961028053055a03a462682bd004a18f402a8329022e1a540258643051d045e0ff80fa80ab31341028053055a009431e80e906520f5415e808b148e1724112821900360a5419781cb00aa24c41c080cd02922322079cb330c2603ca066c2bf06aa145a02ac3e105460ea433489fd14aa114c4204025840a014c15682bd189a00941cb81d302ee03a4543820500a61a5402a84fd01d203ec066896b0251033634a80630442047c5dc843107fe0c4c126834d12620ea433489fd07f603341ef8a550baa1f5c27584e913e103ee1f080fb081a168433483fb17821f5c4208ac11079015607483d5148e172408b8ad9044a0c8c099801b17620cbc198806305fa0c4c3b94025840a014c15682bd03f6313402a81cd16d62c9c33c806307c203ec2d08669146621244258025106d01561028053055a073c0bb8293057a07ec5e580e904ca0b1c33c8a1909b2047c22584ed045e051405383e101f61684336839f01c6037c02b80bd00a90b1e15681cf02ee155426c41fb896a0f5452385c905ea129429e822500360cbc0fd80bd13ba0b161628a7b048d0b1653d882a85730e5c0e9813309550ade240832a854f24844d582a712110ace21e840a840308040b1890311e20e44464420193ea275c1c88958825304a44d0406380c608045c040639346018c47242a7807626ea0a6c993029a23f207dc0fb1085036e03283630cfe036a151c6990efd046e542805f008e046a094c12911f90a460b2896b0d8d09760fc81c31895059e179867b1849017647e805d1215046e4ab89d5072227ba084c3a9101a0d543fd40d587a607e406a8b4280c3018440240fb908e2114076883281e71c1c2528100819b20ac0f1879c816b059c1214095989a09e40fc82ab003a1af400380cc80a70114029800a80f702d404a4053871a0a94062808f07560e542b0807b055607e413c8053003a001c62680cd845215b45dd407b871a042203ac94d0576253a029c0a7054a0f6c1c6808f018a0eac2f1839504ca158422d89cd14690116049800b00a60112030c3530fcd014e00580750002127c14883c7054a0f8414283f500f60184029407b854a0a1404880fa80eb000424f800f054a0f840818a5907de292426582a30dde09ec03a82850536024406684350ff5011603d82a7013a026c007800101e602e45e2867f06c624944f18091008903ce08d80f280f70dfc15383e105660eb41e1825d0ff612fc1aa807a85670a94142809100a6011432242a780020fbc153836d14562c9405c832d144d0a9e00083ef0012003c08d82a684f72f043c5411b878e0a9408d827b0509046e08d80250f1d0a9e00780f280eb0a9403a88cc81e70a941f0828b01e627f433485a1118622fc35c886885470f342a982db0172192a14ec553070906de0b581dd036d03d653a86a70d561ab430e860901e90a4640280d110610a2e0488804850f0f1c1e188c284f70244400425d917a0344462425b814e178a12bca5306aa270a125c6b90ff505e615984dd0bb9033e1b380c507860f841aa83f30cd219ac4fe86590c6a092c52e4089893e0032005c79f00160224067410d878e095a044c00b001a0434563827f020602d40698093018a253c04c808904da20ea086c10d019f) (ReplayFast.packedGroup 6 0x1b4a014c8290efe1e5c1e3827102162f044b8827d0fad008e011802906aa092436688028053008c026809307de0f8401482af105a1e6c1d4866f0cda1a0c16a878308b2015a026c023001a0f541ed83a9018a19a4335866d13fa185c1cf8b0305120a0c0268029805230b43cc404d905a1e6c3c1827503c6042c06f8bc9030d008e01280811051003e0b781e902b10026011800b001e0094006801900120fbc049804f0752069c3344023801e003400483ef1506009401185430126087c069804d022a1f5a026c0c712ad008e102800d001e2a0c6008023001e291c252849307a617245418025180e07c45cb8281009a05e428284090482051434c83a90cd227f43bb8a530edd008e007800d15060814600800f148e129424983d30b922a0c0128c0703e22e5c140804d02f214142048241028a1dfa007c00f0016014c097400f801a008c007809301060f1c006808f16221dbc3368b3d04e20e7c09c4083801e024c1ed87b30f0603141528b3d04e2096a033c3c7011e0ebc3d84023804a028c081809300ce0f1c04183c7011e2c4401187868107023c3d740818d9a209a033c025022220a2014c5fb15c9009615780250166040c01481210aa207bc04d80d316da00342e886df01020bbc03282dd1202079c4944029804a0abc059802914d6134c0f68ac917be066c2b785ad02ee0404284849b001900a601281030126058400c8083005204ac005402981a600a404c87b28053026c07c8106804b0224012800f00da026c227826503de003459e84a30dbe021c053841d0a12143c267835d023e0bbc494866d13d226844ea890b13ce0e7c20c80e2804b04d43868093005200643e48133018a0f1c0128156805304d45ef82650e1a024c0f684d314d6003401483c705322c44335866d13fe0e7c2df85c108f6019c285835d08d625dc1058be68053006409a8bdf050204d40068aeb07662f7c0f68a6b003200a42c1824f02360b344f480bb12ee26840c18834826b0064051800b025f04bc52c81338f92316c3db412f812604ae09487c88147006415780a314b20fbc2ef856107c204ac2f685710fb104ae2b887da8147028c0494129878e023a051c09b01461ec41d787b28147003404782a5078e1bbc581882d0f360a2c3018275182a2fd449082070146244a08fc34d075101c615483c300e205cc2c787d7012602f413e825e823b042c3bb404788ca0d7418c82d706e20c3c02382c314b614a41de411b8ab22a54075411984fa157c2bc83a70b69045608a8791019e1e3a08ac3db022a033c63187ce822f1e440858778822b092c3d441118f361ecc35c880481f30a9452980910c06182417380f90eda1dc414b816b03ea0a3207cc20501f21f6c3c580d5001a0314138810b0fa2243c051890c820f1e9c3e780f90eed020604085d1167a085c17786f081fb07ac23740dd82aa037207dc297021609c410a40f984ce032615280c881e70f6c2d083c30a5e19545fd40ef87c60b82076c275076d036e1e481b281b30a7c0db40d587920572066c3e1040500a6203802881670ffc0a34053840a014a022c205008902060408170815f0ac40e840a394ee04745698559179d017e3ce805f0f2d0256208862f148e124c230842a80e7201c41580ed1061018e123882a80bf2c2c3c7405d878e0a9404883530df5015e0f1827309e62d742d240558f4e0d543d7404f8e0a1ef2025c2c301d5010e5858802807f2c2c402403d979a01ca00cc019040a014c01dc02d001900660068019040a014c0c9803b078e0f841fa866b13fe19a44fe83d50032081402981ed186a00fc01e8b250172010c04980d318ce2974059828301160b0c2df8521070a0e1c1b782db06660ae2021c70d0ced00f61e38bc107c200f4452889d01f2218a01fc3c7178207b4156878b0fb20f1c1f083f50cd20fec55285630cd627fc5e0829b155e0b2c293847f07f627f41548a3317a617545528169017e10dc07e81110c6500ee00c803b04f207e45df801900760f8424f820500a600fc2d08810807f09e40f68c59093e19a45f1883080770814029803b007b1c34051403b893e08140298c35020d0096045818e80330064006401b855201a200cc025003600ec04980c5003220a41e380c118ce2c445e082830cd219ac3eb865913fe2bf403d85bf118a148401e40198076024c00d803f078e03046338b1117820a0c334866b0cb227fc45485bf0a42006457e878a80330314021807b045a21ac00c86bc8087217c067885c807f00ec0498025003600fc57e8acf00860ea433489fd082a1f6a021c35b0fcd00fe37780c5040a014c15680c116222f0433486590fb607e403d843d118e102c01ecb0f0d8208b201dc0250036081402981031746012401d8287008500ee01d83c7178200fc0d1403b8dde2f044538b0b113500960068ac70037006c006401f856a10140e08b32800f001c5dd401b803608140298b25017203a4111801f05762eb40fc81fd00960094049804f00760a4401e8064809f071c31c404b80362c9407480b9040a014c00f82bb175a07e40a082230096034c04982bb055a00ec03c8a870652076450c86790d4a0c12025cbc501b5007e00d820500a602e400f84fd007b0b5c08c838707720dbc2a981e4803f313400d8b2500fe03a405c803d0126164c06980b3003e081402982ad189a))) (q (q (ReplayFast.packedGroup 6 0x29c10680dd00e9012e59e807503c60092023c3eb183d011601b8009090200c2000c0010cc9010e000889e807f000436c403b80021f5201cc0010f5900de000881e806300043f8402d8002202a014c0010f8500960008794804700043be402180021ffa00cc0011041005e0008824802b00043f14011800218a430b87c30f2a00443be400d813602741b080010f5a1fc440f85670ffd002e0b6806a8013208c000c00d07c20064004800b0f960aa40008197002e1e24156808903da1f2401283c70536024c00a87bf004219a434b83f7069a18ec380402180422ed43db4015801600640008009032e005c3c480890f920a6c1e381ed086a2f043e38be90f6d003600683c70016006400487cb00521f12006c00d00160064004819700021f2c3e485430f8e0ce426f80930f6e008402788ca801b003400580190f8a1efc1e18028801b002c00c80090f95002e0058001002a008c1e3800d0182024c0f683df016200b2005c001002a008c1e3800d0182024c00586eb03da2fa41e383df0012065c000880f004200b633483f48047005404480010012065c00b879b052e07b4156800d0552008c3ed826903ea105406186030c0a29ec2f28631096a05a454e823a8047003400a8089000200240cb80170f3600b40f68023012600845f487830c4e19a441683a900c22f140228bb6805b00040f6808907be006440880ad035e16843ed866b17d218a43c1882d0d2603ea011c6b706721f6c5f4882c80430fec4fe83d508a62f4c2ea8aa5011602f425a85611796067410b80a50095005600683df0012065c0008015078e002c14c83f5059619ac23d89ff0da216fc298852507be0f1c1fa866b13fe19a41fd8021115211fc370880101822f042ea8aa5098a0b0200ac023001a00542a1882904920b7c4024015802a003400c8009005a024c01883630cfe0ea433489fd07f6114c5e985d5154a00e405f83a5086e158c01b84bb011a130437088290f2e02846008972806f20143c78c01023a25ca018c023001a00640048197178a2edc05380b70a42048c01887970b361dfa018c2a900620d545978ab68063200c3c786910eed00b60068015067204f419a80c5104e20b43cc860314f6185c31484e701961e02011c00d0012065c000802d0dd60a6440682cb08f6120c3688022805b003401882a9005a0d8c33f83a90cd20fec01b83c3101a2adc3fd4037802a003400c80210076300401b811712e500ee01f8828806f003400c8009032e0004600841112e601c40858b0b0eed00b60048197001a00c401b8093002a006401d83c30dde3004016403b85520f7c1fa815f119a19a42b080bd07f60a3c174841110522adc4024037818203141e18a7b101a12ec3fd4031801a00c4413880f0786010a018c015001a0f7c01885a1021100c633483fb00620f0c4068ac10ff500c6010866d05aa19ac31480311616203404b877e80631fec400852f0cc21dda010c00900bd005600c8009032e00c4000400d801a00040f68015078e16ec00c800900aa2fa433b400d802a16ec004882b001a0f1c00c8009032e000458880310cd600843ce4015802a00240448830802b002403180150012098c3ee4015802a00640048197000220c4415812d01261e7401b882f082209f40988785012a0194129403780120ea4335866d0c2e18a416a87850076032a00ac3a90cd60b9c00c8009106220ac00a882f0a86011c1e18812802b00640008009032e00c43ce86f3075219a44fe8a5d018a19b416a839f0cde1a0c13a80df0316201c05580a9006e02342f480150f09011e2a186af032100c60b78b3d010e07a40d081a50061011629086dc8077197c330402996161ef2006c00900e604b43ce400b878e0f7c2784001809a014c000802900160ddc1f080090f661ed435d8787001a0f1c14c82a90f4e0b2c14288cd02be246423f8489017e10dc1a1805b0d1100a60268001025a0036004810d0f650006026805300520034022812d0126000415283e100ae011c02e80d100a21e3c3de829702d60fd45e086690f9e09f401d405d801220c4403805d0fd1015e02a80d11006201436687bc80ab0024089400d80aa01340298029001a011c02b808f027a0f1c0304057801204a4418405580320134004812b00ce20c419c882c80a7013402a805300ae002c3d485ff0f65015e06886f480ab0024409883100a61bac3e5404d801a127c014403b85560912014c00900521ed43d787a700aa0b7a014c029009a00ea028c3c7100900ee0688801025a034400484bd013a1e3c0ef803a809b00a40688801097a08d201dc1f1134900a6004882b0012095c40340258a261f22011c6eb0f2100560f1866108b206d42794009801200ec0118009004a013400a8028809b01340a780930012006401180250f8a1ef43e3800d019e01443df82270f6d013601180250053006402787c50f120f8461687c880470034011814f012600243718029009a200c1aa80cf0752203c334822713fa10543ec404d840a0034011814f012603145418c01001209d40798a830dc60814016822701a60a044a7402d822e25da014c00d0046053c04980090dc6009441380f300a2203411387d680470034004802d0046040c0498205001a0f54004811b004a00a402683c70dd62c4433589ff11521e445e081190f1501363cd878304e2) (ReplayFast.packedGroup 6 0x140058009000618c416a8035167e00e4016840501720f441b6829c8023003c2b0803b0542024c02183e704de008c0788605073e18c416a80e102a208fa007c005055e00ec2ef83ef0126010c06988da801b00145ef844f004a0084021803b007202440098022800b005c0058009000600ec0078019002200b41e48a210c0627fc006802505362abc2e08521000a30d401c80f500410036001800f003203dc006401197462de4049400f89be00ea005c03b0016000c5b1801a801700ec0018b630032088c0a7802d0472024a001c00b002e000c006c0470071000e019800d006e07b40288019055600a40058bdf002e0ce4049800f001214ac00a802500220f440738003005900560cc8b6915aa052a008c051003200a400780090a5600cc00680370016005c19c809300462f7c0f6817b0216046c4b6897d096600444bd848b030a00c4483807f010a039437c892f178a250406b806511a5004614c847b084e298c05786970d3e05a40ba89fd07f618640d6818d15aa01dc027400f801a00dc019802303da014400c802907ae31445778b0d181200942468521021625b40078105005a02b407d892f0c522ffc34588d302c603b2007c4d10262074c02088d0801700cc0068037009a008c0288019005200fc52c806f012603340048021018a0a64295800f00da00e415282430122305430186070c0a029c05680a9015627fc2f7839f167a00b4070803107a201641e580b5063603ac2e1836900ee121c23e800b0352179c1a584c70ca1003e02880190052003401b803300de00242958a590126031401182ab004a042c0078011000200e415e84d304a2049c0dd893c8023003401b80330046296404980c5004a003c2b080290216014400c806f001214ac14c8021009a05ac12181dd0c061814008861705ce27fc32e80770312035456680ef08f600b401883370029003e01080ff14d612d401c82a5048602440ee821a801b014400c8029001a00b413a800f00120a6400f400f805200cc0288019001a00b4297800f002e02b4013802500922b8435482d50cc2008a024c2ab0002012c01c40278d22008a007c00d001e024c0168051003200a40a78009053209d400fca970045003e014802d071a02b4062893712ae125404f400d89ca014400c80330042009c0188351001e005c00682a909762b040d886ab01161a0c0ea8025090a007c277400f804e00c401083eb0052014400c827507a2003c00482990a562fb41e586970d3a1a7c316862b0c9207dc15b803900ee03ac05380b7042a0bac011810b0049003e010802700620d442728051003200cc155802915de2c3452c84270a76024c0628a1b000200e42028023180e05f40078a1d0049009e010802900a2006413a8027000206ac048809b0329009e0108051004e00e404d8091004200e425f84e50032008c0f08459123a012448d402787a200a40298023004e009408d8c1880a71a3c019405180662fa400081ab006609f4010809b01220134490404f842e03aa025c07d16d10126310868c808f0344010403d87d6008200fc4590045006e00c84df002d004e08780d8800f0aac13e81f90d7a001c22d4003896624ea000c0390576000c011800104ee0134136801900760ab40fc82b3045500060118001005207a401282bb00062f72000c01b0002005c15d8003045207cc342803b04620ab4010801300320a8406183eb14aa18143188601009608f2009c5490aee007c049865b16b1000600182bb04621484342803b002607a4012802303da00dc000854500120a6c2de8b7d0d2d00062e78019000211644df869b136d006e00d801916c60aec0098003001202e4072802d079207a4012829b055a25c448485c102fe1a5c4ff89fd007a005c10885c5007500f62bb803d0126259c01d401b83d2009401181ed006e006c004829b152e02e4016401b8576008c0f6803708b2166400d8017180e26c200dc023006e11642cc84df136e08dc01d401383d200940f6803708f6011c2418a470011000e15d8002800b11ec009400383d2000c54c8ad303da0014009c025006e011c24186bf00110016001802903d22a6454a8ad3137224e410489f6800707b40f48003000a00dc01180250012120c4dc826d04ee00ec00c813715fa2a2c01e8049005a158400b801b01250016577800383da07a456c800301d212ba001c1e915b2000c002819f0025013601482710045011e0188025090a00da019c03b00520a840fa803300120f5c0618269009a00642a1802d0b9202b4290804f002e28845cf86030c0a18a43188213008e08ea027c3d709420f64631404d84d6183c049814f002d00ce014803b009e0abc01083eb009a00cc027803b0052162c01683d104d2030c08180d300460144012811b02162502028c0230206024c03680c90071013e019803b0052162c01683d104d2030c14c81f50542005c1f68bd30ae20f9430186050002024c31486310476013c05380eb140201dc29085370a8e083c092802904d2008c0a9813f00720044156833301f9013e0fa80c3054209a45e986050c6208ec3018629173e0834023c143004500ce01d80c3006e011c00b80330041011e157803b005200841f58047009b00642b8826b009715840eb8092808f00dc01d826901860a640fa810301a6011c2fe86270d2e2fb401180310096)) (q (ReplayFast.packedGroup 3 0xc002867304f20502003c0c507ce0e34001800504f22bf4016807b002e0aa45e980690c0618242b089ff0d5a1af455e8521001600dc2a880068017000c5b18009000a2bf401683c9157e2abc01c80f70049001601d8005012617640054005800a040c007400b80760e34063800b0ac2003c0028003055e09fc07f80d3057a000401081c90d65002e01d80c7001600b450383e30041002e01d80c7071a003c002800b000602e42a582af04fe034c03c8231057a0034015801112b5003e0078018802300dc0048003090601145898024801f008c01d80c3000a003c008858115ba15840098605007a2952009c03b04de) (q (ReplayFast.packedGroup 2 0x2652c8004800f000c0028279000e006419c80170ce605a40058009172e00bc01081db000206e401b400b800e006419c8017001600b4001800504f20aac0fc85bb001a194c34b80db014e2af45a78555146a00740078ba10049003e5028b50801b0f241b380c507ce27f432c863714ba0e4c1a080208017) (ReplayFast.packedGroup 0 0x6001413c82ab000e000415e4007800e024c0048047002d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17555 : (runProg 6 (evenMask 217) (s17555,get4 s17555 0) p17555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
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
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h44 h64 h72 h76 h79 h80 h84 h103 h108 h112 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R (R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80) u112 112)
  have u96 := (R (R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80) u112 112)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u96 (R u93 (R u78 Z1529 78) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u14 := (R u78 Z671 78)
  have good : Claims4 f s17555 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u93 Z1293 93),(R u113 Z2507 113),Z3460⟩,⟨⟨Z283,Z5557,Z283,Z283⟩,(R (R Z1463 u76 76) u84 84),Z2748,Z3823⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6877 u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1834,Z2878,(R Z4300 u84 84)⟩,⟨⟨Z1107,(R (R Z7571 u44 44) u108 108),Z1107,Z1107⟩,(R Z2183 u108 108),Z3037,(R (R (R Z4796 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4895 u8 8) u72 72) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1347,(R u113 Z2549 113),Z3545⟩,⟨⟨(R u65 Z440 65),Z5702,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u29 (R u15 Z1565 15) 29),Z2775,Z3878⟩,⟨⟨(R Z933 u84 84),(R (R Z7127 u64 64) u128 128),(R Z933 u84 84),(R Z933 u84 84)⟩,(R u109 Z1917 109),Z2946,(R Z4402 u112 112)⟩,⟨⟨(R Z1142 u94 94),(R (R (R (R Z7672 u44 44) u64 64) u108 108) u128 128),(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R Z2237 u108 108),Z3067,(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5362 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1385,(R u113 Z2602 113),Z3645⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z5823 u103 103) u112 112),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,(R u49 (R u1 Z1675 1) 49),Z2801,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z991,(R (R Z7319 u64 64) u128 128),Z991,Z991⟩,Z1990,Z2983,Z4564⟩,⟨⟨Z1178,Z7733,Z1178,Z1178⟩,Z2329,(R (R Z3182 u61 61) u64 64),(R (R Z4832 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5451,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1411,Z2662,Z3733⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z6822 u44 44) u108 108),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z1770,(R Z2838 u103 103),(R (R Z4033 u8 8) u72 72)⟩,⟨⟨Z1007,(R (R Z7494 u44 44) u108 108),Z1007,Z1007⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),Z2999,Z4716⟩,⟨⟨Z1208,(R (R Z7811 u64 64) u128 128),Z1208,Z1208⟩,(R u45 (R u15 Z2386 15) 45),(R (R Z3261 u125 125) u128 128),(R (R (R Z4860 u8 8) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4883 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1323,(R u113 Z2512 113),Z3465⟩,⟨⟨(R Z296 u72 72),Z5571,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u29 Z1474 29),Z2752,Z3855⟩,⟨⟨Z883,(R (R Z6991 u64 64) u128 128),Z883,Z883⟩,Z1857,(R Z2888 u128 128),Z4318⟩,⟨⟨Z1117,(R (R Z7587 u64 64) u128 128),Z1117,Z1117⟩,Z2187,Z3043,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4899 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1354 u94 94),(R u113 Z2554 113),Z3564⟩,⟨⟨(R u12 Z462 12),(R Z5764 u103 103),(R u12 Z462 12),(R u12 Z462 12)⟩,(R u29 (R u15 Z1569 15) 29),Z2780,Z3883⟩,⟨⟨Z959,(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),Z959,Z959⟩,Z1946,Z2958,Z4422⟩,⟨⟨(R Z1147 u94 94),(R (R Z7687 u64 64) u128 128),(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u45 Z2297 45),Z3080,(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5414 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1391,(R u113 Z2612 113),Z3675⟩,⟨⟨(R u15 Z531 15),(R (R Z6778 u64 64) u128 128),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u113 (R u65 Z1701 65) 113),Z2807,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z995,Z7332,Z995,Z995⟩,Z2001,Z2987,Z4596⟩,⟨⟨Z1184,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),Z1184,Z1184⟩,(R u45 Z2335 45),(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R Z4836 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5492,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u12 Z1416 12),(R Z2677 u84 84),Z3758⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z6838 u64 64) u128 128),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,Z1799,Z2844,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z1042,(R (R Z7505 u44 44) u108 108),Z1042,Z1042⟩,(R u45 Z2095 45),Z3009,Z4730⟩,⟨⟨(R u96 Z1229 96),(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u45 Z2396 45),Z3327,(R (R Z4867 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4887 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1330,(R u113 Z2516 113),Z3505⟩,⟨⟨(R u15 Z320 15),Z5623,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u93 Z1490 93),Z2764,Z3864⟩,⟨⟨Z906,(R (R Z7067 u64 64) u128 128),Z906,Z906⟩,(R Z1866 u108 108),Z2893,Z4358⟩,⟨⟨Z1122,(R (R Z7614 u44 44) u108 108),Z1122,Z1122⟩,Z2209,Z3047,(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4903 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1359 u94 94),(R u113 Z2558 113),Z3575⟩,⟨⟨(R u78 Z492 78),Z5798,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u93 Z1590 93),Z2785,Z3927⟩,⟨⟨Z980,(R (R Z7237 u64 64) u128 128),Z980,Z980⟩,Z1969,Z2964,Z4466⟩,⟨⟨Z1157,(R (R Z7712 u44 44) u108 108),Z1157,Z1157⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z3099 u108 108) u128 128),(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5428,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1396,(R u113 Z2616 113),Z3704⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z6799 u44 44) u108 108),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1729,Z2820,(R (R (R Z4019 u8 8) u72 72) u103 103)⟩,⟨⟨Z999,(R (R Z7369 u64 64) u128 128),Z999,Z999⟩,Z2033,Z2991,Z4660⟩,⟨⟨Z1196,Z7771,Z1196,Z1196⟩,(R u109 (R u78 Z2362 78) 109),(R (R Z3232 u61 61) u64 64),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5525,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u12 Z1427 12),(R u113 Z2708 113),Z3762⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z6855 u64 64) u128 128),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,(R Z1817 u103 103),(R Z2864 u64 64),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7521 u64 64) u128 128),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z2116 109),Z3028,(R (R (R Z4787 u8 8) u72 72) u84 84)⟩,⟨⟨(R (R Z1250 u72 72) u84 84),(R (R Z7836 u64 64) u128 128),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,(R (R Z2456 u44 44) u64 64),Z3339,(R (R (R Z4871 u8 8) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4891 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1337,(R u49 Z2523 49),Z3531⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5678,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u29 Z1507 29),Z2771,Z3874⟩,⟨⟨Z929,(R (R Z7111 u44 44) u108 108),Z929,Z929⟩,(R Z1870 u108 108),(R u113 Z2928 113),Z4368⟩,⟨⟨Z1133,Z7637,Z1133,Z1133⟩,Z2231,Z3052,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5331 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1380,(R u49 Z2587 49),Z3596⟩,⟨⟨(R u78 Z504 78),Z5812,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u96 (R u80 Z1640 80) 96),Z2793,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R Z985 u84 84),(R (R Z7286 u64 64) u128 128),(R Z985 u84 84),(R Z985 u84 84)⟩,Z1974,Z2976,Z4502⟩,⟨⟨Z1172,(R (R Z7726 u64 64) u128 128),Z1172,Z1172⟩,(R u109 Z2318 109),(R (R Z3104 u108 108) u128 128),(R (R Z4828 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z5441,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1407,Z2646,Z3716⟩,⟨⟨(R u12 Z568 12),(R (R Z6811 u44 44) u108 108),(R u12 Z568 12),(R u12 Z568 12)⟩,Z1750,(R Z2834 u103 103),(R (R (R Z4029 u8 8) u72 72) u112 112)⟩,⟨⟨Z1003,(R (R Z7387 u64 64) u128 128),Z1003,Z1003⟩,Z2044,Z2995,(R Z4698 u112 112)⟩,⟨⟨Z1200,(R (R Z7797 u44 44) u108 108),Z1200,Z1200⟩,Z2382,Z3254,(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨Z266,(R Z5543 u103 103),Z266,Z266⟩,(R u96 Z1440 96),(R Z2731 u125 125),Z3773⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6862 u64 64) u128 128),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1825,Z2869,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z1091,(R (R Z7556 u64 64) u128 128),Z1091,Z1091⟩,(R Z2159 u44 44),Z3032,(R (R (R Z4792 u8 8) u72 72) u84 84)⟩,⟨⟨(R u93 Z1281 93),(R (R Z7850 u64 64) u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3375,(R (R Z4875 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4880 u8 8) u72 72) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1304,(R u113 Z2508 113),Z3462⟩,⟨⟨(R u78 Z290 78),Z5568,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u29 Z1468 29),Z2749,Z3829⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6883 u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1837,Z2882,(R Z4302 u84 84)⟩,⟨⟨Z1108,Z7572,Z1108,Z1108⟩,(R Z2184 u108 108),Z3038,(R (R (R Z4797 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4896 u8 8) u72 72) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1348,(R u113 Z2550 113),Z3547⟩,⟨⟨(R u65 Z446 65),Z5705,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1566 29),Z2776,Z3880⟩,⟨⟨Z934,Z7148,Z934,Z934⟩,(R Z1920 u103 103),Z2950,Z4410⟩,⟨⟨(R Z1143 u94 94),(R (R Z7677 u64 64) u128 128),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R Z2238 u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5390 u84 84) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1388,(R u113 Z2603 113),Z3649⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5848,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,(R u49 (R u1 Z1678 1) 49),Z2802,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z992,Z7320,Z992,Z992⟩,Z1993,Z2984,Z4576⟩,⟨⟨Z1179,Z7742,Z1179,Z1179⟩,(R u45 Z2330 45),(R Z3183 u61 61),(R (R (R Z4833 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5453,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,Z1412,Z2668,Z3735⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z6823,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,Z1782,(R Z2839 u103 103),(R (R Z4035 u8 8) u72 72)⟩,⟨⟨Z1008,Z7495,Z1008,Z1008⟩,(R (R (R Z2081 u72 72) u103 103) u112 112),Z3000,Z4722⟩,⟨⟨Z1214,(R (R Z7814 u64 64) u128 128),Z1214,Z1214⟩,(R u45 Z2393 45),(R Z3263 u125 125),(R (R (R Z4863 u8 8) u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1327,(R u113 Z2513 113),Z3467⟩,⟨⟨Z300,Z5584,Z300,Z300⟩,(R u29 Z1477 29),Z2754,Z3859⟩,⟨⟨Z894,(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),Z894,Z894⟩,Z1860,(R Z2890 u128 128),Z4322⟩,⟨⟨Z1118,(R (R Z7605 u44 44) u108 108),Z1118,Z1118⟩,(R Z2188 u108 108),Z3044,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4900 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1355 u94 94),(R u113 Z2555 113),Z3566⟩,⟨⟨(R u12 Z473 12),(R Z5767 u103 103),(R u12 Z473 12),(R u12 Z473 12)⟩,(R u96 (R u93 Z1580 93) 96),Z2782,Z3884⟩,⟨⟨Z960,(R (R Z7169 u64 64) u128 128),Z960,Z960⟩,Z1948,Z2959,(R Z4450 u112 112)⟩,⟨⟨Z1148,(R (R Z7704 u64 64) u128 128),Z1148,Z1148⟩,(R u45 Z2298 45),Z3082,(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5417 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1393,(R u113 Z2613 113),Z3680⟩,⟨⟨Z554,Z6793,Z554,Z554⟩,(R u113 (R u65 Z1704 65) 113),Z2815,(R (R Z4012 u8 8) u72 72)⟩,⟨⟨Z996,Z7341,Z996,Z996⟩,Z2003,Z2988,Z4616⟩,⟨⟨Z1186,(R (R Z7758 u64 64) u128 128),Z1186,Z1186⟩,(R u45 Z2337 45),(R (R (R Z3208 u94 94) u125 125) u128 128),(R (R Z4837 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z218 u13 13),Z5493,(R Z218 u13 13),(R Z218 u13 13)⟩,Z1417,(R Z2678 u84 84),Z3759⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z6840,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,Z1800,Z2847,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u29 Z1044 29),Z7506,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2107,Z3018,Z4732⟩,⟨⟨Z1231,(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),Z1231,Z1231⟩,(R u45 (R u15 Z2397 15) 45),Z3331,(R (R (R Z4868 u8 8) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4888 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1331,(R u113 Z2517 113),Z3506⟩,⟨⟨(R Z323 u8 8),Z5648,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u93 Z1493 93),Z2768,Z3866⟩,⟨⟨Z926,(R (R Z7094 u64 64) u128 128),Z926,Z926⟩,Z1867,(R u49 Z2895 49),Z4362⟩,⟨⟨Z1125,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z1125,Z1125⟩,(R Z2211 u44 44),Z3048,(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5320 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1368,(R u49 Z2577 49),Z3589⟩,⟨⟨Z495,Z5799,Z495,Z495⟩,(R u93 Z1592 93),Z2786,(R (R (R Z3986 u8 8) u72 72) u84 84)⟩,⟨⟨Z981,(R (R Z7247 u64 64) u128 128),Z981,Z981⟩,Z1971,Z2965,Z4468⟩,⟨⟨Z1158,(R (R Z7716 u44 44) u108 108),Z1158,Z1158⟩,(R u109 Z2313 109),(R Z3100 u128 128),(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5430,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1400,(R u113 Z2617 113),Z3707⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z6805 u64 64) u128 128),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,Z1730,Z2822,(R (R (R Z4020 u8 8) u72 72) u103 103)⟩,⟨⟨Z1000,(R (R Z7376 u64 64) u128 128),Z1000,Z1000⟩,Z2035,Z2992,Z4668⟩,⟨⟨Z1197,(R (R Z7775 u64 64) u128 128),Z1197,Z1197⟩,(R u109 Z2363 109),(R (R Z3234 u61 61) u64 64),(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5528,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1428,(R u113 Z2714 113),Z3763⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z6856 u44 44) u108 108),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,Z1818,(R Z2865 u64 64),(R (R Z4045 u8 8) u72 72)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7545 u64 64) u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 Z2121 109),Z3029,(R (R (R Z4789 u8 8) u72 72) u84 84)⟩,⟨⟨Z1254,(R (R Z7841 u64 64) u128 128),Z1254,Z1254⟩,(R (R Z2457 u16 16) u44 44),Z3353,(R (R Z4872 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4892 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1341,(R u49 Z2525 49),Z3539⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z5685 u103 103),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,(R u29 Z1509 29),Z2772,Z3875⟩,⟨⟨(R Z930 u84 84),Z7112,(R Z930 u84 84),(R Z930 u84 84)⟩,(R u45 Z1873 45),(R u113 Z2934 113),Z4370⟩,⟨⟨Z1134,(R (R Z7659 u64 64) u128 128),Z1134,Z1134⟩,Z2233,Z3054,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5338 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1381,(R u49 Z2589 49),Z3613⟩,⟨⟨(R Z509 u76 76),Z5814,(R Z509 u76 76),(R Z509 u76 76)⟩,(R u96 (R u80 Z1649 80) 96),Z2795,(R (R Z3993 u8 8) u72 72)⟩,⟨⟨(R Z986 u84 84),(R (R Z7291 u64 64) u128 128),(R Z986 u84 84),(R Z986 u84 84)⟩,Z1975,Z2978,Z4506⟩,⟨⟨Z1174,(R (R Z7729 u64 64) u128 128),Z1174,Z1174⟩,(R u109 Z2319 109),Z3158,(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5445,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1408,Z2651,Z3718⟩,⟨⟨(R u12 Z579 12),Z6812,(R u12 Z579 12),(R u12 Z579 12)⟩,Z1755,Z2835,(R (R (R Z4030 u8 8) u72 72) u112 112)⟩,⟨⟨Z1004,(R (R Z7391 u64 64) u128 128),Z1004,Z1004⟩,Z2047,Z2996,(R Z4702 u112 112)⟩,⟨⟨Z1201,(R (R Z7801 u44 44) u108 108),Z1201,Z1201⟩,(R u45 Z2383 45),(R (R Z3258 u125 125) u128 128),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z5547,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,Z1443,Z2734,Z3774⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6863 u44 44) u108 108),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1828,Z2870,(R Z4256 u84 84)⟩,⟨⟨Z1095,(R (R Z7560 u64 64) u128 128),Z1095,Z1095⟩,(R Z2160 u44 44),Z3033,(R (R (R Z4793 u8 8) u72 72) u84 84)⟩,⟨⟨(R u93 Z1286 93),(R (R Z7852 u64 64) u128 128),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3385,(R (R (R Z4876 u8 8) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1307,(R u113 Z2509 113),Z3463⟩,⟨⟨(R u78 Z291 78),Z5569,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u29 Z1470 29),Z2750,Z3830⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6931 u64 64) u128 128),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1845,Z2885,(R Z4308 u84 84)⟩,⟨⟨Z1111,(R (R Z7577 u64 64) u128 128),Z1111,Z1111⟩,(R Z2185 u108 108),Z3041,(R (R (R Z4798 u8 8) u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4897 u8 8) u72 72) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1349,(R u113 Z2552 113),Z3559⟩,⟨⟨(R Z455 u77 77),Z5706,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u29 (R u15 Z1567 15) 29),Z2777,Z3881⟩,⟨⟨Z936,(R (R Z7151 u64 64) u128 128),Z936,Z936⟩,Z1924,Z2953,Z4414⟩,⟨⟨(R Z1145 u94 94),(R (R Z7684 u64 64) u128 128),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R Z2239 u108 108),(R (R Z3077 u44 44) u64 64),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5399 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1389,(R u113 Z2604 113),Z3651⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5849,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R u49 (R u1 Z1679 1) 49),Z2804,(R (R Z4001 u8 8) u72 72)⟩,⟨⟨Z993,Z7330,Z993,Z993⟩,Z1996,Z2985,Z4580⟩,⟨⟨Z1180,Z7743,Z1180,Z1180⟩,(R u45 Z2331 45),(R (R Z3205 u125 125) u128 128),(R (R Z4834 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z5478,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,Z1413,Z2671,Z3741⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z6828 u64 64) u128 128),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,Z1783,Z2840,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z1009,(R (R Z7500 u64 64) u128 128),Z1009,Z1009⟩,(R (R Z2082 u72 72) u112 112),Z3005,Z4724⟩,⟨⟨(R (R Z1222 u8 8) u32 32),(R (R Z7817 u64 64) u128 128),(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,(R u45 Z2394 45),Z3323,(R (R Z4864 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4885 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1328,(R u113 Z2514 113),Z3491⟩,⟨⟨(R u15 Z315 15),Z5585,(R u15 Z315 15),(R u15 Z315 15)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),Z2762,Z3860⟩,⟨⟨Z900,Z7054,Z900,Z900⟩,Z1863,(R Z2891 u128 128),Z4332⟩,⟨⟨Z1120,(R (R Z7611 u64 64) u128 128),Z1120,Z1120⟩,Z2189,Z3045,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4901 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1356 u94 94),(R u113 Z2556 113),Z3570⟩,⟨⟨(R u12 Z475 12),Z5785,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u96 (R u93 Z1581 93) 96),Z2783,Z3885⟩,⟨⟨Z962,(R (R Z7171 u64 64) u128 128),Z962,Z962⟩,Z1957,Z2961,Z4458⟩,⟨⟨Z1154,(R (R Z7705 u44 44) u108 108),Z1154,Z1154⟩,(R u45 Z2299 45),Z3087,(R (R (R Z4821 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5419,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1394,(R u113 Z2614 113),Z3684⟩,⟨⟨Z558,Z6795,Z558,Z558⟩,(R u113 (R u65 Z1705 65) 113),Z2817,(R (R Z4015 u8 8) u72 72)⟩,⟨⟨Z997,(R (R Z7342 u64 64) u128 128),Z997,Z997⟩,Z2030,Z2989,Z4620⟩,⟨⟨Z1187,(R (R Z7769 u44 44) u108 108),Z1187,Z1187⟩,(R u109 Z2360 109),(R (R Z3209 u94 94) u125 125),(R (R Z4840 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5512,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u12 Z1421 12),(R Z2679 u84 84),Z3760⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z6847 u64 64) u128 128),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,Z1811,Z2853,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u29 Z1056 29),(R (R Z7511 u64 64) u128 128),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u109 Z2110 109),Z3023,(R (R (R Z4784 u8 8) u72 72) u84 84)⟩,⟨⟨(R u96 Z1236 96),(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u45 (R u15 Z2398 15) 45),Z3333,(R (R Z4869 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4889 u8 8) u72 72) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1333,(R u113 Z2519 113),Z3512⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z5672 u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z2769,Z3868⟩,⟨⟨Z927,(R (R Z7100 u44 44) u108 108),Z927,Z927⟩,(R Z1868 u108 108),(R u49 Z2907 49),Z4364⟩,⟨⟨Z1127,(R (R Z7622 u64 64) u128 128),Z1127,Z1127⟩,(R Z2212 u44 44),Z3049,(R (R (R Z4808 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5325 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1374,(R u49 Z2578 49),Z3591⟩,⟨⟨(R u78 Z502 78),Z5800,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u93 Z1594 93),Z2787,(R (R (R Z3988 u8 8) u72 72) u84 84)⟩,⟨⟨(R Z983 u84 84),(R (R Z7271 u64 64) u128 128),(R Z983 u84 84),(R Z983 u84 84)⟩,Z1972,Z2973,Z4486⟩,⟨⟨Z1167,(R (R (R (R Z7717 u44 44) u64 64) u108 108) u128 128),Z1167,Z1167⟩,(R u109 Z2314 109),(R (R Z3101 u108 108) u128 128),(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,Z5434,Z139,Z139⟩,Z1402,Z2626,Z3708⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z6806,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,Z1735,Z2828,(R (R Z4027 u8 8) u72 72)⟩,⟨⟨Z1001,(R (R Z7381 u44 44) u108 108),Z1001,Z1001⟩,Z2038,Z2993,Z4670⟩,⟨⟨Z1198,(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),Z1198,Z1198⟩,(R u109 (R u78 Z2364 78) 109),(R (R Z3235 u61 61) u64 64),(R (R (R Z4844 u8 8) u72 72) u112 112)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5529,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u12 Z1429 12),(R u113 Z2719 113),Z3764⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z6857,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,Z1821,(R Z2866 u64 64),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u93 Z1082 93),(R (R Z7546 u44 44) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2122 109),Z3030,(R (R (R Z4790 u8 8) u72 72) u84 84)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7842 u64 64) u128 128),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3359,(R (R Z4873 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4893 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1342,(R u49 Z2526 49),Z3540⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5692,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,Z1553,Z2773,Z3876⟩,⟨⟨(R Z931 u84 84),Z7114,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u109 Z1905 109),(R u113 Z2939 113),Z4374⟩,⟨⟨Z1137,(R (R Z7666 u64 64) u128 128),Z1137,Z1137⟩,Z2234,Z3056,(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5355 u84 84) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1383,(R u49 Z2590 49),Z3620⟩,⟨⟨Z512,(R Z5819 u103 103),Z512,Z512⟩,(R (R u96 (R Z1654 u94 94) 96) u128 128),Z2796,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z988,Z7317,Z988,Z988⟩,Z1976,Z2979,Z4510⟩,⟨⟨Z1175,(R (R Z7731 u64 64) u128 128),Z1175,Z1175⟩,(R u109 Z2322 109),(R (R Z3180 u61 61) u64 64),(R (R (R Z4830 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5446 u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1409,Z2659,Z3719⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z6817 u64 64) u128 128),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,Z1762,(R Z2836 u103 103),(R (R (R Z4031 u8 8) u72 72) u112 112)⟩,⟨⟨Z1005,Z7489,Z1005,Z1005⟩,Z2068,Z2997,(R Z4706 u112 112)⟩,⟨⟨Z1202,(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),Z1202,Z1202⟩,(R u45 Z2384 45),(R (R Z3259 u125 125) u128 128),(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u78 Z281 78),Z5550,(R u78 Z281 78),(R u78 Z281 78)⟩,(R u96 Z1446 96),Z2742,Z3794⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1830,Z2872,(R Z4258 u84 84)⟩,⟨⟨Z1096,(R (R Z7565 u64 64) u128 128),Z1096,Z1096⟩,(R Z2162 u44 44),Z3034,(R (R (R (R Z4794 u8 8) u72 72) u84 84) u112 112)⟩,⟨(R u93 Z1287 93),(R u49 Z2505 49),Z3432,(R (R (R Z4877 u8 8) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1315,(R u113 Z2511 113),Z3464⟩,⟨⟨(R u78 Z293 78),Z5570,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u29 Z1473 29),Z2751,Z3854⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6958 u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1854,(R Z2887 u128 128),Z4314⟩,⟨⟨Z1116,Z7582,Z1116,Z1116⟩,(R Z2186 u108 108),Z3042,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4898 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1353,(R u113 Z2553 113),Z3563⟩,⟨⟨Z459,Z5707,Z459,Z459⟩,(R u29 Z1568 29),Z2778,Z3882⟩,⟨⟨Z941,(R (R Z7154 u44 44) u108 108),Z941,Z941⟩,Z1945,Z2957,Z4418⟩,⟨⟨(R Z1146 u94 94),(R (R Z7686 u64 64) u128 128),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R Z2240 u108 108),(R (R Z3078 u44 44) u64 64),(R (R (R Z4818 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5401 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1390,(R u113 Z2605 113),Z3672⟩,⟨⟨(R u12 Z522 12),Z5852,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u113 (R u65 Z1695 65) 113),Z2806,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z994,(R (R Z7331 u64 64) u128 128),Z994,Z994⟩,Z1998,Z2986,Z4584⟩,⟨⟨Z1181,(R (R Z7747 u64 64) u128 128),Z1181,Z1181⟩,(R u45 Z2332 45),(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R Z4835 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z5479,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,Z1415,(R Z2676 u84 84),Z3756⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z6833,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,Z1788,Z2843,(R (R Z4037 u8 8) u72 72)⟩,⟨⟨Z1011,Z7501,Z1011,Z1011⟩,(R u45 Z2084 45),Z3006,Z4726⟩,⟨⟨(R Z1224 u8 8),(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u45 (R u15 Z2395 15) 45),Z3325,(R (R Z4866 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4886 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1329,(R u113 Z2515 113),Z3498⟩,⟨⟨(R u15 Z318 15),Z5621,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u93 Z1489 93),Z2763,Z3861⟩,⟨⟨Z901,Z7057,Z901,Z901⟩,(R Z1865 u108 108),(R Z2892 u128 128),(R Z4350 u112 112)⟩,⟨⟨Z1121,(R (R Z7612 u44 44) u108 108),Z1121,Z1121⟩,Z2203,Z3046,(R (R (R Z4805 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4902 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1358 u94 94),(R u113 Z2557 113),Z3572⟩,⟨⟨(R u78 Z491 78),(R Z5795 u103 103),(R u78 Z491 78),(R u78 Z491 78)⟩,(R u96 (R u93 Z1583 93) 96),Z2784,Z3886⟩,⟨⟨Z979,(R (R Z7214 u64 64) u128 128),Z979,Z979⟩,Z1966,Z2962,Z4462⟩,⟨⟨Z1155,(R (R Z7711 u64 64) u128 128),Z1155,Z1155⟩,(R u45 Z2302 45),Z3093,(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5424,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1395,(R u113 Z2615 113),Z3703⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z6797,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1723,Z2818,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z998,(R (R Z7352 u64 64) u128 128),Z998,Z998⟩,Z2032,Z2990,(R Z4638 u103 103)⟩,⟨⟨Z1195,Z7770,Z1195,Z1195⟩,(R u109 Z2361 109),Z3211,(R (R (R Z4841 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5519,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u12 Z1423 12),(R Z2680 u84 84),Z3761⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z6848,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,(R Z1812 u103 103),(R Z2861 u64 64),(R (R Z4043 u8 8) u72 72)⟩,⟨⟨(R u93 Z1070 93),Z7516,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z2115 109),Z3026,(R (R (R Z4785 u8 8) u72 72) u84 84)⟩,⟨⟨(R u96 Z1242 96),(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u109 Z2420 109),Z3335,(R (R Z4870 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4890 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1335,(R u113 Z2521 113),Z3528⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z5673,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,(R u29 Z1505 29),Z2770,Z3873⟩,⟨⟨Z928,(R (R Z7106 u64 64) u128 128),Z928,Z928⟩,(R Z1869 u108 108),(R u113 Z2921 113),Z4366⟩,⟨⟨Z1128,(R (R Z7636 u44 44) u108 108),Z1128,Z1128⟩,(R Z2214 u44 44),Z3050,(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5326 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1376,(R u49 Z2586 49),Z3595⟩,⟨⟨(R u78 Z503 78),Z5811,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u96 (R u80 Z1638 80) 96),Z2790,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R Z984 u84 84),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R Z984 u84 84),(R Z984 u84 84)⟩,Z1973,Z2975,(R Z4494 u112 112)⟩,⟨⟨Z1169,(R (R Z7722 u64 64) u128 128),Z1169,Z1169⟩,(R u109 Z2315 109),(R (R Z3103 u108 108) u128 128),(R (R Z4826 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5439,Z141,Z141⟩,Z1403,Z2628,Z3710⟩,⟨⟨(R u12 Z567 12),Z6807,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1749,Z2831,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z1002,(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),Z1002,Z1002⟩,Z2041,Z2994,Z4672⟩,⟨⟨Z1199,(R (R Z7786 u64 64) u128 128),Z1199,Z1199⟩,(R u109 (R u78 Z2365 78) 109),(R Z3237 u61 61),(R (R Z4845 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5530,Z247,Z247⟩,(R u12 Z1433 12),(R u113 Z2720 113),Z3771⟩,⟨⟨Z830,Z6858,Z830,Z830⟩,Z1822,Z2867,(R (R Z4047 u8 8) u72 72)⟩,⟨⟨(R u93 Z1083 93),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2136,Z3031,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103)⟩,⟨⟨Z1278,(R (R Z7847 u64 64) u128 128),Z1278,Z1278⟩,(R (R Z2459 u16 16) u64 64),Z3363,(R (R Z4874 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4894 u8 8) u72 72) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1343,(R u49 Z2532 49),Z3542⟩,⟨⟨(R u65 Z434 65),(R Z5693 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1564 29),Z2774,Z3877⟩,⟨⟨(R Z932 u84 84),(R (R Z7117 u64 64) u128 128),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u109 Z1906 109),(R Z2942 u125 125),Z4394⟩,⟨⟨Z1140,(R (R Z7669 u44 44) u108 108),Z1140,Z1140⟩,Z2235,Z3061,(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5356 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1384,(R u49 Z2591 49),Z3633⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z5821 u103 103),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,(R u49 (R u1 Z1669 1) 49),Z2797,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z990,Z7318,Z990,Z990⟩,Z1987,Z2982,Z4556⟩,⟨⟨Z1177,(R (R Z7732 u64 64) u128 128),Z1177,Z1177⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z3181 u61 61) u64 64),(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5447,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,Z1410,Z2660,Z3724⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z6818,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,Z1763,(R Z2837 u103 103),(R (R (R Z4032 u8 8) u72 72) u112 112)⟩,⟨⟨Z1006,Z7490,Z1006,Z1006⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),Z2998,Z4712⟩,⟨⟨Z1205,(R (R Z7807 u64 64) u128 128),Z1205,Z1205⟩,(R u45 Z2385 45),(R (R Z3260 u125 125) u128 128),(R (R Z4859 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u78 Z282 78),Z5556,(R u78 Z282 78),(R u78 Z282 78)⟩,(R u96 Z1452 96),Z2743,Z3800⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6873 u64 64) u128 128),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1831,Z2873,(R Z4280 u84 84)⟩,⟨⟨Z1101,Z7567,Z1101,Z1101⟩,Z2182,Z3035,(R (R (R Z4795 u8 8) u72 72) u84 84)⟩,⟨(R u93 Z1292 93),(R u113 Z2506 113),Z3434,(R (R (R (R Z4878 u8 8) u72 72) u103 103) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17555 ok17555)
