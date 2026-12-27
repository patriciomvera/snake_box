import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s29342 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (node (lf 100067236438150) (lf 94568603549726) (lf 100067236438150) (lf 100067236438150)) (node (lf 117111478853765) (lf 1130534359494672422) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449927751) (lf 9445795912016963928112) (lf 7449927751) (lf 7449927751))) (node (node (lf 900803497552822404) (lf 3482023) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131403384938639) (lf 139651667968076) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 1130534363923857512) (lf 130305886822541) (lf 130305886822541)) (lf 16040911023)) (node (node (lf 99516339658901) (lf 131951999451166) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772698647) (lf 8855355999663247949896) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839052823) (lf 8781713103371979554824) (lf 5839052823) (lf 5839052823)) (lf 1103514964915290292)) (node (node (lf 84122774184073) (lf 123159530176596) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 137998239318030) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 9445561710542689075222) (lf 8523603999) (lf 8523603999)) (lf 141304358904001))) (node (node (node (lf 1409359877) (lf 3473729) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 9371810767442782191646) (lf 59926403964965) (lf 59926403964965)) (node (lf 4899528773) (lf 1153059505128341552) (lf 4899528773) (lf 4899528773)) (node (lf 1621353597059760200) (lf 9445831945212029468728) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95118293049483) (lf 3473789) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369155863667154988) (lf 7822284272944942678060) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 130856783528078) (lf 7674476113383164837896) (lf 130856783528078) (lf 130856783528078)) (lf 62129722499121)) (node (node (lf 47830836387863) (lf 100067101294636) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 792718755695558664) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510256201) (lf 882782497476739084) (lf 6510256201) (lf 6510256201)) (lf 17249001717)) (node (node (lf 85837127663780156267462668) (lf 112160387203096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 1130531059751780372) (lf 12685058221) (lf 12685058221)) (node (lf 8657838161) (lf 7674674287159932289060) (lf 8657838161) (lf 8657838161)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 3490125) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 117659421818926) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416009) (lf 1130517868833275972) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 1044949469739221062) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 100065759117336) (lf 10671480971) (lf 10671480971)) (node (lf 16308953267) (lf 9371900848231422787630) (lf 16308953267) (lf 16308953267)) (node (lf 132506252353741) (lf 9002749773083725561864) (lf 132506252353741) (lf 132506252353741)) (lf 141303419363505)) (node (node (lf 118209782161559) (lf 139649654702126) (lf 118209782161559) (lf 118209782161559)) (node (lf 1405154423445291032) (lf 1130538755527983112) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810587) (lf 1152999578522927118) (lf 1810587) (lf 1810587)) (lf 2089211)) (node (node (lf 8191210140077751713934) (lf 9371810764144247308312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 1130517865746268182) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 9445669804630327558180) (lf 1925351) (lf 1925351)) (lf 3195157))) (node (node (node (lf 10134560903) (lf 3228009) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 109964048269376) (lf 61026184060967) (lf 61026184060967)) (node (lf 1925323) (lf 138004547862598) (lf 1925323) (lf 1925323)) (node (lf 1067481769849749676) (lf 9076861061328427384936) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509587) (lf 112160655638556) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447589) (lf 7379562420672666271798) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 8560172030501967134728) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1990771)) (node (node (lf 31337759301653) (lf 139650191573046) (lf 31337759301653) (lf 31337759301653)) (node (lf 516139) (lf 936833944040112140) (lf 516139) (lf 516139)) (node (lf 761941) (lf 9445795896623801139220) (lf 761941) (lf 761941)) (lf 9445881521099733975230)) (node (node (lf 1315106069726666756) (lf 123155772080156) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 9445602264933595545776) (lf 1130531060825522212) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16443580645) (lf 8707691961886615994416) (lf 16443580645) (lf 16443580645)) (lf 3227941)))) (node (node (node (node (lf 155655) (lf 3359031) (lf 155655) (lf 155655)) (node (lf 1035927981531652230) (lf 131951999451166) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1026937276964864197) (lf 1130504673351368752) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6912794663) (lf 9002893914660080746552) (lf 6912794663) (lf 6912794663))) (node (node (lf 109961364447364) (lf 3342709) (lf 109961364447364) (lf 109961364447364)) (node (lf 8781442908838841073806) (lf 123159664394326) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132620) (lf 1130534364192292972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856946281)) (node (node (lf 117110136316053) (lf 1474612) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633159703) (lf 8855446071655795523656) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254830145746) (lf 9445804897225986129928) (lf 135254830145746) (lf 135254830145746)) (lf 69826975031351)) (node (node (lf 84122707067016) (lf 139653010145376) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575925) (lf 1130485979774369812) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 9445615753738217619478) (lf 15101321375) (lf 15101321375)) (lf 17248821441))) (node (node (node (lf 2483134469) (lf 3195205) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 9372026940224896368670) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 1130517868027969592) (lf 57729796874311) (lf 57729796874311)) (node (lf 132506789404873) (lf 1098986069003124804) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607917) (lf 8855337969871575646252) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 6493920521460625080328) (lf 62128917192781) (lf 62128917192781)) (lf 70926083956785)) (node (node (lf 84023517438318590189256710) (lf 116559775957036) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 1130511267736879112) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054145634376) (lf 1044912086343794700) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 17249001657)) (node (node (lf 990878240020267148) (lf 131951596797976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592311) (lf 1130537656821645332) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095056) (lf 9002893903664964468772) (lf 123709958095056) (lf 123709958095056)) (lf 3211529))) (node (node (node (lf 1105927) (lf 3178841) (lf 1105927) (lf 1105927)) (node (lf 130304812916909) (lf 112162266251316) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 1130533261996294212) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584194605) (lf 1071984262045827142) (lf 7584194605) (lf 7584194605))) (node (node (lf 11745222791) (lf 116558433779736) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 7527136372163099492404) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430150867) (lf 792708305905909768) (lf 14430150867) (lf 14430150867)) (lf 132507057856689)) (node (node (lf 100615985488007) (lf 112162266251316) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 738675560435449868) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 7674638249566820237332) (lf 1826971) (lf 1826971)) (lf 1711438234930479196)) (node (node (lf 4362330137) (lf 7822338305145354944536) (lf 4362330137) (lf 4362330137)) (node (lf 12819226783) (lf 1130538756467507222) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 9002803832771928522790) (lf 1876069) (lf 1876069)) (lf 3277079))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 131954281152576) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 138005219033158) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503521126143666995246) (lf 9445840980998586548332) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46732801187861) (lf 131951865233436) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 7896107283534492270646) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206597) (lf 1044909887320539144) (lf 134705007206597) (lf 134705007206597)) (lf 16443662515)) (node (node (lf 31337759301641) (lf 123158187999296) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 1062934733606715404) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 738672806958759958) (lf 15101305045) (lf 15101305045)) (lf 8658083953)) (node (node (lf 125906229502117) (lf 7527046286976412385308) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620096901296) (lf 1130534359360454692) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906676933) (lf 8560172052492199690288) (lf 15906676933) (lf 15906676933)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 8855211861385427648542) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276964839556) (lf 138000521019440) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16577847527) (lf 1107986671322316856) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 3309943) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 139653010145376) (lf 1450033) (lf 1450033)) (node (lf 14027415695) (lf 1130538762238869612) (lf 14027415695) (lf 14027415695)) (lf 70926084202601)) (node (node (lf 117110136283269) (lf 1671244) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 698134917183275016) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830145686) (lf 8707538819708075819020) (lf 135254830145686) (lf 135254830145686)) (lf 16577880247)) (node (node (lf 237595) (lf 7084252369413516525592) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 792718756500865044) (lf 4094074909) (lf 4094074909)) (node (lf 2089183) (lf 9445669796933746163734) (lf 2089183) (lf 2089183)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 109962706092076) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 1130534360702631992) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145161) (lf 9445669822222513602628) (lf 16175145161) (lf 16175145161))) (node (node (lf 918828891447050372) (lf 3506559) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131954281685166) (lf 9372026947921477763116) (lf 131954281685166) (lf 131954281685166)) (node (lf 1513271053890756680) (lf 8707529810309797806088) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 111225898279994892218925104)) (node (node (lf 87421443301523) (lf 98967723868206) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076626847213796245654) (lf 1130517864806744072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 9076861010750892507148) (lf 761931) (lf 761931)) (lf 16443580601)) (node (node (lf 1302559) (lf 7379508360984463310872) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 738675561106538518) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1098968476817080356) (lf 843877) (lf 843877)) (lf 3326217))) (node (node (node (lf 4764803079) (lf 3342681) (lf 4764803079) (lf 4764803079)) (node (lf 6936768500368374268044) (lf 131953475846196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114362699776136) (lf 1130537660042870852) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507057873101) (lf 1108015258624950342) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 8265042163909842763828) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 9445525674049088651272) (lf 14430134419) (lf 14430134419)) (lf 141303419314385)) (node (node (lf 6715326495144419672198) (lf 139650057355316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 792718755963994124) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 9445561709443177447444) (lf 2056395) (lf 2056395)) (lf 1711431637323710524)) (node (node (lf 6509797401) (lf 9372026936926361485336) (lf 6509797401) (lf 6509797401)) (node (lf 1581121) (lf 1130500274499485732) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 9002893904764476096550) (lf 7047258149) (lf 7047258149)) (lf 3473693))) (node (node (node (lf 9740205143286557491204) (lf 3342701) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221927) (lf 117661166649416) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827885064449117683724) (lf 1130533262801600592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140203907735783)) (node (node (lf 83418980840616371656237060) (lf 95668115193886) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322458773) (lf 8855337980866691924032) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 1107960283043250184) (lf 990909030104334484) (lf 990909030104334484)) (lf 2007157)) (node (node (lf 204821) (lf 116561655005256) (lf 204821) (lf 204821)) (node (lf 1564851) (lf 1098963530625744908) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 9076545764274534137878) (lf 14832803997) (lf 14832803997)) (lf 70927023743041)) (node (node (lf 125356406513796) (lf 8855220867485170778140) (lf 125356406513796) (lf 125356406513796)) (node (lf 11953868503918762827780) (lf 1130500274633703462) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 15369543845) (lf 1044931877553094704) (lf 15369543845) (lf 15369543845)) (lf 3309863)))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 1053937981860438154) (lf 8855220868584682405918) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12027736550504451858438) (lf 1130533260654116912) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1908841) (lf 9003074058645175894072) (lf 1908841) (lf 1908841))) (node (node (lf 42334217674763) (lf 3375485) (lf 42334217674763) (lf 42334217674763)) (node (lf 62126769446957) (lf 7527082324569524437036) (lf 62126769446957) (lf 62126769446957)) (node (lf 122059750981774) (lf 1130538762775740532) (lf 122059750981774) (lf 122059750981774)) (lf 70926084186217)) (node (node (lf 7822230218758660702340) (lf 1966192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091735) (lf 1130485978969063432) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167513) (lf 7231952416195958210572) (lf 5839167513) (lf 5839167513)) (lf 16577781975)) (node (node (lf 1269907) (lf 98966247473176) (lf 1269907) (lf 1269907)) (node (lf 499741) (lf 1130511268542185492) (lf 499741) (lf 499741)) (node (lf 794719) (lf 9076897045045469675542) (lf 794719) (lf 794719)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 3260743) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 131952938975276) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 1153059505665212472) (lf 7047028805) (lf 7047028805)) (node (lf 16040960235) (lf 9445795923012080205892) (lf 16040960235) (lf 16040960235))) (node (node (lf 1215988393071165446) (lf 1245208) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12282405043) (lf 8855301942174068244526) (lf 12282405043) (lf 12282405043)) (node (lf 15101206729) (lf 6789140484234552836104) (lf 15101206729) (lf 15101206729)) (lf 141303419363561)) (node (node (lf 100615985504407) (lf 112161863598126) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 1130533257969762312) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 8707655914397899292686) (lf 1827037) (lf 1827037)) (lf 140753999134904)) (node (node (lf 855771350710796430) (lf 7527136356769936703512) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 1130504671606538262) (lf 8523341855) (lf 8523341855)) (node (lf 1594336947366314084) (lf 8707800041680603316260) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3162383))) (node (node (node (lf 2617434119) (lf 3162467) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 112162400469046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249731208) (lf 138002668585030) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057627309) (lf 1108019656671526982) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 98966515908636) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 8855355988668131672116) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852433477) (lf 9076626821371245559816) (lf 7852433477) (lf 7852433477)) (lf 9445818464107210014896)) (node (node (lf 7896026205551489900678) (lf 116560447045686) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953526425) (lf 882790748511567884) (lf 12953526425) (lf 12953526425)) (node (lf 6510321741) (lf 1098959680724058132) (lf 6510321741) (lf 6510321741)) (lf 14093889002893308837950)) (node (node (lf 1297089473536032792) (lf 105563585773596) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 96718788228421268288241712) (lf 1130511269615927332) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564549) (lf 1098969576328708134) (lf 7852564549) (lf 7852564549)) (lf 3490079))) (node (node (node (lf 1188989885655097348) (lf 3342703) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 131403384971431) (lf 116561923440716) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323589) (lf 1153035864219058256) (lf 130306155323589) (lf 130306155323589)) (lf 16175194287)) (node (node (lf 99516339626131) (lf 109961766567966) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 8265096213702441074752) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 9445669789237164769288) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16443662517)) (node (node (lf 3825410057) (lf 116561923440716) (lf 3825410057) (lf 3825410057)) (node (lf 1466539) (lf 1153059502712422412) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 828744799506333718) (lf 8523620447) (lf 8523620447)) (lf 8657838145)) (node (node (lf 1324114369164140550) (lf 8855355975473992138780) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 117111747322053) (lf 1130517866820010022) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 1153018270220599344) (lf 7986815079) (lf 7986815079)) (lf 3457325))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 90117) (lf 90117)) (node (lf 126456052433063) (lf 95668115193886) (lf 126456052433063) (lf 126456052433063)) (node (lf 125907571875973) (lf 1130537658029604902) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927719) (lf 9445840948013237714992) (lf 7449927719) (lf 7449927719))) (node (node (lf 109960357789828) (lf 3178869) (lf 109960357789828) (lf 109960357789828)) (node (lf 131404458745999) (lf 117661971955796) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132676) (lf 1130537662458789992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114718383)) (node (node (lf 117108525703317) (lf 139648580960286) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424767508519) (lf 9371864833728054919240) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667543) (lf 9003074032256896827400) (lf 7986667543) (lf 7986667543)) (lf 2023543)) (node (node (lf 101715094462613) (lf 131955623329876) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 1130531059349127182) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 882787995034877974) (lf 15101321431) (lf 15101321431)) (lf 141304358772929))) (node (node (node (lf 2483101701) (lf 3522881) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 7822320294045380313118) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 882806692436803640) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551800392) (lf 936856480001867844) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 112710479093899) (lf 3506557) (lf 112710479093899) (lf 112710479093899)) (node (lf 106114751783085) (lf 8855301941074556616748) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 8707493781512778776584) (lf 1712209) (lf 1712209)) (lf 70926084153425)) (node (node (lf 47832447000599) (lf 105564659515436) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 1130500272620437512) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256153) (lf 8560172032700990390284) (lf 6510256153) (lf 6510256153)) (lf 16577896681)) (node (node (lf 103914386137229) (lf 116558433779736) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 1062934734143586324) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490641) (lf 9445561718239270469668) (lf 141302345490641) (lf 141302345490641)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 100067638165556) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 1044942876092203076) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584194667) (lf 1062963868517138502) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745222795) (lf 105563317338136) (lf 11745222795) (lf 11745222795)) (node (lf 1089971177462849682) (lf 9372026949020989390894) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 132506252353737) (lf 9445471630853560107016) (lf 132506252353737) (lf 132506252353737)) (lf 132507191877809)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405158271937331224) (lf 1153059502443986952) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827027) (lf 9076861011850404134926) (lf 1827027) (lf 1827027)) (lf 2056435)) (node (node (lf 2080612377) (lf 7822320290746845429784) (lf 2080612377) (lf 2080612377)) (node (lf 12819292335) (lf 1130531059885998102) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 8707908128071660404772) (lf 1990887) (lf 1990887)) (lf 3277077))) (node (node (node (lf 11208302727) (lf 3260777) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 112163071557696) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663115) (lf 130852286480454) (lf 1663115) (lf 1663115)) (node (lf 1080994217999302828) (lf 9076870070726705397868) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 7527136373262611120182) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319301) (lf 8707745983091911983112) (lf 134704470319301) (lf 134704470319301)) (lf 7986913395)) (node (node (lf 1677910037) (lf 109964048269376) (lf 1677910037) (lf 1677910037)) (node (lf 417835) (lf 1130517865075179532) (lf 417835) (lf 417835)) (node (lf 761933) (lf 9445804903823055896596) (lf 761933) (lf 761933)) (lf 9445881521099197104318)) (node (node (lf 1315106070263537668) (lf 131951865233436) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1153027620231151800) (lf 1062939682415673380) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241477) (lf 9445561724836340236336) (lf 15638241477) (lf 15638241477)) (lf 3260709)))) (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 6420241643651337650206) (lf 1400875) (lf 1400875)) (node (lf 954875284611965060) (lf 882802294390292528) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040927463) (lf 9445615772429915291704) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3162487) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 131955757547606) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 1099008061853302892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 70926084202605)) (node (node (lf 99516339626117) (lf 1490998) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 9372026963314640552008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122060220809366) (lf 9445831918823750402056) (lf 122060220809366) (lf 122060220809366)) (lf 13798732086116386390102)) (node (node (lf 101165338640532) (lf 139654083887216) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575917) (lf 738675560972320788) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 1044917583901933590) (lf 1827031) (lf 1827031)) (lf 141303419248833))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 95669054717996) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453641) (lf 1130531062167699512) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 1107993268392083524) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995961004) (lf 7822338316140471222316) (lf 105564995961004) (lf 105564995961004)) (node (lf 62128917192777) (lf 6789068426640514777096) (lf 62128917192777) (lf 62128917192777)) (lf 111225344864161882050265136)) (node (node (lf 84023517546408279848181778) (lf 123156845821996) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 7010591510958326464662) (lf 85221278531592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549285556453179416) (lf 1098955282677547020) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 16577798329)) (node (node (lf 990895282651873428) (lf 139648178307096) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362592303) (lf 1130538756333289492) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 9445615761434799013924) (lf 140752589668572) (lf 140752589668572)) (lf 3227913))) (node (node (node (lf 1006706695) (lf 3211609) (lf 1006706695) (lf 1006706695)) (node (lf 130304007577741) (lf 116560312827956) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 1071964473856475204) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 1108013059601662022) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745353871) (lf 117657945423896) (lf 11745353871) (lf 11745353871)) (node (lf 29140480991253) (lf 7822284277342989189172) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 8560081958509419560968) (lf 16309199059) (lf 16309199059)) (lf 141303419347153)) (node (node (lf 118208171532423) (lf 116560312827956) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416639157) (lf 1130493675819008012) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 8707655917696434176020) (lf 1728715) (lf 1728715)) (lf 1711438234930479164)) (node (node (lf 6509813785) (lf 8855392002071987912728) (lf 6509813785) (lf 6509813785)) (node (lf 17114325167) (lf 1153059503383511062) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 828753595599355942) (lf 7315726437) (lf 7315726437)) (lf 3326231))) (node (node (node (lf 747680011046158471) (lf 3244397) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 97318524510375) (lf 139650862661696) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 140754333728838) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 9445831974898843418734) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980732527781374738436) (lf 139648446742556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 8855337975369133785142) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510330671253) (lf 1062924286098456584) (lf 121510330671253) (lf 121510330671253)) (lf 16577880243)) (node (node (lf 1677910025) (lf 131954281152576) (lf 1677910025) (lf 1677910025)) (node (lf 1548459) (lf 1130533258238197772) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 7674584207470803320854) (lf 15101305037) (lf 15101305037)) (lf 8658083937)) (node (node (lf 98967590576260) (lf 8855211860285916020764) (lf 98967590576260) (lf 98967590576260)) (node (lf 1613893) (lf 1130537657895387172) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 8707746005082144538672) (lf 15906676901) (lf 15906676901)) (lf 3211559)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 9371720695450234617886) (lf 15772000427) (lf 15772000427)) (node (lf 1468229559387750471) (lf 1130517867491098672) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16040911015) (lf 1153022668267110456) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622125) (lf 139654083887216) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730767) (lf 1108016358136594459) (lf 16040730767) (lf 16040730767)) (lf 62129856913489)) (node (node (lf 6641530511650192507012) (lf 1736788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 1130480481410842632) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 7674584201973245181964) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114783975)) (node (node (lf 253979) (lf 86871619387416) (lf 253979) (lf 253979)) (node (lf 499765) (lf 1130500273425743892) (lf 499765) (lf 499765)) (node (lf 1826975) (lf 9076843001849941131286) (lf 1826975) (lf 1826975)) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 112161729380396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416069) (lf 1130537659237564472) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110461640) (lf 8707908145663846449220) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828892453707914) (lf 3539327) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131954281685164) (lf 7084369475098456277038) (lf 131954281685164) (lf 131954281685164)) (node (lf 14027432137) (lf 9445399573259522048008) (lf 14027432137) (lf 14027432137)) (lf 132507192107241)) (node (node (lf 100615582834835) (lf 100067235512366) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 1044920334828765192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 9445795892225754628108) (lf 761883) (lf 761883)) (lf 17248886969)) (node (node (lf 2080563215) (lf 7822230218754297856024) (lf 2080563215) (lf 2080563215)) (node (lf 8523341879) (lf 1130493676490096662) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 1107975676206039076) (lf 942181) (lf 942181)) (lf 3178765))) (node (node (node (lf 1543626759) (lf 3359067) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476249731208) (lf 1130538759554515012) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057873069) (lf 1153051255569743942) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013707411) (lf 1277980) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 8855337974269622157364) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 7231952413996934955016) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 141303419314353)) (node (node (lf 7895918115861830975622) (lf 105565330604086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 1130500272888872972) (lf 106115288703129) (lf 106115288703129)) (node (lf 1663131) (lf 882786895523250196) (lf 1663131) (lf 1663131)) (lf 2089087)) (node (node (lf 6510092317) (lf 94568469331996) (lf 6510092317) (lf 6510092317)) (node (lf 4362543153) (lf 828752501791981604) (lf 4362543153) (lf 4362543153)) (node (lf 7852630117) (lf 9445615762534310641702) (lf 7852630117) (lf 7852630117)) (lf 3490077))) (node (node (node (lf 1188989884648439812) (lf 3244399) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 105015240155279) (lf 123158724870216) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114897932) (lf 1130534362313244752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16175194343)) (node (node (lf 86321931657363) (lf 98966650126366) (lf 86321931657363) (lf 86321931657363)) (node (lf 6936804533563976614036) (lf 9371846814931498893376) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653364884) (lf 1152996279988043784) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7852433461)) (node (node (lf 31337759285257) (lf 117661166649416) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564843) (lf 1130537656284774412) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 792716002487304214) (lf 14832738461) (lf 14832738461)) (lf 70927023611969)) (node (node (lf 1026919682631049348) (lf 9371729701549977747484) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940561512800755716) (lf 1130504672680280102) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9003074085041038983332) (lf 1062946276331012144) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326247)))) (node (node (node (node (lf 80273610948740) (lf 3350935) (lf 80273610948740) (lf 80273610948740)) (node (lf 1417261) (lf 9371729702649489375262) (lf 1417261) (lf 1417261)) (node (lf 1468229559387742214) (lf 1130534360165761072) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 13282160193960349040712) (lf 9076861034940148318264) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 1369129474381430828) (lf 7822230229749414133804) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 130855844003982) (lf 1153059509691744372) (lf 130855844003982) (lf 130855844003982)) (lf 62129722695761)) (node (node (lf 7822230220957683957892) (lf 2080894) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505339063) (lf 738675560167014408) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510272585) (lf 7674674273965792755724) (lf 6510272585) (lf 6510272585)) (lf 16577781943)) (node (node (lf 1269899) (lf 100065759117336) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 85222083837972) (lf 12953559221) (lf 12953559221)) (node (lf 8657838161) (lf 7674593222366639472676) (lf 8657838161) (lf 8657838161)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577771) (lf 139649520484396) (lf 130304007577771) (lf 130304007577771)) (node (lf 4899512329) (lf 107762541969476) (lf 4899512329) (lf 4899512329)) (node (lf 15906726091) (lf 9003083072441500418116) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215997189164187654) (lf 94568200896536) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12148170899) (lf 9371810776238875213870) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 738665110377365512) (lf 16174948553) (lf 16174948553)) (lf 132507192074449)) (node (node (lf 118208171548823) (lf 116559910174766) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813337) (lf 1071941932593037320) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 9445561706144642564110) (lf 1810643) (lf 1810643)) (lf 135256306679992)) (node (node (lf 999886538786652302) (lf 7822284261949826400280) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575607) (lf 882790749182656534) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 8781587017975575740452) (lf 1892581) (lf 1892581)) (lf 3244303))) (node (node (node (lf 4764917767) (lf 3195235) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488437388) (lf 117659958689846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679563) (lf 127553751547974) (lf 1679563) (lf 1679563)) (node (lf 1080994218402152652) (lf 1153055653616320582) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 7896161325630509187124) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704818709) (lf 9445561702846107680776) (lf 5704818709) (lf 5704818709)) (lf 8892402629997261095088)) (node (node (lf 7896026205551422750854) (lf 117659958689846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 1130511268005314572) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 794717) (lf 1153002877057810452) (lf 794717) (lf 794717)) (lf 14093889002892771967038)) (node (node (lf 1351717) (lf 112160655638556) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 90170355925028) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564517) (lf 1153012772662460454) (lf 7852564517) (lf 7852564517)) (lf 3244321))) (node (node (node (lf 110511187370119) (lf 3375473) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384971407) (lf 117661435084876) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724033677) (lf 1153059507275825232) (lf 114912724033677) (lf 114912724033677)) (lf 17114718443)) (node (node (lf 117108525670547) (lf 112160789856286) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 8855392024062220468288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 8707908112678497615880) (lf 1761367) (lf 1761367)) (lf 16443547861)) (node (node (lf 204809) (lf 123158993305676) (lf 204809) (lf 204809)) (node (lf 1466523) (lf 1130484879860072462) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 7674674279463350894614) (lf 6510338079) (lf 6510338079)) (lf 17249067249)) (node (node (lf 10847144912193109417990) (lf 7896161312436369653788) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840344261) (lf 1130531060959739942) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 8707800048277673082928) (lf 7047274567) (lf 7047274567)) (lf 3457327))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 126455515504774) (lf 112160789856286) (lf 126455515504774) (lf 126455515504774)) (node (lf 125908377247941) (lf 1130538757541249062) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 7674728341350577111096) (lf 7986798663) (lf 7986798663))) (node (node (lf 900803497552822404) (lf 3195253) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7010555477762724118670) (lf 131955623329876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8117504253868195217548) (lf 1130538761970434152) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9372026984762366017710)) (node (node (lf 99516071190661) (lf 1409068) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508503) (lf 8855392028460266979400) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 9076861008551869251592) (lf 65426780905495) (lf 65426780905495)) (lf 69826975260727)) (node (node (lf 101715094462601) (lf 139652204838996) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 1062934733740933134) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843423) (lf 9002893895968383074326) (lf 1843423) (lf 1843423)) (lf 17248952545))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416805) (lf 7822338308443889827870) (lf 59926672416805) (lf 59926672416805)) (node (lf 40136939708425) (lf 1130511270958104632) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551784008) (lf 1044942872669372484) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030849709) (lf 7527172396562072010796) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 9445363544462503018504) (lf 53331750395977) (lf 53331750395977)) (lf 70926084153393)) (node (node (lf 47832447049751) (lf 109962706092076) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 1130504670667014152) (lf 135801968418967) (lf 135801968418967)) (node (lf 5704851481) (lf 8707745985290935238668) (lf 5704851481) (lf 5704851481)) (lf 16577896633)) (node (node (lf 121506572181645) (lf 117657945423896) (lf 121506572181645) (lf 121506572181645)) (node (lf 12684992669) (lf 1130533258775068692) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 7674728330355460833316) (lf 141302345474257) (lf 141302345474257)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 105565196386356) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028745) (lf 1130531062973005892) (lf 7047028745) (lf 7047028745)) (node (lf 7315742797) (lf 1153035862406725702) (lf 7315742797) (lf 7315742797))) (node (node (lf 96217938911367) (lf 109961363914776) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 7896026217641687826484) (lf 1482805) (lf 1482805)) (node (lf 1080987069898653896) (lf 6789149491433807593480) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 141303419347177)) (node (node (lf 118208171532435) (lf 105565196386356) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405158271937314840) (lf 698139315498287116) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827019) (lf 7231799298206673846292) (lf 1827019) (lf 1827019)) (lf 2056427)) (node (node (lf 4362330141) (lf 7896107267041817853976) (lf 4362330141) (lf 4362330141)) (node (lf 12819292319) (lf 1062934734277804054) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 9076861023945032040484) (lf 1990891) (lf 1990891)) (lf 3293461))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810471) (lf 117660629778496) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 138004682096710) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 9076897092324469669996) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859493557) (lf 7822284278442500816950) (lf 134702859493557) (lf 134702859493557)) (node (lf 117112149942421) (lf 9445615746041636225032) (lf 117112149942421) (lf 117112149942421)) (lf 16577896691)) (node (node (lf 1677910025) (lf 112163071557696) (lf 1677910025) (lf 1677910025)) (node (lf 11584834534455200006170) (lf 1044920335097200652) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241755165) (lf 9445831925420820168724) (lf 6241755165) (lf 6241755165)) (lf 9408965512754617893054)) (node (node (lf 10773348927599370608644) (lf 139648446742556) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1153027620231151792) (lf 1130533259848810532) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638241445) (lf 882802288686039088) (lf 15638241445) (lf 15638241445)) (lf 3309861)))) (node (node (node (node (lf 1161938600137375748) (lf 3178809) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3154485291) (lf 6715389548831227346974) (lf 3154485291) (lf 3154485291)) (node (lf 1026932878649892996) (lf 1130511270421233712) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16577798375) (lf 1062950674377523256) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 139652339056726) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898083468) (lf 1130537662727225452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856946257)) (node (node (lf 117108525670533) (lf 1572928) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 8855392030659290234956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 8707529812508821061644) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 13798700558169410289718)) (node (node (lf 101165338640520) (lf 85772107743256) (lf 101165338640520) (lf 101165338640520)) (node (lf 532541) (lf 1130493676355878932) (lf 532541) (lf 532541)) (node (lf 17114587351) (lf 1098960780235685910) (lf 17114587351) (lf 17114587351)) (lf 1157564758318907584))) (node (node (node (lf 2483200005) (lf 3260741) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307651620) (lf 98967589650476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 1062950677531951160) (lf 7047028807) (lf 7047028807)) (node (lf 16175145189) (lf 1153029265336877124) (lf 16175145189) (lf 16175145189))) (node (node (lf 774704907278172292) (lf 3441023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131953275027628) (lf 9371864818334892130348) (lf 131953275027628) (lf 131953275027628)) (node (lf 1513262256791060552) (lf 666607516339306504) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 111225898279995991998988336)) (node (node (lf 84023517546404981246148614) (lf 131952938975276) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 137997836664840) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054145536024) (lf 1152998479011299340) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 17248985321)) (node (node (lf 990895282651873420) (lf 7084333434206809341976) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592287) (lf 1153006726691160084) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668560) (lf 936838887815823396) (lf 140752589668560) (lf 140752589668560)) (lf 3260681))) (node (node (node (lf 1543577607) (lf 3277145) (lf 1543577607) (lf 1543577607)) (node (lf 103915460010125) (lf 117659824472116) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 1130534361507938372) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315497005) (lf 1153049056546455622) (lf 7315497005) (lf 7315497005))) (node (node (lf 783713206178758790) (lf 131951596797976) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 7896071253637961613364) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 8707655911099364409352) (lf 14295916691) (lf 14295916691)) (lf 141303419347121)) (node (node (lf 118209782210711) (lf 123157382692916) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719513) (lf 747682759690207244) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056403) (lf 828743699994705940) (lf 2056403) (lf 2056403)) (lf 1711438234930348092)) (node (node (lf 6510092319) (lf 9371900836136794882072) (lf 6510092319) (lf 6510092319)) (node (lf 17114325151) (lf 1130494776941264932) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 9445561719338782097446) (lf 7852597349) (lf 7852597349)) (lf 3375389))) (node (node (node (lf 1122313) (lf 3260781) (lf 1122313) (lf 1122313)) (node (lf 105015240155303) (lf 112163608428616) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928820162573) (lf 1130531063778312272) (lf 59928820162573) (lf 59928820162573)) (lf 16175194347)) (node (node (lf 83418980840616371656237074) (lf 1294366) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103915996881045) (lf 9371846809433940754486) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 1071931485487415304) (lf 134704470204565) (lf 134704470204565)) (lf 16309182643)) (node (node (lf 3825410071) (lf 139650862661696) (lf 3825410071) (lf 3825410071)) (node (lf 1548443) (lf 1071941932861472780) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 9076536757075279380502) (lf 15101304989) (lf 15101304989)) (lf 8658083905)) (node (node (lf 125356406571173) (lf 6715398554930970476572) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412161093) (lf 1130538757407031332) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 9002893910262034235440) (lf 16443547845) (lf 16443547845)) (lf 3227943)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 11745452171) (lf 6715398556030482104350) (lf 11745452171) (lf 11745452171)) (node (lf 1468220762355195910) (lf 1130531061630828592) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577781927) (lf 8707800052675719594040) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 7084360466799689891884) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040681615) (lf 1130538762373087342) (lf 16040681615) (lf 16040681615)) (lf 62129856913457)) (node (node (lf 7822122132367603810436) (lf 1753174) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669491) (lf 698136016694919176) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510272597) (lf 792710504929165324) (lf 6510272597) (lf 6510272597)) (lf 17114783959)) (node (node (lf 1286299) (lf 7379409281792660979736) (lf 1286299) (lf 1286299)) (node (lf 4094009373) (lf 1130504671472320532) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 9445777883324803252246) (lf 17114587295) (lf 17114587295)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 116559775957036) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 1130538758749208632) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 9003074065242245660740) (lf 1925227) (lf 1925227))) (node (node (lf 918828892453707908) (lf 85772107743256) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 7822239238048180518958) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 6789077433839769534472) (lf 15101206733) (lf 15101206733)) (lf 141303419363565)) (node (node (lf 118207768879251) (lf 105564793733166) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653868811560468630) (lf 1130531058946473992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778267) (lf 6789077437138304417806) (lf 778267) (lf 778267)) (lf 140753999134952)) (node (node (lf 86441664369572064459407374) (lf 7896026202248525037592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 1130494776001740822) (lf 4228243487) (lf 4228243487)) (node (lf 942183) (lf 1153011673150832676) (lf 942183) (lf 942183)) (lf 3195149))) (node (node (node (lf 2617368583) (lf 3318163) (lf 2617368583) (lf 2617368583)) (node (lf 8707655931444491223180) (lf 105565330604086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 127556839309448) (lf 1153029267149291588) (lf 127556839309448) (lf 127556839309448)) (node (lf 132507057823949) (lf 1099009158747635782) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 9371846808334429126708) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 828737102924939272) (lf 1744981) (lf 1744981)) (lf 132506789224625)) (node (node (lf 7896026205551489900690) (lf 109963377180726) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526453) (lf 828747552983023628) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956932425629850) (lf 9002893894868871446548) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 70927023792239)) (node (node (lf 6510092313) (lf 95667980976156) (lf 6510092313) (lf 6510092313)) (node (lf 70922862534705) (lf 1130504672546062372) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315693637) (lf 1044926379994955814) (lf 7315693637) (lf 7315693637)) (lf 3522845))) (node (node (node (lf 9740205143286557491204) (lf 3285391) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131404458762415) (lf 131954818023496) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082885) (lf 1130537660848177232) (lf 114912724082885) (lf 114912724082885)) (lf 132507192058031)) (node (node (lf 99516071190675) (lf 100066161770526) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424759972) (lf 7822338327135587500096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 8560226073697495678984) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 13724904574675183108148)) (node (node (lf 1677893641) (lf 131954818023496) (lf 1677893641) (lf 1677893641)) (node (lf 1564827) (lf 1130538755796418572) (lf 1564827) (lf 1564827)) (node (lf 1008927826794610844) (lf 8707655918795945803798) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 8657969249)) (node (node (lf 1324087980348203014) (lf 7822230220953321111580) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 11953940565910847266820) (lf 1130511269750145062) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892455) (lf 1098975073886847024) (lf 1892455) (lf 1892455)) (lf 3375405)))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 7896026205547059920926) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 1130537658700693552) (lf 1646665) (lf 1646665)) (node (lf 1621357445551800420) (lf 9445795916415010439224) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369155862660497452) (lf 7896017206044386557996) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1071978771065159822) (lf 1153059509825962102) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 62129722695729)) (node (node (lf 7822230220957885309060) (lf 95669054717996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 1130493675550572552) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510272537) (lf 8707691942095406694412) (lf 6510272537) (lf 6510272537)) (lf 16577650871)) (node (node (lf 1286173) (lf 105563317338136) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 137998641971220) (lf 12953559213) (lf 12953559213)) (node (lf 794705) (lf 7674638258362913259556) (lf 794705) (lf 794705)) (lf 3326211))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 109962840309806) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 138001863196740) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 9445804930211334963268) (lf 16040943787) (lf 16040943787))) (node (node (lf 1215997190170861574) (lf 95667712540696) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16308936883) (lf 7822320302841473335342) (lf 16308936883) (lf 16308936883)) (node (lf 16175079633) (lf 7674584199774221926408) (lf 16175079633) (lf 16175079633)) (lf 132507192074417)) (node (node (lf 100615582834823) (lf 123156980039726) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558553) (lf 1130534357481406472) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 9002893891570336563214) (lf 1810635) (lf 1810635)) (lf 140753999036600)) (node (node (lf 999903581552459926) (lf 7896071238244798824472) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 1130511268676403222) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 9002947946860493013028) (lf 1925349) (lf 1925349)) (lf 3326223))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 138004279394374) (lf 15772262603) (lf 15772262603)) (node (lf 1080994218402152620) (lf 9076861048134287851600) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 8855392017465150701620) (lf 134702591025331) (lf 134702591025331)) (node (lf 7852433429) (lf 882780298453483528) (lf 7852433429) (lf 7852433429)) (lf 9445818464107209818288)) (node (node (lf 1253401) (lf 123157516910646) (lf 1253401) (lf 1253401)) (node (lf 499763) (lf 85221546967052) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 9445669795834234535956) (lf 6510321693) (lf 6510321693)) (lf 14093884494345342271550)) (node (node (lf 1315079681447600132) (lf 116558702215196) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 141300197695665) (lf 137999715713060) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 9445669805729839185958) (lf 6778560549) (lf 6778560549)) (lf 3178789))) (node (node (node (lf 110511187370117) (lf 3408241) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015105872015) (lf 123158993305676) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 1062977065811017832) (lf 130306155323533) (lf 130306155323533)) (lf 16040943791)) (node (node (lf 117110136283283) (lf 116558836432926) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 8855401031261475225664) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376054807) (lf 8781695088973470040072) (lf 6376054807) (lf 6376054807)) (lf 16443547829)) (node (node (lf 466969) (lf 131955086458956) (lf 466969) (lf 466969)) (node (lf 2056371) (lf 882790748645785614) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 8560117995003019984918) (lf 8523604055) (lf 8523604055)) (lf 17249067233)) (node (node (lf 100617059360903) (lf 9371900838335818137628) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 1062940781927301158) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274535) (lf 9003074054247129382960) (lf 7047274535) (lf 7047274535)) (lf 3178801))))) (node (node (node (node (node (lf 90119) (lf 3424565) (lf 90119) (lf 90119)) (node (lf 126456052375686) (lf 123155906297886) (lf 126456052375686) (lf 126456052375686)) (node (lf 117111747289221) (lf 1153059504457252902) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 8707746009480191049784) (lf 7986798631) (lf 7986798631))) (node (node (lf 109961364447366) (lf 3277173) (lf 109961364447366) (lf 109961364447366)) (node (lf 8781505959783715651750) (lf 139652204838996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707800064226900869260) (lf 1153059508886437992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1974385)) (node (node (lf 117108257235077) (lf 1425454) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424633258023) (lf 8855401035659521736776) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164759) (lf 9445795890026731372552) (lf 135804116164759) (lf 135804116164759)) (lf 65428660084791)) (node (node (lf 101715094446217) (lf 131956428636256) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548349) (lf 1153059502846640142) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 9076680872263355498518) (lf 17114603743) (lf 17114603743)) (lf 17248952513))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416781) (lf 8855355976573503766558) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436416071) (lf 138001057890360) (lf 5436416071) (lf 5436416071)) (node (lf 16175145191) (lf 1062957271447289924) (lf 16175145191) (lf 16175145191))) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607919) (lf 7896107278036934131756) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418185) (lf 5534689829625983565832) (lf 62127843418185) (lf 62127843418185)) (lf 62129454063665)) (node (node (lf 84022336846697872777953286) (lf 112161729380396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 882790748243132424) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510157849) (lf 9002893890470824935436) (lf 6510157849) (lf 6510157849)) (lf 17249001705)) (node (node (lf 846763051944411276) (lf 123155503644696) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564735) (lf 1071941933398343700) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 8707745998485074772004) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915728511117) (lf 109963242962996) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035269) (lf 1062957274601717828) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584194637) (lf 1062977062656868422) (lf 7584194637) (lf 7584194637))) (node (node (lf 10671480967) (lf 112160387203096) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579237) (lf 7379562419573154644020) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 7231916385199915925512) (lf 5839167571) (lf 5839167571)) (lf 132507057856721)) (node (node (lf 118209782145171) (lf 109963242962996) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 1130484879725854732) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 7674584206371291693076) (lf 2056415) (lf 2056415)) (lf 8658002029)) (node (node (lf 6509813789) (lf 8855337958876459368472) (lf 6509813789) (lf 6509813789)) (node (lf 17114325175) (lf 1130537656955863062) (lf 17114325175) (lf 17114325175)) (node (lf 133056612319460) (lf 9445795905419894161444) (lf 133056612319460) (lf 133056612319460)) (lf 3162391))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 123158187999296) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 138005084799046) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574767) (lf 9445831973799331790956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801155093) (lf 123155772080156) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 7896071254737473241142) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470319253) (lf 936823494653034504) (lf 134704470319253) (lf 134704470319253)) (lf 16443662547)) (node (node (lf 204823) (lf 116561118134336) (lf 204823) (lf 204823)) (node (lf 1564861) (lf 1130531059214909452) (lf 1564861) (lf 1564861)) (node (lf 761885) (lf 6789140491931134230550) (lf 761885) (lf 761885)) (lf 2105473)) (node (node (lf 99517413499013) (lf 6641602571436743295004) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231119024) (lf 1071946881670430756) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443613413) (lf 7674728336952530599984) (lf 16443613413) (lf 16443613413)) (lf 3326245)))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 7527046288075924013086) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276696404100) (lf 96767425691696) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638257831) (lf 1098979471933358136) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3277175) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 131956428636256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730827) (lf 1108015261108060268) (lf 16040730827) (lf 16040730827)) (lf 62129856946225)) (node (node (lf 117110136348821) (lf 1638472) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730988573316399126) (lf 9372026965513663807564) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135254360342678) (lf 6493929530858903093260) (lf 135254360342678) (lf 135254360342678)) (lf 16577880279)) (node (node (lf 101165338624136) (lf 6641530511643681980440) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074925) (lf 1130494775867523092) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 1153003976569438230) (lf 14967038111) (lf 14967038111)) (lf 3162371))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 90673421184014633310388236) (lf 105564659515436) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4899528713) (lf 1130533261190987832) (lf 4899528713) (lf 4899528713)) (node (lf 15638241481) (lf 8560226106682844512324) (lf 15638241481) (lf 15638241481))) (node (node (lf 918820095354028164) (lf 3473791) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1080969475564880044) (lf 8855392013067104190508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1513271052884082760) (lf 8559955857719852957704) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 111225898279995991730552880)) (node (node (lf 84023517546408279848181766) (lf 139649520484396) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925142) (lf 936833943771676680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054011318296) (lf 9445669791436188024844) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 17248985273)) (node (node (lf 8117414155484147122316) (lf 7822203197156533583896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 1153059503249293332) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652176) (lf 1062939679261245476) (lf 140752589652176) (lf 140752589652176)) (lf 3293449))) (node (node (node (lf 2617319431) (lf 3293529) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 123157382692916) (lf 130303739076749) (lf 130303739076749)) (node (lf 127557309112516) (lf 1098986071620747332) (lf 127557309112516) (lf 127557309112516)) (node (lf 110016382146554406048989228) (lf 1099008059235991622) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1543675923) (lf 139648178307096) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 7822320306140008218676) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 9002803816279254106120) (lf 16309215443) (lf 16309215443)) (lf 132507057660081)) (node (node (lf 118209782145159) (lf 131953475846196) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526455) (lf 1130494775330652172) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 8560117993903508357140) (lf 1728667) (lf 1728667)) (lf 1711438234393477180)) (node (node (lf 4362313753) (lf 9371909843336049639448) (lf 4362313753) (lf 4362313753)) (node (lf 9371810785588483047582) (lf 792723704772952100) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 8707745999584586399782) (lf 7047258181) (lf 7047258181)) (lf 3391773))) (node (node (node (lf 1188963496369373188) (lf 3309933) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318524477583) (lf 116561655005256) (lf 97318524477583) (lf 97318524477583)) (node (lf 59928551661581) (lf 1062963871671484496) (lf 59928551661581) (lf 59928551661581)) (lf 132507192090799)) (node (node (lf 83418980840614172431630340) (lf 94568603549726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 7822320312737077985344) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098999269653364932) (lf 1098953083654291464) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9224480056519836713138)) (node (node (lf 1677893641) (lf 112163608428616) (lf 1677893641) (lf 1677893641)) (node (lf 2056381) (lf 1130534357749841932) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 6789149499130388987926) (lf 14832804045) (lf 14832804045)) (lf 70927023743073)) (node (node (lf 125355869642884) (lf 7527055294175667142684) (lf 125355869642884) (lf 125355869642884)) (node (lf 11953940565911115726917) (lf 1153059504323035172) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16443547813) (lf 9445615768031868780592) (lf 16443547813) (lf 16443547813)) (lf 3260711)))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 7527055295275178770462) (lf 15772016811) (lf 15772016811)) (node (lf 1468229558448218118) (lf 1062946279485440048) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1108016365787996326) (lf 9445669815625443835960) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 7379508371979579588652) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783577290) (lf 1153059509289091182) (lf 130856783577290) (lf 130856783577290)) (lf 62129856716849)) (node (node (lf 7822230220957885309074) (lf 1835104) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015777091751) (lf 1130481580922486792) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167561) (lf 8707655913298387664908) (lf 5839167561) (lf 5839167561)) (lf 17114783927)) (node (node (lf 1302683) (lf 7822131139562495524888) (lf 1302683) (lf 1302683)) (node (lf 499757) (lf 882790749048438804) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 9076861016248450646038) (lf 1843297) (lf 1843297)) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 117659287601196) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 1153022670079524920) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 9076861041537218084932) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 86871619387416) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 7527136368864564609070) (lf 3691421747) (lf 3691421747)) (node (lf 16174948557) (lf 9445408580458776805384) (lf 16174948557) (lf 16174948557)) (lf 132507192107217)) (node (node (lf 87421443301511) (lf 109962840309806) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 1062934733338279944) (lf 1515577) (lf 1515577)) (node (lf 12765570287955020955674) (lf 7674584203072756809742) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 1153056760913526968)) (node (node (lf 105014031999119) (lf 7379562404179991855128) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341871) (lf 1130500273559961622) (lf 8523341871) (lf 8523341871)) (node (lf 942187) (lf 8560226089090658467876) (lf 942187) (lf 942187)) (lf 3244301))) (node (node (node (lf 4764852231) (lf 3514795) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488486540) (lf 109963377180726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127557309112456) (lf 1153059506470518852) (lf 127557309112456) (lf 127557309112456)) (node (lf 132507057823917) (lf 1153052355081388102) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 95667980976156) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 7822338320538517733428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820693) (lf 8560117987306438590472) (lf 6241820693) (lf 6241820693)) (lf 141303419117745)) (node (node (lf 7896026202252887867526) (lf 112162400469046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 1130504670935449612) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 1062930883168223252) (lf 6510321749) (lf 6510321749)) (lf 14093889002893308969022)) (node (node (lf 1297071879068287000) (lf 98966515908636) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8657575993) (lf 882795697320525860) (lf 8657575993) (lf 8657575993)) (node (lf 7315693605) (lf 1062940778772873254) (lf 7315693605) (lf 7315693605)) (lf 3359007))) (node (node (node (lf 1188989885655097350) (lf 3309935) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 131403519221903) (lf 139651399532616) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 1130538760359821392) (lf 114912724082829) (lf 114912724082829)) (lf 17114734831)) (node (node (lf 117108257235091) (lf 105563719991326) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759956) (lf 7896161332227578953792) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 8707800026287440527368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16443662549)) (node (node (lf 3825410069) (lf 139651399532616) (lf 3825410069) (lf 3825410069)) (node (lf 2056383) (lf 1153006726154289164) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 9076590800270807924758) (lf 6510338135) (lf 6510338135)) (lf 8657969217)) (node (node (lf 1324114368627269638) (lf 8855337961075482624028) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 11953940565911115702276) (lf 137999849930790) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7449944167) (lf 1107982273275805744) (lf 7449944167) (lf 7449944167)) (lf 3391789)))) (node (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 9371765731446508404766) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 1130538758212337712) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282160193960349040712) (lf 9445804923614265196600) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9887797121270128132100) (lf 3441021) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369155863667154990) (lf 8855247897879028072492) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 130856783577230) (lf 7231754255613330292744) (lf 130856783577230) (lf 130856783577230)) (lf 70926084186161)) (node (node (lf 1237015) (lf 98967589650476) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 1130494775062216712) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839069209) (lf 9445561705045130936332) (lf 5839069209) (lf 5839069209)) (lf 9372058511608756486326)) (node (node (lf 1946329101) (lf 109961363914776) (lf 1946329101) (lf 1946329101)) (node (lf 12953559197) (lf 1130517865612050452) (lf 12953559197) (lf 12953559197)) (node (lf 1056865) (lf 8707655926492527198244) (lf 1056865) (lf 1056865)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 112161863598126) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047094345) (lf 936856485035114564) (lf 7047094345) (lf 7047094345)) (node (lf 9224444023324234301610) (lf 9445831951809099235396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 98966247473176) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282388627) (lf 8855392014166615818286) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 8707601867903835865096) (lf 132505178579145) (lf 132505178579145)) (lf 141303419363537)) (node (node (lf 118207768879239) (lf 131953073193006) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953542169) (lf 1130537656016338952) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 1098956382189174798) (lf 2056413) (lf 2056413)) (lf 140753864818872)) (node (node (lf 999903581552459918) (lf 8855301930079440338968) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 137998776188950) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 9076734923155465437220) (lf 1990885) (lf 1990885)) (lf 3178773))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 131953610063926) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 129752774836294) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218401956012) (lf 9445831958406169002064) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 29139004465171) (lf 109961632350236) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573461) (lf 8855401024664405458996) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 7674728314962298044424) (lf 64327135043605) (lf 64327135043605)) (lf 9445818463007429755056)) (node (node (lf 13745439023113) (lf 131953610063926) (lf 13745439023113) (lf 13745439023113)) (node (lf 499755) (lf 137998105100300) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 9076861015148939018260) (lf 6241820749) (lf 6241820749)) (lf 9445881521099734106334)) (node (node (lf 1315106070263595045) (lf 117658213859356) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 869299194305118384) (lf 936838892849070116) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906709733) (lf 9076861025044543668262) (lf 15906709733) (lf 15906709733)) (lf 3195173))) (node (node (node (lf 83572078723204) (lf 3457393) (lf 83572078723204) (lf 83572078723204)) (node (lf 131404458746023) (lf 131955086458956) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 1130533264412213352) (lf 130306960629957) (lf 130306960629957)) (lf 17114718439)) (node (node (lf 86321931657349) (lf 123155906297886) (lf 86321931657349) (lf 86321931657349)) (node (lf 1499191) (lf 9372026958916594040896) (lf 1499191) (lf 1499191)) (node (lf 7986667591) (lf 9076842994153359736840) (lf 7986667591) (lf 7986667591)) (lf 16443416757)) (node (node (lf 3825410057) (lf 139651667968076) (lf 3825410057) (lf 3825410057)) (node (lf 1400987) (lf 1130511268139532302) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 9076626829067826954262) (lf 6376054815) (lf 6376054815)) (lf 17249067201)) (node (node (lf 127005875364007) (lf 8855401011470265925660) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 1130533259983028262) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986864231) (lf 9076861030542101807152) (lf 7986864231) (lf 7986864231)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p29342 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dc27f6c6211fd73cc442e4fe984c207da288c5d909b20fd2287c50f0a8614427f3c4c90a193f9601c80829fc71b942f685c69fc3136c1fa4fdb9fae3f6c0964fdf825a001403a4fdd86123f1a094c41902523f6e17e88389fb305ac28089c49faf181428284188f5f3ea4028886500ea0cce42a87ae86630cc41b883329fab00cc7c24fd380a606cc0944fd1860607e47a686229f9f22343dd4fcd8026003c0a84fcb801e054a7e4c1f71eba01d27e3c5fd00b207e27e2c0cf02c20c040fc812d1f871fbc17ec8750f910be617e836905f13f062c585089f7f15a47dec5830b513eee081857109e53ee62c886770ebd3afe1e58ebe952b0e341cb8a949f6f1de43b68a909f6b00cc03f8159802a02c20aac159002e05527d9c03d03d53ec622d84989f5f03440894fad89861e142d646638032028c747465f8cc616f432f4fab91421fe644087f89f5317ec3104fa78e4237027d2c22915353e8e27285549f4318e43424f9f811a02b20dfc36d06ce16240df431b8182006a18ac31b062a0e127cec3c5079208227cdc6491cf13e661e1832a9f2f03440a94f958b7616f43424f938f1216b27c8c5e90902198a7bfc54709313a06740826890cf206c43347f79efe1fda3c8c79110b93e3e014822903c13e3606881189f17043c17b4f89811a03327c3c58b0aa93e1604680b09e6f0adc1b28f3711313dfe44e88aa9d3b065c74e855481f703ec7bf45af8a7216ba459c5850b5216be29e8496837b164c0de45ad8b5e14e42d6481991660d9441288189f070c347c0c8ad1017224c4054f7f8ae239ba761c3c91d853df627f85f90c42217444a8833083506b60ca81ac9ef716242d44f79811a02ba7bbc19b032a02ba7bac835110b225c4424f738422006a7b8c4171e8e01da7a5c0511e953dbe18181f89edb0ef41ef4f6b80a2008c7a54f698f4e1e463c88833082d3d9e30484169ecb09dc1584f6380ba10627b0c7e3110f21d44434f5f8c26171a3cdc7f10f3620ec20d4f5d9d061e9a7adc61300c608127acc05f1e253d5e03987df8fbe3d5644b87a89ea72184400c88d10013d4630f8f4f83ee3d36741885c8ffb22543fe48439e62210a7a5c4171e9301cc7a3c833112a1e9a7a2c8d31e87071c4764f41888610a45964f3f98660b345d448479126211a79ec1c512013cee4698f39921a07144764f379152204a79ac3ab07b13cce2ad87489e6322544194f2f8606295a796c06101013cae0cf88d29e53017c24c4f27836623b2792c06709313c8e1c9874a8dcf1d0c3734f218b9e10d41f94f1f88b6121211dc23b07093c762c285a88dcf1b9c2aa4f1b859a174401681e29e33173c21c86209e2f0d0478ac7e9112a2032789c20f01220332788c0d1022902d62ca83cd0ec502ce059801101693a1e1e28e869e1f15bc1fc84849e170e5c326874e8a63065c0de44738b0e3c2a238c4710a6211ca786c5630c8e39e2785c7410f0604761e08762822f045c009811c87d300dc2f783e785d207c2044c3e906ce0f9a043c089001e021a784c061010d1e56021840a8f2700343ca879288ef023c23b80b09d4f0a8c7534f0787961d92782c5e308113c0e2f286329e031a542fb86229dff17440f04efd809208123e2c31d040d13a63cd87c489c7138c27485549df7183c1034ef98c1e081277bc5f70d22188a3ccc80d10221e443cc888b10c61c342d986209daf000476b42c185820e1277ac6ff0e753bce15c832c9de3010c08c4eef808613b408c4eed9332203a775c89510b93ba63cc884d0a553b460ca8ed09dcf03440ab47658e821d92772c87510213b8e022801a9dc31044259840e88ff17a423f84109dbf15bc2aa4edd9db61882757c00900023aba3e0c8970f813b6e4cc885e9db317c4022840c905f21544174eaf81de3abc2954999912e1f7a3f3c33913311e7e069838484db1e7c3f3409583360252135c26d04d60e1276bc5cf0c423b5675683f49da721d44264ed18aaa0dbc0d74ecf8c2a081a766c0d102a11f4e2b687d29d970e940d54ec9821a03ec00d4ec781ee041c00d41ab8ae206aa762c56f09e13b0e2c98197019606fa760c1951d693afe3a085910d061d8a75ec82b0f6f22343db47c390ea1f0a435c88d10d53abe75787c09d77225c4144eb987e621ac446882a9d6f22743fb4eb58ae60e7c0d64eb3905e21543f24ea1873a3a82758c8291d5f225c4254e718ae639c2756c829112e217a43dc6390cb91ab643d86ac9d57201c449889e914f083c143487f8f46228a43dc8a7115221ea088c111080e13e23d0c7a110fd3a661ca8e989d5339d444c4ea7873a0f7a739c3531ce53a961bc828e9d47029c0d64ea1841e095a746c3a91d191f3e44e87ce9d3f3a541ec4e9d81b206f2402c89d10093a6e32482309d33159c324874e9d2f0ae410783a107093a5644d881e9d270e8c0808e6e9d2323140e788de9d1f06b40d483a302313a3615b830c9d17159c3a64e898212063a743c197027206f2742c5ed081d3a0e44a87e8904722cc1ec87a58f4a208a42cc79110b216e2740c75b115e1fee44087fa9cff034400d4e7d832e06fa73dc4c909e539e6356874f10fa226e44e889a8faf22a43eb4e7791621f6642b87d89ceb22a44534e7387360f7a738c19501561f4e1d281ac8f471e8c3e941ab832a040c0d54e6f832a06aa736c461092d) (q (ReplayFast.packedGroup 6 0x36f47f186391b763bdc7d3506d997a36840bf8dad00a2419c03b506b8bfa410a81fc03f207d41a68198267201d3da62fd8f68a07f05842fd8fa91fe2172481f8db8a0cf1ec440d883d02c241962fd8416a00f008480350638e5e3702830c0c30035417e4d987a6a0bb140420c46a58d4a188a82dc445121d41662fe900ca0af023c2aa50558b9e17dc34a861ea05f17347d450218c2a4082804c63b0aa9401e0b780749fb73ab47d44fd38c72196a433c7b110ce187a783c8670f611a0e3418f069f8b033c0b1812c9b6f061c828488f80b23f1243cc56f09e521ce00580ba90a313b420747ed8fd222543d3806e8f7b0bfc80f449f87aa0d0a0b0cdb71b5a127c02487bd197a01840318d6b1b3618240b08da10e561cc46df8dbd0a020c243f6479b8d7a18ca0b0cdad093e1ef465e80631b36182402f8d3700c235ac0248db706020584305860d1b7636fc13385050f35058624f87bd197a018c6cd80611ad60c046d6860900be34dc0248161083a36dc210850110a236946ce85e30c661af46dd82670f351fb6371870d1fa6223a3decdad085e058205ec25f0c123f6c4398879111a206c41b87ed0f7a106c0fd81250179214624f80631b3601846b588511b593f6e31b868f0cd121a644b8868893f127c6d6479b8f3607ea24fc1610842369420e842f1fca32f224dc49b0a8a127a7ebc3031e2e01e27e9c8751072106a4d9c0bb0f7322543dc4973844e175423790388ffb1ff414e485180ba0c040b689b10fd22254406901e902719a43f9881b10f11f2e0d980bc85c722a4409836482c305840248db71b5a1f2c428806100c635ac6cd86090e561cc46df8dbd0a02400c371830905c5216e1e0878107c921466db81610f9636b465e87330e5637046df902509fe20cc44a8849205d1f2e6d680491b421f2c030806300be35ac6cd8d37060218240b68501083220e443a87c9036604ba3e5cda11b5a01243e58d9b10a23fbc6b548518a0226ca3e5cda1009201a40338d6b1a6e36b42808cbd02fe216c6df87271b8221440028fd30b3e1f2c4b9852c90a314040bf80710f62206c428902c9df71ec440d883d0829271628283051fb5216e182885a936718247f989b18602404a427c05d2012404a414c71d066113e60c0808482c3401c65e8db71b5a0584399872b0e6237046df8dbd0c0a13fc37184f91ad606148088d9b00ba400c41a883b1066225c42a889510522244424870b109e02142258da509b21dac294484f803a00e42888da489f3181402d8fd710762154448870d05fe0c2477d8d9a82c336b46d08161136218ac22589c51b3605f482c90531b4a36846a384db109e36fc3918dbd05f20b444d984f589ea14ec27c484f8c1213fc181884e938b36840be9056909f136c017852b1096213c44b8855105222441fa85b30e1926c66d6816120b236844e28d9b010a00d46a3817713621c8c82a8dbea07b017481e49c59b5a183c1038085065200e401a8dbf1b4a351c27f84db02ee270c4e284c909e214e42845009a0121fca82ccda102ba06046a390591b3641546df87270e4637042d68dbd05f2167c168894ca0ab182402e84ff06064154801505982ba183c82bc20705fe0ca46df860509fe104c82ac83b1066215444a889110921c3481686e320a9414e01a807e82c336b46b581610a0236840b6844b1b4a016c8298d9b0c1210644198895109214ac29684d90b3e41566de872d1b81414e0b08dad1ad614043158207209a24524b9c81b10a105866b58da112e605740b08d4720a300d404249739ad636b44b98d9b1b420c04304805b0a02106441c88750f9204b40678d47209f00d404149b19a8e36846de82f905a226c24b9c60f040e35ac6d6850112e6413638e850ea09705c46a340eb8056033c26d819f01d53fce7f98418a09315c40d450478a9615142844f6f9052225c02e8f6e8ffb1ff43f447c7912a1f1a822c5b120870c040fc50418a96142281fc481082140d601f9034a04716cc2d885051fae0c14171c83b20461c3216dc2e305b60e1281ed0031fe601e2805d00b00e940ee22d849ca07318dc32741bd837a3e2281bc26f1df13fce7f9883aa06b12042064247848e20ca819c601082d40c644b88290a2140be0bd902d8b3e14b2815c141031940a67a38076a04f0bfc103502580a2400a7efc7550e15216e0b586051fbd16e644b885b0b71408e42a8890911722544454fdf80a2140420c88331072225443a87a70f923f7a7b7c8351ecd181e02780798c0e3dba03bc077000201e2810c31f040d3b9e0c18ee6a03f0f4c1a1501d8c123d2a80dc21707093d567aa8828a033068c08d5017804a144280ac1b31a6d401e8038db6a02718240fc50118c1e1f12806c25f03ed401e6d690071b3601440bd900ca01f20ec7f981f6a01b01dc805c7b12013206c41e8f66a00f36b430790070f8a081c6b5831f0a0205ac28783511349401e3078dad00a236840bf80770f62206c41e90031b7e401c6b58329040d401e6d690058a021052801c60509fe1062800c2711df13ff634c8ffd07ba37027ffc3cd0b2a14c27fec6870d320ac46e0825d03f60c247fdc7291b7d3fe678b8fc69fef17f41808fc71e9a3fc2123c8950f4e01d211cc24704720e127facebb10693fce42a87f09fe3172c3104fef80d2366c6d6860900c232f4217804902f6) (ReplayFast.packedGroup 6 0x1ec640d87b09077215441d4817910220fa403c893100d1e5e44e87968a6f22a429b48099152202240ac88d10891f6e44687da8f6b225c3da478f912a1e3a29bc8530a6d0d9640b83648f2f20541b2400d8f2e00323c7c78f00191e763ce800c9d1706548244dc180ae40ca6dfc56d1ef536f602e90129b5b10bc8124d9b8bae3e3a6b5c7411f71351e02e8f669a6f0ef4753411d8e8204723e2c0690f8922463078f028fa706543e940db8332036a377c7430ddd1d7e3a0875e8ec31d043b047638e821d8a0d3c195034d06a60ca81a8835f06540d7463f8e8a18fa0ddc197037507060cb81c08373065c0dc485187323a2a194c06906511a0e2c88682906701a480845b380ce40da05ac741016909f623d840c82c316cc13e88511ad601840b086191f4e113a386c5fb1fda104a385c4c90a1116ce13e8d4688ff04c400d427d9b5a11fc02e8d9b1ad621440b0842d02ba015c69b85fb00c20ca46df84ff082620ec4198855112a219444888491f5240bc311902d0a5614b42d985c91b7a1a1c6e084d50b2e1c3438582ff0ea6081c100878d0b8609f41378e730e013bde1628fae8fe7061403087f29dd710e483d4ecf80c23ad60c280849d6306147844e978bfa3b3c0fc4e8f85be0e126ddc06304de081212dc4630aa9095612a836b04b535ae6b5847f00b636b26dcc5111d6214ba6d2c6890c35368602c8fc51f863f1a6cec4391fdd351e04388508f9300bc7f7447f88fe1f2482548e58072113a3e4c8e51ad6214401a80610f912f7e29c89938a7a12623f4c5fb0fd23bac7d448e582ce11fa43ac5e9206920461e18e968fe700e404247c988fe057403f47bd858a04623ccc06320411a960d989928d23206c3f9447f8d2205846d685fb10a210b423f8187030236846b58501083220ec42a87f10d4a41ac6cd46a590a21a4423f8dad030235ac2808161085a17ec20c8833112a2124296859f1b8220ec42a8865030e36843cc86a51b391e66428806302c236b42fd842d0d2211fc0c08d6b0a02106441c88750f921e6430a8207040a0bfc1379015025d1e66428806302c236b4216869108fe06046b585010bf610644198895109214ac26a852d107221d43e4883b10aa21940c38da1006a18645ef8dbf0a1e0c14811812f0c3606c40d981c70d0e34dc137820505623e2404188e50b763ad4208844e8d4b058421683d3205e1e646de87211b7d11fe40881611b5a10b44288691006a17ec30c8bdf0f7a351c6b58501083220ec4198855112a1fc443288490a5613543528d9d010e01fc22780170232045417583551b7a173430d86871ffa0acc6dc824b08fe3a3a352c1610d4a3f747fd8dc09a8f214434880351a27018403f49c38a7614223dec81102c236b421685fb1b421ef46b585011fe641aa3decdad02c210b440888510d2200d42fd8bdf00c203443de8d9d0fd2225442e8f19205e3fc43118da51b7a36e43438f9109da11fc7478f108fd31fa441989c303f11ef634880d110a201846d08dad02c210b4408903d1b7e00d42fd8619109a36ec0428611089e1ef477b49c388320bfc27d81569023366c428806320a61a423ddc311070902e644687bb01711ef642e8863112a21d44198811083213ec3de8156909b3c041308f4e8d231a446cd884d1a8e36b44288d131ad606144e14d1382c210b42fd8501083220cc41c889510ea21243e4852b1f8a13741849070938705846d6842d109a351c428861900c2344c6df87251b7a13744e18fa7807201fa4e1c44f09ea270a689c161085a13fc8018833112a212429584dd1b7a1cbc8168dc0938b098434a8f508d2321346a381611b5a17ec4288063204236fc21684ff200620ec419883910aa225443a8865112221243e4852b09ba36f434882ff063a3f146b5469190a2018c8108dbf02c2081c3098dbb20c61a443aa861b0b661c2a426cdad138a366c0b08da1085a40f46df85fb109a106441d883310aa22544328849205e14b47d38dbc909b36846a3884d1b7a0be41688908909b0584216903d1b7e41fc689907510ea213483e4d1382c210b42fd8ff11b7221446a3907b1b4a00e45ef84d50a2a40fc23f8d130352067c4f087210b5941fe0b0842d204f17ec3c849c59b5a05846d0842d1a8e17ec428806320fe35ac0678501138a10646df88390c2a409a83fcdad10a2018c0b0842d0bf60ca46df84ff200620ec4198855112a219444888490c42188c7f8852d205a16cc2e486871b72165c6e0870b0e1a1d4c17f878d040e08041de85c11d4e197283ec52f1f4f167c7d3502790ea1f248138fc4a0f700bc78c8ead1fdd41e6031808280f301e4767cf4d0c410ca61948ece8f3317ec18285050f320d0a7cecf9d037141de7f5861ea0eb05842fd8839082d41ce18f906f8c2a080a836c45b092d32f61038205062209aa331c5730cc5214665e8161088a2142803c17b00ed3fbe2e78fe090a33fbc27d8cbd02c218646d684570bf6014420c883b1066215444a88650f4e40bc8038dbd1a8e3ea478c85c91b4a010c4284fef82c23fbc6df86191b5a115c833c4ff14e13fbe837906d0642419c6a38fef1dcd419e65e8dad00a2419c803506fa0de35aa838cdbf0e4a36f2837c1610c3236b422b850114e13f8e0c788b89f471b9c2aa80d909a53e461258f9089d713ac7d14ef782c218847f885cd1b72))) (q (q (ReplayFast.packedGroup 6 0x370441a8ebb09b636741fa8e610b92183c4c9c44d0daa18ca1f8c0390892020a1edc0991a8604a46ef8f5b1cc639446e088351d76018c0058d5f0066020c0b1844d089239843e48e3684cf17c40f74163813204a47818dde82530f6c0058d5f04ce398409480610d4638dc01784db02c6113472e8e511a8e20d475d83f507e217242ee846b1b8a34c401b8881848607ba0b1c3db121d04a66cb8e510016357c0b180cf07b602646a186090a0206cc09447c3a0ba14043dfcee910711e76030818500fd099e2fe83db0132350c0058d5f04ce371401b8eeb1c6e17c40f78243048218966988d5f034e3caa133c5fd00aa00b42e886251dfe086c310885d1d0607dc12e8267055a398c36086c31cd216b42cf89168c4b17f476e43db87b63984274c42d1ca10f6e1ed841b81d638da1edc0b91cba1b5420e80991a8601540058d5f0072178c351827d0c66018469885f51ca2365c0458027019e14043ce883d083502e62138e50801700d40058d9700a701840c0807e8017047c01a80991a8606cc1ed8e5d1ca2143c280800b1cc2113483c80871bbe061c70d83310602404450e400b9ca2140404c8d430366059c029842d0bf641740948837001602e21edc0991a86167425181b3023e264a0a1cf6f07e903ae2108e508133017c3128d5f028639842d98ddf0d4638dc01784db07b600dc0198dc51a621774440808702ba026470d82cd03c61f8c3e1819f01e102662ee84db005e3ac46cb80cf00b203ac3df84e90f861e3c3f2882d03c202641fb4881883a0fd47b78e5087b7017c041841d07b51a8e01c844b0105050e0a18d311b7618946af805f1dd638dc01c8083089239740cf859d11a63dec48b462580be00d4041807f083a05740c083db1b2e38dc224844b1cba39443128e6087b7017c44083db1cc216cc6ef8083089a3944351907d104e3fcc6af81811b2e143c2808f65066e0cc41808a5a9fe700bc26d83f107ea11942ee8fd5048637126ddc5f50bfa36ec6ef46a39fe639721edce51110217ec83a8f3120ba365c0c086a28287428c72e83db011a00cc02f8083083a422c6e285d11ca217ec30f885d1e6241f482e8ddf1b2e09bc0a18200a117017c0198083083a428c72e808d048602c40f785bb07f636ec71b908b1bbd429608083a30ae639ba851c05f0066020c02f8033191e10742248e511c6e41d483e8ddf04de428a83ac5cf20e93d960c38e1a8d473bac6af43db8d4e37fc02f86931cc609dc7c486a31cd21a1c0468033191e01fc7b283db08fe06f2845c5fd21160fac04184a30c32113a7f9c4a307d63fca845c037006a00cc6e28d5f1a623f447fd88310d261a8c353826d1cc639a46ff8f1b04ee422c70d4ff39a62121c23589108f7b00c41fa81e309aa1ef2246c5fd1fe5121e243853d09193f26304805d04c23f22851c201011a050c85150378cb21b6a751c5fb0852105c41b8f31102a217481b428185023a8a6b6c5011ad9428e1008f89078a06f20a1c01b028603327fdcffb1fa1417602d905ca1430d341ef509f85720bca84ec6150409426e10b85c6a133036c00d509790be186a781c0631e05425627684109acf05f46b344b18d2612c2849c5c10cb5424648c8fad122d35a66d98d688f97014c3e5508f9d5a186a846c3bf07c912c62ce84b09d7b1754045802b044e027c75e83f29d1b0efc7464993a022264c47f4f2188d23c822d0c5a10961408681084ae9087136c0b1852a895b351c42184ac91971404465508b87ba1b0415850898bd2196a843c5cb0d36186a842c1610b3a264c48b506b80b241aa6d0c3090a063682841c3092103140c52d4ff39fde1a9c7f95077882e1a4c83b507f90ba41f67988d469fdb17ec20b85cf1fd941ee2e78620a0eb21747d450718b9e3a5a834c5cd0c413f460158fd0a0c71a9c2d850598bb20fd281bc4af0c3e119481b50538072178c206504b8cf20812824c39f1cdd41161df81b8a07f00bc28850378b9210326b6c4ff1ad940d6180884ea0670aec06d502f8066020a816c4db1da940962b981a89b6714042818db29eb709c47ad5023895a408640a882a8c4b016c28085fb083220e4769859d0a59188e206840b0bda13ca2d8c6250b62188a80ac58903753a162768e84a027117c04a4bdb97b62f742aa50118b2606ea7fec301060635b27fdcead1fb13fce7a68fd89dab3f642e7802f1da93fbe02a90589fb3173c30f4fd78bf61a9c20b884309613f462358f208dcb1cfc372873c9f93403c6a34fc78bd210326e1c6a70d42370a7e2c5430a9612627e1c46300353ee62ce8a729f4f1e240444e999156226c74c4f9d8b1239f27c8c77d0b593e3e17f871e9ef715b40d44f6780c2020a7a7c54309e53c2602b8d470c12097c8074f0389363a9e1388ea38c26081274dc593079a39f2006c7c300193a362c98e7c93273c742c28992817b015405e412980b604a24e2c5fd1fa126c60278fc88f5f10c43d749738bfa2712426c5fd109901e62fe80789153065c7ce489d8c0241a244bc04f1fad03ae0b880ea912b10bc7ec4893872e3a6a446c03300fd220602f807e90af10b4817479b8c161e6a42ac68f12e5214e027900c908b0164822484180ba26c2088c56f022120fe2b98ea2834306440d0482586723a320dac19303691f2621c87c88fab20943ea481b90ae21023cec81b0f39) (ReplayFast.packedGroup 6 0x1ca10cc00b1a0a012c1ea821900d239446cb842b02d201dc14fc7ab102a168210cc00b1a0a02643098c91191e081412e829f10060ccc86b801d00461eca101c0990c26080c10c904a849b0ccc7b242198016341402580691ca2365c21885fb02d23dc2101c00b1a0a1a1c04c8613009632446478e1b0432080c103827f04f2394400b800f06223714126838505b20b0c2df81f08433386c34380990cf20862126c00b1a0a012c1888dc5049a400469843118bf610c47f4421986220c5c04c8613001634140258205002a003c72884310bf608646e28fe98046174443342199922323c10c90011a6209347f450018bf6002c6828431218d08660f581ef05c216f410c83848d7b18f410c426b8132184c6a190cb1cc2400435e80691ca2365c85c826b0f4e3cc4728800b1a0a350c0259004a173002c682841d084a42e431950cb9a86002c68290cb04d610c4728426b8016341402590771a6209ac6e2802300e509ae04c82710c26002c6828c91191e090c01e820503de09ac03485f11c36365c71b8169004a01d2865c00b1a0a350c025800b1a0a1e9c7988e510862419283bc01f009601ca04cd0cb013241da865c00b2196341283bd077200f002c8038d049cc7011420740998f4e3cc483b8e63013239842fb84171ca142ee026801f21762192433c86700e541de0058d05013211147304fe9847a0e1265ec5f720ed214e2f1844704f902660058d051ca210bc7318e51197a37fc04c8fc91bbd02664298e371cc63944300800b1a0a02646488c8f00ce3a147b58dc49d0b011420d49b380863a1213ec03f04f9214e7318e510c02002c68280251e951ece20d8dc481d7180c7f44099997a37fc731800b1a0a350c13189b31c3603ac74187b910a6377c419809881d726cc70d90db0016341465e8dff00961e9c3d9807300de03ac698808b21b242d685a8d5ea1b303ac698841d0016341485b90db0bc6010c82f840d1b8a1194111809e81d710740058d05216a357c01d80eb1c6e11042f190d8a1b7002c682801d004600846e28d5f20bf17946cec2e703e126ce0058d05197a37fc731905f1a62367400e8003004600946e28e370bca05fc4d987a700ee107422090d984fa39724d9c00b1a0a098c02589b29b3b417c698800b1a0a398c02590d70f4e3cc47288d9d1b81214e3018852a1a30b3c868505f8016341465e8dff1cc6098c025801f0116417c86bc00b1a0a05fc03750d58bba0fca869c441121d43462ed81e2997b42c465e8d311cc6002c6828e51219f180486350cd8daa111c31950c7803e3d2a22ec45d0c7d42fe15c832e8287176426f8142997b002c68290bf003a008c65e8dc4a17f431c866800b1a0a42fc6ef90d10f4e433c03a50d19cc6180c8668f311ca2367420b50bfa18e4334731800b1a0a16cc6a190cf217e01d2867cd9d1ca13bb67768340a19b002c682804f0096377c2d98d42a197014472850c993521da44d550c7801605ec68250c5a0fa1e9a861c33300dd36760058d051b3a109401f8e36a183002c0bc8d04a17f1e9c7988dc11ca142f63988e64a1770ccc03950b98bc638da7aec0731eba07da85bc43b1c6d42d600581751a0942ce0bf8e1aa163002c682842f1ca142be034841aa15b0b9c0ba8d5ea157002c682816902be386c1738d5e9b3b002c682841d085610946ce5075801605946824cbd848641d2135c24d048607bc7d985bb0b7a0b6465e826b002a080c10c831707090936170824ca11f423c1f950a9a0fa377a853c02904460782821c0592085428e76d85b09edf00c42118f6f03c53d4e7a985b0a12f14e42865091826a036a845c03700c6106a83ac5e503dd3e1e4cc90969edf266442f8fa89ecb21942d84f0389923e1a258c83104da078a005c00b1bfe39447818dc50962007401c8035006638dc6af8d310842136c11187ca896312c47288f031eca39846e28061001637fc7b7841d084e10840408e5d1c6e06042f1840f1abe09f469882551d16088c0cf88d49edf12c47288f031eca39846e28f6f0bba422a7b7cf651cc2371403090911fe641d471b80d10062357c7b78fe0a12337140058dff058a344c0ae8181030a357c70d802d07a63b7676e81e2a0eb01847f98e37006241d47b7c83104da078c03f8181030a3dba845cff31c6d41d601883f509aa136c6af818102313fce03086a29edf386c1668d5e9ecb37142fd842d0ba23d943ce8e1b0c42217c42e8ebb13323cc478d8d5f030203443de8e371ede0b14167811909da39927b7c1e30002105a7b2c00b1bfe007401c8035006638dc6af8d3109b6088c77c4f2ba0fe187a781ce5109623c0c73085fb006e01840058dff010601fc0c08d5f1dd638dc2248e5d0d4e16748484f03806e12c403086a30bca01fc71b81f10302357c26d89130dfe13d277cc4390f953ba61668f1b1dbb3bb41a24dbb9d521d6a126c24d03d5367672e8e370bc609f250ec501084e10623e5c5dd03c23acc1fa44b19ca2365c280850f1229106e30785e5040e08140f8881103dd058e2f881f082530dcc12b400b8252377c031800b02c60fc420d43db836623ea04cc7cb1b2d002e0948ddf1eb6398c03180991a86394402b8dc1106e3f3c40a83db1a62022c0058e5d0176097477c84b11cc1002e0948ddf00c60fc471b800b1abe0f6c69880270132350c7ad8e631ca2)) (q (ReplayFast.packedGroup 6 0x7e473088531cba02e40b441f9801634142228169a00e037c6ef800b1a0a350c02587a706663a0c43284e91cc217f4222849f03f209fc0b48e1a89d31e9c79883271a62037c6ef88531cba02e4135449f8666219406f8ddf001634142fe84450c4105a606f8ddf0bfa05a402183011b2e188406885c90ba217346e28e6505e213b40f985a11ce2046a193c00b1a0a007c06f8ddf1ca218242178f4a85db1aec319429f804210ec7f0429b807a07ba104c2e311321d2a0b4cd5f053608241e8800b1a0a05a470d81730042350c025806f0f5a3b9414f8dc5068a0b141688e6505d717bc0f6429f8f5a3b940058d0502e60b341a2429b843608241e88d5f001634140b48e1b02e6037c6ef80211a86012c03787ab10020a7c6ff825f05350a7e6af800b1a0a00840b48e1b0436350c025817300de1ea44cc81dd1b8a08241ce82430c49077616681dc84130a7c72e82ed1bfe357c104800b1a0a05a470d80211a860c9c3d38e830562097417543278016341402590d685d7037c6ef800b1a0a350c02582eb03ed0bb66af800b1a0a05a470d817301be377c0108d43009601bc3d38e83201a0bae3048e508413026436186bb1bfe0824730429f8016341422081691c36037c6ef800b1a0a357c0108d43009605cc03787a71e6209aa0b4cd5f02d2398406f8ddf0bfa002c68280211a86012c27480730666219483d8e370c4209fe2e485d10b9a3714732804507cd09e62f88e628413037c6ef800b1a0a00846a1804b1fde1fc4199817500dd05a60058d0502ea002c68282091b8a00846a1804b02d242f2135cd471ca1082604c860b001634140108d43009617941048dff21621ccc3988e691cca05d426e80710f521eb475d8ed30a2214bc71b859b219a3972104c00b1a0a05d46a180df1bbe097c0058d050bca0084025806f0f521e9c3dc88730f82002c68280211a86012c3c9808b1a6200f40f882c505d203bc26e8e6482d3176c169806f0fbe078a06fc2eb1cc2037c70d883304f205a20ebc04120bd05a66cb800b1a0a05ac20d40df84f20bac730800b1a0a350c1358dff0096037c6e2802321ae1ea43d58ebb0fb608246cb81690d4a0bb471b82c5059a17746af832703ae045a104c00b1a0a05e406f8dc51a860264309826b1bfe0bac73082ed059a357c068806900163414011804b21ae1ea44cc90d11cca1eb477282790e5a39a424f82ff04123b340ab827f0407163c73e40df801634141358dff04f20bac73082031a860264309804b1922323c14f8e37004a435c3d487ad0f6a3b943548069215e081c01e804105fe34c46af808b02e626a41a183410f260a6406f809c8d53002c68282791b2e05a445c441b9ca2365c28788ca853f17946488c8f1d0a011403481f11ca2143c6cb90ab119509e61758e610406002c6828d4304d637fc025815d04f2365c20d8e37053e386c3528dc51122107403b8e510f4e140479884148d4b002c68285e30096008c17682cd21ae0b3c6af87a71cca13b40218f31081e10748028e50853f178c0058d050132184c02586330e66111c7348e511cba1aa414f441b82ba002c6828d430096009420d8e6500de1ea475d843b0a21106e13c82eb083639820ebc19d03660f4c0eb441b80161cc40c643278016341401284d508760fd213cc0990c2601a413c820686471ba416142ed80163414011804b00de1ea44cc90d11cca1eb4772872d1cd20f541a24279801634141758e611066386c034815d1a86012c6488c8f05fe09e41918dc508360074176432380163414025802305db01bc3d68ee5068109e6191832700d202643098c91191e0bb41c2827904090bb609982ff001634141358dff05d639840ae8d4300960bb471b802500de1eb477288331c36057480f42ed86d60b141758e611066386c0348c91191e178c7428dc5059e0b347328d5f008613b4176801b20261042176c03b20310bae274800b1a0a350c175815d00ee1e9c798804b20ca3942175c00b1a0a026430982eb1abe0bb43e28e1b02e622e2176c00b1a0a0bac6af8d9702be22e2175c4e9001634141358dff1a860264309804b1922323c175806901a20814103827f04f20c7419183851c360bb46e280230ba23fa403987a91d7626643de90d103c638dc73282c51ddd0bb602082ed03d60e947d742eb89d2002c6828d430096365c17588950d4a007401180251b8a058c71b46a5801634146a1804b04d637fc10184e91b2e0bac44a80730f521eac4cc87db115237147f48eff0d4a05940d980171352044c14c819d03ad22a6274800b1a0a350c02580730f523aec6cb82eb112a39942e6804103e217c471b83f509aa22a408c48959cca173430c82c5112a1ea44cc904b03c64002825c00b1a0a186401190019b8a0b9c39d4895801634140398077004642ac6e242eb9b2e002c6828d4300963dc46e280230ba2225416282eb03c6386c3f28169218522566a1826b1bfe3dc46e28fe91152365c30c800b1a0a04642768e510a1e115444a4fe98016341401d80431a6238dc3d9843d0fca0ccc83b4f71808217bc17881f09153005c352cd970016341404c86131a8622a40b286a49ecb00fc20547b38ba2429a2d0c5f1008a104210cc24d00e5080e3438d4304d637fc04c82031cc21aec35c8e5d1cd2086470d800b1a0a012c728829f8016341421590db053e) (ReplayFast.packedGroup 6 0x984301804f102607da61fcc3f223e2da261fc223044e2f8a5b0cb6108da11a45ac4b6196c211bc61f51298bf63d2a893cf871dfd449677f91239332217c30e51218332066c00d511f844a2d225aac19b03323b8c5ac801d006e01045888b45087a3b5430f84df10ca2dc419985ef223e05cc32a8b54a23f01d40288b5c8f7f13fc3df90028cab0ba40f646518ca219542e3511d8bd2179c27740938ae2024c046855506de06b288dc1d303aa22d288cc1450296006a0a6c3c50b1e05342985117878a04e40dc51158b1e04ec0dd51138b1e04ec2984149878a05240dc435f8c52113a11ac0a7035d08be11a835f045d40ee25b903a944315e42bd8a20a22323740e388f6a21f116c245510d82020be2881c38b0526440a885c5e70cba171438041f38bde07ca884c58b09410f2e1e5828d8e2a16343b04289851a0dcc14451078b1604d4286510582063a2a872c3a321c935ae3bd87151ad51a0e38a8682a20708341185101823e02dc0da50ff820613c287ec13f031943ee2b68e92a1f30f043c190eea1ef134406d50f58f1222a2879c3bd073e43c61ac90f0a1830d6486050f18f120f8a3aec58107721c243ae50c38ada430a877c39b06a60f8a876c067040143ae33390e9877216043ad50e788c60252872c101034d42de32386ad89521ab23eac5eb03dd157e1ca855f0de61f5445290b6a1c7158c3a74169841a05a273bc2951cfd1d76092875d1cee06d2870c2e30fea08b286fc35507c5437604483e3077a0ab286dc5eb03d943663c38e5085970b2c0d04eab9d560b52856c78b215921fe85b887f0341435e2b488a8a1971dfc75f50c38f06161c2d550c1873e0f8a85ec3bd054e0f9285cc20d052a08c285bc64d0ac61d4285ac5870efa16aa785c5631e1542ce2b6900c9f330adc37990188caf07f47cc46538cae194c2e350b1875e1d62857c785215b12f42d650a1877642827d3c3591f4d42ae02f8084a1530e4c379874ca0f7199c7865075831600cc7b3485b8552216a82fc6670eb5416674f874ca0970f6474a874e9f033e043ac5035821213ca80fc56d0fa639bc01d80a101e6006a80cc3931c6e1d32809c5ed081940362c284bd0b51402e26680daa00f0d641ef50058ada3982800c3c10efe0e741ac83e29fd3040417b4d31873a0a8c6984f6b8992142a7a3c2a91e2f1e1c777c35901113a1608482f69cff199c3564e69827e143a732c4d303491ef62df87bc9cc715b43c48e618b0a16aa356c6ad0eb539762c48e869a871c2415b8d429ca30eec1a783e29c6f3aac16b4e1b86f2094a6ffc4c909dd377e1b982529b8b3aa44284d97821e39ba6afcea90e9921ce04d88729a8720643ae4d31877a0f92682c7090eb132463c4889491970adc17148a98b0616aa439c3ed0abe21cc238455f871e157c04d80e9034122562b485aa90e7205c3e8481b9036228a3efc2510426196a3e2c0431f8d1ef62e2865a8f7301040f546e98bca07b2354c56d03590d361dd834d07c51a961e187bb051d18f6027842f0c1201d47a384188c4b1774853459b89b614bc769802f105a3f82274c5e5083700dc0f74365a1a20b3c77643198fbe01da170c03121a23acc28841a58076046c0ca81a50aa90a0e0328e7e850318240fb426b9eae429a0b2c0d30585050e2c7853081330ec413487fb06c9012e3048f6a801739440a18dc50132012c0fc8ddf0c1242c40058f6b1a09050e04c800b1a0a050c20e8e51086210ac7308e5d0c16179417641439ca2059404c804b03f2377c6488c8f04d639842f282811abe106c14184e91b2e166c16c82e905c239940a181ef1ee60e140db831906ae05420a1c00b1a0a008402281431c6d166e20d800b1a0a0a046af802104d639842f28099009607e46ef81f1008a38dc39881431cc913a60058d050502357c0108099009607e46ef804f02be402a141c41b001634141408d5f004209ac73085e50132182c02581f91bbe18240b2804f1922323c00981f105b20ba417082831b2e057c03a87a7093f3cc482e42838032036437785c70c7a0e1414181b70199106e0058d050502357c0108099009607e46ef804f1c3605cc805432789be4162140c26b1cc202640b2800b1a0a012c0fc8ddf009e010482f8e1b0502034419387a72182106c03a43278132012c0fc90a884d7002c682826b09d2127c6af80411ee20b9c73281f10b9a0c9a24fc26b0132012c0fc8ddf00163414027849e89d309ac04c804b03f2377c0058d05009e0a0427481650096002c6828f7101a239942e687af0837009400f8e371a620234771426b80163414859800b1a0a42b40ae90751b2e42d40b2800b1a0a026402581f91bbe013c02080d103e217243f441658016341402580651b2e059402580651ca2002c682826b1cc210c4140809903f2377c20d800b1a0a10c402782e709d3357c24fc0212015106e0058d051ca209ac730800f03e21724193c5f11c6e00943d742818132012c0fc8ddf1b2e40d470d426b8132012c0fc8ddf1ca201946cb800f0bca07c416290ab04d6386c42083011e2d09ae00785e5009601946cb81f12156012c0328357083507e6033828081bf17f431040b98bfa3c62025c00b1a0a07e46a1804b017238dc01280730f4e3cc406f826b1bbd09fe18081b311e907e60058d05017242da0b4c2e30fea08c205cc3271a62)))) (q (q (q (ReplayFast.packedGroup 6 0x1947848b84979f21dc5b4803d094615042a98bbb89063dda5cbc42718bd2dde25185530a923c9443b8b69007a448243bc4a3012e2e5c5c28b7717762ff4033815f00ce3a9c43b4b7796ee110459b4bbb96ee2cdc027801f16fa01ca5d8c04f00e52dde5cb8b850946154c04b854900be2ddc0af8bad84ee125a5cdc4351ff52e5e05b84a30aa6152424c4b9187ce07c45c5c2e709e52df63d38f311a8e317a5bbc19b032e017c0664b6594ce2d944f04b718ace0e643a748218ff220825b6c4291fad2d960e288fe96c310ac86747fd84c21ff407540ef91da0714469400d801a03ba5aec1b311e12d662ef86328c0717a401c84490c052d4621c890e969b07e424c4b49806a062a5a2c96f11be026c4924b3b91a6244404d8904965f0b3c51644af8d2e12ba593c2510cbd1fb602787ed01d52c86359865a962b177c849863296232c4458a8923052a25aa58ac293052e24b2588c91d127e0a6449a4b0380a23d246d6497389260a12188c051062121de2a98549092d21a602e897290270f7c1e9819f13b11eb602884188f5706640ca804102290bc6178811a8f1f18e47af47558bf63c6232ac5e90c0518f60b580768c4b17e4310460388f210321bac17f00e90c663aa8b02853f183c31941ed8606290a0b9c4ff0c79057e890815f182e2d440b981ed181509ae344861c83db00e459081ed085e303a0f6c0391642010c5c88175008a2f3c18c8d9a82e7057c5a88c172242154c2a0854f07d611bc245817304522f3c0208b9109e2136c4bc41738a82154c1f5848b02be2d4460b836d06fe095c88f415fa24200741b6837f04ae154c2a0826b16d2057c2458c4702e62cdc01b8035187e2f8c5d181ed053e31bc2268c7d09b63be214fc46b124d07b662f8421124905ce135836d06fe095c890815f188e2da400e829f17c601040b98c7d18be10f48944173988e10ec623829f17c617945d183750f521e9c3d68ebb1e623b941938c8b18be351c5fe860f03da195410382c5185a0bfc0b98340853f18943f2833318be0144212807282bf00740228039008630fc5f18b3717460a7c1ba406f809a057c037437582ea01dc2178c5e853f2da43d4899903c21ecc0ee85db18fa30b43988c8a84d744841b6837f04ae154c2a0826b053e180c11383750072122c3c78be710ee21a42268c430f5630ea3c7c541007200d42a9848b0c06089c3c7846f10262cbc5cd478f8a9e150401c803509e2089c00e8877172e1e3c434cb61124d1e3e2eb82271876429c3ee87e10f6e124c5be808b00ae027449480e10f1d1eae2eb869d0bf610b4588437586da0dfc12b912104d60a7c301822710d21eac5958b1508de21dc59385d70086366c4cc885f06ea2ccc34e85fb085a187a1bac4650a82153c782837509e52c5614f826b22420db41bf82570c0621a43d58b2b044e007459788771b361f843db809f09262c5204fc08b013d2cbe2a9854107d610842458aa48f574484135829f06da0dfc12b860310d2154c2a08b2f07d611bc24587aa965f107443b8b270bae111c5998b2b0d3a17ec588cf871b351eae890826b053e0db41bf82570f56180a434c22706da0dfc12b85530a821224597846d124d204e0ca88128c0700742a98541162200e401b803509162d6461f8b4910d22d943018b3b16c22d145ac85410a9e13c426d8aaa96772d145ac85410a9e113435d8b5d0e5a2ddc278869f0842136c5824603968a2d245ac836d0a820dec2a78b7105f613dc30148698baa1a7477f899910be2d7421185fb0c3d0a7e4348b5d10d24484217801d00a201cc3d48ebb13320a7c5a485d716750a7e0cc819b1dc6010414f4b3b987e07845a4486780a21a742e584310bf6219a1bac4651e0a0db42a483750d761cb439886ff0e460f843b08b1b167630dc34f8aa30eda2ac259dcb3b059a2eb259dc69f07aa2a8a58dc647153d21a6113836d06fe095c48247ff88de3af23d5c227124d180e26f82d3153509ae1bf860304ba44841b6825704d600743d5868f10d22c4401c803716b230fc5a485d5053a07844cc87fe90d31a3c113829d0ffe21a44cc88551b3621de43b804500722c6a43bcb27006e2f5a3d5c5530a822db459d8227169909ae1bf83750c060a1c12e9121003a1eac61f8b8b0bae07843f08801053a1a3c5b68c6300a210bc13547ab86fe0dd4301828722420db412b8553033215040cd8ee309161eaa401c83b10ed1eae020819b03323b8c12e801d032e2ec4625868f0f562f4c113829d0ffe200c434833310aa01bc5cb815d02be05cc5dd8c23063a3f325e9cb59084a2d723d5c68f0336066477180730f521eac75d880117a5312e5b68c4b17cf089c88f4bb1833606647718bb097a70a74113829f96b22d142ea829e976301445ae8c630d1e089c14e87ff10d2215461d4b8b803a154c2a485410a9e30fc5a48be70d1e0a743ff880310d20ccc42a8bd700862e2c5d8806f00a22f6a5d8c199032e05740b9815f17a62ec418e81508c07180c1b6837f04ae30fc4824ba7809e03aa5aac26305392d3601c848b223e312a301d12106da0dfc12b8553033206542a0819b1dc60104245860318962db45d3846f044e204e0cf89e88c07066c0cc8ee3224200dc1b6837f04ae18dc347881316b22c442ea8603169a08142fa860f16aa2d9288fc46f124d204e11389048c07) (ReplayFast.packedGroup 6 0x13d27f6c3f909e907fe2e3871103fe0cb27f4c37904b13f8612a8259041e0ac2388c7110e36171a7edc66d0ce6171a33ac3a31cdd19be33786750b8d39de1db8e768f5f108c3d74fd7889a41e25d1c4291745024e0ca8092960710bc581448d886a12327d4c43920e13e1e2118fec8cc700443314f77876e417a62fc57118bd2f8e2fb8be28c4b17343124bbb8bb62eea5d6c05117593dbe26891069eaf132487f406f804201ba7a4c3a31fd1077601681dc9e4b178c8664a1d80b628723e5c0310f953c8e0178fe098fb160463e4c6f876631ba784c585060d1c4e2c887129df300c486a428180ba0a0277bc56121513af621d90169b2f15c46cb4ea7877e3e72334ce9f1e45098e347860104c618dc334483f832a20fa70dc39f03550b7e2c98c6281a70b7c0694be78bda2f9a133c04504cd369622590529a0b0efc8894cbd8b1216aa647ce6f035a02347644c8b821a06ba63ec3b90eb131be2be8d048ec3161c1e3876098c70f2406581c098bf043c625c6ff09e5311e1d2901e98871c5c19743078ad612d42d3408b9cea1d6c3ab8535060e0b8a013c49d0a7a169a006c08b004e003261fc595079a1d8261dc5390a8630de37f9034985b04e41e2832a984719dc05a475f8742386c17a47138cfe1c4c3af4c178e2a1ce2607c7150ebd302e33d85c68f5f00942e787af0bf6173c7d4802510be217475d8f3107ea14643d64bfd804617443d740d381a60c8a5f3c04321292f8e2e58da497af00c42ee83f4979f15bc22d8f02978b0184068818102ad239e0e181cb11cd2eee16981e29747017465e4b8589663ec25bec3011d2d2dde23c865a913b177444e4b4582b6062a193c5dd00620c9a44ec031168912c602e889c864f0c9c16984b096d300c42ee81e096bb1b1c32d4b598bbe196a5a2c3f31d66078232ac4470ca91eae3d58b37917e039446c47ab81d2039c45a479388b2243a364c6a70621152600f901c8a8311941f3c5cf07e50dfe23c8ed8823700f408d4375808201d21b6c04500e90bc60a0818a82eb1b243078b58823717ac12781ee81c30d441034075848a1f52025c0e10a9231bc0258b3718be113463e8075188e05d45f185dd083a3f6c070854918de012c59b8c5f089a31f403a8c4702ea2f8c2ee8031083a06640ca83f51fc213545d1803502360b147b7404b98be014403a8c4702ea2f8c01880e1083a012c5e2816b00e20384036807508aa317c623841d0f521e9c75d8f31202e36b45bb404b81c201d462f8c4702ea2f8c018841d00962c0c5fe8329191d05d662f82f1006e2cdc028804117460074070841d02ea01c417880e1006e01d422a8c4700822e8c26d8b3702ea014400e841d0f523aec193837519150bc61b68f7101c210741788c7d0a9231bc62f844d166e01441b68ba302ea01d462384db06eb1c8c3df800a86db152463780e105e231f42268b3718be01d462385e5083a0db41bd8c8b202e209c7988dad191e0dd40f8872b05ed0dd6070854918de317c2268b37083a01d46238c8b202e20c43d88051004a075c1ba8c2c85e301d407081990a82153c0cd82f1166e0dfc27783e70f5601ee03d801a87cf03841788b3700ea311c62f85fb0b9e10740cc819b174600bc7f088271e6241745e2806100350dfe62f85fb00ea311c7b88eeb17450bc603a806d0c32115407040758a9231bc5a2854918de03842248b3705e22e8c0ba837f17c617c4022819b03323b8c00f8c5f00a2111c63e85fb083a065c03a87a706663a0c79888650f5a417442b84fb178a322c0348bfd1b7a0bfc1f3818f02a90bc61bf8be3008a152463780e108922cdc00f8c5f00a2111c63e841d033206543c980750666219442b8c8b09da0bc23c9c0450a9231bc0708449166e06640ca815d02fe044c1738c2c86ff152463780e108922cdc00f837f1746010c2a48c6f01c2112459b801f06fe2e8c2238c7d0ba2317c20e81950f26322c42b885f21761ebc4cc8bc502ba3bdc0f1479386fe2e8c2a48c6f01c2112459b844718fa174462f8199032a13b408a815d0f5d0dfe2a48c6f01c2112459b844718fa174462f81750f5d0386070890f0f262e1402f837e8f27243c0708793178a01841bf4b4597762da23c9c1971e4d18f612f8b5c86ff2df462f415f8f361282070c63d18fa03845a88c4681c3066c0cc801b033606647718be30072010c59b8ba306fe101c62f863d18fa2f3c5b4802902be06542fd843100a22d145c2808b20ee237c4b887a901c21e4a5a2c19b032e033412e826f082e403c5fe437f80722cdc1bf8bcf06da066c0cc8ee304b22da431e8c7d032a11145a24bd3923e026c4a44bcf8c7a31f42a48c6f1776311c8908033166e10f44874bbb807e11ec7bb4bad884a105a31ec63d18bd2e5e21d890e8c7b243c31e8b7d885e2cda31ec6a30842311a2a9c28f055915262a98549094618f424c4b7799161c8c64748779eae078231ec877182e128c5bb806717fa317c2518877182e2ddc02f8b37085618f40258be296ef154c2a4819b032e2eb406648778c7a21dc5b484a306fe0db414882530aa606542a0819b016602b401f84828c7b21dc5b484a30aa606642a0819b007a18f47718bba8c7b21dc5b4803d179e17c431e8bc517a6220460b463d8946154c2a4849900be2cdc5cb863d16ee2ff45cb8b7c97a7317c5cb8b7717fa)) (q (ReplayFast.packedGroup 6 0x436e86d8906a0e3005483850db8526241237bc6f723b11fde85c87f71eed3ece3b48f76940f0e4c914448784ce436c7d9848693c33b1c0c749a793c2281c0e189a681230244846522b9eee48a6754900ea44f3aa43a74797856e1e5a912c13d03fa0cc27abc5711ead488e2b881aca36748748d94ee78066063a52eca5d149e0ce453340d7814a03fc0d34091987e0e7c8d383cd0b2a14c419091931d3602d40ca874101ae0e140488239034e0a347734d5d859a3572910c1850a6145fe8ed917ea43f00dc03f521d8032005c066521b8926113a06bc0d70dd71bac1614099841a026290cc5e70e0114d62b980ff0a69208e4118c6ea42f0e3419c8ef71d2b3a5479a52158dfe3a128f7c20d23dd3e0e0928f82a42704fc02f818c85370dc414d4c8b8ae20e940528c8a843f0e747284209871e087c16782c7041114d605381a884cb39d429a8264a4230e343a74e379c6e1d42907c70f099e1422906cccb085a3322905c31b1f61482638787190ca5481e2b88f02826f0c6c09b801a8f2f08341c78796a11b0e7c846475187261d4216bc33b05ad481643d863923ed480e38e8738a4031b9c38051ff8b2615cc41f845b1d3a43fa465c5eb0cb5229e1d888ca822700ec08946ed8dda134416142d5856e0b5236fc3c3114d04be00c8013015d04ae379856101ce4062004c12f001204aa36cc6df09261b628fec393201d47ee38e873ca00f0efc80351f9806602ba8fbc5bb0d0947d60918f82a25344a417151f3857e0cba412c709104947c62178609136109ee05a82771d35024613d8090843b087417151ef8762199c2be8d429f070ecc3848f8318dd47b612885eb23d147ae2f281f0a3d300dc0f851e78bca0952896c4bf2259479637d873ea3c704c416151e18c1a1c7a0b1c04502c5477e15383bd07c147761de82a307c1476e009801700fd476637d85c6a3af0104788517ba3a245ec0584231871608c28eac63b094104560078114a3a70bdc02082f4a3a3005400780b0a39f00cc83c51cd8746206a8e5d1c1006e0bca40dc101053643923a5c47110363c2a0acc03302b2020a110c2210e9545ae2c5916a9d8b0fe476251c98bce19728e3c0690511471610a90e6a3873eac3a551c185e646e40f751bf9f5608ca8dec5eb0cb9406e15c86fd0df207fa6efc74520351af633e86810b8d0a2e6ef828a8123024435e42358ae60e8c11a516189a2155287fc59322c119d66cb83a3032a15cc852883f0cc643fc33a51bb8dfe3e2a14dd1b905360bca8dcc2f30bde0bda8b1c59322c5042e1d1810b05f200f40d351b7872e08c47d5875084170bd41c281db041608b28dac5630c8e1d428d9c06502a109961d88e7510120994171478187821e028d8c77f21dd46be318873e84d30edc3338268a35b0efc73e51ab8ade120a81dc593207546a62c98e86a2b312ec8ac514f8a9a14fc27847818f02453a8bac03322e904de09b90109bbf1a0410382848caf04f432b424f849e06ba16ccddf07c108fe1d082d9047d469e1df83e2a34b184c34251a38a8a46860508094a33f1bfc770519d86364042377c4cf0e1e1be4377519b8ca611842e35199816a1ca4829519785720caa11fc23f070946562c991938a62019473e51918742042c05281a6a31f01fc4468035034d463644c8e7518dd462e29c853d094146262c58496a30f00cc04050e38b16438a8c2c8ab18dd3f0e02f8fc300fd460e02f80831f8700440664d139f9a344a3b1c4d30aa91c4e2c8871318161d8a616c139230630b224ec5930636070424e81371f85455e2c9853122ae39f28c1c32f0c2a081403381b8a3030ae438b832ca2ff01840ab517d87820f8a8bdc01302ad45e614582850c2645de0318206a2eb00540575173883a18828b8c4d91c1545be2be8f76a06b15c481a4c5f8992317a8b6c58f0c6212ec22b844f007201fc03080c722d73f142855167a2ce055a8b4cf610de9459e15d80d105e545961c6874c8a6b14d43ac516386e20aec8b0c31b1cf909961328756a2bf1bfc17c515d8dfe042417c515b8c221c7a7f4c3a11fd20bca8acc63108ad455e098831aa2ab085c23050e3a1c6142a8a9c6f1227545461b98258a29f19dc7b3514d80be01940c440f187da11c2076c0f1000a03b28a5c109057644f28a4c13b05bd38162378e04a28f1d141098384a28b0e840f486fd05e911fe09b847ea287076c37882f8a283017c041513f83d21bf417c513d8262402a18dc0c706353d9e2c8876286c73d9c0c5430b89923eea132c36304ca0c2a830c0c920c1448631786fd0e7503160629120a277079c08282f8a27337746c883011c2d08d60858234a26f076c1795135897e40da899cf89001e3e12366c2590d9a0942898c5951d0d44be07c810b003544b61fc84869f170e8c7c5512b8c2601a4102512984160e12890c0bf00351bbe15e86ee88c3118431f511f8576006a39bc6fd0e6d405e2b783f9202e13ba883c1091fd943fe07c801aa1c7152c24b50cd850e433414550d5807e116285dce6f217606b2867d09b070943360338206a17700ec05850a9835a39bc01d8f8498471dec61150959fd20bea83bc2130b8d41c600c8156a0bf0fe424150538b2a0f343b25035821e06ba647c571191d407e2598f0ea03b1fe48814881807a22026cbc3a31b2d405e2a58482a01f191c8714ffb8212) (ReplayFast.packedGroup 6 0x2abc6d58b07198d36ae5a48cc7938e073c4fb4b498842384a428c62d14a218bc3168a7510a22d22586caaf059e36ac3a38da6960f1cac2ef85e30e8e381c2108e0c90a31c8c2f187270e5618b42ef80ab14d221445868a5f06722c1c3bc928f151d2c3631680ab14d21c9c39585df0bc61c5c549876d161a0b3c583ce0b1c3a10845834b0d8bc6179494548518c5a02ac53485e30e4613d43818b0d06720cfc52f89a90e3a1c5c0818a8b1526278c2be876d10a2330675490b0961b178c395872316192d26391872b0c5a178c0558a69150a1bcc5a48a5f06722c36704842116192d2638e851715152c36391872b1c1d2c1e3a38e1295d73824557ce0b0e8e381a548ce09151b10847074473865211cc0c64a899bb610846e94a879b9e10846eb4a7d998e10846644a7b99a6108466a4a738a2a1dac520cb0b0e2a2c1a51fccc30e8e330251ac71715d528ce1cf9222940b2abc3268b0c93bf469c044839d055912964ba84a512f921f643e8e668fa302b481743f7905e0fda255c4ab12dd1aae0b08e5f059e385a2dec4d91b7111ce5a490788157178c2ef862d0bca18bc2de872b0e461834393861908e63c240554115802e045216cc15d010e0b640bf843b1c150b66672842119e502ae30c87270c1a1c8c39585bd0c5e179431685df0bc611cc3558a33122e02ac08ec521121d02ae5028649122e28d41ce82d90ab60a441518a3f012e02ac489856f09ea13bc06e85430a9613248d584a3023a1abe28d890e823b277c520839903421f443d086af0cca199c08e8a8c947f443c2b78912946b28c451a851b0ade37fc51b46ab8c321c9c30687230e5616f431785e50c5a177c2f1847314ea1aac54747cf9d660fda355c5210a362a149468a8a88e711cc35587cf14ea2a1454785270a3626a45458e1b1a0a28264f181c714111f3e3e78647140a28ce3ba8916940b399c70e8dc71c720b84439c4211ca51f3e3558a6d14fa29e4293851b134229ec70d8d0513b6071c50246ab8d561bcc3e7929514911f3e43986470f9e29cc3ba887d89b238e23e7c3ed252e148428b8a910e2a2a22355c6ab0f9e21ce53a8521151d1f3e3238e671c6a1dd41f68a728d5729b42908a7c88e74324947890f252211cc5248a7f14f21bcc355864914660e7469890f1147e0f0454086850ed2199c73546ab9cce1da428b8a810e2a29ea239d2911f26128c9478fa70522158c54383c108e6430c38a83e30cca0e1c1ce8873150a292c4ee8a350c8e026c355887d0f9e3adc44d81a1045e0b4c8da48738a2e293454589df146e191c4394a87a5222a1c1f692991526294c32386f31c692a1e5428a871496191c3b48e1d1b8e0b3c733529987da246494bc6470ed238e2864d0c914ea29b4323928f14de4a5c538871514ee1da471c8e1d1b8e0b8473352978a32267a94ac39b24d20f8a864d28f1222432454289a30c8e147c5418715150e1da40be8e1ca1930fb42928517135226943238715219238e2949c9a9150a147c2b484ef09922a2a948d26921dd4a3e2b484ef0a8616aa946c56f1bfd4a2e6da84211b554a261dd834f07bd19a61c482990c9219a2943c5691cf546be1ac8787235d4a16008800f00fa2782804d11d0cb61d1480451f5856e47d2941c4b91e393a1615c83491d094a0614c83d8a38b164c74388daa3033b0c88851558c56113a40cc20d10323dda127c3b9036908fe0ca823f0a7e093a5b6c34b2301015e02b8b6c8cc70654331513d81ee44f25ddc02d1775447e06191c48cfb19f48aa47e980ba1fa2045c3b30115350e1d98d4295df0e8c897911f05f526de9408aef0a4626da940c5270a4226ea93fc71d0a11466e1cb874ca09b0504826515d82121bfc8cd509186ae457207ac0f5212149f62f68410a4f715e42bd8902a4f301a47cb52779e16248a93ac58b0a1547662a191d8815b005400780aca4e700fc2065267865214228cdc3a10ebe0bdc0f49266a12b425420542138b8e084c8cd424f87420b9c12752718a9614f4279526f8dfa171a936c463093149ae0ea88b8a4d30dc41b382f4a4cf0af47ed5041a0821282932c04f1389006600c80130161498e88890a514051c3627f870ca4c3151c2a884969edb0e6c7b6525fa4be49843c38d971d12446a81ac3a32069239e2cb88e6a4c30d5c92f8d970f0e446a92fd25f06ae1e1c0c781012481497e8ac9259a4b2243a92ed12f1cdd496e2f58660a4b3149c29088c8a4af05e44cf52559186148c4b3509189a24242929ced908121e542f682f89f0317842f282f495ef178c207430f87663e0418749bd937a26ec28e8af6937b148c28a89bca4a324bc4a0829312d94256022909491cf239c45b81d111a1239e47381c71169493e48181cb119d32866508cf708de337a926c9ab0a462a1a925c8b70a4623f23b1c8b9039623b215dc2bb06fa0af43b152498c9a08348db52478bd6106a848c2bb21214916008800f0199490e4b181d311bd4906486923f83a6234a702ce051c2948f62f48408a133061c0c29098a47700dc8a05239820a03d418d511ba23623740e888c2a12b0e8401f8043212948de0328067232d444688881d3039a234291ac9390526249a919d0db121948c688f8384a45b24340e688ec940748b4501522f8a76036a916c1cb03aa23da501c8b7039a230a500ca03052628028ecc54b0941))) (q (q (ReplayFast.packedGroup 6 0x1aec6f18e1d1b9a387c351914100c234ec05e8d8080e300e466d8067885e384a001c7270e56043c0018cdb1c2602ac3918e2108960c3401c90791b9a18240338d8110121f0a033c10f0e4e1cac0018ff319b5000e393872b047236040b5804d0006347c00f80710e4e1cac11c8d811c2614040268efa80071c9c39582391b02384c280804d02d6019c69d8415106e20e441e8fcf05fa1ec40388003000a02ec096837504ba0bfc8378dcc80cf1c9c395810f10a6385c11c8d811c2614043918e210156019c18681d910923cc41318a1d1b9a18040fc8e1e80cf1c9c395810f10a6385c11c8d811c2614040b5860d0c620dd46e685b300ce081c0fc8de30e3a387c34b8a8a86eb40a4131430d89aa137420780431aa108e639587271c26043c39587230e4e388405583291b9a08e426a84dd1aa2010c208840f08ca111c18641518e3a0542186ce170b3a12b211cc7270e560ca46e6823920fa212211cc7270e560ca46e6810f0e561c9c862805104710b661218266847305ec297859d1c2e214c68f801f00e107660b585010a55043e393872b1c161c8c71081d919b63af441887b1004a043c11c8d8102d6013403842398e4e1cac70587231c42076466d8ebd10621ec4012810f06522ec46e641d9821e1c9c391872b155e382c71080ab0c1a07646f182391326385a11cc5d90472384c2808d810652373416c88351d760fbc2888f2308d200c46a88e1d06ea368a16ccd471c2508e611c859d0a5108e62ec884b1d760fbc288846908d600c470e8d1f0236368a0ecc72b0e4e076470b859d0471098e3048f6284731c9c391872b155e388470585d9021e076470b82391a3e11ac81183ee84731c9c39581d91c2e043c3918e0b006608e470e8e210236368c0188511104e098c6e6907d1c25098e1948d810b3a059c2de42398e4e1cac0ec8e17021e1c8c7108e0b0bb22abc350846907de20ac416886b110e08e432785b70dea0b1413191eb1b45098e39387230e562abc705810f0f9608e610d822509d2368a0ecc10f0e561c8c3938e211c161764055860d089a18cc36386bb1c3a387c0ee81d91a3d0776237802b1d7221520ecc0332282384c69d8dc11006098a087c72b0e4e2a32055c72b0e4e178c23380ab151a02ac18684670bc6177c39587230e4e13f42108aea81570c3434f853708ce043c05585e30c5a179431785bf0b921cac391860d0e4e0b6434581d90e8e36a46288e29189e38ec7ad808705620acc6e8815d04ba09dc13a821b00ba0a0469e87eb0fde266417e81df1b3607840ee82c51a4e00146aa8239030205946c282ff0366049a0ecc68b08421d1c6d88e551eb6021c15882b31bb2057412e8277043634fc5b480550fba1f8474187db03ea0c046c68061030240bc6ac8d2b0b3e0f5c0cf81d885b34a2c15882b305b2097410d87cf084200c45b489f71cb51f3e7168e3f059e077c3ee87e31d063b9414083410f9e374a428ce3108423912186c69f0a6e119c05585e30bbe18b42f2862f0b921cac391860d061a381c6d38e35059e389c04382b10566057412e821b03be1f743f18e831dca0a041a08a870f9f0bfc8bb430d8f9e1a7c29b8467021e02ac2ef862d0bca1cac39184211c1a36bc72782cf0eea1ddc15882b314ce2914107830c8f9f119c2f185df0e4e21ca34fc7270e461cac2e485e50bbe178c055810f08ce214440789990f9e1a7c94589c7084200c470990d11cb5271e7058e3f1bde0b3c11281de8f9f21cc4e384211c1a36bc3e78e4e938f381c6f583d512192146233810f0156178c2ef85e50e561c8c393885110e6271c7038deb1b4e38d41ea82cf02fa0d124e3c4211c1a36bc7278df307aa0b3c1a287690a3e29ac38a8a6490e721cc71c48518a6e119c08785e30bca172439587230c1a1c9c428928b138e10840188e131cb643444fbc4d90fca191c1fb49c79c5a382c71f8def059e08940ef87dd1d0605f41a28341052e0bfc14091771ba52146233810f0bc61c8c34fc69f10a21d1c6f6485188421d1c6fa45b58dea16d4821480982ba021a3e7c03121a114de233810f0156178c2ef85e50b921cac39187270a6d1f367b081e28a6f14dc3e68ce3084233aa3e6c43b15d638e46d38e3502fe1ddc0118b0d1db914de29b842f087638b432387cc8a6f19243238a3f0a6e1f363ba877714c63c2453345379a16339426c8b6900621f3a27ec7471c1d0c3631780870bbe1794395872305f20e84886810503020964041830d22e911ce0b38cb483cb00c40f244678c5e243a183c8ab11362dc2087c62d0c5e29d408788510e461cac2f2862d0bc602ac9348a6908ce2a2c38e8a5f060e44344f191131e79119e28b851b151e4a4c8488a84861b1cac39185e524d218bc2df860d0e4e15ac85a88a908e6465c38f4307867a26a2087c7270e461cac2ef85e315d6043c2108a9116921d1c706410f8e4e1c8c39585df0bc618bc2f2862d01562bac428870315e2043c5828aaf14e61db45848a41161628d428c89c7221a27dc1d48aaf0eda2c2c2c384c70ac20e3417c80dd09b23864186830716010c360c8864d08ce11bc55481a1228a1f3415a88090a6e13f41864aafa2e23882546cb491c15043e2f188510e461cac2f282f9021e4244317862d155e38245468cc6955f178c42887230e56179417c810f21221c9c2ef862f0c5a) (ReplayFast.packedGroup 6 0x24487463d84c228f2211c62b0b8d10763a28b5c801318f421184810c1a183c0b182c5083a09e4004854706ee0df42a687db03ae04241968509100620242178b40901310bc5928b1f09fe05f418189b490072cb46348bf7184e1ff60bd889685db182c17647f18aa214fc242811b09051f863f08b2d088231623f0c42f084e2cc23edc53f0a9a312a31ec63d00121f4659a842f18b918f60048505888a10c62168b2c884700242da43db91ce269a0afcf41166210c462c4009806e00248f5816302be13f462e415f8012058c1bb87d100be151c03081c100c60f6c210815f17790f6e0048163006e47ac0f885eb03d60ddc3e8805f0a8e01840e085510a7e090c2458505084631fc5c18bc307b62d9a282c4fd188900263e8805f0a8e1544004849883f7122476c4009883a0024043415f86ee0e041428bf516fe18f460640098fa2017c2a387450aa21d0c004815f18ba17943f885c682bf1f440308bbf00c62fdc1bb837d02be0cdc180832b12150026216800882bf107429f854d09fa16cc13c83e9171500263e8805f00c2018c02487db02be2e0c5fd8bc30a0a0974004835718550026304815d060207ec3f782fd03660022282cbc317f60ddc2a387450e820df42a687e10d861a14158861106a60cd4642851318561414181895a8fc3151c2a884a082bf1f4402f841d0aa2151c2f2815e8fb71f4402f854700c215443ed87e10fe3182c25047e186ee151c0e08b831e4e2f0a3edc37707021f4402f8063050a1d143a185c70bca07a460a8e7324651f4601b841d01051f3e21f842718b91f2e1c0836f03d607c42f582568913154429f836d05b212223e3c6e30dea216444143db88de0f6a3d8c86110020f4c1504791a062217a209c4ff08251d7e3a28ff10b621a1c349875f1e0231cc5bb8c888ebf1d1460c8b7718251a4e353869318351b8602887908dbb1d1434386a70d3a2cc45bb8b388d773164221861f0d4e3042355c61f1e0e2ec2351cbfb009e305464080eb0fe220ec6a38c5c8d3f12c45c18065090217d40688ee3011a431c5b3403d807a090c7c245b78d9e16da345c01f00422d1a327c0650fd118fe218804f204d16f623783f28b6f1d1412291bc84d7172c13545b58b6a2ca42178c3c8b6b108421d8b2c8b6710b4613452ba2222d92294c7190a1110a62948429086a30f2294cc590846310227ec42d087230f2274cd4718d112b65fc805d18b112063a287430be2171a1f7c5d309b211a41f744678bf617f45fb445d98c2180c62c44158b9e173462841d980ba076202ac05504be07621fbc5ed250d0dd63b990b086cb1e1c1aa91de861b1924326897c84730e7c0d3421789b2176437a42058c161ae431941d98bfa3d420b5c39d05520f92096c3cd2361043e2c483bf0a61033e22d8ede8013140400440bda45a245a05dc061006a13e2033c067019e33ca044c6970ff901c61808341101a01c4741884480e3203c40688851d0616d2006c41d01561c8c30687270c6600340078071008600e40448205040e02f438886c70d76085c22e863f24e23c12044c727000600340388043007202ec391872b008a0be401f801d0156183420e8633017a3c9436386bb04aa02240878d0b1a0e334416782251459043e2178df91bb61fb472b40bd817a10bc2208e44817b33e42138cf2817705fc0bb8cb28113330c2178db480e31c9c04480711c8a10cc7164089801a022401980ab0c1a107431986d50d8e00dc12a87230e5600d417c84f500061c9c94580bb017a0b341678d64817b292c516822510f902ee6fc84211bdd0226393806701750036055860d0e4e003405e8723011202ee05d80cf887638b205ec41d01561c9c3068723001a022405d84410156103430686330e4e12dc72240bb8e4e33ca044c41d0c661a1c033840f081a13542328427085e342c67c88530caa3c9435d8ca51a0e334468482270ba618dc327886d10e2221c13690a7198647ac0f782c507421bd412b86e120ed019e210842f19c90036055860d083a18cc001872b0e461c9c006806700e21b1c35d8993084237bc71e808907a605f42108def18aa315c71f8873017647ac84582c515120d1402e8f1501d502ee9458225059e28bc3af8a4480e3109c4284067801a02ac306872700ce10743198e2d086621444c986bb205e37e402f80631a820a246ed825f120d019e00680ab0c1a107431987230e4e38b472d8d2d0bb210cc26c802b10a2264c36386bb1bf2394c72b885508de0fdc437400d883a019c03880ab081e1c9c83c86a3010e45046ed8d41009201846c7800306021c9c69680ab0e46057472d800d03e236d40148364801b057426a82c50212356c067800c80e3019c20e80ab081a103c30686330e561c9c429848100e236d427491eb05b21b748ae808680e3107403380ab081a120400187230e4e01c410d90790d46021c6ed8e5b1ca601840ae85d3059e363c0ef83011dd901c620e88530156103c391808722821f447e28fba80cf10742138ff300061cac306872700ce36440b6850100e20bfc8bb913880e31c9c391872b015601c46c88e5f0006016c63c8c7b0682203c40689991d061f1c420812d1bba001484590d102c101c616281f10d55019e055840d0c1a12dc319400381561cac3068727021e000c20e863300e2019c66d8e13084e385c4c986031fae)) (q (ReplayFast.packedGroup 6 0x7ae12187db03d63a4c05941e98e8a232a03ac5511efd00be1eb87f1001200bc62081e917323dc41948c450bf6105403a8b5b0236312434d861f10ba21847988801048a3034150883705ce16ec3dc821b053a09746a390651dfa2fd2150cc0d06de0ddc2ec8c24848b00bc03a8b5b023631240f48b9900820f5c3f882430d66127a03ac02f065231140f48b991ee2314402083d718821fc41228c0d00ea3124236869b14fe1d1c62b86c124c1091604b8329005e07a45cc8f7100820f5c00482910f960b9c122821b044e1f546244245984a31446208c450bf61a9c3d8906883d30f5c01787f100121d141b7853f01ba07a4624811b0bd6198432d8b5b035e086c1228c0d082e311493086870d6a315c1508741033e2792150c76d1ea60a820f4c0dd07ae00bc62087f100121d143a187410c820ca462285fb0b961a6c30f885d08a229b453a864d08da28c45ad82430db607a44368f5f18a6104c5fa41e9801214fc2a685ef03d213dc42a8c5088a30ca422844139e623a0c6de82630e0e1c2442c864515010ca61eb81ef8bca1d143a185c70173182c930402f87ae1fc400487450e860ca401785e5017211a42118a6c817300bc2f280b901ba0f5c00481ef229e1d0c38087230e620b1463b8c2909b621c20f7c0dd0e8a1d0c29f854d09ee31d42118790805f0ca405c802f01ba0f5c3f880090a7e15340f785ef09ee104c2fd85bd18ea137c53c86471da916f67908ead1059104e6368c8308d2137c53c41ef8652175405c802f07ae1fc400487450e861d040f7841318da11a454083f314fe190c2e388270d1a17d47418c8110b23d7c3088bfb190a1c146de441383de0ca41eb87f1082611a434d8a7e88270ca42ea83d700121ebc4408b63082616f23d7c1ef06520f5c0048c130d3a113c53a41ef8172002434387af0d0e0ca42ea80b9005e0f5c3f880090e8631b42348a6d07e6114c415803710d607bc10d90391fb63202194c0b907ae1fc40048745065231c42f5865b0d0e105c63687af8bf640b220bc7450e861eba194c0b901ba0f5c00487450e86453c20b85ef09b60ca453747af8c4e171a20bc0b901ba453c1eb8009082e186422784db14dd105e05c80dd229e0f5c3f88009082e204c26f8a6f089e1ebc3a28743023617ac5b385c70c52196a20bc0dd06de14fc04b846b035e29e44ed84df01d203946418a4913420d5c20b47559ebe4982209cebb10be1d5205cc53f0a9a02e47b884ef082520b62fd869b1fb1204e646811b16e51f6e1218fb48f231364537449f87ae1fc40048881048617942298a6d0c9a28c2209c413093e02e2359c1eb1f6a0404059449f87ae1fc424f8c711ee231d400484d914de29e422786470c622a122ecc3df07a6298c32682a08b7b00ac2de449f9ee231d42ec804100121d1408d85eb00ea196c5b188370d0e00ac24f8c6d0bf61e4430f449f86de151c1bb853f0e821b1463d83e10b4e2112209c3d70fe21d14209846908d6127c2f287af0cb61acc93047af8bca00243a2874316d6220460c85c70c1e182c5ff852d9f92322224fc7db08a30f5c227441798661d143a1837706fa17942e3860f0c1a0cb46018c9906062962209c3d70fe2002453687450e86113c2f2842281730f5c3f88009173e104c536914f017229e422884d907d22ea2209c46908d62e9408d8b4681730f5c004836f06fa453c05c85ef0bca46e45d4844f10a902e63a287430a8e153405c8509175613fc5388329a2aa171a05cc0b90a02104c5c4860906522e3a05cc7450e86151c2a684170a160ca45c7849f04c62e8441d88650171127e3a287430c1a171a20bca710b8e183422744138e861d0427d850117120ca45c7805d082e213c41d82ff10ca1c7c05c860d17410f5e004882d0bf6127c7b883d71e323bac42e8f3120ba2e242098bab0652351c5c744138bf6104a1ebc49f0bde1d0c7b8914f0e020ba41b78009173230940bb82c5105a17ec29f8e6f0f5e31247f888631dca3b4c1a283d7247e315c296872109fe314a3d7cc2506de0ddc08d85b716b6204c606449f905a17ec41880090e8614fc3a0854d09de105424f8c510c4221744318f311dca41745de87af09ba2e644218455165221546d687ad058a0b9c62984fb0a32309443683410b763e3a3d7cc510a9a14fc277800906de0df4537845510862e643d7887d18491ebe0c281711345127e41687af0bf6002443784d909b62cfc5d488431e322f1c24f885c90df20b400485fb1dae3e1a416c8310012151c29f854d188a21bc2778c8309b229bc22a882d110e210c2858bc30a022a0a443cc2b19060dbc1be8ba110fb0bdc1688a4a90df20c400487430bde3dc48a78701058a0ba443748738bde3dc4174914f0e0121be8a78c45174230ac26d8871190a1c84437487182ee13fc75787be90df30ac1b7854706ee14fc64383e30b56167c1eb8af8908701840c0921e905b1764004885117423c8c4168ed310de2f0c280884290df00dc3ce47c382da1f0a422cfb7108909c6361827090db3cc43a287430b8e18546a38bf490ab29bc3798a4690a300dc17381871097476c08c4845908a29aa424c3d514c121163b58a6690830cb479742718e8a1d0413891a490732ce42db8b22906f01046ce48318fb6203e2f287450e86108a406c74112ee199c4ba480994ee29d43338a3c8fb7) (ReplayFast.packedGroup 6 0x2dac0398b61191101ce305845680db128c3a280070e8617c43aa8007090217c4036807316461b7434b8b350c162cf2039c06d005e002403986a70d2e01fc6448c01023615240ee407f800e1204004860b18fe2fec08d854916cd01ce0178007090217d40048c190236431c5a9406d805e001c240806d00e601fc60c8c150236182c5a98b61183501fe0048007090201b4039802f0bea02e4305861118fe046c03f8f4a8173033401780070be2099c00487450e863f246448c8108463b6432c8a7480e7128c05c8b3480db0024036807303df2c8c58f8fc9167901ce017800900a203341268073003e077408d852d183107765a98fc916dd03360178bff1802046c5b08b4e80db1864017800709020024308806d00a203345ff811b00fe0862066c00700a21204308802f03ba014400480cd1761077630c80070be20024010807f0236002c5d289c5106e30ba066c0091ed101fe00385f10012007c345883703f101b600384810c22058c0048b1f168201744e28b2505d22cfc83f8624805f128c00384810bea00242a8854700da07bc0178b350d36172c59684970c263cac58f402f800e099c320838106de077412b84a3005e001c2408163008a15442a3837d0a9a1264340805f011a033403f8ee32472091623f80da83df001c25180b9090107762518007090202e425185470a7e16a4003816305b2128c24485a1206a07ec240836f0a8e0ddc1be81dd08ae485477a871b0e32487c8bf805f03820f6a0f4c61124c101b632084a3000e120403681e903de07ec314845683f32d9c5a78b7524ca2d5a0f7c0070946120405c8007094617c43a18fdb0db507a603684a3000e12040f481f905ce091422b81ee863313fc54542e78d421a3460a860b18350a86305860d0c1e325461887fd180107e600384a303f612040fc82458c1600ba0fcc06d08ad07a634d81e903df002453a41eb906e21e20f4c61900da128c22b41dd800e17c4022853f0a9a2e4204ec83709e500be2519260805717f435386aa804b098420a4007805601b400384a30fe200bc0048c3d004a114c04e8c6102362d7c2358a6c813b00bc61e8025000e128c015806d08a61fc4004846914d90096015802f187a009400380090e8a1d0c2f281dd18c2175423483f3105621ac0f4821b013a1a3481c41e9805e30f400381dd18c211a40158025001217541f988271d0617943a287430dd2171c306860f07c231a45fb8c670c0e0ba4613402b800e128c0f7802a83bb00bc61e85e5000e128c3f880090e8a1d0c3a0811b03d20a845af86c518ca11ac63585c70c1a18a418c8c68813b319430585c68057001c0178009187a2cb462e802b18c211a434d809d16be40847e8409f8aa2151c794409d813a00dc00384a30fe214fc0f5409d800e00bc61e8c5d0056318401b84a30fe200241b7853f1822027c5af81dd17ee12345c0805f0139077600384a324c2001c2518244813f1a6c2e781dd0ffe0ca463281f9170100ae0178c3d0b9e001c25187f10012046c0f482e716be1a1c10d802b08d63f444158ebb0f6e217c04f8b81065207e463285f70c350ca62338b9a809b01341f7409d811a3de403f801b01e639ba026cebb10be421a003c04d0652001c0178c5d013a0f5c63387470e6631aa1f0c5f50c1618346328c690c6e1b8c42c409d805e203c2f280090e8a1d0c2e38079984e0ddc1be860d0c1e31a44208bf6809b00bc61e809d065201e4003804d0d3a1a6434385cb005e002429f87410a9a2cb46328c6b182200dc1388bf708ce0f8461383d707ba1e74277878d177e21442cb81670b362e721f0cff71dd62efc0298b9c809b00bc004853f0a9a013463285b110be3aec3e48b9d1ee2319c27784d9150a29bc1b783770e821b0c35f84c318d60f84422404d800e172c0178009165a013475d885f0c3617e4233879918d101e604e86190652001c017800900da319403c83e707ae319c29f854d08aa13bc26c8b050e8e1afc63543e7805e3194036861900120dbc1bb8c2708aa29d436186bf18220f844248c6a80f3009400385cb005e00243a287410d0e1a74608827117ee119c02783e7184e01e463486110d0a09740bf89b087cf00bc00483d70826319a1ebc74310e507c637185b8813b002419480070d12246425d890e80ef0f4c486404d805e30f4004853f0a9a0fa4633903f173a13bc4284007805e30f4630811b16be00ac20b8c5d0b6e30440268c650d2a001c5969247043617ac01b81f100120dbc1bb874120aa217c4308ebb10020f9c5aa8465170207a402f86cb247601fc63584c3108a0d4c1f0404d800e2cb4923821b02362d7c015841718ba173c00486b703d211941f3882b1d761edc42f809f170207e406f8bf6800f046c5af802b082e31742db8c110bd600243a1800720aa319435b81e90f1e11945fb83e71eaa2ec2003c5cf02362d7c015800910be219475d87b506660f5c1fa807700e6086c26a815d000e013404e8bbf033a03948eb8b9c882f16dc608811b16be17ac0048745083a1b1c23291bd0436105c596845117ee12cc4484451809e2ec43d487a70f6a3a0c04f80eb1702124c632441780120e041bb8741006e11347eb82ed18ca0a1c4044415809e3d72209c5111d5a3c621ebc0090faa0b9c00e8540865300bc62c42e78e8a496a150c745164109162a885471699))))) (q (q (q (ReplayFast.packedGroup 6 0x3b601990d4819b0c5c3dd40b98bb600c43e68216813b039c07189dc81132cdc525408580c636da03fc051004621da039c5d10c3d01be1cf90bc809f0e5c324855b0e9d0116278901309e5008622585e30f35007e31c91f70cb5002601883f4800f15342a387430e8a002400382670be2120400f8021009e30a402284d504f216842448c13106231b40378f5f0c2a3164639913518ee142434a831880df2fe462c84ad207a213463b861118e50116010801f009e30a400384810bea058c16280090a8e0ddc1be854d008a31b4306860f18b231dc284832d095a1f0c3df8871178205fc5cf8bc516610116010801f009e30a40038481001201147b88b9f02ee01bc63986130c22316425687bf18ed01be00f8021009e30a40228f71173e05dc30c8007090217d40b182c50be2099c00487410cca01bc609875f10c63b9476983450a5e0f441ea859718f61e3437f90370b4101be00f8021009e30a40228f71173e05dc0038163058a002416c836d16c631c45f1885f0f82067c07640458042007c00384810bea002463a9069003e008400480070902058c1628c750b9a0114639836f009e0df417b8619185217d442f885d110a3cc437a86e318ee185462c8bf9095a1f0c74b886904c62f0417f8c1309f62f1422b81fa809f007c010800702c60b1424085f104ce002429f854d05d220dc63a84f3173e168426e8489182620c463685cd008a31cc34a903706ae05c44e540458c26184462c84ad009e31da010c00702c600842f88045233d008600380210be220dc29f854d09e601147704021800e008402285f11dc10086003848102c60b1400484d500421124223806f164a30ac6198c270b9a01440278c350c2a2fcc31f885680df001c01083f9088e11241b7816306fa0bdc07e81091f16135424085f5001201bc308861500e601fc0428b3f165a2cf458f85cd0f8612c458c864f162d02163a0817f134226ac4c6871b0e321cfc1cc899b134a1d9c36b8c6f245226a203fc00709021854308836f02c60df417b85f500122cd462e8c8117f61f0c34f8bc280e7001c240806f0c2a184401084470892002403986a3166901ce00380210892120403786150c2217d42f8800900e61d7c42e8e8300fe2fdc6328ba7182101fe00384810bea0024370407383de2cb2037c0070042111c0374025968213fc5964021800e058c1b7837d05ee042424085f104ce00241c0837f04fa095c0438073004a021477a800704ce0dfc1c0836f0be209f412b80870522002492b80210dae001c240861104ce0dfc1c0836f0be209f412b8291001220e403f8b3c810b0dbc1be82f70212021c0128c2f1dea1cfc30886d7186201fe3448a7480e7001c0b1836f06fa0bdc084826706fe0e042f8827d04ae021c24085f5058a0024305860d0daa01cc5928c27185e30c461a86371b5a20d461985d303e101ce1be83770c1a183c196874100e60a8452b899f10120cf41518a6080e7151c2a68509163e2d04596830309fe2ba2012c36f06fa0bdc0848c2b24ae2cd2010cb4310721d1c59f401f800e120400f84a303d1007e00f802500421864003806f9dea058a00fc025003e001c2f8853f0a9a0fa404e40258946001c2f887450e861d54012406d98ca13fc64a402f982213fc60f4025894649842a380070be2153424086110a12128c2d08489004218640178267004a01cc0378f71106e1cea012c0070be2007c2408611094616842448021005e17d40b182c504ce00243a1806d07d202147ed802480e7151c003801f0a9a142425185a10912008430c802f04ce00241bb837d09ae137403983e9065a1cf43b3808500fe19646308c2f17fe40f40054085982230245f8903d183d01fe3a086a71516297c5498c6f1d521d22037cb9d17262e940378baa80e7319c6468c1d193201be32c86a7063101b60368c8d183a1964012406d8b9a01b435380250c36196442e8c6117fe002c798805d200501b66088bf1183e0174027c6e320063dd437a40258d4e2a12010c01f005e001c24081630be2099c2a383770a7e1534010844b18fe317408d836d16ce00941f48837047e320c2798ba10b42137432c804f00da1844642850909fe067c4fd406d97f630541c08377050e320434b8261157d013e25187450e861d52012c01f000e0084225802f18fe0db460a8c5d094612042f880090e8a1d0c615804f0eaa2fea010c01f000e058c0228279004a128c2a8854700da0424010406d86de0df437f82f6809f40f47e48c850c223202012c00704f23b6400f85f10a9a0fa40f540219e52021200fc02f000e17c4036801f106e013c0378007090217d40048c6118ba2e741b6860b0c1e00846088c65004a2fda037c04f000e17c400f883702c60ba4036802f094612042fa8267043600243a2874318c2319c5ce836d0b9a008460886a700561aec5fb886110ca3d7c400833318ca0a745aa806f04ba2e045df831d21d9013e0368b2c803f01b4596807300da001c133821b090217c400487450e86007c3078f5f18ba30446138c650d261ec4780401f80e601b400382670436120400f8c5d18222fdc305804f0112319200fc07300da00bc00384810bea0024630811b16be30446138bf7003e1a9c20a804f138a0984634861118c901ce036802f000e0db4630406d805e128c003848100da07ec16c836d1672) (q (ReplayFast.packedGroup 6 0x40119065165901ce8318c7118b21a742fd807280ff31b463f8b3518ba175c215807e813f0a4402687450bd2197435a926080eb0a4402680070e8a01d42f488750cba1a1c35a809f02c22c745ee8b4b16c22fa204fc22316ce2c4c1888b5e80eb0a4400380750102027c5f28c7f0d92318204fc08100aa00fc00382250d422f845ee80511d4502060038b1d044a2ce203ac41718e10156003805502ae2f9202ac22504462daa026c00707020dbc128887507dd007e0b98007003e2f846368c450bba013410d8055166a10dc03f8c5c80ab0e04148836f000e094410d8be10bba00c48e78bfb03c21f7462e841f20f901360b9801f188a31b42198173003e31140038be118da0134004874500ea320402a866108ca3be44158815095d01560b9853f0a9a179c02a40758e8a14fc2a686b510f6472402ad11d0f22320a00fc04d052200240038745003e0584620803100aa31cc2fb869500ea10a41fa84650cc2179c2098c7480eb001c0b08c410062086c77f899910be10a482a40559882001c0b087450d6a0154598843d00ea086c32f91c908ca31d477c8ebb10be18943948c7680eb10f435a800702c200c43a2889d1dfe11943f2865b105e179c75e8c7480ab01d400383810aa20dbc29f8080803f01340048055003d02062428b2680eb027c03a803306fa153404690990101015621a85470a7e16a47dc402b80760a0a00fc6a7000e2f642e8801f0436088c5ad81d917ea01545948443004600aa02acbf5000e2f642e8836f0a7e00cc214805516fe017c0408f9f030e39ba0ecc00717b2007c1118b5b03b2473c59441d98886243a00fc00717b21a9c00f8b290886008c8518efe803f0e04148836f000e07941288bd90ba21a9c00f8c4d239e2fd45d18c3c803f0e04148836f000e094401986b5003e41e40ec401f8066151c1bb8741003e3ec402f808124423e220eccbf5000e2f642e8825d187a10a40ec41e5885228c2026c173009a3114214800717b23124112838105220dbc1298a30809b14fc2a88483052205cc004800703ca175413185f3044e09b434e804d02c2105c0189124809b09b4003843504c201345f5426d800e0e04148836f04a62f84636822508d22a9420f8c5c844f1d143a1822684c71cbc00442618d3a17540188225224d07966388c7f086a1cbc63f80070e8a1d0c2f98c8d03ca089e2fa85c683cb001c5f28031082505ce399800882af089c5a540eb946203ac112863d17fd03ae2a6853f09de001c5e6841d04c22af2042c00707020dbc129854d0a8e142460d8b3d00da016c2178aa680b7001c5f48225191100260ab8c8718d605cc2a3854d00121cac02d8509010a10bc2108b430fe6315a042cbcb193a0ddc1be84b103c900260ab8c8718d605cc004805b8e5613fc64e400982ae321c635817314e2002464b860100b620f43488085180e01740fb80eb1842085e12e85510a8e1d0440486d5092d02162a3854d1066142a02dc2630832301c02d8833179500265388157190e31ac0b9800717de1d143a185470a9a182c39885c7193617242f18c57064e2ebc004883504c6301c41980850a6e144a004c0311d76266400486f303c5055e635800717de174421681570e1a32720abc217192e31ac0b9842d0bf6001c5f785d10e4a188464d885f10ba26647988bbb20ba37045d78bcb170e060c068832100ca1fa40ab8c0709f61e643d68b42842f31ac21685fb02e61d0c3a08217180e184c136831f0f321c9438f8b43193613ec3d68feb10ad09b6635842d0a8e153464e850920cd085e216800717de174402e82171efa327210bc05d000e2fbc21685fb0ba2037c74b885d05fe3cc425641e5980e0cd41848a5a82f31b8c2ed8217111218b41368add0c9207920b9cc3904fe2d0c0b98c8718d6001c0bc8bee82e7130c39c84c3193a09fc5a18c3902fe001c5f780230e8a1d0c2f085c70c1e31ac0b98c0689871d143a1860d0156171a0bcc17917f912c63a28743085a10846438c570c1e178c2e344ad8c221d0c3a0871f09f61064216800d190d09fe2588c071872151c1bb837d095a017c0308b8717960cac0e0827e895b30e40038bef06de14fc1be902f095a020a258cc39000e2fbc1b7853f06fa473c83c84ad96f200d45d782f3035e0b340cf89d68957018427c44a581aa3a741b38e6e893f0e6404d887e813b183429b863281130274044448d80263f2a228c3bb08a112261a38ef2890315e47bb4471877e05aa229c76b1e1511461a390be88971e1c318873c88930edc40c4447873e4282211c64b1ced10760038bd909b22faa20bc00702c2089460943ef87020fba20ac78700dd0fd62e78031211d0fce91390e887df001c12943e9873e0f7a1f0c3c107c10f9e25284a909550f863bf90c087af1de48b243d5879a0a321bac3970c92199c73c436d8dfe3fea1b2c73109e90c5e1cd8316868b0f348894333a01e191c450881708e10ca615c83c718850c761c6905886330e4c74f8ef6862f0ae41a382f685d30ae41a383bb06550b9e1df90de85b3226c77b42a1878e2db214ec57906e909f62b584b51e39095e24985ac849b0a8c750423f8e021cfa10cc5830a15080e1df820283f716240fcc56d0b5507c629c8e6e83df0e7442d41eb885e111421d8e2483d316342aa41dd884210b4670411b887233a207ec39b06c9) (ReplayFast.packedGroup 6 0xdbc1bb8853228209642a940858a8e0ddc298853f0e8216a43c680871c36021205cc54706ee14fc396854d0bc600e420784f3017614c46d2837d000e0dbc17a874502ae19542d48e71010b3d14527407986fa007c004802f0da6008c39380050e5a01b4003836f05ea14fc2a684ef14960df41bb832d000e0dbc17a807909b230cc60181ed193101e61be8377065a30945fa81ed18a501b6003837d06de0bd41c085510a8e0ddc29f854d0c1e473c8bb81750c66096419785e3017613bc24581e51da201546248b6b00da1364646406d953627d404d8ad680ab015458d8a9880ab19343248ad88047007c004802f0da60014003836f0a7e0df42a68023164a2c7404e872d16820bd459f82cf00aa183c0ba86331672178c2778b2909b205e202acb41164a0ddc1be80bd163d008e00f802f001200140038023121e10bc5ee40238da61cb404e802300aa178c10286330c1e01b403c842f184d01e62178c67059e200a036c37d06ee183c196854d0a8e14243a08a7700f229c452b870900da30d4602821702fe47c202ac54d0e5a14fc277800706fa0dbc17a8055172e314202ac5b510a900be00f802f00a9020661482cf18e9016e61282cf18a10156004800501721cb4003838106de14fc2a680550bc6177c277825300b630741138b23181a136421d8ace80b7153429f84ef000e016c042808117d62f6421d8854810b153429f84ef186605cc42a4081810208946248c8d08760b82040ca31145a0b3c21d8c5080b7001c5928b1d01022cbc59f40558e861d1410287270b8e183c313805b009a0784026838106ee183c14386270a9a151c2848741010a1f844298055147628ac51c8a370cce01b2042c6270c1e0e041bb8287147a01e4406808480b70e0410280b90e5a001c3a2855106de151c2da805b0cb6055c128847d092d016e1c08377050e001c1b78253148e089c51880eb00b505ce612843b164902e6003836f06fa02e2017c01f000a0024003836f06fa00bc05cc72d05e900be0048005003e00bc030872d0a7e153405c85e30072103c27c84f281731c9c39681730a9a14fc27782230172098c13083d31865098e1e98c2484c31364567842107a6309a05cc00717a2307460f8c0d0dc602e2111c54d0a7e13bc1bb836f07be2b2c1bb836f07be2b1c2a3854d0a12145c566421b84a648ca017c0090e5a00140b9837706de0f7c2a3853f0e82153439382230a1a1e342d4826109de086c0178ac7159a145c565402f805e098a10dc54d0a8e14341be8377065e30245db821b183d098e56f800707020dbc25a829904c6094c54e402f8a9a1cb429f84ef000e0e041b7802f096a098c129826d0532253a136ca970a2e2a6a131c74516b10986429804d0c06015448f41738e5a079401a872709561cb41bb837d065e05cc2a685470a1a0df41bb832f044e0dbc1ef800704c609845d98bcd1b660f4c7fe8ae684c715342a3850d06fa0ddc1978bb917e6420c61a42618a9a151c28682cf178e300c64c83d30602140c5734227800e30245e882cf1839088e2a385510d721b4424b421b860a140c56241e5800e07945ea8beb05a22e320f2cf3f059e0b4c5ca41e18bbe055a02ac00700aa2f445a98229183105ce307917682bf0c1460241578d8a197205ec32d03d9007e00f87d1121d007e0438005003e31b40038be118560dbc2a3853f06fa02f40c082f3174216a4166859d0f9e2b4205ec547121e001400f8c6d000e2f84615836f0a7e0df405e8c450b52062c2ce89b305ea320c167894c817b10cc636401f98ba001c5f08c2b06de14fc1be854d003e06041798ba11cde0b3405e8c4509e2108426d8ace817b2e840038be107020dbc01c860300fe31fc23d8b6704b2067c11489e6803f31740038be118560dbc2a3837706fa15345e1850b0316243c2808035084241e4622832b17f626cc18082f519060b3c56240058012001c2a3853f0a9a05cc0028be1003e2cd462e80871d62061c5e1850b0e5e0d5c5d08501190613cc16984dd15b5007e3948c8518ba001c5f080231605001682d8005017a0a4400f800902ae057c39781d9086213f423380070072180c2168bdd17ee318434e861d10be21744cc8e830f663fbc5af8b8108f63e120afc04d09f9055e00280bd00121cbc39481d902ae2174798815f09d230120afc54d0a8e14240af854d0a8e1424003815710be21744cc8e8320ce2f745fb87b31fde3f745af8b81177e00cc02f8eb482bf419c59640bd803e02f4093c505121d01ce216890e800b001403940bd817a13f448740bd80c60fc2039c90f085a3042002c009003e02f403983dd0dae1ca40af85fd121e1114218808702ba06140c382b10566097410d81e50fd61fbc4cc82fd03c2000400e8005005a45045d58b8916f606cc184812683cb0a040fb8059177d057e00f890f085a11145fb8b2d00c60fc427e40bd921e001c2168bdc80e71cbc0ec401f921e05cc00f87cf18d9007e004801f00e60f742a3837702be10a40f280391d9e14c405e41e58a8e14fc2d441d9800e17442e68bea82af037c31085f91809027e21f890e80e710fc609401f80e615442a38f29003e3f94039407f8a7e15343114075887e2fe2039c01f02e600240038075013e01cc0b08dc317c22f9458e8bdd00a2219c00e8ea280e701fc0af807310be21744cc8f311dfe))) (q (q (ReplayFast.packedGroup 6 0xdc4752446783ce020a22ec585096a41b2221cd7909fe35fa21ec63923a901d6019805f1ef2311c8c3407180ea01c221bc60d0156264a0f1c2d322d2078a21ac5e70c76171a218c96511c2071447d442b84a6152c7624429834e06a41b3841f8a7214c220ec4ff1bf1106638a9052882f0edc7404269841a09a2207ce9b0f190fc637b83f087eb13242c5852887e315c47648e7a87df1e1445441f183e214c21ebc4cb019d0f4e05591e486f719343a5430986960c22129c56f04a50d8e2b2849e85cf0e6c17341dd885e07721a1c33b23e90d063b78480865f15a40ef4053806a014a195c39d23b90ca61dd8488864f15a46ff432186960ca2127c581049d01663be8058845317948f4404f8eea013a104c229041109961d8826483ff0f0c0ff431f871e47ba188d07122f50c261e1901a860b15f46a14303a47a4252180c3a324b9084e7ed821285770dec15d42fd86ae4852170c4c924e90a0608f927484ff0f043bf828c84cf4244133836c834b06940c74271856e3e0a136c13b0a1d09ae3b58c6e84af1df405a82571d3504ae15b812a84c7156c1eb42618af21d6a129c4bf20bd08c625c8f92844f05c40bd817d195508962c28c90844705c40bd8167194d086e0bd817d14f5085e45088a50ff21e94118836107b108161f6833283ef15b494141ed8b0a22520f2c569216907866b68d6883bf161425c85a683b30c344938647125905e60ee8cdc815f005400780ae82eb162c5c2417386da3b64848415f85720d2417b415799221c02093c5870e2a270c85a408187920202087c56d216903ae1498f3481bf1d9c80240b9873e15b435480b91cdd030e2c980bd9cfa464c64740b9821e00ac753408b841e028406190e6810b0d5c0c540818b123e74141853080ff12e42d6407b8ada22a203cc67f181501d63b4877714d501c6534876d152501b603e807a80570234015405b9cfa0d9c0d640598e2e1d82026c6e709c61c02017c5830e1500a67a7889480471634607402186963bca00fce9112c5002601c840a800b427419782008003243c00f84fd0012001400f800100461bc4003837d06de0bd4222842d087e2f740108b2d18b2180c630802918ca17dc135885f1332366c8e78b5e8053001c5ee82710d7e304402682250d3a2a7a011c5b3088a10c4216843f0052008c22e84fc805310b43a2874309fa319c63285ed1ebd008e21680070bee13f46338bdd13662e741358edb1e35000600f81270002002401486d7000a007c4878429007200bc05d89b30106001c02f8023210900be01c8363010d00a60028007003e0024000890f005202ec030837706de0f7c343805900b600bc1e98bd117e22e4c2e885fd22463c6a02dc00706fa0dbc179837714aa2914196872103c901661b7853f1cde001c1be800505e60ddc1ef801f00121d0402c8a6b148a27640f283930ace1bc43a687851132299c73a911103a231bc4ce911314c9016617f836f0a7e39bc003837d05e60ddc1ef802f0672275c3c281d314b900be604843f0872098c1f88c2880530ddc1b783df06fa0cac4858029181210fc0178c28805300a40178075060210fc5e0402f800e0e041b783770d7e1b2c143821a80532fc41808bb68003007c00280090e82000401485d1005e02ec3908059180a2fcc5c785f91e3605dc77589991dd22fd442f83d1007201fc310878d096a01d202cc0590b66243a02cc02f017600a402c890f085a2e7202cc5d11e3605dc16687e313323b9442f834101be0c0c216872118d100be014802f17e62ed40b68059171e26cc5a88bf480b33c6c16687e31dca0d04390815e805f0ddc1be832b005200bc5dc8059172a1c846d08c3480b326cc5a88c24805f00bc02c8b8913662d445de40599e3605dc16687e31dca0d043908303179100be2e885470e8215340b6830100b241ac7d48b7d0fd61fbc21f89991dca3c6c1a183d10f1a1c84286802f007226cc03f84b5173d00be8408c528053001c5e685fd17aa15442a3853f0e8215340148bb301762e340bb8eeb17b200e403f872117da0c0c01787ef1b7a2f6a017cee500b60d0a014c5fd000e0c0402c8fa917b226cc5c6888f0e42140c5f64001803e001400385510a8e14fc2a681d900022f545e6802f03ca02ec5d9805900522df2017c00717aa2f340178bb302da0c047fc402f800e2fac1be836f05ea15442a3853f0a9a02ec2798b8d09ba2b3c014c42d17b50006002801f005e02ec0f280290002300c26e8b8e805314fc2a6837d017613cc0f2800706de0bd40368ace8003007c2fe8005005e0764003837d06de0bd43a0806d01be2b54569885f10ba266474181e303be00a41cb8649000207dc74b90b9041a199c04587f480db001c1be836f05ea0e0429f854d09fa10fc216803918b2319c796860303023184279807f173a11ec26e8b5f04b23e9202dc3d104fa1e32017c005003e243c011c5470a9a142c1bb837d0656001c1b782f50b660084216817d18ce2fdc5df80710602145c5624021885a02e200fc0050012007c01786d300461cb4393806d00f2021405c890f084e108402d8021010102e663382cf184d02160038bdd121e109c210816117b20086301802080f3001400f802f00121b4c011872d0e4e01b4003837d06de0bd429f854d00f2178c01c840f09e602ec05c8085004300e401080070702) (ReplayFast.packedGroup 6 0x39a4394814a81b704d400d40918082024406d85b503de10ac3b7827f249d07be0f7876b249d16d606d80911e8e09fc2d844cf8ed61dd4514442b9202072c466437791e2072c45e40db8082036c3b142a5918e072c47d41b5917e072c47940db8122186c06d80911c3639c413f8f47036a189c4c241b58082024470d827f1e8e0a9493d835906ee24c44a08ef7077206d4451437781220d640208e1b04fe3d1c152927b0c360ed41bb81b51162228c8758ef712a106d614080910c361f64290890f036a02840a54281826a03cc0c541b58c3608e424080f30a7614f40a58211012a02dc14081b486ef0ed4020927b129e262c77b88991cea31f43ad87030cca3dbc08e8fc1029614ec26791d8854b23f447888f31206187c480416b9ee60e120a5c01b00da43f2048c0910ef202443b3810d12da008c3ba867712d502460208a0301ae036c0208a0301221c5406b8e6909863dbc29d801b01421202048c091008239c40a581cd11f6240c47888f312020e2414b84a920f50596734801a829702440208a03074a06ac49a8967128a23dc4b6896b0a6a43aa048c04114060e940d58d6b012225b40e689028123052c0e683af11fa0244479414b926a259c4a288f7076a024207ac0d701b73a4c07a90e50a76028400d80bf827e49d2048c5791dee22642908e75011e243a020c1970b1e053421583a51ce202441e4820f1cfa14c405f9119014a46440d38481008214fc1288259070a0a943de8164812310ac06d83bf06ee1d9c0b5814b012216c63b5877513150dde682858f017a0ddc2d88203029a09fc4c28961025616d44a845b18a6e233a1bbc3770b1e080c73880bd0b6216d42918627927625e44a58983072648a41a0455992ae04ac4a443779a0a22e20ddc76b0eea27420a5c5b50405036e31380db0ece052c0ea877307aa233a0a5c767021a0f544b6410d8ea618da06dc627085639c431c81d5118e156406d814d11820e942c78e7d03760ddc1b9814502962324307801b014a46440d388bf0de6037415b83392031036e2da88bf021a232473888c70ab20534460833901b504361d285710902043473740db829a230415b83a50b1e1bcc80c80dd1cde069c29d80a1014a0c6c88c80db06e214c231cc8c30c7205344a9858f1cfa06ec1bb837312ce183c88c91910256251231cc14d12a6230c1d280c70b6a323c4a2896702570cec095437799160dda047c4bb011d16d607c85b48c6f1de43b5896c8c530ce448546278856035c23f44cf811a120223fd11306e2445409d80c1026e13a487b442b8856490222fc4bb099d10ae68288d304a7074445c41f1806a212a056d12d04a610ac056845e8373029400d40c58792083c1d280d703e206e4062847f234639f20f8c13101e607c2306c3bf0bd71e1c86045d78df61c4c03c860c886f1ce439f843701390936151820f073a093412885eb106e175a312c56d01ae0e946238e6f002a13a2311c1ab0cee1dec1b38f6681af0e9406b462186b234da22ccfab11250ff68ab84b307fa01f422c461f868214d67548ef6848b028429d8245026d028e2c985350ae60a0c80880a300b512ae1d08197057204e41e29117228e48e4255424186b21dfc4ef4237846e09041c2461d8202062a30dc0ff014a08e230cc7891a610b063a182c0810315b404046138ac21bcc3a846119eca1e547bd460f88c64682306c72120a5182e3bc8afc8c0f0edc3cb4603a32a19d226bc4d70e9918061e0877f21bd17ee2bc8775216d14de3bf8536840343b41008069208917de33390b68beb114493c83288be319243fb441fa3223a4c87281010a76028423f841f06e2036c09b45e58f0a32f22eec1a90a91028e051847e8bb31df475f45d782c613d22eac2a306aa3db22e9c1750001173e2f68408862f1bfc18b45cd8e321c3c2e3449d9fb612722e5c45b203d172622d84b3231116de2c585290a1e44048ec44ad877e163c2db8202827b04f40d4410d821a0ddc01584ac8b7b140c71541c18b1e44640e045b9877e0d64942915689971bfc88341a98146029c00d4093811a06248a680330035023e3ac875b0e061994265404d8b1e365c2648571032a024c73d8e6f09e206a437d836706de10040268531011e4462049c58f099204341bb8093223212b21bbc58f099215c40ca81bb1cfa016c88c837720ad0fee907844f07f63f6a141c0c105050d7e5e7845b096e1d0c00082530ca20fe41af45b7805614c22dad191063516ce04985488b631e1c154908c8b4f04ec08080848b373c2c1498e9481f313440a280f92065154e3388022899b0efc8ab41b9879203140dc40cf819e133418d45499d923a2a05ec39f077e02f22a0c78705cd14de17380908a5f145c487452d8b063f9a288d11920291416000855489fb0f348ab44f9881a0c9a27bc4a31e3902061d287d3014239bc052808089d303cc09b44df8ada0e943e9802b1cdd133e93a90e322d6133c26886b924363f6c201831a89b314ec93a44d78de21d3c32090168997411c8c444c38e2a3f0222fc45f1d8d12c63238b70895f15a494144ad8b1e3daa255c2b9069646e438890be894b1bc48cd449f8b161c2a02ec05d0842400c7fa8bd688f311e491e448987164a02141c59308b615cc18d848906ee0dbc29882831cdd12260ca84a50aa9120e28184ff1af112061d281ac88fb)) (q (ReplayFast.packedGroup 6 0x66408c42038a3a24520ddc451065212340348f97238104ae28e804d122903ee1c58389123d01360268ec3025603ec45b412b81f601340e6812b04061d9c0dd89bf0ede0f2c4e041bb809a0ef43b3828d0375080e0268683140604ac07d80411176239c466924f073e013c44c8e7521d231f4332870303a33f0429d854b08bd05463268a1081f701040e58a0311ce0e7c92584c9146603ec7e0927523a20542095c04d11ce105450140bd91a2026c477404d809a09fc09581d1017a24e20e8c12b12fd02f6095804d054a231c10180b7029a163c2bc81d111c2166c05e820d12f21dac2ac854112fa0594134c295082d04ae095804d06ee22f42c786a1017a148c49d412b825601341f88529040602dc4678041119a0d0445787fb04d222ea294d24f0ed615e41f8812b008222ec359842a87e30134095852907e21adc2c780bd24991ade3b585790b1e02f402081d90d6e12a473b89048d6f148c4c143f1a49e1dac0e5812b008210ac1f888ee8a5304ac294424f816e093a294c529119e15e402088bb072e19b446646b38952108a294c1d111ce053446d804111d2235447583b10cce0a542fd43f18952199c1f8412b8a52013435988bd039623c44a0858f029a02f43b58933127604ac35ac54112611ace45e86a183a2235a294c6a10a521dac46745298d4201343c3876305ce05342c780410a5222ec10683971e16233c46088bf116a22641db82b703220b8a350c04d0ec605342c786a10a5302f429492588d43074402686a10a4e237a355c76b0eea2b0a350c6a10a5345b425d852922b11a8638e834f08951a7e785892c8d373c2c508469391d6026c497466d8ed248aa04acf73012901d603a8fd489d303fc27443d58eee0f52334c3a50d25038e1c880e28c3b0d4c30e41b58a8e06d2134c29504d10f5e3a183d68c7f0eb431f45538ef6154a300c39b0c0119862c59040842f0e2c10b46438eee19a2014c5690051009e2c280268113057404444138872104a2cdc041124d0f56323921083ab1c74330404d940601340ea88bd2236053402681d50756010446088bb118e1de4785849711320ce41ea8e75117e233c1a08c5f0af22334047925881d70e2c0754497871a166a026c04d14050fc61cb82951e190136461911b0a4e4954026896287ab05341f883d488bf42a4884440f8c8e2ac20b2c97d12fe199c49c405b9cfa0dcc0b2805a88071bbc93743f1892e117c50183f10b16103c20186a70a1e14c4390837106ce474c14e44038b2e0fc424b840f0dde05143c687150805125e1f886430d361a82207c597081d0fc61f8849708bf456425d845f0a533f0c689916a892f162c1f8920f0b2e1e3438a84c30a1e13442018e9b14050fc63b3858b0d560fc48d9850b09921a7a1f8c6ab0ece065c1f884910002446c903925887e31a6c35586a1018e125c33680c122360fc492c44978b16125c2a58e6d0b5e1a6c350920f208e14a42e3872724b2447436d46a18082165c26286a08d57280c2c580410b2e3a6c73e878d06ce1acc35f84a123161aaa359c58b1cfa0d9c0208bdf09321aae23190bb2235117e318845f22b11a9e394850e8d471ca482346a187ce1a8234fc04124661a7c48646a18cbe2c441fac1d91bf50fc61fa83f08d3f075445e88c1117e485c464469b80820aaa34cc3b30d3518ae31586988d370edc499416b8dd605aa34cc7190c2d1a5e4c584a912fd1a5606d927483d31d040f445df8bbe479a349c0fb02191a4639084f28d1b162c29881450635183e1c2860f0dd61432345c53b0a7214a2344c719015618ca342c03924f919fe2dd90928a9f153c30745c38b8618ca0ccc1990f3d09563ef8254847f1b9411f467b891e15521ffc3ff08a919de7c480650a1d19c690e92450231183e2a686ed0709025600d810d01290846108860e8cc31734375914685af3aac3a840e3856e038c16b465d888a10e466f46598ef21dac3ba8afe8cab2b9457183ed15c1193e37e862d0e7d191609d91152472021222fc4bb11ca117a321c08724bd0c0e20485ed060518fe1d783a9143d18f622d84b7092d0fee25b858b0c620fec2e4445f8976162c22f9119018249b231dca230a46265231cc40108a918be01c8fc68c5300dc2f9462783324582201d1b320a60c6c249867b00f2100c126844e8c3f1eac47188c901c6252a30dc6291211053e3ca8f65034d051e0a781470035175647c852111f916d619c895886170c2c7ab43eb8a76425a185d01306150bee17d872505e506e605081b8853b0c6c2689274849b18ac31785c683df001c12c41b9814a44620dac54d0a11059629e809481b704fc06d410d814206e2048caf51dee2b22020c04101223d1207ac4c90ade30da048c0411ce203d41528091140634c43b38d3705460ef410783a504fe17543c392890e5249ec92781b5085604341dc8393201e22643eb8e750eb619942db90cc821b010473880f5054a02445018d310f0e10ac25485d5036a34dc3978767116e148c1c988fd099215c412684ef012e0fac19940f5812203d43b38d310ef204341e5896c81eb024431083a50356035c04880f503de07344b389451dee226473a81650d0625b20b2c16518f907be02088f7008203d447983a5035623f40488ef70d06226473a804101ae0244481829d02cb1c0c045c08b02973dbc0b241358036) (ReplayFast.packedGroup 6 0xa5c2cb8c5f02020104157865f035e01e43c68262835f197c2cb84c507ce494c6fd8d491bce191c26d8a2480f31c541d186ef0986448429d854b00f206bc8999108853700f4134804d00824444491896503b20abc588865f18be439408084a91a96259c04b84db06f509a601e9262846b19241cb86b6845724c4085c10b007a08ac0888e1b12760b441158111020208e447890a50c0225043b58e930ab624740a481d922660e5c1f98665231508ae47881cd126905261cd8357020217ac14d8238825b3a4c29f8101032a0d4c1cd83bb0572111c11b909e822323c40e388d6821700f41bb4005800a0ba201ec149007a042c4988111126a341448a812d0a820b1c255822b127e2504499893904d63aa4134422b846a0b1c2558541025a0efc87787671a0a24541a989ef13e227b44f9864704d622ac44d8f3322a61332088c9351a0a2454088822a829300f449882a1057600f415e8149025622f20a4c8bd0d5624fc0a4891d1ce21a820a4c941009e226473a86a1073612b40a48915059731bc49942bd8c020a8215dc03d0d6a0a820a4c1490ce90a8601e810b126909a63ba84b0847b199c100c20d04d100f601e8908820b164c1cf883f050646b201ec03d020a04b4082803d24820d5c08090e51dce13f2084c6fd00f1041601e8601007a16541e68741032e446c74d8fff23260e8c8ff80c1009a44bc0d38105054246448b19231047a0f2c57782fb0e5e30fa082c59506220d2c16540f9852a194201ec10b007a03e41ab81051a0a245408482c7099a44ec37f8515130904261df90ef1a0a24543b3854106ae0b1c266913b0de21bfc0848dc50681042628a8982820b00f4085810512da042402089150742165c3c684f303cd042632c80f9124625ac74c8340820b042c4b6876b021600f40828041122a04240f3c51512cd04261d083570212452c37f83c705fa44fc89d817306e20af425d849c820b042c32289150b2604144b2927711323a1c73a8c6f12a5041632289150a2a146c4b384cb12c503e607c83bf1a0a245473983530a8208d408282ad099a44ec37f851513f9041611a83bf21de34141a9839b0b2e0b1c255820105aa13342c98011020a44ec0f38e7d0df21bfc390872d05e6063c2ba91f905763fa424a861708690b562a08d05077e43bc3b384ab0b4e22ac44d8353099a041489d81e701521bc47f486411e6504461a983bf02121bfc61d8e891fda04448c98082858f15041df82ad1ce508d61a98e93214a0404872841f0a720b548d640f991ba0d5c08090e501f23b9c8b140f987460d5c20f881a807b042c129803d118600f4095911b046a0b1c07c8202858f00f4163911b025625ac1a088ab113639c40278922858f00f44b640f981f20b1a01ec39b06aa180c45a84ad0d5a0efc1f4839b0b2646b42989193018244bc11c803d213e459a301c3bf0256180c46946ad877e180a256c4ad009905261df8347246e0522194c8e911aa0ca41a0467391d2013c46a44ad8ae6412425681ac8ca315e4333864b0d591016339845b07ae3f6c32884052355169e1a0895f18de27fa2b3c0331f3d042e0e9926b021624c446b85a71b2e2454115c5151275042e935810b1212107c91f410b83a649ac1c6810b123e23643bc822b12a244c405189490c36125a115c779075615e405189490cda1934785894f1132228473a87f92206025c8d491051286252c1358521122a023c4a3410ba4d60f441ab810b247e429408090e51d26156c29c822b05aa39f2115d0e5012e42941b883cd1e9224bc928897f0de24922085d26b06ae159c3228915247e04048728e93012e14e4743810b0455098e0ec8e008217439404b83a3035624542ad835702161bc428a89290c9a083414991b682173d24085916284570e3491a892712ae083413588ab1d6e226c115914304c5159e852923e89e70d5c37f82fd1d0a1cfc39c82bd23c10f1e25b8593032e042484886ff0ade04442798007019e3f12187c98518de256216acfd5031d0b4602082c8858f12dc16342cb8e2e0f1a164c51512290b1e2c7920a83e7352c16682d11b3e07cc6fe4169871e0ed40b441258b020494384830e845b159c1c7809b045a3c2c44c88a305c61e8c1654221856e0e3c40f8221100a0b52116c64d013646fc7854221903a207c171889b0441082609991f282d30834324822d058e08240b4422da1c20b248e1822c8cbb004c007815a882f1b7432e84168dbb10cc21f844119c11b6e67a842d19cd1b5e021840c88a348f422842bf86a230b207bc2bf01ee402a36ac607115512161a8902a82d30a540b4438b880e12120e0c463038103ae1c580ea8da70ebc41146d1856e0ce47c146cb85724732253c09721c90f1e1e38ef3217e44ac3b240f1894e03c2364c4b90d851b1e2b690f4860b083418246c59d523eca361c5af1f791afe1c98399131d0fbe2b683ee8d73193435c8f0a8d77463478546b9a03a2282075c0eb21711ade33383f281d7208407546838b0219b2238c78b08e115662c48c908a531f9c4cd445f86d6085485d44518b42096220bce2f087633d20bcc1eb02f1105645a809b11750fc608687d287ab158c1ea43cb8b2a0f347ff919322cd078e2ed81e286533aa4027432191d61dbc47442f787363942150c71706420a8489590528247048c09088f4851b0de41b582f68333)))) (q (q (q (ReplayFast.packedGroup 6 0x42c0478985125225e449d8579071e19b44c1860d12ce125c8d485b48217145448a808f0127445409d847f002603fc04984288133028c047c099011e44c408589291d8600f40d8819112f225640bc893a8363238c085c10b011d057e3c08240811f008c047892911c606440e9894b12ce341448a8ec302bd023e04781b10a2a237468289148363008c46c88d51d86235c14991a9242e236a0bcc20d076208b20a4c29302130ce43694099804604240c881d3029244c40bc89291296259c4ac8395056e44c44ac8e9b016e1dfc77780b5052209ec3328099127505e608581498212074c047892912ce0efc68289150a3625c40a4863107f905264c28023129606440a4408f8b32074c0c880230a2a148448a814d222634148a48953074e03f44918945248624d415b8607072a1124455808f12d5057e49d91a9130a256436a830e8293260c68289151d8646a449d831f12b10426471810902170d14164410991c604248d488eb1d8600f468289151dee226473a8c6f11b504260848915021614841fd92428217042448a9113074e03f433988991cea098433285c90a42490a084c0fd2352042463788ab11363b0c77b803c820331bc455889b0ce502c63039184810b23240e588fc8047156c1628085004603d47618a028047008c16281da8047042c85282c50162008c87291d1003204041ab86cb09f62d12058c10b214a439474985390a7604041d1835702be063c0198fd5016208540c582770dde0524085815f06ae04040c5827721ca429400c818f1faa3a4c29e80850cbe0d5c884867d0d02100c14641499036499c1b8829b0509042e04282c503b64442084c95303a6236a07ec8eb03a625b2042c2c5010a03d476182c5010a03d41de839b036223bc473819506aa180407e8f6d07c6240c4808291072e19240278899114239d43fc8109122a09ac47a81bb05721c840bc820a8213013c45087f9113239d4473804d1d82025c449836104c219946cb82c501ea01340ee845b01924422042c2c503b606c41628f45020208e404b8149010a042408540859e8a052430090a5020208e474985390a760d4c1cd81b1077a3db40af82bb10360a440c7808506f23f54933828f0cca0804163826f1452257c15e8579076636ea137c3971f3508065098a0d1422283c1d985fa83b73b0c01e41b18362071c0e581cd04de076c4c892631b2e01344de41db840206c40ed83571d2614ec08084c303161b2c13b4201840209be30081db839a072c0ed88c304de076c14a8e930a76365c0d89263039a259c4b2892308a6226473a8c7d0e0614547e08914852b07344b6426f83b608060d8911083b7072c0d882c50402365c0ed80f501fa10ac92788bb11920e5c324852107e6243c332826703ba12cc064849a84cf013416441db840206c416281db004613ec15d41db8402040411c90a50292076404b8e930a7214ec1aa839b03620ef47b682bb10360a440c7808506f23f54933828f0cca099c1dc90e911563adc44d826f045e076c25282f884df166c2fd892c84cf262c497869712fe0e5c78642018362239c0e382c5040203f413380230a2a238a100c355038e15ec16288eb0ce6080446a88e907720e5c44c810b0c921f5c73a8f6d07e631f413386650e06238c290890f22420b2437781750a1e09bc2db865f052a426c23042c789462f7a15ec69b144d0a6e14786c10c9e19ba0afc1010746065415c83c30536057a15dc357020208e485291d100321b2c0ad861c856b103c556428d856a04041d191cb221a0a341b88037083641842dd917922ee0acc33c828e856b04041d182b90692472a150c4b309ad09be2c5826f23b2499a123c065238d01460288247175909de87290a5003247440ad41eb85de3a3a0ddc2b9073606ea0eec5730cc60c020bac17504ee17220bcc00705e9046e0bc81eb03ba046a14dcddf06110a56377862b0b8d09a620e8e0284c7242c637891a81eb008c01e851d11ce365c28a88c880f316fc2dd871e80472454011822b007a03d403c804108ca01340a48f4480f3098c0e383b50326119402683530736010413f8269020243942d88097052a01e44964295808208cc4824269864223a446a80f911d501e6106807884c7010413f84cf120212a493d88ef0846240a03ccf0b072e193403c410991de08cc48040f5804608ac07a8109038e09a413188e100820522134c1c704fe09a485281c700820802134c97d11c2166c253823284c70d4c1314201865223aa084c03d0ec503d6011822b007a042447d827f06a603d41318901099e175402081750b9202dc33288ef24f6080448142638f0e193c377858b1fb618f2084c023073608ac01e8597009a0d54131878707c60dc41ed91bb07f60422131c04d0b2e01041ed890111de3b0404b8233841a0a5422c804e8047008c48a40799132228417187f9056a44dc119402384d201e4115803d00461de40118263039a0134888804121ca23bc04b86b88047008c31b80231442098c47b9111076a008c62f804124ee25b44b388991cea023c290896284c725940e688fa835f0d2c8fd41098c761484293899680471bbc3bd87150aa6008c33584030b8e18b439a4079807a01e43ba860b0ece1bbc931804d06ae19640118109182d01e648a803d00f225ac0e6890080f308ac01e829b24c60734888804d06ae) (ReplayFast.packedGroup 6 0x14ac101891501ee165c295859f0046010448a83a10406079a084c109009b01340ed4109809a013c4a281cd11e501b61ea8956809b0134027911b0352308c036859f009e06a4898804d03a6236c19c83a911d2156c1c9918111ae0a5c90b904b11c6191c08488e080db013c0d48345122a013428a89671ffe04c42ca83cd23263a6c8ab80c10a36490c03681e2835301340279110809b01340d4819124d506a6027859f0352280c7658046840706ac50141a9809e167c0d48041008e280a0d4c91501ee0136027859f04061634020804d008e15cc50183cd1ffe3a6c8c98419028a06a4812820d099216ca106c59f008e0b1477884931e3d080e02789150b22080c1e681911d36464c060820d0a9208cc05382828467033c461420d809e245410181911379080e027859f1406011c76581e68323167c02d8046821b260c14c8928809b167c0268041008d013e865804f04fe080a027c8b92002043429b859f008e22f4086803d046e167c02380230d7e22ec11984150466025c0278899041a22d44638191114e23040a689150a2a146c46485cb118908de2cf80470f022332042c59f008e22ec2158233012e3b045198267010904363bf8781078204341cf810a821b167c02388e680b708dc07984e900b60054086423781ae455c1b883a5034e0914737405b8b2603fc07984e90636016a11ac5770af2273a116c631097e0fe4227406180c2054a10ac38f0de6193416b40b181624412105c23f0b861c02104ca1907aa285a100c3a105f9078e76389e108020d9431c41d189a21a520e3c6470672412a0ddc89b07a906d63b4823482eb12dc20241659eca1142095c5611f3101be2c9806e823b0e7c2564007800e08da07ac2c501e9033e0ae812a818f1da483d406f832e033a016c02d03c5011e063806f1c36011c7a2406f920a244c0b2811d0aae031c0238023235e1e1c3788175073e17ac037834d074e241c48488ed12160e5c3a6820d03263cda0bac11d02ca031c01180470a2a245413f83fb0aae0e5c8d786f10e9a226473a835908961c0c09c817518fa071c475417591a2157c47d416582ca06ec08e8919018e05d428a89151dee22641f08557004606d44838235123506d61ac82811cea0e5c1f08193073e06541de891b0b160ee463e904d241e1c0c48582c3036a0adc8944175872e031c1f08359073e155c011894f12a2192411a804f07e608ac44c8665077a39d41f48c7d0e06145448a817503a1077604b823311e106ee06381bb04fe0b220ddc023008e059409c838f0aae28240e38ef70c9223ac44c83f30fae39d43328c7d0e060b24287811f049e19820b2c04711d9057e16190ce827323cc0e388d88267040c26480b11d1503de0e680ed8a2a23f2063c047245902b609980f6811f140c48a407d86a248941e182090035011e0238ec302be02b2023c0ad184604e405683cd011e059425183e7008e040c74d910522ae3f5401f80ed06ca063a023c1390166023c0b283e7004602b41e68e9b018e0304763915700fa011a0d8c1f31bc105e601f84f50e5e27820b2c08f015a04e476182af16220592023c40109ea0bac02341658cbe165c1fa83cd22ae3a6c262849323324a1209cc08f015a04260cb859507ae0f342eb83cd02f2455a05bc13923c502b604780ad122a13242c7813b0a1502c608185711f7613c437d9272815b02b404780b1220a47440d58369227a0d9c0818e1b1d8643fc008803f0066278427a872f0e4a48cc15582688163028c056c59d120a02b405980b7021206440b283bf06b23c5c3c382a7234e00f41b4891b057e02c404d864d1a5e1b3c69940b192ae02c449c4165821202b407e81d312ca49dc44c8e7518de46a44a94161a50a1332084c0ad11c223ac22988991cea0422056c59d016e02b4047819700460d6478b8787054e469c01e836f0b2612dc202903b019e385c2438161020e3572056c0b7015a03f2084cc6f238902b6047816511ba04240568b708213023c44c8e7518de04240dd41658ab6023c0b29211015b1904056851b248505960e9808f113239d463788db0213146c743911706a2490c2a29285097e3e7c78740f99d86235a05bc0f9011e441404b8e1b016e0594084897d125a25ac35c8ec3127d042604781ab070e15dc08489270cda3b0c48e4109811e0764882809703560e1c70d85770fee3b0c8d4803d162224d4084893282cb023c8828097131624bc1198ec3128103e62c980b70aee3b0c743803d036206441c8820102ca03e4496893f0162257a07ccec3007a0e442bb808f01f219b448e40f989523b0c2c98e870d3203e432581d3126a16e40ee4165924e059449c830512ad08064c5892f020208cc4a041b191d623a446a88e10d66235a080c69312fd02de05181010aee06c41df85931d8646a473e8961016e24844af823d126507762bb8e770a3624da0d8c1b10202164c74381bb83a6254a0d8d1c502033b0c01e8101011e06c41ac84cd250a1aba0d8c1d3032203f44b58923063e24d2085c2ad07c90406047856f0b263b0c01e8101077e0d6426691930022101c0bc89e10066443c4ef92050e4227544f2810b13c5040608080fc82f3041c20384f482171c243338c93063e274a04cc3890211023e04780992262028c08581db1d8614dc49d897912b224a44b38339092d026604c8ec3007a)) (q (ReplayFast.packedGroup 6 0x13e0268085008f013401e810f009e01442b68cbd0bca028c0fb806f072626142be804681532814324864715550146028804f007a0134087856d017239740fb8cbd0bca1d9c5888ef7242e22644af85171cea45bc5764051809e00f402680510ada32f405c80a303ee259c037c1ab020644141b391d1205e455c0c7803f0e5e13d2028c04d0ada00f465e87671dee227c42388991cea158437984c709aa013c27d810f0172397405181f700a2037427085170caa31bc57940518ada32f43b381f70002028c30880b90bca2c441578dbf1cba16240ca815d1ef639bc8e88367037e06f48ab8075092200747d190ed199e37246fa8ded0c121094028404d804624f4011806f009a0e4c01e8c2313121db48d4895d056e0ce4384814904ca24ac44c8ecb015901be011804d007a18344b4404d804600f403780a9130e01344c440ad9dee2602054c0a32262029e01183ab0726261c4bd895d0eee0a5c2b181c680df01bc011898712d226243b4916f1c3622ac16c898080df008c1f08968809f016c01e404d80460a5c3b880992352257201ec03d2166008c03788fe807b01bc01e83d1058a013c08180a7021e3dec76580a9012e280415780ad1436286450580990c9228541a8804d031e082432f803303e6085a056c1031ef6025c08780a91d960e4c481890111de15f42f8404f80de013c47840a98eee1db4514404f80de029c087890311fa037c0278900814f008c47f406f80de029c05880ac814f00f41e8806f015a3b2c1578b1102063dec08780a709f625043b680991266013405440ad804624f4053c06f007a029c05680b18f0a3eb40fc85ad0a86130405840ad80de00f40538ecb07a20abc58881031ef613ec13e80a8809b040c0268f7a81530b1432f81d9003244cc8e88d39036635d40ad8351031e00cc0d840a7814e008c08183930c4626243b68ecb220a24ac04b81490d7225744bd804d86a20132053c023130e008c14b877703263b2c882892b012e05a432480ea80df0104037893b010b07dc28b893680df01042b6806f0afe0e4c042827d201a011a042c1f70a5d01be011810f122d00f602090b300790136056813d031500f6026803d11ee23c44808e1b218623f4481857d1f661da429a403d809a00f449f8935073e386c861893b12821da477b878911320d3473a82ca807b15fc0268e630079011e4c189850cda25e201ec04d072600f44b5866d008e2592027cef70afa1b12026c023072625a449e88ff130e386c2bf83e11302262437985611f661da46af404784fa008c4b440418046245a01ec10f12d9008e01e926b004500f601e923f004500f60c880230b3e011c0208915039a0f442cb852b1d9603b2011c02304a60132011c0230b3e011c7a3804d033a4902011c04f1d86013c037859f0046011c1ce90070082245401e8515058a029c489402380de167c023804f06b2010448a8515004624ec28d8161126d008e48c802300de0d64027859f008e013402089150a2a15dc1cc866d0a3625e40b0896e8047008c2cf8047008224540278515130a01bc1ac851b02c225da037c59f009a011c02089150a2a15dc1cc855d033a008c07e893512d6259c1a0866d0a3622ac4b2924311360a82027cf43009b234c054804d1d861d8a026c04f0152013405b88b8809b22e4067857320920e7c41f804d01ea06542cf806f0396008c48190d9020d01be48a845b0b160d7c08c86710ba6189a026c04d016e0134082804d01ee245401e8393077e0e7c28a806f010a030c4d7408581ee24542bb83bf073e030c4e4866d139501be01180c313990136215804d019e072c7388ec103ba23ba026c42b01ea008c45e8085008239c411a82a5009a19b41c988be809f16740548111021200f40ca859f023a08cc037852312ce013c29189670ae6167c1a18953045a0f14000859308b639f48c98e9d01821772037c0a904661a1c2cf812500de26ea092c0a909aa145448a916d136d047649a8109007a0e4c088811d1ce22c442ad859f12d60dd4491411d8af202a406789b9135a19b44df4111804625b2084ca030153042405481111d8604240548111007a0e4c162859f008e0e742ad811d1156226c77b874f11c63d1c80388e90c8e029c470411d8b3e008c4758111008e010448a826b238904462cf80470c4204442cf802311d604744708047008224542bb855b1e8e28247d988ab1136145428d88e311be0fe41b688d907260a8208ec59f008e0e740208915004623ac08e90a111b609ac28a88ab11c6226c2cf8047073a0d647a383df14120dc48fe8201027104761db8041122a15dc2cf8291055217dc50440a983220424054859d0b3e011c0848f470b3e011c7388ecb0082245408e851512f104762cf80471d96042402089150aee008c08e822b0262260c4c288fd1296191c3368667076e04b473f835d12b2049412f875c8263167c1688046823b167c0238041122a15dc01183930a2a260c4c2866d1275042646e859f008e3b2c02081e71229041e2cf88f3116e0d0c47a40a98b3e188402340a788b602a2037c45b0ae6164c0cb89bf096e05d4116903b000201bc053838a81ef341408e40b7820a033a054c56f073a0efc0cb8593099a0f5c29881070152101c05b848b229e08ea027c35f1229013606788cf004701342cf810900460e8402785970082) (ReplayFast.packedGroup 6 0x35342168d4e816b01040cb9053016a141c45984910b4a07a2056c0410d9205347618197070a1174075858f003e021c1ad82db05ba4a1c45984bd056202b4399872b01e102b608d80ed015903c64e185aa81db0c0c58840eba22a03ac09d818d031600d406081d1026d03ae13687290276037e02084d9115103762c08fb281b7036c220843f084e33a206dc6db088a10bc72040d789063842067c4ff0a02364a062c36722a1030e7038e1508d6347205cc739013a1cfa04cc56d0032026205bc4c909a20462058ca7d087610bc6f240ada41a10bc2228df0814f1d9c454406f80de23540e188ee80df01bc2c488d5015a02c40538894816302b40588fad125902c646a89250a4a073c55040ad8b1232444968fad124a149449440a78f0a073c55140a38f120b9a04cc8a91229025e68681771a39025615a86490c9a2c3a049c64913d102463238649141d02360a88a26811727ac32689f8810b0cec15b86f31c6d01f66a5816f1999015e05c8040809b0dcc8f6804c8047008c02b406f804624aa036c39907262362035cdcb0a0235ba02dca45149229445298a4d07aa15f46604051811a47e2027c0af205d01361b38128807b006448a80410b0615b42d587671e3a128c1f7810f003603ec13e81f7012604cc026803d1292252c4a7895111e6251c2b1900f07da16040da8899066624c473a809721623dec88f870301fe052a01ec30d01f600f41d7804f12fa257c48089830ac61a7c19c82b70326226418c821d0429013e14c804f06720142027c319009e412a028c2990109013600c891503ee1c741a8848505e239a407f8082807b4134056401b8032245400380158d8e0102003c03d188e006448a813f0b0615b42d580d7000e3c747388785002a005c09a808b014619943818195074a083c00d87670002183c1d38e6f01ba1f4c04b84a3021e06ac026806d00de01443ab404d928a259c4b2896b12c60e4c102403d800e006448a803d0e2a0e940d580c50e06008c4a68969131223fc4c0876d0a6a31f201ec019122a001c06b808a8037035c1d2871d028201f41f580a10359001e02d8019122a013438e8715079e00f41f78019122a013438e8715079e00f4904870f0e32035c73883a503560654109801b243a1bac035813f24260244205800680d7487478980948037006448a804d0e3a035c1d2821101b60264839801b1cde14ec34a401b8036061c03540998046035c00c89150422036c026871d0e2a0e940d5818b01ba297404c403d80322454026871d0e2a39c41d28195007a15b4623801703aa3e54051c13f0b1616ac93a87290a96484c250404d81ae006448a83a5032a09b4051921d0cee39a424081a71e2614fc1f581410306029c6b583cf0099029e00c891504da028c33b848107d605043e98e710079028e00c891501ae08440a54099804625344b4898912ba26043b6812a812b3e240f7816a800f02ac39487250db2001c2f94091a4ea45647ac854e809b0e1419187390e7647ac366403d8046253449e80a712d1006e1d2819501fe03cc00d855102d5006e07f80f301290066011801921f6245a00cc03d008243cc020827d008215b48068019009a024454a801901220154020810f0ada00f44a88949129e247c1d7876d0ac60a641ea86bb209622844a183370f4207dc78e801b128e128c04b837b08721ac2048c0410ada4034020801900db1f4c04b8ecb1292253c4a583d50c8e228440b81f701e2251a026c9450033010401e90f3008215b48068041200a010413e804d008215b401e80190e5e024422f82b300da040c0d5910509ea0d9c8e8803f1f0a0a2a036c0410ece0134087806c812301043b3804d021e3b2c036c05104c500660208767009a00f427d806d01463b0c05b80b10122006406e8098803300647bd409981860ce404c812b0219030e4ac851712a9024604888991cea31bc570851715c902de08191050033474400c40b1808201b4026810f015a25b200ccf7b031600640ad40ad92c2262c4c2892f06720ea4379864280db01043b3804d021e15b401e8081074a311c7658e6f01ba01b4031805f121a18fc03780b10cca0a2414880ac816315f4028875a80db010476580a30ada0e9473780dd0fa6025c623803d01021d9c026810f031a243431f806d052201bc056c099010901b631f811f0ada091c33280ad0afa1d6c45588ad1136202c412806d12bd02b627b838912ee25fc4c58205130902460488ef723fa2bea051c1f7008102164ac861b063101be4b0861b02562612026c041009a4012028c8ab11363bdc489404f8ac625e2026c0410ece0d4401e81f704fa000400d804d02063b2c0ac818e809b00f40208351003609f42b68f1d0b0a07dc27d804d009d006e7bd86a9223e03fc079801a809f01042b6803d08be0d441e184fb032a00648e8902f031e03fc0d1847705823992026c585078615b40ca83a5041e311c1608385002e07f406484d30cf611f200dc01b06d2195a023c39307b20c742998220807b010487d803d1262010473180470afa01042b690fb007a25141c6827d201a2524336894e808f010408790fb12a200f601e804d017218942b685e5162232f43b3810f009e011c72e80a300a201bc0d58103220a0d9c0df91d1011a3f540bc915680df2b0404c8ab480a32ae40288a07156d01465598c6f1575))) (q (q (ReplayFast.packedGroup 6 0x4de09b8d29019e348a09bc07316a2348201fc03f08f63de2014c7330e6200a4020413589720102099c4bd008104c62d68040825b0e3c68b822f1a6606841ee82cd1a39036e0e488fc81af110c28080d6811f036c047412ba15a0102094c46b08de33da093c469193d015602a80bc81eb0e6c1a990dc80b70e741a6405786b200ce020818500ae00cc023c4d9250500ce023805b0066234448a80570082237425c85ad0ece0d441ab8f9101ea236436880f080b700cc79c4057823e00cc0238041030a061c02b8009024e016c4714127886203ec056812680b714bc02d4127825203a409381c506ae2512094cd451aa6140402dc05b1229049e074835711e5049621880ad01f703ec47e405b8b06142c353853b0b55015e02081870ad2015c27884f50a861cbc2d54057808215a408f8033008e061c19b803900ae011448a85430b561d9c1a88357216a1e1447680f501e21c24138805a808b15a402240718a7a01c208fc27d0081046e68785011a29036e28084ff1b3102666f480cf1be102560398de4808f01040c2801901321a9c48a4033808206142c490150a620d9c019856d0c4a09f48544033830e06140209015008e046c0c280410b1214c41e4837306ce00dc01980db04a248cc04a40db85620aac25e86cd0b5902561ab8037030a01042c4853106ce00cc1b9825104fa036c857811c808f061c0c280411cba162429883c9074e0dcc1b38fff066e42bc158890d023e00dc019825104fa436c32f8095023a07646a58d9f033e0b4c46a88db0eda011a08fc041030a40540c3811b8236450208ec65f03b2345a04ac65f012a040468b411b8b1214c41b89283245e467208cc51f121d044e217890e8223109c48740cf8842243a048c0cf012100161a38004803f1d0400f410f9e120102086c33f067a290a085c529133904262f186d6820f12347d741058866243a081c127008103fe7c0873681fb149448740fb91c607144b340f592a6071446d40f191d607144b640ed8a0213fc6bb408f9cb23634287808e81cf35cc2818df68123362c2818e4a811b024404640db97a6236206cc06711ee070c46e40d5831e089c45c40d381aa036403a40c189c6173a03ac18900e902f620b8792817311b470240b588ae036c487402d8dc600b2058c0c31a3211a468d40ad87da243a054c0191229029e097811281131324804407d817a23ea03ac223117101c62a285aa804734d46bc8d7d004635ea003d0fb000d019e0e481cf11a1015e20683f7081501562278086800b0ae41dd8004807715b47bd8e6f230e017c0df402b805622e2017c895022d00ae08b8226803f01c40004011814e13e2006c041001a126c25c918b0b1e1284017801100560d9c1b880eb08ba22e4808801f11521a8c8238721014e474c08b80d2803f1aa40dc90ba801b0034020802b0d9206dc07588b9010e088a006c04100561b240db802f077e0d9c01a804300761aa428792750a7639843b3801f001a046a017c02f0082163c25084630a2100be01581b7053900ae015868d0056163c0e084a08057010436180410d9200ac487401f81d6007a015c055008200bc2c784bd0d9202b41b580eb08ba22e4015805707360e7408b865f08c2019c78280390111019e25e865f022e22e4033920f0f12171c07880ab0c52046a033d20f0f12055c07885e10e4a03b2015c02b01d601043648086805701042c785311f3a12f405a86c9015a03ac22e88b9005601c4033402b81d622e4015872f0e5a089c021811a80cf019c782804301ea03ec679402b9d8601540cb8041005e0dbc2c785311f3a124425e86c9015a117407585a50aaa141c01584090c66046a015c8b900561ccc08d804301f900ae113873b008600ac15885df162202c202ac041005e163c2988f9d097a1b2476180ad001e03ac22e88b90b761024060868b01721e2433f8055010e0ac408d80b10e662c4411383a1074a045a02ac8b9003e0e8c26f8b11055e01d4828805502f6333202ac05501521bcc0bd8cce80eb3dec03a807d00aa03fc07380a881ff05ec65440c18d1602b402086c90b76065c017836f0b1e3e74248836b01d622e490081eb05ca034a056c02f06de01040cb80f31f3a12447df40a7864e010c943402f80823e7402080a7097a12e40a18145005e0e041bc845d01d6163c0cb80c10636124405680f301fe03c4043890f0206010c344811a820722e4113872b02363b6417d808982f6022407d8cac81ff065c0208381092203cc22e80c1015a051418d80eb0f1212e407f84b9010d03fe1bc801f117203fc07ec17b01fa05c465640ff8086045c08d872d0e66474a07ec2270e6603ee0b8842d195d03d621784451c9903ce2b48f02814f1b0c020402f805e498402084b9000214fc053402f808211742c78f9d0a621b2406080ad005e03d4361804101e611c42c785310a7615a42d2850902ca0f8c758868901ef046c48740f5808211747ce858f0a620304056802f1d8603d42d785a5097a042a07ac04108ba3e742c78531018202b401780f38f1202e6020858f0b5502b62b684df217500be02086c30082163c05686c923260534075845d117202e401785090a9e494c00f80d320a2086a069c087044d02e60cb80410b1e14c47ce8491097a02b4364814d070a03ac45c85070aaa1694043822701a602e2076c17102fa) (ReplayFast.packedGroup 6 0x22e402a8041003622e404080010246245202ac17b00a632d201cc041003601b4000835a8047010400d88b880070104000806d0036014c020800100aa1614036801b074a02042b6835b010e344c8c781df0972017c3b38fb122d600e445c891501ae048c001802280ab01042c2806d00360e941078081032a0d6c04391db1a26463c25c805f093245ac24d8551122a09d41c286eb01ad014e086810a8063143c0b0400180820e942b680011cdd009622a80f6800301040388041200a010400d80311f1a00940ca820f07860e941608081000247ac02984e50bc604f47cb80650d7a0a3a029c0410e4e014c26a801b117205ec0be805c8003010402987670786006c1d2820f0ada0654000832d0e760df427684e700aa168c26f8555091e0a3a000c3c305820c946ef838503fe0ffc00040318082009400d88b9006201260be806e80630104414891506621c9c00d81190062058c25c805480630104414891500360e948c782ff04ba01240b38d67023205f40358d7d0bfa07d42e88f4d22e5009602083c300360e94107856d032a22e4012808501320e1418a83130a5a245405087330e5e01540d680a503c2023c0488167015a35c46c385fd006102b62fc84ff1b0600c60188412814b083c1218973050d0286020819500360e9404281ed0131021602080250786006c2b6854d0a8e0214277872f112902163a2837d03e23e34076833501561ca407b81df0081009602083c300360e942b68195004a02647c6837d0a8e0cd439485aa804b01040b18e710786083c0428547004a1ca444a4025808206541d282c10e8a02942a3837d09ca2f9c00d88b90ada0cd402987350f0a402412c80a1028e24540bd8024814b09340844085808239c40ca820f07860e941608085014a194c2f48fd30dbe092c3e940a58082083c1d28195062a13940b18be70ada096433480a51e3a01041d2820f0ada06542d180c90aaa123c35240a580821cd442985ac81374a0c0204085808215b42dd9283081901c605287d280bb32e46628cd519b20174669406f82f611ca036c6190081016e82d8df0801b0104112800c809f0d3c2ac87890dfe0c5c0a285f50e7e1c6c1e9832f0c650036006804f00b6250c1c88959025624640208789122201b445c85190abe070c48a892111ea040c1ce8d31077e25842d6893307ca128c14880c680db0034027805b12862564095891900821e244888fa706b20104323855f0c26248444c839d054639d40b291a71266258406e88f480b7013c095891900821e2402c806d02d6016c88581d900de01c44a880e9130901c60ce80b3033e1da4699406f80da01043c4805b02d61bc44888363120901b6027812b033a045c30f804100b224643c489111ca20e7405981d90cbe34346b087690d25013e09d8041014604ac48c800d0f12244447a839902de010487c90ef12c20ef43418932801b04ac020878903da013c0b68985001a23f448c80410f122444036839b06aa0f8c1de83990d0624ea036c04f12960e4400688fd02da261448c80410f1224442b2819d0d06191c3b481c31276403c45c8d311142228c7d3816b125202cc88587f90f460a4404d812c801b013c0b680410f1206744888ea70ab2028c4c2806d025624643b4900f113239d4637800c809f01043c4804f014601bc03888b880df010402780a302da1e240378084801b24542d684930019021648c819d09aa057408b80e5122215940368647010a25443b48d610cfe3b0c7d089310cce358a037c041009e028c488868708e224240ce855f00dd013e0208789009e22e403f80fc809f02b41aa839b02da0bfc0208789033a3e4c878816b029204ac1b983bd0dfa1be406c8e610a76038c7e980f505da1cf407b915b009e02fc23380c481c701043c48e610a7214ec0b580e30a5e2452071c0e30e461422071c73d0b9a118421e918301ed03661188040815b038c020878900e301fc0b58359008204ac3c4807109aa067448880ad1cc214ec29c853f0b9e03641ce90f104160dcc2f385ef04b2013c09781a481b304ac0ce89110166076432f80d91a4905ae1ac804102563e9c7c98789046210da071c8b902ea1bcc1c8891101c6201c44f91b502d505d60e188f282e30794020416f838622e20b6c16d0082161c648891282db040c48a80410f1201fc297416b825624620b4c25700810366482809b11a500f606c88b8807315b49418087015200f40048039061500f6043801b0ada40342c285ab0cbe02a487d8f5702d600f40ec892702d224a20b5c0a91eae006c32f878903b225944b38169815a37aa00dd0fb003505963c1917c82930524020816502d20be434280d482cb0524020816502d32f9c3c4929482cb457c0a4ced9008212bc2d0413b82920102076c7110669039e07680e6821b043409d4161823224520acc1fb0081055e23a804309d62bda0a8c0af025e054a0a1cd1102da3472058c143016201cc713414d9232191c218414b8ece169428240c3818601cc82d8cea818733ec0898e46817302e467580cf19c502e65cb81131c4d02c60a18e328127030c05c80b08117022c46a864b0125019e0a6806682931e2417b40218e3a00820a2c34b0dfe480a0a1cb51019e391a0a0c56b1979026610783c31022066204ac09916a2025209ec58324fd04ee0858a550676291209cc05720e9)) (q (ReplayFast.packedGroup 6 0x124c05f849100da00b40128ed90066245408c88b906a20d5c054803f00ae09cc15980131fc20dbc005804500e9004e09985e91f8e196c12480130b8a1d142e0815e80af04cc0368033004a007c48c80c1015617a4007865b0e6a17142e0871e80ab04cc036843d211100f6065803c80a3014c06e404d81ea030a00ec02d00060ac400e805a808f003c0ec8028805b011c02b80430059011e39980bb010e00b6399810f162a00b201bc003117100d601a8d9100ba00d46c88135006e36540398d8e806f00d46c88037089a36946c480cf1b1d00de01a8d91026a32dc0898d8e806b128c0984033806a01cc01940359666044c62d4033a0b62caa010c057010d006e0018086802b0454828401187360d541dd82b90e3a06bc01080ff053d00363b4810080130604004400b89d61e52004c11f001a002c381805500221d9c001804300122454054891901a615f400a814d11da023446e4015922242c40dd88aa8013011c004400b8022000c28780a91e75002600680090e4e0024021800d0e66062c01a9079023e369400780110006143c19889150152035c04a812501aa08a40f080550e5a03d4069808f00160b3c38489428013003408f800f00da005448a8f6b001202c400cc04301e9005600c80031e76004608f901100c614c41b380110046006c854401180c6318c00180430562015c0c5901100a214c491c804d16222cec08e400d801a0b7c098813500da000c06f891501c60244008400d8006038c79d80ad2022017c031853106ce46a47ff800300860ac401980df122a038c00b80510262062c827844d001a01e439f8f7104aa2cec034400d8006010c15880d700ee039a001c05300062454054806d023e01fc048800d0a5e238a001c00300a6028429d804301b21a247e0400381b2000c02980a10a7649d40c0813f00de015c39f86e5010640bc01b8015073a02941b880c505e6486200ac003023e01bc02b80530e7e1a14050853b24ea04fc8178137002a2cea037c06f00d6132404c870b05c20604348400386b2063c08f800301b21e540124003831a04fc001806f00d6132407489e0800714fc001807a81ab01ac04d811f02e502ee0998130812f197c0ec8096805b24440168918817304cc07a403b807600d405d90ab2021012600b804880d30aac919811a808704cc021404b88da049a021c069026100e608f80f7001100b63238029805a044c016802921a6390a016c02919d6044467b4029818602e401487270bc601b404880f3009100a6021804b0226318401680291366075c07080390e7100a606a849f122a04640148fe2805b010c089800b01aa127c48a81191b5e00b402e8108805b13546ab80fb005a393a07dcd570e621bfc70682cd031e22fa06ac5e300ba1022021cceb0172030c2f180d50e661cc43958d071a06002c07d86e30c0a13fc13c8af7197e010c2ed8cb109ba0b4c37a888305da222c7ef8d0081f7002c24f84ff1229035606180b900ba042406a40e182ae0422055c0ab00b70384089805a81c333240398cca811b0c1c63e408b811a070c045400f80d2003a05ec48d1e59025604a84ff0a02361a04ac5bd1b05004629780fa801f003c043800f0c5e014c0088ec3162a0ac404a801d921a246414b89068023014c32f801b1e75003e00780d50f8a2c54012400f8e66009439980bd0e5e1ca433f805306fe11e43e28fc70bd213540088075001e007432d8fd3122a18d4081811911720d44070865d1d860ac408284ff022633fa082ce4919d237543f68df08207416c0398ced19e232ec6778cad0bfe174416987c6817b02f407b923c809b0d9c02640f780d601ea07ac9190c8e2442079c017081103c60b088b881db0a5c47840e98336096a072c0530e79027e074809f01c903a60748111020a3892074ce2f019e3902072c07316a2388a044c06f00d60222069c0f11205011632e815b0816034c02240ab81861a743478e49022633f2027c5e101561ce2020c04f0081006e00d804081c740140204047808e0102022c045008101fe03f804081bb05040204007800e0102008c011008100be017804081a303cc020403b80760102066c5590081028e0518040818f07e402040bf8bb2010205bc32f008102b665e804080b301640204027804e0102052d0f10081028645480408133435c0204091912a0102042d0b5008102067bd804080f73c7402040719f5a0102037c583008101b62c2804080d715a402040698f0a0102031c5890081017625a804080ab1df402040538f120102024c5ab008100e62d18040804715b402040178ad60102001c0410a9a14fc2a383830aa2005a000c0410ada0e94737804100360004036800306b601041d2820f032a03342a885470a9a15b42d480178b564a0c0a540038082020400b801b00463e5c1d2918f0082006c00140238082006c45c8041003601b400081fd06b6018c0348048802f01041d2856d1cde0104000801b002e003c03480b70431005e02083f10002005c26880d10046081c38e80410b061432011c0410b0618542894003809222e2000c041074a15b47378041004601542c1803900060004036801b010215b402e8fcd1f1a1c2c035872700a64a0c0bd8cd700e63352035c04100f6015202ec041004600e4001800100da006c029806e80ab010404080010036055403680390006) (ReplayFast.packedGroup 5 0x2890d000222e400180eb000e010c08f80011172000c48a891912220f5444c8e750eee46a4131400782d2000e00088b9000603ba000c1cf000e00040e488d08003010c004838d12321ddc08f891107aa22943d2800701b6010c03583d1123207240428d9711e6002c19f848907b223bc00080ec800f010c48c811f1222191c004815d001a073c4718023000d00360e78043001e365c48c811f12220f5445287a5113239d43bb838d0019003e007815d039e004446c400f82ba003c0e7801102e223aa008c04300d6047c48889190c8e001e0038158801f010c19f8919023e24441ea88a50f4a1ddc1c6864702ba0ebc0e783d9052e03e4036806b0122047c0034009839e010c08f8911123200241c6877707aa22644528e750f4a0724468800d801a236c1d4833d07b20a5c07c400d8086246402c806711d624548b780f88013008c04d80fc800f026c007803b0051000e00180070086038c08f80230136011c00481390101002e00583b9075a25b2005c8f7075e240a002c00501b2002a002c06d00a6024406c806d006e001402980c7000600340218011002a045c08a80a31d9a02740184011806e006c113400d800600340438053002e0092006c06d00a60122002c053000a1c74072804f0e72010c06c8011093e082a002c053021e014c00280bb001900160368019002600dc02980c7000602cc057832b000a22340538222801b014c10f806d0032004c01b805900a6031c32f800d0116050a006c07d122a00740068918803301b401b83bb00b2014c06380031d1a014406680a307c6010c015802f073a159c04b865f1232187c07a800d1ac1004e00f8053021e01c409a80b7005a009c00c80211fa6004a00cc003003100b6029810f000601940a9921d0656007c09a80b70cbe0064009c06d00a6031c0018151091a00dc01084111222024c0bf8012803f000c05e8037003e089a010c053009e1cfc2f68024803f01b4001848d00a6031c0838f110256010200ec121006900668ed8060802f002c78285cf0e7d004e650804b194604a4671400b805a002c05a8039013d002e010805d0266002c00e88b9023200b40198025002602e4061401382660062005c02d00660094099800b0006004c45c8119002e006623c80891229005e0998013005a0132009c00b00a6000c00b80a101e1002e02e802d004a002c02a80190185002e0168033004a04cc24884930016004c00f891901a211e4055401380160174016802502660acc009803d00020e9462f814e802704cc02e802d056609cc012803306a20d5c009804c801704cc02e80c90196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29342 : (runProg 6 (evenMask 217) (s29342,get4 s29342 0) p29342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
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
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h62 h72 h80 h84 h99 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z3985 u8 8) u20 20) u72 72) u84 84)
  have u81 := (R (R (R (R Z3986 u8 8) u20 20) u72 72) u84 84)
  have u33 := (R (R (R (R Z3987 u8 8) u20 20) u72 72) u84 84)
  have u97 := (R (R (R (R Z3988 u8 8) u20 20) u72 72) u84 84)
  have good : Claims4 f s29342 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5193 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1753,Z6436,Z1753,Z1753⟩,⟨(R u49 Z2587 49),Z7681,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3830,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1193,(R (R Z5389 u20 20) u84 84),Z1193,Z1193⟩,⟨Z1969,Z6660,Z1969,Z1969⟩,(R u103 Z2832 103)⟩,⟨⟨Z497,(R (R Z4780 u8 8) u72 72),Z497,Z497⟩,⟨Z1368,Z5757,Z1368,Z1368⟩,⟨(R u44 Z2198 44),Z6874,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R Z2997 u126 126)⟩,⟨⟨Z593,(R (R Z4884 u8 8) u72 72),Z593,Z593⟩,⟨(R u93 Z1497 93),(R Z6136 u99 99),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),Z7352,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1102,Z5267,Z1102,Z1102⟩,⟨(R u44 Z1820 44),Z6492,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7731,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z281,Z3877,Z281,Z281⟩,⟨(R (R Z1227 u8 8) u20 20),Z5457,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6723,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,Z2856⟩,⟨⟨Z519,(R (R Z4801 u8 8) u72 72),Z519,Z519⟩,⟨Z1396,Z5982,Z1396,Z1396⟩,⟨(R u44 Z2253 44),(R Z6992 u99 99),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R u124 Z3079 124)⟩,⟨⟨Z696,(R (R Z4943 u20 20) u84 84),Z696,Z696⟩,⟨(R u93 Z1531 93),Z6212,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2455 16),Z7514,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3677,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1132,(R (R Z5334 u20 20) u84 84),Z1132,Z1132⟩,⟨(R u44 Z1836 44),Z6540,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2734,(R Z7770 u99 99),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4739 u8 8) u72 72),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1293 93),Z5571,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2070,Z6803,Z2070,Z2070⟩,Z2875⟩,⟨⟨Z548,(R (R Z4825 u8 8) u72 72),Z548,Z548⟩,⟨(R (R Z1437 u20 20) u60 60),Z6024,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),(R Z7144 u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z776,Z5011,Z776,Z776⟩,⟨(R u93 Z1583 93),Z6264,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),Z7545,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3795,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,(R (R Z5363 u20 20) u84 84),Z1155,Z1155⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6584 u99 99),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2785 u126 126),Z7835,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z466,(R (R Z4759 u8 8) u72 72),Z466,Z466⟩,⟨Z1344,Z5653,Z1344,Z1344⟩,⟨Z2161,Z6842,Z2161,Z2161⟩,Z2893⟩,⟨⟨Z568,(R (R Z4848 u8 8) u72 72),Z568,Z568⟩,⟨(R u29 Z1474 29),Z6070,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7286,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3260⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5083 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1654,Z6380,Z1654,Z1654⟩,⟨(R u113 Z2550 113),Z7638,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z988 u81 81),(R (R Z5204 u20 20) u84 84),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1759 u97 97),Z6452,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2591 49),Z7694,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3849,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1197,(R (R Z5403 u20 20) u84 84),Z1197,Z1197⟩,⟨Z1974,Z6676,Z1974,Z1974⟩,Z2841⟩,⟨⟨Z501,(R (R (R (R Z4786 u8 8) u20 20) u72 72) u84 84),Z501,Z501⟩,⟨Z1380,Z5779,Z1380,Z1380⟩,⟨(R (R Z2236 u99 99) u108 108),Z6880,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3018⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4897 u8 8) u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z6172,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2412 109),Z7361,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z5309,Z1114,Z1114⟩,⟨Z1824,Z6504,Z1824,Z1824⟩,⟨Z2660,(R Z7738 u99 99),Z2660,Z2660⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨Z1242,Z5469,Z1242,Z1242⟩,⟨Z2044,Z6752,Z2044,Z2044⟩,Z2860⟩,⟨⟨Z534,(R (R Z4806 u8 8) u72 72),Z534,Z534⟩,⟨Z1406,Z5992,Z1406,Z1406⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z7003 u99 99),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,(R u124 Z3085 124)⟩,⟨⟨(R Z719 u80 80),(R (R Z4948 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),Z6224,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z7528,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3352⟩⟩,⟨⟨⟨Z88,Z3725,Z88,Z88⟩,⟨Z1136,(R (R Z5343 u20 20) u84 84),Z1136,Z1136⟩,⟨Z1857,Z6552,Z1857,Z1857⟩,⟨(R u62 Z2749 62),(R Z7783 u99 99),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4744 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1311,Z5599,Z1311,Z1311⟩,⟨(R u109 Z2110 109),(R Z6820 u99 99),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2879⟩,⟨⟨Z555,(R (R Z4829 u8 8) u72 72),Z555,Z555⟩,⟨Z1442,Z6046,Z1442,Z1442⟩,⟨(R u109 Z2321 109),Z7230,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u62 (R Z3179 u61 61) 62)⟩,⟨⟨(R u16 Z783 16),Z5022,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1593 93),Z6288,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z7575,Z2522,Z2522⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1172,(R (R Z5369 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1936,(R Z6596 u99 99),Z1936,Z1936⟩,⟨(R Z2810 u39 39),Z7848,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z478,(R (R Z4764 u8 8) u72 72),Z478,Z478⟩,⟨Z1348,Z5666,Z1348,Z1348⟩,⟨Z2179,(R Z6850 u99 99),Z2179,Z2179⟩,(R u113 Z2928 113)⟩,⟨⟨Z573,(R (R Z4854 u8 8) u72 72),Z573,Z573⟩,⟨(R u93 Z1485 93),Z6082,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R Z7311 u99 99),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u62 Z3266 62)⟩,⟨⟨Z927,Z5093,Z927,Z927⟩,⟨(R Z1658 u80 80),Z6388,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2554 113),Z7646,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z5218,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1763 u97 97),(R Z6460 u99 99),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2612 113),(R Z7703 u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3856,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,(R (R Z5411 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u103 Z2007 103),Z6684,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2845⟩,⟨⟨Z505,(R (R (R (R Z4790 u8 8) u20 20) u72 72) u84 84),Z505,Z505⟩,⟨Z1388,Z5954,Z1388,Z1388⟩,⟨(R (R Z2240 u99 99) u108 108),Z6927,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4910,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z6186,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7376,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1119,(R (R Z5317 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1828,Z6520,Z1828,Z1828⟩,⟨(R u124 Z2671 124),Z7747,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3885,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5505,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6759,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z2866⟩,⟨⟨Z539,(R (R Z4813 u8 8) u72 72),Z539,Z539⟩,⟨Z1410,Z6000,Z1410,Z1410⟩,⟨(R u45 Z2299 45),Z7029,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3093 124)⟩,⟨⟨Z724,Z4981,Z724,Z724⟩,⟨(R u29 Z1564 29),Z6238,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R Z7536 u99 99),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3732,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,(R (R Z5348 u20 20) u84 84),Z1142,Z1142⟩,⟨(R (R Z1866 u99 99) u108 108),Z6560,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2763,(R Z7789 u99 99),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4751 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z5612,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6828,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2883⟩,⟨⟨Z559,(R (R Z4837 u8 8) u72 72),Z559,Z559⟩,⟨(R u124 Z1449 124),Z6054,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2325 109),Z7247,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u16 Z790 16),Z5053,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1606,Z6356,Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z7594,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3455⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3817,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1181,(R (R Z5376 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1947,Z6612,Z1947,Z1947⟩,Z2818⟩,⟨⟨Z485,(R (R Z4770 u8 8) u72 72),Z485,Z485⟩,⟨Z1353,Z5713,Z1353,Z1353⟩,⟨(R Z2184 u108 108),(R Z6854 u99 99),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z2946⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4861 u8 8) u72 72),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1489 93),Z6090,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),Z7330,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3273⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5111,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1734 u33 33),Z6404,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2558 113),(R Z7654 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1091 u81 81),Z5231,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1789 u33 33),Z6476,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2628,Z7724,Z2628,Z2628⟩⟩,⟨⟨Z257,Z3873,Z257,Z257⟩,⟨Z1216,Z5434,Z1216,Z1216⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6704,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,Z2851⟩,⟨⟨Z509,(R (R (R (R Z4795 u8 8) u20 20) u72 72) u84 84),Z509,Z509⟩,⟨Z1392,Z5968,Z1392,Z1392⟩,⟨(R u44 Z2246 44),Z6982,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4939 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6196,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u44 (R u16 Z2442 16) 44),Z7395,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1124,(R (R Z5323 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u44 Z1832 44),Z6532,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2708 113),Z7762,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R (R (R Z4735 u8 8) u20 20) u72 72) u84 84),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1281 93),Z5538,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2061 103),Z6795,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2871⟩,⟨⟨Z544,(R (R Z4817 u8 8) u72 72),Z544,Z544⟩,⟨Z1414,Z6012,Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z7113,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨(R Z771 u80 80),Z5003,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),Z6252,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7541,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,(R (R Z5354 u20 20) u84 84),Z1146,Z1146⟩,⟨(R Z1870 u108 108),(R Z6572 u99 99),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2776,(R Z7794 u99 99),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4755 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1335,Z5621,Z1335,Z1335⟩,⟨(R u44 Z2150 44),Z6837,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2888⟩,⟨⟨Z563,(R (R Z4842 u8 8) u72 72),Z563,Z563⟩,⟨(R u124 Z1458 124),Z6062,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2331 45),(R Z7262 u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3234 u61 61)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z5077 u20 20) u84 84),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1628,Z6364,Z1628,Z1628⟩,⟨(R u49 Z2530 49),(R Z7602 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3825,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1187,(R (R Z5383 u20 20) u84 84),Z1187,Z1187⟩,⟨Z1962,Z6626,Z1962,Z1962⟩,(R u103 Z2823 103)⟩,⟨⟨Z491,(R (R Z4774 u8 8) u72 72),Z491,Z491⟩,⟨Z1357,Z5733,Z1357,Z1357⟩,⟨(R Z2188 u108 108),Z6862,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u16 Z582 16),(R (R Z4869 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1493 93),Z6100,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),(R Z7344 u99 99),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u62 Z3280 62)⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z5161,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1749,Z6420,Z1749,Z1749⟩,⟨(R u49 Z2577 49),(R Z7659 u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z5194 u20 20) u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1754,Z6440,Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z7687,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3842,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1194,(R (R Z5397 u20 20) u84 84),Z1194,Z1194⟩,⟨Z1971,Z6664,Z1971,Z1971⟩,(R u103 Z2833 103)⟩,⟨⟨Z498,(R (R Z4783 u8 8) u72 72),Z498,Z498⟩,⟨Z1369,Z5760,Z1369,Z1369⟩,⟨(R u44 Z2199 44),Z6875,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z2999⟩,⟨⟨Z594,(R (R Z4885 u8 8) u72 72),Z594,Z594⟩,⟨(R u93 Z1498 93),Z6148,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R Z7353 u99 99),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1107,Z5270,Z1107,Z1107⟩,⟨Z1821,Z6494,Z1821,Z1821⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7733 u99 99),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z282,Z3878,Z282,Z282⟩,⟨Z1229,Z5460,Z1229,Z1229⟩,⟨Z2030,Z6726,Z2030,Z2030⟩,Z2857⟩,⟨⟨Z522,(R (R Z4802 u8 8) u72 72),Z522,Z522⟩,⟨Z1400,Z5984,Z1400,Z1400⟩,⟨(R u44 Z2255 44),Z6995,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u124 Z3080 124)⟩,⟨⟨Z714,(R (R Z4945 u20 20) u84 84),Z714,Z714⟩,⟨(R u93 Z1532 93),Z6214,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2469,Z7521,Z2469,Z2469⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1133,(R (R Z5340 u20 20) u84 84),Z1133,Z1133⟩,⟨Z1837,Z6546,Z1837,Z1837⟩,⟨(R u62 Z2736 62),(R Z7771 u99 99),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4740 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1304 u81 81),Z5583,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2073,Z6805,Z2073,Z2073⟩,Z2876⟩,⟨⟨Z550,(R (R Z4826 u8 8) u72 72),Z550,Z550⟩,⟨(R (R Z1438 u20 20) u60 60),Z6028,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),Z7165,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 Z778 16),Z5014,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1590 93),Z6272,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z7552,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3797,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,(R (R Z5364 u20 20) u84 84),Z1158,Z1158⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6586 u99 99),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2786 u126 126),Z7844,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z471,(R (R Z4761 u8 8) u72 72),Z471,Z471⟩,⟨Z1345,Z5654,Z1345,Z1345⟩,⟨Z2170,Z6843,Z2170,Z2170⟩,(R u49 Z2895 49)⟩,⟨⟨(R u44 Z569 44),(R (R Z4849 u8 8) u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1477 29),Z6072,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7289,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3261⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5084 u20 20) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),Z6382,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2551 113),Z7642,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1042,Z5208,Z1042,Z1042⟩,⟨(R Z1760 u97 97),Z6454,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2602 113),Z7696,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3850,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1198,(R (R Z5404 u20 20) u84 84),Z1198,Z1198⟩,⟨Z1975,Z6678,Z1975,Z1975⟩,Z2842⟩,⟨⟨Z502,(R (R (R (R Z4787 u8 8) u20 20) u72 72) u84 84),Z502,Z502⟩,⟨Z1382,Z5785,Z1382,Z1382⟩,⟨(R (R Z2237 u99 99) u108 108),Z6882,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,(R Z3020 u60 60)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4900 u8 8) u72 72),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z6178,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7364 u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1116,(R (R Z5313 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1825,Z6512,Z1825,Z1825⟩,⟨(R u124 Z2662 124),(R Z7739 u99 99),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,⟨(R (R Z1248 u72 72) u84 84),Z5474,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2047,Z6753,Z2047,Z2047⟩,Z2863⟩,⟨⟨Z535,(R (R Z4808 u8 8) u72 72),Z535,Z535⟩,⟨Z1407,(R Z5994 u99 99),Z1407,Z1407⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z7006 u99 99),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,(R u124 Z3087 124)⟩,⟨⟨(R Z720 u80 80),(R (R Z4951 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z6228,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7530,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3726,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1137,(R (R Z5345 u20 20) u84 84),Z1137,Z1137⟩,⟨Z1860,Z6554,Z1860,Z1860⟩,⟨Z2750,(R Z7785 u99 99),Z2750,Z2750⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4745 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1315,Z5601,Z1315,Z1315⟩,⟨(R u109 Z2115 109),Z6823,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2880⟩,⟨⟨Z556,(R (R Z4831 u8 8) u72 72),Z556,Z556⟩,⟨(R u124 Z1443 124),Z6048,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2322 109),Z7233,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨(R u16 Z784 16),Z5038,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1594 93),Z6292,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z7579 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3430⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3813,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1175,(R (R Z5372 u20 20) u84 84),Z1175,Z1175⟩,⟨Z1937,(R Z6600 u99 99),Z1937,Z1937⟩,⟨Z2815,Z7850,Z2815,Z2815⟩⟩,⟨⟨Z481,(R (R Z4767 u8 8) u72 72),Z481,Z481⟩,⟨Z1349,Z5668,Z1349,Z1349⟩,⟨Z2180,(R Z6851 u99 99),Z2180,Z2180⟩,(R u113 Z2934 113)⟩,⟨⟨(R u44 Z574 44),(R (R Z4855 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1486 93),Z6084,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z7312,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u62 Z3267 62)⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5098,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1712,Z6392,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z7647,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z5221,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6464,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2614 113),(R Z7704 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1203,(R (R Z5414 u20 20) u84 84),Z1203,Z1203⟩,⟨(R u103 Z2013 103),Z6693,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2846⟩,⟨⟨Z506,(R (R (R (R Z4792 u8 8) u20 20) u72 72) u84 84),Z506,Z506⟩,⟨Z1389,Z5956,Z1389,Z1389⟩,⟨(R Z2241 u99 99),Z6951,(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4921 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6188,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7386,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1120,(R (R Z5318 u20 20) u84 84),Z1120,Z1120⟩,⟨(R u44 Z1829 44),Z6524,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2677 u84 84),Z7754,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z297 u72 72),Z3886,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5521,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u103 Z2057 103),Z6763,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2867⟩,⟨⟨Z541,(R (R Z4814 u8 8) u72 72),Z541,Z541⟩,⟨Z1411,Z6006,Z1411,Z1411⟩,⟨(R u45 Z2301 45),Z7030,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u16 Z729 16),Z4984,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1566 29),Z6240,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),(R Z7537 u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1143,(R (R Z5351 u20 20) u84 84),Z1143,Z1143⟩,⟨(R Z1867 u99 99),Z6564,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2764,(R Z7790 u99 99),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z4752 u8 8) u20 20) u72 72) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5613,Z1327,Z1327⟩,⟨(R Z2133 u97 97),Z6829,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2884⟩,⟨⟨Z560,(R (R Z4838 u8 8) u72 72),Z560,Z560⟩,⟨Z1451,Z6056,Z1451,Z1451⟩,⟨(R u109 Z2326 109),(R Z7248 u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3211⟩,⟨⟨(R u16 Z793 16),(R (R Z5073 u20 20) u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1623 16),Z6358,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2527 49),Z7596,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3821,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1182,(R (R Z5377 u20 20) u84 84),Z1182,Z1182⟩,⟨Z1950,Z6616,Z1950,Z1950⟩,(R u103 Z2819 103)⟩,⟨⟨Z486,(R (R Z4771 u8 8) u72 72),Z486,Z486⟩,⟨Z1354,Z5716,Z1354,Z1354⟩,⟨(R Z2185 u108 108),(R Z6855 u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u62 Z2965 62)⟩,⟨⟨Z579,(R (R Z4862 u8 8) u72 72),Z579,Z579⟩,⟨(R u93 Z1490 93),Z6092,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R Z7334 u99 99),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3274⟩,⟨⟨(R Z934 u81 81),Z5114,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1735 u33 33),Z6408,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2574,(R Z7655 u99 99),Z2574,Z2574⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3613,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1095,Z5234,Z1095,Z1095⟩,⟨(R (R Z1791 u33 33) u39 39),Z6480,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2649 u60 60),Z7725,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R (R Z1222 u8 8) u20 20),Z5436,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6708,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,Z2852⟩,⟨⟨Z510,(R (R (R (R Z4798 u8 8) u20 20) u72 72) u84 84),Z510,Z510⟩,⟨Z1393,Z5974,Z1393,Z1393⟩,⟨(R u44 Z2247 44),Z6984,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4940 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R Z6198 u99 99),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u44 Z2452 44),Z7493,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,(R (R Z5326 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u44 Z1833 44),(R Z6534 u99 99),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2713 113),Z7763,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4736 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),Z5541,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2062 103),(R Z6797 u99 99),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2872⟩,⟨⟨Z545,(R (R Z4819 u8 8) u72 72),Z545,Z545⟩,⟨Z1416,Z6014,Z1416,Z1416⟩,⟨(R u109 Z2314 109),Z7127,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨(R Z772 u80 80),Z5005,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1580 93),Z6254,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z7542,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3767,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1147,(R (R Z5357 u20 20) u84 84),Z1147,Z1147⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6578 u99 99),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2781 u126 126),(R Z7795 u99 99),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z455,(R (R Z4756 u8 8) u72 72),Z455,Z455⟩,⟨Z1336,Z5632,Z1336,Z1336⟩,⟨(R u44 Z2151 44),Z6838,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2889⟩,⟨⟨Z564,(R (R Z4843 u8 8) u72 72),Z564,Z564⟩,⟨(R Z1460 u84 84),Z6064,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7264 u99 99),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R Z3235 u61 61)⟩,⟨⟨Z883,(R (R Z5079 u20 20) u84 84),Z883,Z883⟩,⟨Z1641,(R Z6366 u99 99),Z1641,Z1641⟩,⟨(R u49 Z2531 49),(R Z7604 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3471⟩⟩,⟨⟨⟨Z176,Z3826,Z176,Z176⟩,⟨Z1190,(R (R Z5384 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1963,Z6628,Z1963,Z1963⟩,(R u103 Z2827 103)⟩,⟨⟨Z492,(R (R Z4775 u8 8) u72 72),Z492,Z492⟩,⟨Z1358,Z5734,Z1358,Z1358⟩,⟨Z2189,Z6869,Z2189,Z2189⟩,(R u124 Z2986 124)⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R Z4871 u8 8) u72 72),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u93 Z1494 93),Z6104,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z7345,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z962 u17 17),Z5172,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1750,Z6428,Z1750,Z1750⟩,⟨(R u49 Z2578 49),Z7662,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5199 u20 20) u84 84),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1755,Z6444,Z1755,Z1755⟩,⟨(R u49 Z2589 49),Z7689,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3843,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1195,(R (R Z5399 u20 20) u84 84),Z1195,Z1195⟩,⟨Z1972,Z6668,Z1972,Z1972⟩,Z2835⟩,⟨⟨Z499,(R (R (R (R Z4784 u8 8) u20 20) u72 72) u84 84),Z499,Z499⟩,⟨Z1370,Z5770,Z1370,Z1370⟩,⟨Z2209,Z6876,Z2209,Z2209⟩,Z3012⟩,⟨⟨Z599,(R (R Z4888 u8 8) u72 72),Z599,Z599⟩,⟨(R u93 Z1499 93),Z6150,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7359,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5278,Z1108,Z1108⟩,⟨Z1822,Z6496,Z1822,Z1822⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7735 u99 99),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z290,Z3879,Z290,Z290⟩,⟨Z1231,Z5464,Z1231,Z1231⟩,⟨Z2041,Z6730,Z2041,Z2041⟩,Z2858⟩,⟨⟨Z531,(R (R Z4803 u8 8) u72 72),Z531,Z531⟩,⟨Z1402,Z5988,Z1402,Z1402⟩,⟨(R u44 Z2257 44),Z6996,(R u44 Z2257 44),(R u44 Z2257 44)⟩,(R u124 Z3082 124)⟩,⟨⟨Z715,(R (R Z4946 u20 20) u84 84),Z715,Z715⟩,⟨(R u93 Z1534 93),Z6216,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,Z7523,Z2475,Z2475⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1134,(R (R Z5341 u20 20) u84 84),Z1134,Z1134⟩,⟨(R u44 Z1838 44),Z6548,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u62 Z2742 62),(R Z7775 u99 99),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z343,(R (R Z4741 u8 8) u72 72),Z343,Z343⟩,⟨Z1307,Z5592,Z1307,Z1307⟩,⟨(R Z2082 u72 72),Z6807,(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z2877⟩,⟨⟨Z551,(R (R Z4827 u8 8) u72 72),Z551,Z551⟩,⟨(R (R Z1439 u20 20) u60 60),Z6034,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),Z7178,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u16 Z780 16),Z5015,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1591 93),Z6274,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z7559,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1161,(R (R Z5367 u20 20) u84 84),Z1161,Z1161⟩,⟨Z1924,(R Z6588 u99 99),Z1924,Z1924⟩,⟨Z2787,Z7846,Z2787,Z2787⟩⟩,⟨⟨Z472,(R (R Z4762 u8 8) u72 72),Z472,Z472⟩,⟨Z1346,Z5656,Z1346,Z1346⟩,⟨Z2171,Z6847,Z2171,Z2171⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z570 16),(R (R Z4850 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6078,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2338 45),Z7291,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3263⟩,⟨⟨(R Z908 u17 17),(R (R Z5087 u20 20) u84 84),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1656 u80 80),Z6384,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2552 113),(R Z7643 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3581,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u29 Z1044 29),Z5210,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1761 u97 97),Z6456,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2603 113),(R Z7700 u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1199,(R (R Z5407 u20 20) u84 84),Z1199,Z1199⟩,⟨Z1976,Z6680,Z1976,Z1976⟩,Z2843⟩,⟨⟨Z503,(R (R (R (R Z4788 u8 8) u20 20) u72 72) u84 84),Z503,Z503⟩,⟨Z1383,Z5798,Z1383,Z1383⟩,⟨(R Z2238 u108 108),Z6912,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4905 u20 20) u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6180,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2420 109),(R Z7367 u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1117,(R (R Z5314 u20 20) u84 84),Z1117,Z1117⟩,⟨(R u44 Z1826 44),Z6514,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u124 Z2665 124),(R Z7740 u99 99),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z294 u72 72),Z3883,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5480,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6755 u99 99),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z2864⟩,⟨⟨Z536,(R (R Z4809 u8 8) u72 72),Z536,Z536⟩,⟨Z1408,(R Z5996 u99 99),Z1408,Z1408⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z7008 u99 99),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,(R u124 Z3089 124)⟩,⟨⟨(R Z721 u80 80),Z4968,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),Z6230,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7531 u99 99),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3729,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1138,(R (R Z5346 u20 20) u84 84),Z1138,Z1138⟩,⟨Z1863,Z6556,Z1863,Z1863⟩,⟨(R u62 Z2754 62),(R Z7786 u99 99),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4747 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1321,Z5602,Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z6824,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2881⟩,⟨⟨Z557,(R (R Z4833 u8 8) u72 72),Z557,Z557⟩,⟨Z1445,Z6050,Z1445,Z1445⟩,⟨(R u109 Z2323 109),(R Z7239 u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R u16 Z787 16),Z5041,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1595 93),Z6352,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z7587,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩⟩,⟨⟨⟨Z141,Z3814,Z141,Z141⟩,⟨Z1179,(R (R Z5373 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1940,Z6608,Z1940,Z1940⟩,(R u103 Z2816 103)⟩,⟨⟨Z482,(R (R (R (R Z4768 u8 8) u20 20) u72 72) u84 84),Z482,Z482⟩,⟨Z1350,Z5671,Z1350,Z1350⟩,⟨Z2182,(R Z6852 u99 99),Z2182,Z2182⟩,(R u113 Z2939 113)⟩,⟨⟨(R u44 Z575 44),(R (R Z4858 u8 8) u72 72),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1487 93),Z6086,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),Z7318,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u62 Z3268 62)⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5103,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1723,Z6396,Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z7649,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z5223,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6472,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2616 113),Z7707,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,Z3866,Z244,Z244⟩,⟨Z1205,Z5432,Z1205,Z1205⟩,⟨(R u103 Z2019 103),Z6696,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2847⟩,⟨⟨Z507,(R (R (R (R Z4793 u8 8) u20 20) u72 72) u84 84),Z507,Z507⟩,⟨Z1390,Z5958,Z1390,Z1390⟩,⟨(R u44 Z2243 44),(R Z6973 u99 99),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4927,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1508 29),Z6192,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),Z7387,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,(R (R Z5320 u20 20) u84 84),Z1121,Z1121⟩,⟨Z1830,Z6528,Z1830,Z1830⟩,⟨Z2681,Z7760,Z2681,Z2681⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4733 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1254,Z5525,Z1254,Z1254⟩,⟨(R u103 Z2058 103),Z6768,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2868⟩,⟨⟨Z542,(R (R Z4815 u8 8) u72 72),Z542,Z542⟩,⟨Z1412,Z6008,Z1412,Z1412⟩,⟨(R u45 Z2305 45),Z7057,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z750,Z4996,Z750,Z750⟩,⟨(R u29 Z1567 29),Z6244,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2496 49),(R Z7538 u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1144,(R (R Z5352 u20 20) u84 84),Z1144,Z1144⟩,⟨(R (R Z1868 u99 99) u108 108),Z6566,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2772,(R Z7791 u99 99),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4753 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z5616,Z1329,Z1329⟩,⟨Z2136,(R Z6830 u99 99),Z2136,Z2136⟩,Z2885⟩,⟨⟨Z561,(R (R Z4839 u8 8) u72 72),Z561,Z561⟩,⟨(R u124 Z1452 124),Z6058,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2328 109),Z7254,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3216⟩,⟨⟨(R u16 Z796 16),(R (R Z5074 u20 20) u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1624,Z6360,Z1624,Z1624⟩,⟨(R u49 Z2528 49),(R Z7599 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3458⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3823,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1183,(R (R Z5378 u20 20) u84 84),Z1183,Z1183⟩,⟨Z1951,Z6620,Z1951,Z1951⟩,Z2820⟩,⟨⟨Z488,(R (R Z4772 u8 8) u72 72),Z488,Z488⟩,⟨Z1355,Z5718,Z1355,Z1355⟩,⟨(R Z2186 u108 108),Z6857,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u44 Z580 44),(R (R Z4864 u8 8) u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1491 93),Z6096,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2381 u126 126),Z7338,(R Z2381 u126 126),(R Z2381 u126 126)⟩,(R u62 Z3278 62)⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5120,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1736 u33 33),Z6412,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2575,(R Z7657 u99 99),Z2575,Z2575⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨Z1096,Z5252,Z1096,Z1096⟩,⟨Z1818,Z6484,Z1818,Z1818⟩,⟨(R (R Z2650 u20 20) u60 60),Z7726,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z268 u8 8),Z3875,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5437,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2027 103),Z6712,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2853⟩,⟨⟨Z511,(R (R Z4799 u8 8) u72 72),Z511,Z511⟩,⟨Z1394,Z5976,Z1394,Z1394⟩,⟨(R u44 Z2249 44),Z6987,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u124 Z3035 124)⟩,⟨⟨Z671,(R (R Z4941 u20 20) u84 84),Z671,Z671⟩,⟨(R u93 Z1528 93),(R Z6200 u99 99),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7504,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,(R (R Z5330 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1834,(R Z6536 u99 99),Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z7765,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4737 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),Z5544,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2064 103),Z6798,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2873⟩,⟨⟨Z546,(R (R Z4821 u8 8) u72 72),Z546,Z546⟩,⟨Z1419,Z6016,Z1419,Z1419⟩,⟨(R u109 Z2315 109),Z7134,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨(R Z773 u80 80),Z5006,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z6256,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z7543,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R (R Z5358 u20 20) u84 84),Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R Z6580 u99 99),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2782 u126 126),Z7810,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z459,(R (R Z4757 u8 8) u72 72),Z459,Z459⟩,⟨Z1337,Z5634,Z1337,Z1337⟩,⟨(R u44 Z2152 44),(R Z6839 u99 99),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z2890⟩,⟨⟨Z565,(R (R Z4844 u8 8) u72 72),Z565,Z565⟩,⟨(R u29 Z1469 29),(R Z6066 u99 99),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),Z7271,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3237 u61 61)⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5081 u20 20) u84 84),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1650,(R Z6368 u99 99),Z1650,Z1650⟩,⟨(R u49 Z2532 49),Z7611,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3488⟩⟩,⟨⟨⟨Z182,Z3827,Z182,Z182⟩,⟨Z1191,(R (R Z5385 u20 20) u84 84),Z1191,Z1191⟩,⟨Z1966,Z6654,Z1966,Z1966⟩,(R u103 Z2829 103)⟩,⟨⟨Z495,(R (R Z4777 u8 8) u72 72),Z495,Z495⟩,⟨Z1359,Z5739,Z1359,Z1359⟩,⟨(R u44 Z2196 44),Z6870,(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R (R Z4872 u8 8) u72 72),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1495 93),Z6130,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z7347,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u124 Z3296 124)⟩,⟨⟨Z979,Z5177,Z979,Z979⟩,⟨Z1751,Z6430,Z1751,Z1751⟩,⟨(R u49 Z2579 49),Z7679,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5203 u20 20) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1756,Z6448,Z1756,Z1756⟩,⟨(R u49 Z2590 49),Z7692,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3847,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1196,(R (R Z5402 u20 20) u84 84),Z1196,Z1196⟩,⟨Z1973,Z6672,Z1973,Z1973⟩,Z2840⟩,⟨⟨Z500,(R (R (R (R Z4785 u8 8) u20 20) u72 72) u84 84),Z500,Z500⟩,⟨Z1375,Z5775,Z1375,Z1375⟩,⟨Z2231,Z6877,Z2231,Z2231⟩,Z3015⟩,⟨⟨Z605,(R (R Z4894 u8 8) u72 72),Z605,Z605⟩,⟨Z1500,Z6168,Z1500,Z1500⟩,⟨(R u109 Z2411 109),Z7360,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1111,Z5281,Z1111,Z1111⟩,⟨(R u44 Z1823 44),(R Z6500 u99 99),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u124 Z2659 124),(R Z7736 u99 99),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,⟨Z1236,Z5467,Z1236,Z1236⟩,⟨Z2042,Z6748,Z2042,Z2042⟩,Z2859⟩,⟨⟨Z533,(R (R Z4804 u8 8) u72 72),Z533,Z533⟩,⟨Z1403,Z5990,Z1403,Z1403⟩,⟨(R u44 Z2260 44),Z6998,(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z718 u80 80),(R (R Z4947 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1553,Z6218,Z1553,Z1553⟩,⟨(R Z2482 u108 108),Z7526,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3351⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨Z1135,(R (R Z5342 u20 20) u84 84),Z1135,Z1135⟩,⟨Z1856,Z6550,Z1856,Z1856⟩,⟨(R u62 Z2748 62),(R Z7782 u99 99),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4742 u8 8) u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1309,Z5598,Z1309,Z1309⟩,⟨(R u45 Z2084 45),Z6819,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2878⟩,⟨⟨Z554,(R (R Z4828 u8 8) u72 72),Z554,Z554⟩,⟨Z1440,Z6036,Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z7207,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u62 Z3169 62)⟩,⟨⟨(R u16 Z781 16),Z5017,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1592 93),Z6284,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7560,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z5368 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1930,(R Z6592 u99 99),Z1930,Z1930⟩,⟨Z2796,Z7847,Z2796,Z2796⟩⟩,⟨⟨Z475,(R (R Z4763 u8 8) u72 72),Z475,Z475⟩,⟨Z1347,Z5657,Z1347,Z1347⟩,⟨Z2172,(R Z6848 u99 99),Z2172,Z2172⟩,(R u113 Z2927 113)⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4852 u8 8) u72 72),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1484 93),Z6080,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7309,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3264⟩,⟨⟨Z926,Z5089,Z926,Z926⟩,⟨(R Z1657 u80 80),Z6386,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2553 113),Z7644,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z5213,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1762 u97 97),(R Z6458 u99 99),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2605 113),(R Z7702 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3855,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1200,(R (R Z5408 u20 20) u84 84),Z1200,Z1200⟩,⟨(R u103 Z2006 103),Z6682,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2844⟩,⟨⟨Z504,(R (R (R (R Z4789 u8 8) u20 20) u72 72) u84 84),Z504,Z504⟩,⟨Z1386,Z5813,Z1386,Z1386⟩,⟨(R (R Z2239 u99 99) u108 108),Z6920,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4908,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z6184,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),(R Z7369 u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,(R (R Z5316 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u44 Z1827 44),Z6516,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u124 Z2668 124),Z7742,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z295 u72 72),Z3884,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1251 u72 72),Z5490,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6758,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z2865⟩,⟨⟨Z537,(R (R Z4812 u8 8) u72 72),Z537,Z537⟩,⟨Z1409,Z5998,Z1409,Z1409⟩,⟨(R (R u44 Z2268 44) u60 60),Z7015,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,(R u124 Z3091 124)⟩,⟨⟨Z722,Z4972,Z722,Z722⟩,⟨(R u29 Z1557 29),Z6232,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z7534 u99 99),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3730,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,(R (R Z5347 u20 20) u84 84),Z1140,Z1140⟩,⟨(R (R Z1865 u99 99) u108 108),Z6558,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2757,(R Z7788 u99 99),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4750 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z5610,Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z6826,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2882⟩,⟨⟨Z558,(R (R Z4834 u8 8) u72 72),Z558,Z558⟩,⟨(R u124 Z1446 124),Z6052,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2324 109),Z7242,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R u16 Z789 16),Z5046,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1604,Z6354,Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z7592,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3452⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3816,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1180,(R (R Z5375 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1943,Z6610,Z1943,Z1943⟩,Z2817⟩,⟨⟨Z483,(R (R Z4769 u8 8) u72 72),Z483,Z483⟩,⟨Z1352,Z5710,Z1352,Z1352⟩,⟨(R Z2183 u108 108),(R Z6853 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2942⟩,⟨⟨(R u16 Z576 16),(R (R Z4859 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1488 93),Z6088,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),Z7321,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3272⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5106,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1733 u33 33),Z6400,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2557 113),Z7651,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z5226,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6474,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2626 u99 99),Z7711,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨Z1210,Z5433,Z1210,Z1210⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6700,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,Z2850⟩,⟨⟨Z508,(R (R (R (R Z4794 u8 8) u20 20) u72 72) u84 84),Z508,Z508⟩,⟨Z1391,Z5960,Z1391,Z1391⟩,⟨(R u44 Z2244 44),Z6977,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4930,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6194,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2435,Z7390,Z2435,Z2435⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1122,(R (R Z5321 u20 20) u84 84),Z1122,Z1122⟩,⟨Z1831,Z6530,Z1831,Z1831⟩,⟨(R u49 Z2682 49),Z7761,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,(R (R Z4734 u8 8) u72 72),Z300,Z300⟩,⟨(R u29 Z1255 29),Z5533,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2059 103),Z6778,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2869⟩,⟨⟨Z543,(R (R Z4816 u8 8) u72 72),Z543,Z543⟩,⟨Z1413,Z6010,Z1413,Z1413⟩,⟨(R (R u45 Z2312 45) u61 61),Z7087,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u124 Z3100 124)⟩,⟨⟨Z767,Z5002,Z767,Z767⟩,⟨(R u29 Z1568 29),Z6248,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2499 49),Z7540,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3763,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1145,(R (R Z5353 u20 20) u84 84),Z1145,Z1145⟩,⟨(R (R Z1869 u99 99) u108 108),Z6568,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2773,(R Z7793 u99 99),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4754 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5618,Z1330,Z1330⟩,⟨(R u44 Z2149 44),Z6833,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z2886⟩,⟨⟨Z562,(R (R Z4840 u8 8) u72 72),Z562,Z562⟩,⟨(R u124 Z1455 124),Z6060,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2330 45),(R Z7260 u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3233 u61 61)⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z5075 u20 20) u84 84),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1625 16),Z6362,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2529 49),(R Z7600 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3824,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1184,(R (R Z5381 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1954,Z6624,Z1954,Z1954⟩,(R u103 Z2821 103)⟩,⟨⟨Z489,(R (R Z4773 u8 8) u72 72),Z489,Z489⟩,⟨Z1356,Z5732,Z1356,Z1356⟩,⟨Z2187,Z6858,Z2187,Z2187⟩,(R u124 Z2975 124)⟩,⟨⟨(R u44 Z581 44),(R (R Z4867 u8 8) u72 72),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1492 93),Z6098,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z7341,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u62 Z3279 62)⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z5153,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1737 u33 33),(R Z6416 u99 99),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2576 49),(R Z7658 u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1101,Z5257,Z1101,Z1101⟩,⟨Z1819,Z6488,Z1819,Z1819⟩,⟨(R Z2651 u20 20),Z7729,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z270 u8 8),Z3876,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5439,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6721,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,Z2855⟩,⟨⟨Z512,(R (R Z4800 u8 8) u72 72),Z512,Z512⟩,⟨Z1395,Z5980,Z1395,Z1395⟩,⟨(R u44 Z2251 44),Z6991,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3051⟩,⟨⟨(R u16 Z682 16),(R (R Z4942 u20 20) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1529 93),Z6204,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z7507,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,(R (R Z5331 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u44 Z1835 44),Z6538,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2731,Z7767,Z2731,Z2731⟩⟩,⟨⟨Z340,(R (R Z4738 u8 8) u72 72),Z340,Z340⟩,⟨(R u93 Z1292 93),Z5568,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,Z6801,Z2068,Z2068⟩,Z2874⟩,⟨⟨Z547,(R (R Z4822 u8 8) u72 72),Z547,Z547⟩,⟨Z1425,Z6020,Z1425,Z1425⟩,⟨(R u109 Z2316 109),(R Z7142 u99 99),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨(R Z774 u80 80),Z5008,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),(R Z6260 u99 99),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z7544,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,(R (R Z5359 u20 20) u84 84),Z1154,Z1154⟩,⟨(R u109 Z1906 109),(R Z6582 u99 99),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2784 u126 126),Z7816,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z465,(R (R Z4758 u8 8) u72 72),Z465,Z465⟩,⟨Z1343,Z5639,Z1343,Z1343⟩,⟨Z2156,Z6840,Z2156,Z2156⟩,Z2892⟩,⟨⟨Z567,(R (R Z4845 u8 8) u72 72),Z567,Z567⟩,⟨(R u29 Z1470 29),(R Z6068 u99 99),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z7285,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3258⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5082 u20 20) u84 84),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),Z6370,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2549 113),Z7625,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z3829,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1192,(R (R Z5386 u20 20) u84 84),Z1192,Z1192⟩,⟨Z1967,Z6656,Z1967,Z1967⟩,(R u103 Z2830 103)⟩,⟨⟨Z496,(R (R Z4779 u8 8) u72 72),Z496,Z496⟩,⟨Z1360,Z5749,Z1360,Z1360⟩,⟨(R u44 Z2197 44),Z6872,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u44 Z585 44),(R (R Z4875 u8 8) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1496 93),Z6132,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z7351,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u124 Z3297 124)⟩,⟨⟨Z980,Z5179,Z980,Z980⟩,⟨Z1752,Z6432,Z1752,Z1752⟩,⟨(R u49 Z2586 49),Z7680,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29342 ok29342)
