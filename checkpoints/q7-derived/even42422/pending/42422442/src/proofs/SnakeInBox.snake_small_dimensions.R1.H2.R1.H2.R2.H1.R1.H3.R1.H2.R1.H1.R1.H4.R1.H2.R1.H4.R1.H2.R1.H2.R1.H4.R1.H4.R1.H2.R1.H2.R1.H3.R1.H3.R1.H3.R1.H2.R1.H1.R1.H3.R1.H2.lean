import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s37133 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 1107976778201088038) (lf 57349)) (node (lf 1026919682631049378) (lf 900814494413422636) (lf 792723704437309462) (lf 1026919682631049378)) (node (lf 864796144030826654) (lf 963856090620674076) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 900825487046672448) (lf 1925349) (lf 1925349))) (node (node (lf 9740061023700435124228) (lf 3391797) (lf 1108015258960576620) (lf 9740061023700435124228)) (node (lf 8707709974640019669132) (lf 1135014321366990912) (lf 9076843009546522525732) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 9150593953745941037086) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 1008918475173527628) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44531361898509) (lf 3244399) (lf 9076680864566774104072) (lf 44531361898509)) (node (lf 134702591025301) (lf 1134993975837704208) (lf 9076861061328427384936) (lf 134702591025301)) (node (lf 6510223377) (lf 8264925065921484406828) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 698136016963354636) (lf 2007157) (lf 2007157))) (node (node (lf 1220745) (lf 900809546141335580) (lf 7231862345302922264590) (lf 1220745)) (node (lf 1116998273120780468) (lf 1008922871206674448) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1007711) (lf 1116988373556199470) (lf 1007711) (lf 1007711)) (node (lf 8121147449) (lf 1130517865612050452) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1597579) (lf 3162383) (lf 138005085290612) (lf 1597579)) (node (lf 31338833174565) (lf 918829992434565166) (lf 936845489583292438) (lf 31338833174565)) (node (lf 46734412161093) (lf 7527046288075924013086) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 9298113881832055013440) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3522875) (lf 792711608869699592) (lf 13624270987)) (node (lf 131403519221927) (lf 1135019267223158860) (lf 9002839861568947552294) (lf 131403519221927)) (node (lf 59928820162629) (lf 918833285130780712) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 9298122900026426048596) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161436819) (lf 3187075) (lf 7674485122781442850828) (lf 14161436819)) (node (lf 65424767508503) (lf 918828887084204048) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704933445) (lf 9298023798844391161900) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028053) (lf 1130517865075179532) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164980977407000588) (lf 783715955963707422) (lf 1071953477867782158) (lf 10478164980977407000588)) (node (lf 2056381) (lf 774704900767809564) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 918833288486420532) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933496) (lf 828747553654112278) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 1130517868833275972) (lf 11074084997)) (node (lf 11611234443) (lf 963869287243235380) (lf 792724804888477732) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 7896026205547059920926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 9298077857433082495048) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049477) (lf 3293511) (lf 6789140484234552836104) (lf 95118293049477)) (node (lf 105564995961004) (lf 1008922877850550356) (lf 1107986675215024184) (lf 105564995961004)) (node (lf 130306960629957) (lf 918844280247222312) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735119) (lf 1135030259856408672) (lf 8523735119) (lf 8523735119))) (node (node (lf 99516339626117) (lf 13086556176) (lf 792724803277864972) (lf 99516339626117)) (node (lf 135801968320663) (lf 98964502642704) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 963864886713696300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69827109511223) (lf 738668412469018638) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302685) (lf 1134996726899245086) (lf 792716007721582612) (lf 1302685)) (node (lf 4094074925) (lf 7896017197248293535772) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 7379562420672666271798) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054703804) (lf 96768029392923) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 122887) (lf 3211559) (lf 1130537660848177232) (lf 122887)) (node (lf 130304007577771) (lf 1008913531129298998) (lf 7674674287159932289060) (lf 130304007577771)) (node (lf 5436416009) (lf 900806795349000222) (lf 5436416009) (lf 5436416009)) (node (lf 16577798375) (lf 9298167929425630068808) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 3342681) (lf 936845488643768328) (lf 25840603750411)) (node (lf 64324987412517) (lf 136350381621368) (lf 8560226100085774745656) (lf 64324987412517)) (node (lf 100949364644900102929465358) (lf 136347495546920) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449944145) (lf 828747552714588168) (lf 7449944145) (lf 7449944145))) (node (node (lf 12282159251) (lf 123158389325840) (lf 7674728317161321299980) (lf 12282159251)) (node (lf 66524279119913) (lf 918844280247222288) (lf 66524279119913) (lf 66524279119913)) (node (lf 5839167561) (lf 9298059828740921819182) (lf 5839167561) (lf 5839167561)) (node (lf 135805995245751) (lf 1130534357884059662) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1400995) (lf 13086867496) (lf 8560036929110215540756) (lf 1400995)) (node (lf 4362592311) (lf 7822320292945868685340) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 100064014483510) (lf 15101321375) (lf 15101321375)) (node (lf 1024121) (lf 96768164585510) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 9518673074317735018500) (lf 3482023) (lf 138001058758712) (lf 9518673074317735018500)) (node (lf 1368103) (lf 954857689941966892) (lf 8560027923010472411158) (lf 1368103)) (node (lf 106115691389105) (lf 9298275991627431346204) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 8265060184905422045248) (lf 1925351) (lf 1925351))) (node (node (lf 9740205152083120300038) (lf 3359031) (lf 1108016360619688046) (lf 9740205152083120300038)) (node (lf 61026049810447) (lf 109962102161480) (lf 828759099599945766) (lf 61026049810447)) (node (lf 1044949476249731208) (lf 1116979577463177246) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1925227) (lf 1008922871206674510) (lf 1925227) (lf 1925227))) (node (node (lf 10035389073414974177288) (lf 3457393) (lf 8707908112678497615880) (lf 10035389073414974177288)) (node (lf 134702322458773) (lf 98959536488464) (lf 134702322458773) (lf 134702322458773)) (node (lf 15034097868) (lf 7896017206044386557996) (lf 15034097868) (lf 15034097868)) (node (lf 68727597867061) (lf 698140415009931276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101165137297544) (lf 107212853329948) (lf 9002749776382260445198) (lf 101165137297544)) (node (lf 516139) (lf 1117015860944044048) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 7379562419573154644020) (lf 1810643) (lf 1810643)) (node (lf 8121131113) (lf 1130533258775068692) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 872488965) (lf 3457297) (lf 1130511270958104632) (lf 872488965)) (node (lf 57728185999399) (lf 1008913530592428078) (lf 8560117995003019984918) (lf 57728185999399)) (node (lf 11953868503918762827780) (lf 774706005782396958) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7315693637) (lf 9298122889031309770816) (lf 7315693637) (lf 7315693637))) (node (node (lf 15944059559947) (lf 3473729) (lf 8781289765007005958152) (lf 15944059559947)) (node (lf 96218744414351) (lf 116559171977294) (lf 9002893904764476096550) (lf 96218744414351)) (node (lf 59928551661581) (lf 98964502642728) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1008922873220038740) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190509587) (lf 3416479) (lf 6789068428839538032652) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 94566456066064) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433429) (lf 8265042159511796252716) (lf 7852433429) (lf 7852433429)) (node (lf 136905641074869) (lf 1130533258238197772) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10537312397) (lf 878307491057238046) (lf 8560117990604973473806) (lf 10537312397)) (node (lf 2056383) (lf 1008892084880736284) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 98964502855732) (lf 6510321741) (lf 6510321741)) (node (lf 136905574121656) (lf 1044920335768289302) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 1130533261996294212) (lf 13221601413)) (node (lf 15771984011) (lf 1116991674574110772) (lf 8560036937906308562980) (lf 15771984011)) (node (lf 1468229559387799624) (lf 7379562407478526738462) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 1892455) (lf 1008916274136858696) (lf 1892455) (lf 1892455))) (node (node (lf 774704907278172292) (lf 3457357) (lf 8707601867903835865096) (lf 774704907278172292)) (node (lf 3691421747) (lf 116559172321364) (lf 1044949474571255888) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1008916274136809512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438094895) (lf 1130480481410842632) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1237015) (lf 100066497314832) (lf 828759097855115276) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1008906378532012048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974935) (lf 1116987274044571692) (lf 974935) (lf 974935)) (node (lf 69826975162423) (lf 138000521609230) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15101075615) (lf 94568939094056) (lf 9002686729286012026900) (lf 15101075615)) (node (lf 8389107757) (lf 819740902544556060) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 864791192469504054) (lf 16980353181) (lf 16980353181)) (node (lf 8523800687) (lf 828752501791981604) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 1071984265065775208) (lf 9597689991)) (node (lf 97318390243469) (lf 900825483422728227) (lf 9002839860469435924516) (lf 97318390243469)) (node (lf 5436416069) (lf 9150503881753393463326) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 1135017065716875336) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370651179753903570950) (lf 3490139) (lf 1107982274484158472) (lf 81605370651179753903570950)) (node (lf 64324987297813) (lf 711654505045000208) (lf 9003056044246666379320) (lf 64324987297813)) (node (lf 44535523155985) (lf 1117009263874179112) (lf 44535523155985) (lf 44535523155985)) (node (lf 893009) (lf 936833943771676680) (lf 893009) (lf 893009))) (node (node (lf 14429708439) (lf 138551552344080) (lf 9076861010750892507148) (lf 14429708439)) (node (lf 11511308769138242404392) (lf 1008916274136809488) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510256201) (lf 1008901980485697582) (lf 6510256201) (lf 6510256201)) (node (lf 1117028513516011702) (lf 1130485979774369812) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 24741763391493) (lf 117653515862051) (lf 8560117993903508357140) (lf 24741763391493)) (node (lf 4228309039) (lf 7822338307344378200092) (lf 4228309039) (lf 4228309039)) (node (lf 6510321745) (lf 9150593966940080570422) (lf 6510321745) (lf 6510321745)) (node (lf 1024065) (lf 882796796832153638) (lf 1024065) (lf 1024065))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 138002669371472) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1116987276527599660) (lf 9076536757075279380502) (lf 88859811120685952352403462)) (node (lf 12953559225) (lf 819741997224230942) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 954868679756595264) (lf 1990891) (lf 1990891))) (node (node (lf 109960357789828) (lf 3211577) (lf 792710509358055432) (lf 109960357789828)) (node (lf 11142328850567594852390) (lf 109964250038344) (lf 1062946280223637542) (lf 11142328850567594852390)) (node (lf 5167996939) (lf 94563234840616) (lf 5167996939) (lf 5167996939)) (node (lf 15906726059) (lf 117656200593486) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 3277173) (lf 8781713103371979554824) (lf 1204243)) (node (lf 9002839869819446395028) (lf 112155286634512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 819749698637578284) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187077582258228) (lf 96767426265100) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1286299) (lf 1008895937198424092) (lf 7231871352502177021966) (lf 1286299)) (node (lf 417819) (lf 138546921832464) (lf 417819) (lf 417819)) (node (lf 1827027) (lf 7896071253637961613364) (lf 1827027) (lf 1827027)) (node (lf 8121032761) (lf 1130537656821645332) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 1130531062167699512) (lf 1409392645)) (node (lf 57727112224777) (lf 107214061682734) (lf 9076680872263355498518) (lf 57727112224777)) (node (lf 117111747322053) (lf 783713205037154334) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 1008911878103760960) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217707533) (lf 3227973) (lf 6789068426640514777096) (lf 42334217707533)) (node (lf 8781505959783715651750) (lf 136352529055822) (lf 9076843010646034153510) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 900825483422728232) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127393965) (lf 9150593984532266614870) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182981059645553156100) (lf 3383707) (lf 9076473701182937939980) (lf 10182981059645553156100)) (node (lf 105015777091751) (lf 1116988373152940048) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 8265060173910305767468) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513076) (lf 1130537656284774412) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 34636696838159) (lf 89620801503262) (lf 8560226076996030562318) (lf 34636696838159)) (node (lf 1400987) (lf 7379472334386467536924) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 954862085505450036) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 1071941933532561430) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7231862348606289805445) (lf 3490079) (lf 1130537660042870852) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 864791194952532022) (lf 882802294994272292) (lf 59926403915789)) (node (lf 1468229559387799558) (lf 7896071241543333707806) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 7047274535) (lf 7896161336625625464904) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980775231620) (lf 3408207) (lf 6789149491433807593480) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 117656200593443) (lf 1108015262517346412) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 112155421147176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 698140414741495816) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238650327047) (lf 109962102112272) (lf 1062946278478807052) (lf 30238650327047)) (node (lf 35737953558581) (lf 918839882200645648) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 819750794927980590) (lf 135804116164759) (lf 135804116164759)) (node (lf 113038991888536552793096246) (lf 1130511268139532302) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 123158188507292) (lf 105564055535656) (lf 7231862348601457147924) (lf 123158188507292)) (node (lf 12953559197) (lf 7822284264148849655836) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 8265042165009354391606) (lf 6510338079) (lf 6510338079)) (node (lf 8523849825) (lf 1130517866685792292) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 1108013062084804712) (lf 11208351879)) (node (lf 130304007577741) (lf 105564055650368) (lf 8707745998485074772004) (lf 130304007577741)) (node (lf 4899512329) (lf 1134993975838097438) (lf 4899512329) (lf 4899512329)) (node (lf 7047258153) (lf 112158642389068) (lf 7047258153) (lf 7047258153))) (node (node (lf 96217938911367) (lf 3162467) (lf 8707691939896383438856) (lf 96217938911367)) (node (lf 93091568025196665124454420) (lf 85767141687312) (lf 9076734940747651481668) (lf 93091568025196665124454420)) (node (lf 53331750412305) (lf 1135024762163740712) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986913395) (lf 1062934733338279944) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782210711) (lf 878288799225069596) (lf 8559955861018387841038) (lf 118209782210711)) (node (lf 136901614297269) (lf 954875276826345488) (lf 136901614297269) (lf 136901614297269)) (node (lf 1549304248956272724) (lf 9298113871936450363438) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2039929) (lf 96767426330644) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414894044227608610) (lf 138549404860456) (lf 7674728321559367811092) (lf 88255274414894044227608610)) (node (lf 8523341871) (lf 963856087936253980) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 1135007170112225334) (lf 123709958095056) (lf 123709958095056)) (node (lf 8120967233) (lf 1044926383417786406) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 138004548419692) (lf 1335431)) (node (lf 819750800901554310) (lf 107213927465004) (lf 8560036930209727168534) (lf 819750800901554310)) (node (lf 1614019) (lf 1008893184392364062) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1135012667535769664) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3391803) (lf 8707493781512778776584) (lf 9597722763)) (node (lf 97318524510375) (lf 954875282128011340) (lf 7674674288259443916838) (lf 97318524510375)) (node (lf 1053954476615417994) (lf 1008901980485435432) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389501035) (lf 1135043453861691470) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013707411) (lf 3252619) (lf 9076870015751124008968) (lf 12013707411)) (node (lf 31339772796967) (lf 138546786926608) (lf 31339772796967) (lf 31339772796967)) (node (lf 16309215443) (lf 7822284272944942678060) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320661) (lf 1130504670935449612) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1286173) (lf 107212853723164) (lf 9002758783581515202574) (lf 1286173)) (node (lf 1564861) (lf 8264852999531353325596) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 864790092957876276) (lf 1728715) (lf 1728715)) (node (lf 136905775554745) (lf 747682760361295894) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4630683653) (lf 3277079) (lf 1130534360702631992) (lf 4630683653)) (node (lf 3154485291) (lf 98966985883700) (lf 9076843001849941131286) (lf 3154485291)) (node (lf 125908377247941) (lf 9150395795362336374814) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 918844280381472840) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017446539126980612) (lf 3162439) (lf 6789077433839769534472) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 963886874261880867) (lf 1044936280431722552) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 1008911876090232872) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930401964) (lf 1117010363788755030) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12147990677) (lf 89620666875920) (lf 7674584201973245181964) (lf 12147990677)) (node (lf 100617327796375) (lf 900818886352863248) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 7896161321232462676012) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040562678857908) (lf 698140415144149006) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613777399822) (lf 1008895937332641822) (lf 9076861011850404134926) (lf 10551960982613777399822)) (node (lf 1548349) (lf 8264925057125391384604) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1008905281033994292) (lf 15101305037) (lf 15101305037)) (node (lf 114852565098911132447113276) (lf 1107970730551590934) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 1130531063778312272) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 954863187500105782) (lf 1071953479344177188) (lf 11068532865973856059404)) (node (lf 7047028805) (lf 864777998329970718) (lf 7047028805) (lf 7047028805)) (node (lf 974951) (lf 954873080621727816) (lf 974951) (lf 974951))) (node (node (lf 17043571204103) (lf 3178841) (lf 8707610875103090622472) (lf 17043571204103)) (node (lf 1482805) (lf 1135030264486920288) (lf 8707746009480191049784) (lf 1482805)) (node (lf 52232238784527) (lf 1135019264605519912) (lf 52232238784527) (lf 52232238784527)) (node (lf 7449976937) (lf 747682759421771784) (lf 7449976937) (lf 7449976937))) (node (node (lf 10256777044238822162438) (lf 13086867472) (lf 8560117989505461846028) (lf 10256777044238822162438)) (node (lf 66524816023607) (lf 1008911876090232848) (lf 66524816023607) (lf 66524816023607)) (node (lf 135254360342678) (lf 9298023799943902789678) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905775538359) (lf 1130531059349127182) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 352291) (lf 112155286634531) (lf 9002749779680795328532) (lf 352291)) (node (lf 16980091061) (lf 9298023790048298139676) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 8265060179407863906358) (lf 8523604047) (lf 8523604047)) (node (lf 8523817025) (lf 1130533259848810532) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 22541129293831) (lf 3408175) (lf 1099008061853302892) (lf 22541129293831)) (node (lf 6936768500368374268044) (lf 1008911880586788928) (lf 8781587017975575740452) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 954849990877544478) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 8265105227498765598796) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 95668115988618) (lf 3211625) (lf 8560172030501967134728) (lf 95668115988618)) (node (lf 134702322573461) (lf 900806791724777488) (lf 9076870048736472842308) (lf 134702322573461)) (node (lf 53331750395921) (lf 123153758814248) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 1098963530357309448) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416376981) (lf 810737553593761820) (lf 9076473702282449567758) (lf 12416376981)) (node (lf 12953526453) (lf 117653516173328) (lf 12953526453) (lf 12953526453)) (node (lf 778333) (lf 9150593962542034059310) (lf 778333) (lf 778333)) (node (lf 991351) (lf 828743703551475732) (lf 991351) (lf 991351))) (node (node (lf 99517413499013) (lf 783720904101576748) (lf 8781695095570539806740) (lf 99517413499013)) (node (lf 12953575583) (lf 8265096193911231774748) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 7896107289032050409536) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 1071947981182058534) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 1130538757541249062) (lf 90117)) (node (lf 1026915284114751620) (lf 918828892922937388) (lf 6789140491931134230550) (lf 1026915284114751620)) (node (lf 1581121) (lf 9150593952646429409308) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 918839882334961728) (lf 1990885) (lf 1990885))) (node (node (lf 9740205138888510980100) (lf 3424565) (lf 1130538762238869612) (lf 9740205138888510980100)) (node (lf 8707709976289488437388) (lf 105564056043584) (lf 8781713118765142343716) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 9298167906335885885470) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 9298276018015710412876) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 44531361898505) (lf 3285391) (lf 8560226073697495678984) (lf 44531361898505)) (node (lf 103915996881045) (lf 86869874556944) (lf 9076870070726705397868) (lf 103915996881045)) (node (lf 123709085556937) (lf 783720901618548780) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727597867123) (lf 698139315498287116) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1515669) (lf 918823944650850332) (lf 7674584203072756809742) (lf 1515669)) (node (lf 516157) (lf 116556688949264) (lf 516157) (lf 516157)) (node (lf 614427) (lf 1135002772065714222) (lf 614427) (lf 614427)) (node (lf 8121131113) (lf 1044920335634071572) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1335443) (lf 3244303) (lf 135251742646390) (lf 1335443)) (node (lf 22542605918217) (lf 107214061289518) (lf 1044931880640380950) (lf 22542605918217)) (node (lf 55531042086981) (lf 7895981169550786134046) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 954868682575216704) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3350935) (lf 7674485120582419595272) (lf 13624500363)) (node (lf 105015240155279) (lf 1135019269370642508) (lf 9076626837863919976486) (lf 105015240155279)) (node (lf 44535388872717) (lf 954862082686615592) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 963886876946251860) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 8559928838321111941132) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 94563234840592) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933397) (lf 864785694911365164) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028021) (lf 1044920335097200652) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164998020038606868) (lf 810737553727979550) (lf 1107982274886811662) (lf 10478164998020038606868)) (node (lf 1564851) (lf 864776894657396764) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 954862082686828596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905708437688) (lf 1130504671606538262) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 1044942876092203076) (lf 13221568645)) (node (lf 15772000427) (lf 963877534721294388) (lf 6789149506826970382372) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 8264961087021922041886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 918844283602698312) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093893) (lf 3342663) (lf 7231862342004387381256) (lf 112710479093893)) (node (lf 12886352046) (lf 1117009266760155220) (lf 1044942877501489220) (lf 12886352046)) (node (lf 121509793800333) (lf 109956397858856) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735087) (lf 1135043453995942008) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136348821) (lf 94568939094032) (lf 6789149493632830849036) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 864791188308672528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 9150593961442522431532) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440148023) (lf 747682759824424974) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15100797085) (lf 1135014319085289502) (lf 6789077440436839301140) (lf 15100797085)) (node (lf 4094074909) (lf 8264952078723155656732) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 864791189248278582) (lf 14832803997) (lf 14832803997)) (node (lf 1139548161054572732) (lf 96768030367780) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617434119) (lf 3260711) (lf 1130538760359821392) (lf 2617434119)) (node (lf 95119232770189) (lf 1116992774085738550) (lf 8560118002699601379364) (lf 95119232770189)) (node (lf 860233) (lf 918821190637289502) (lf 860233) (lf 860233)) (node (lf 15638257831) (lf 1008916276150272072) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794827) (lf 3359067) (lf 1044931879700856840) (lf 43432789794827)) (node (lf 31339638464533) (lf 136352529105016) (lf 8781587028970692018232) (lf 31339638464533)) (node (lf 1712209) (lf 138546787237928) (lf 1712209) (lf 1712209)) (node (lf 909393) (lf 1130504670667014152) (lf 909393) (lf 909393))) (node (node (lf 14429642899) (lf 136350381572112) (lf 8560172032700990390284) (lf 14429642899)) (node (lf 66524816023593) (lf 109956397858832) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120885333) (lf 900815591442022446) (lf 8120885333) (lf 8120885333)) (node (lf 135805189939383) (lf 1098963530759962638) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1466531) (lf 116553870016547) (lf 828759098391986196) (lf 1466531)) (node (lf 4362592303) (lf 7896107269240841109532) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 8265096208204882935862) (lf 14967038111) (lf 14967038111)) (node (lf 8389599329) (lf 138000521805862) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 107763951951940) (lf 1106053)) (node (lf 30239724216359) (lf 963864884028997667) (lf 8707601875600417259542) (lf 30239724216359)) (node (lf 12953575609) (lf 1116978477951549468) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 9150503900445091135552) (lf 1990887) (lf 1990887))) (node (node (lf 9740205152083120300036) (lf 3408183) (lf 1130538762373087342) (lf 9740205152083120300036)) (node (lf 34637770711055) (lf 109964249645128) (lf 882802295128490022) (lf 34637770711055)) (node (lf 127556839309448) (lf 1134993975972691998) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449976939) (lf 1117009263874179150) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023080250851340) (lf 3482023) (lf 8781695088973470040072) (lf 1225023080250851340)) (node (lf 6936804533563976614036) (lf 100059182333968) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15034097864) (lf 8264952087519248678956) (lf 15034097864) (lf 15034097864)) (node (lf 66528305913909) (lf 738675560435449868) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269787) (lf 954852741669879836) (lf 9076536752677232869390) (lf 1269787)) (node (lf 516123) (lf 1135030259721961488) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 7527136372163099492404) (lf 1810635) (lf 1810635)) (node (lf 66528306077753) (lf 1071941933398343700) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 936849887965347896) (lf 1409359877)) (node (lf 57727112241161) (lf 1116988376039227438) (lf 9076626829067826954262) (lf 57727112241161)) (node (lf 11953940561512800755716) (lf 783713201815928862) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693605) (lf 963875881829974080) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957888523) (lf 3547567) (lf 6051198663690790535176) (lf 24740957888523)) (node (lf 131403384938639) (lf 116561319460942) (lf 8560226090190170095654) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 918834384642424872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590605) (lf 9298276022413756923988) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801187861) (lf 3473789) (lf 7674512144379207122956) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 918829986595848208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 900814491930394668) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 1071941932861472780) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 103914386137229) (lf 900827138461597726) (lf 8781478919489890746382) (lf 103914386137229)) (node (lf 1466539) (lf 1116978477548240924) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 8265096207105371308084) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 1130531059885998102) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 1071964473856475204) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1135006073083625524) (lf 8707610890496253411364) (lf 8633859947400709554314)) (node (lf 1468220762757857286) (lf 7527136360068471586846) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 7449944167) (lf 1117002666804363336) (lf 7449944167) (lf 7449944167))) (node (node (lf 918820095354028164) (lf 3490125) (lf 8781388844198808289288) (lf 918820095354028164)) (node (lf 3691405331) (lf 116561319805012) (lf 1071971072335528016) (lf 3691405331)) (node (lf 8117504253868195217548) (lf 1117002666804314152) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361574202983892762670) (lf 698136016694919176) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 30238650327059) (lf 105564055535632) (lf 882802293383659532) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 1116992771199516688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 712727) (lf 1135001672554086444) (lf 712727) (lf 712727)) (node (lf 69826975031351) (lf 828747553117241358) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1581213) (lf 95668450738216) (lf 6125057704176870785044) (lf 1581213)) (node (lf 8389107741) (lf 7379562406379015110684) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 900819986267308086) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 1130504672546062372) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134560903) (lf 3375405) (lf 1130534363923857512) (lf 10134560903)) (node (lf 130304007577765) (lf 900827140743299136) (lf 9076626836764408348708) (lf 130304007577765)) (node (lf 57729796874309) (lf 918821193858514974) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365787996326) (lf 963882476215320652) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 81605370723237347941498886) (lf 3539291) (lf 7231952413996934955016) (lf 81605370723237347941498886)) (node (lf 93089501971846011145191444) (lf 85764591550480) (lf 9076861034940148318264) (lf 93089501971846011145191444)) (node (lf 5436465225) (lf 1135023662652096552) (lf 5436465225) (lf 5436465225)) (node (lf 860241) (lf 1130517864806744072) (lf 860241) (lf 860241))) (node (node (lf 12282159239) (lf 10939777040) (lf 5534689832924518449166) (lf 12282159239)) (node (lf 11511308769138242388008) (lf 1135017065582231568) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 8120967253) (lf 1116988373153202222) (lf 8120967253) (lf 8120967253)) (node (lf 9150697582724241866934) (lf 738675560972320788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29140078338053) (lf 117660831105064) (lf 8707691946493453205524) (lf 29140078338053)) (node (lf 4228309023) (lf 7896125283639350624284) (lf 4228309023) (lf 4228309023)) (node (lf 794705) (lf 9298167919530025418806) (lf 794705) (lf 794705)) (node (lf 8389402689) (lf 1130511269750145062) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 127555161251944) (lf 1597573)) (node (lf 100617059360903) (lf 1116999921515298860) (lf 792724803948953622) (lf 100617059360903)) (node (lf 12953559217) (lf 864777994169024542) (lf 12953559217) (lf 12953559217)) (node (lf 1925315) (lf 963875879145553984) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3277113) (lf 6789032397843495747592) (lf 1138699)) (node (lf 11142328842320922066958) (lf 112155421147171) (lf 1098975077242667046) (lf 11142328842320922066958)) (node (lf 15772262603) (lf 1008900880973791272) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 1117015860944044110) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 3309941) (lf 9003074032256896827400) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 5234819088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 7379562415175108132908) (lf 14430150867) (lf 14430150867)) (node (lf 112434528969722038816768052) (lf 96766419492876) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1302683) (lf 1008913529384468508) (lf 7674593210272011567118) (lf 1302683)) (node (lf 352283) (lf 7084261378811794538524) (lf 352283) (lf 352283)) (node (lf 1827019) (lf 8265006135112823734324) (lf 1827019) (lf 1827019)) (node (lf 991289) (lf 1107970730417373204) (lf 991289) (lf 991289)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 1062950677531951160) (lf 2483134469)) (node (lf 57728185999369) (lf 819754099167117364) (lf 8560226081394077073430) (lf 57728185999369)) (node (lf 125907840344261) (lf 7084360459103108497438) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 9298276011418640646208) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3260741) (lf 8559955857719852957704) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 138551552344142) (lf 9076861025044543668262) (lf 8781442908838841073806)) (node (lf 130306155323595) (lf 918839882200645672) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598604) (lf 9298167937122211463254) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12147925139) (lf 3408255) (lf 6125057699778824273932) (lf 12147925139)) (node (lf 101717107859607) (lf 95665967710224) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 918828890439909420) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618382004) (lf 1107970729880502284) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551816850382935736334) (lf 954852741804097566) (lf 8781587005880947834894) (lf 10551816850382935736334)) (node (lf 2056363) (lf 7895981168451274506268) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 9150548929844295155764) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 1130534358420930582) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3522847) (lf 1107993270875504708) (lf 1105927)) (node (lf 11068316684945203691532) (lf 918834390481076278) (lf 936845490522816548) (lf 11068316684945203691532)) (node (lf 1646665) (lf 8265006123018195828766) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 8265096218100487585864) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828892453707908) (lf 3457359) (lf 7231871349203642138632) (lf 918828892453707908)) (node (lf 12282388627) (lf 117660831432790) (lf 1108016362028974190) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 954875276826345512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040935598) (lf 1130485978969063432) (lf 16040935598) (lf 16040935598))) (node (node (lf 47832447049751) (lf 109964249595920) (lf 1098975075497836556) (lf 47832447049751)) (node (lf 31339772813353) (lf 105558351282192) (lf 31339772813353) (lf 31339772813353)) (node (lf 135254830145746) (lf 7896026214343152943150) (lf 135254830145746) (lf 135254830145746)) (node (lf 113039213253971785714155574) (lf 936833944174329870) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1335331) (lf 107215269134376) (lf 7674584206371291693076) (lf 1335331)) (node (lf 16980123837) (lf 7896071240443822080028) (lf 16980123837) (lf 16980123837)) (node (lf 6376054863) (lf 9150485880549023481910) (lf 6376054863) (lf 6376054863)) (node (lf 8523849793) (lf 1044925283906158628) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 11208417415) (lf 3506477) (lf 1130538761970434152) (lf 11208417415)) (node (lf 103915460010125) (lf 107215269249088) (lf 9002893903664964468772) (lf 103915460010125)) (node (lf 57729259970569) (lf 86869874950174) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032745) (lf 8265096220299510841420) (lf 8121032745) (lf 8121032745))) (node (node (lf 783713206178758790) (lf 3195235) (lf 8781478916191355863048) (lf 783713206178758790)) (node (lf 101716973740197) (lf 1008892084880637968) (lf 9003074065242245660740) (lf 101716973740197)) (node (lf 5436465169) (lf 117656200593448) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 1130533257969762312) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551422750854) (lf 89620666974236) (lf 6051207674188580175886) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 1008918473160097808) (lf 12953526455) (lf 12953526455)) (node (lf 1549304248285167688) (lf 954858786970566702) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8121147509) (lf 96766956363796) (lf 8121147509) (lf 8121147509))) (node (node (lf 88255274378863047984037892) (lf 138551552344104) (lf 8560172037099036901396) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 1008892084881047580) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 7527172407557188288576) (lf 843877) (lf 843877)) (node (lf 794689) (lf 1130531060959739942) (lf 794689) (lf 794689))))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 130853696135278) (lf 1597575)) (node (lf 1035927981531652258) (lf 810743601377476654) (lf 9076545764274534137878) (lf 1035927981531652258)) (node (lf 1663171) (lf 1116979577059868702) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 105561572622400) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3440955) (lf 8781280757807751200776) (lf 11476770955)) (node (lf 97318524510351) (lf 1008918477656555596) (lf 8560118003799113007142) (lf 97318524510351)) (node (lf 1679437) (lf 95665967710248) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 136347898544206) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161191059) (lf 3277175) (lf 6051171644292049518604) (lf 14161191059)) (node (lf 34638441930775) (lf 8456044560) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134419) (lf 7896071249239915102252) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320629) (lf 882790748511567884) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 33537050976269) (lf 89620801191966) (lf 828759097989333006) (lf 33537050976269)) (node (lf 1548467) (lf 9150296715071022415900) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 7822320306140008218676) (lf 2056403) (lf 2056403)) (node (lf 136905775456441) (lf 1130494776001740822) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630814725) (lf 3293463) (lf 1130537659237564472) (lf 4630814725)) (node (lf 3020251147) (lf 107214463942708) (lf 9076861016248450646038) (lf 3020251147)) (node (lf 117111747289221) (lf 810734802801426462) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 7822338331533634011208) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 3211591) (lf 8559964864919107715080) (lf 95118293049483)) (node (lf 106114751783085) (lf 963886879429279828) (lf 1062950678941237304) (lf 106114751783085)) (node (lf 130306155323589) (lf 1116998268757737512) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 1135024762298269782) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12147925125) (lf 107212852920336) (lf 8707601870102859120652) (lf 12147925125)) (node (lf 135801968418983) (lf 98961281417232) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 8265096202707324796972) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 1130485979371716622) (lf 2023543) (lf 2023543))) (node (node (lf 10671546511) (lf 1008913529518686238) (lf 9076870019049658892302) (lf 10671546511)) (node (lf 4362575925) (lf 783712105525526556) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 9298276004821570879540) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527069) (lf 1130538756467507222) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 73735) (lf 3309861) (lf 1062963871671484496) (lf 73735)) (node (lf 11068532865973856010252) (lf 963870386754863158) (lf 1098975077108449316) (lf 11068532865973856010252)) (node (lf 4899512329) (lf 7896107270340352737310) (lf 4899512329) (lf 4899512329)) (node (lf 7986798631) (lf 9150548940839411433544) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603766799) (lf 3211609) (lf 9002758780282980319240) (lf 25840603766799)) (node (lf 31339638579237) (lf 123156242088032) (lf 8781532985775163473976) (lf 31339638579237)) (node (lf 61028331806735) (lf 112158642372648) (lf 61028331806735) (lf 61028331806735)) (node (lf 909421) (lf 1130494775062216712) (lf 909421) (lf 909421))) (node (node (lf 10256777044239291965446) (lf 116559171977232) (lf 8707691942095406694412) (lf 10256777044239291965446)) (node (lf 66524279136297) (lf 1116998268757737488) (lf 66524279136297) (lf 66524279136297)) (node (lf 135254830145686) (lf 864786794422992942) (lf 135254830145686) (lf 135254830145686)) (node (lf 136905775440087) (lf 1062934733740933134) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 417827) (lf 112161125400616) (lf 9076536755975767752724) (lf 417827)) (node (lf 16980091053) (lf 864776898818342940) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 963870381587415094) (lf 6375989279) (lf 6375989279)) (node (lf 1040481) (lf 1071946881670430756) (lf 1040481) (lf 1040481)))) (node (node (node (lf 22541129293829) (lf 3457327) (lf 1130537662727225452) (lf 22541129293829)) (node (lf 8707709976289488486564) (lf 1008913531800387648) (lf 9002947946860493013028) (lf 8707709976289488486564)) (node (lf 7047028745) (lf 8265105202209998159902) (lf 7047028745) (lf 7047028745)) (node (lf 136904835899593) (lf 9150548943038434689100) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95668115988614) (lf 3260777) (lf 8707745983091911983112) (lf 95668115988614)) (node (lf 103916265447589) (lf 918821190502694928) (lf 8707908152260916215888) (lf 103916265447589)) (node (lf 5436448785) (lf 1135043453861691432) (lf 5436448785) (lf 5436448785)) (node (lf 16577880243) (lf 1130537656016338952) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237129) (lf 819744752848519196) (lf 6125057700878335901710) (lf 1237129)) (node (lf 136902151184565) (lf 123151745400848) (lf 136902151184565) (lf 136902151184565)) (node (lf 761931) (lf 9298167915131978907694) (lf 761931) (lf 761931)) (node (lf 8121147449) (lf 1130504671472320532) (lf 8121147449) (lf 8121147449))) (node (node (lf 125906229502117) (lf 810742501865848876) (lf 9003056024455457079316) (lf 125906229502117)) (node (lf 12819292335) (lf 954848891365916700) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 8265042170506912530496) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 1130534359494672422) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3326211) (lf 101166881374235) (lf 155653)) (node (lf 1026919682161262724) (lf 918841537910636588) (lf 7231862349700968775702) (lf 1026919682161262724)) (node (lf 4362592313) (lf 9298167905236374257692) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 7822338327135587500096) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605864921497911300) (lf 3473717) (lf 1099009161364930670) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 107215269642304) (lf 9076861023945032040484) (lf 1433647)) (node (lf 127557309112516) (lf 1008893186406088734) (lf 127557309112516) (lf 127557309112516)) (node (lf 136355080093896) (lf 1117004866230616140) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 44531361882121) (lf 3309935) (lf 8707800026287440527368) (lf 44531361882121)) (node (lf 134702859460773) (lf 94560953106448) (lf 9076897092324469669996) (lf 134702859460773)) (node (lf 123159329734856) (lf 7084360466799689891884) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329415221) (lf 666609718919331852) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12416360585) (lf 918841536836894748) (lf 8560027918612425900046) (lf 12416360585)) (node (lf 499755) (lf 1008923970718318608) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 7822239241346715402292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 991349) (lf 1130531059751780372) (lf 991349) (lf 991349)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 138005219508342) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 954858789453594670) (lf 1107982275423682582) (lf 57727112241189)) (node (lf 46734412128261) (lf 8264916051025648255006) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258149) (lf 8265105220901695832128) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 8559928836122088685576) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 112161125810252) (lf 8560172046994641551398) (lf 131404458762415)) (node (lf 51132727140365) (lf 1008905279020367912) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104127639757) (lf 9150593983432754987092) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 3375485) (lf 6051198665889813790732) (lf 1220629)) (node (lf 65424633258023) (lf 1008900880973791248) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852433477) (lf 7527172396562072010796) (lf 7852433477) (lf 7852433477)) (node (lf 136905641205973) (lf 1130531059214909452) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164998020038606860) (lf 819744752982736926) (lf 7231952417295469838350) (lf 10478164998020038606860)) (node (lf 1564843) (lf 918820090991149084) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 963869282075787316) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 882790749182656534) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 1130531062973005892) (lf 10000375941)) (node (lf 11745452171) (lf 1008905283517022260) (lf 7231871364596804927524) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 9150404802561591132190) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 954873077803106376) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 3375437) (lf 7674584199774221926408) (lf 112711552835717)) (node (lf 12886352044) (lf 1135023665269669972) (lf 1062957276011003972) (lf 12886352044)) (node (lf 130305886822541) (lf 954873077803057192) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 129752774959212) (lf 7449731119) (lf 7449731119))) (node (node (lf 117110136283269) (lf 95668450738192) (lf 7231871351402665394188) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 954863182198259728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9298167914032467279916) (lf 1761367) (lf 1761367)) (node (lf 69826975260727) (lf 1130494775464869902) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1581215) (lf 89620801896478) (lf 7231799298206673846292) (lf 1581215)) (node (lf 8389107765) (lf 810733703289798684) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 8265006136212335362102) (lf 16980353229) (lf 16980353229)) (node (lf 1139548160517701820) (lf 96768030105636) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 188423) (lf 3309863) (lf 1062977065811017832) (lf 188423)) (node (lf 130303739125925) (lf 1135007172595253302) (lf 8707691955289546227748) (lf 130303739125925)) (node (lf 598025) (lf 7896125284738862252062) (lf 598025) (lf 598025)) (node (lf 16577847527) (lf 9298276015816687157320) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863536651) (lf 3391835) (lf 1071953477465128968) (lf 43433863536651)) (node (lf 64325255864357) (lf 138549404876924) (lf 8707908139066776682552) (lf 64325255864357)) (node (lf 53331750412365) (lf 8456355880) (lf 53331750412365) (lf 53331750412365)) (node (lf 893033) (lf 882790748243132424) (lf 893033) (lf 893033))) (node (node (lf 10671546503) (lf 136352529055760) (lf 8560226075896518934540) (lf 10671546503)) (node (lf 11511308769138242404404) (lf 954873077803057168) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6510272585) (lf 8265060175009817395246) (lf 6510272585) (lf 6510272585)) (node (lf 1117028513516142806) (lf 1107970730014720014) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1351717) (lf 116559171977256) (lf 1044931880506163220) (lf 1351717)) (node (lf 4362592287) (lf 8265042150715703230492) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 9150548930943806783542) (lf 1843297) (lf 1843297)) (node (lf 8389599297) (lf 828753601303609382) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 138001864065092) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 963877534184423468) (lf 8781388851895389683734) (lf 88859811084653856798556166)) (node (lf 12953575601) (lf 1134992876461064220) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 9298077853035035983936) (lf 1892547) (lf 1892547))) (node (node (lf 13490004103) (lf 3424567) (lf 1130538762775740532) (lf 13490004103)) (node (lf 61026049777679) (lf 963880277192015907) (lf 936845490657034278) (lf 61026049777679)) (node (lf 127557309112456) (lf 900814488306286632) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040960235) (lf 116556688949326) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250851336) (lf 3178869) (lf 9003056017858387312648) (lf 1225023080250851336)) (node (lf 9002857885867424759972) (lf 105557411561488) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159329734856) (lf 810742499382820908) (lf 123159329734856) (lf 123159329734856)) (node (lf 68727329169461) (lf 747682759690207244) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237595) (lf 954870333855924252) (lf 792724803412082702) (lf 237595)) (node (lf 1007679) (lf 123153758814224) (lf 1007679) (lf 1007679)) (node (lf 2056413) (lf 864790089736650804) (lf 2056413) (lf 2056413)) (node (lf 8121131065) (lf 1130534358286712852) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 2483101701) (lf 3522833) (lf 1130517868027969592) (lf 2483101701)) (node (lf 31338833158153) (lf 1135002774548742190) (lf 8560172038198548529174) (lf 31338833158153)) (node (lf 11953940565910847266820) (lf 8264925058224903012382) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7852564549) (lf 9150593972437638709312) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 3178821) (lf 6124985639985762959368) (lf 24740957921293)) (node (lf 131404458745999) (lf 117653516173347) (lf 8781587019075087368230) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 100060793061416) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 1117009264277127252) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801122309) (lf 3539325) (lf 6051207673089068548108) (lf 46732801122309)) (node (lf 101717107957927) (lf 95662746484752) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 7822338316140471222316) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664330421) (lf 1130534357749841932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8117414155484147122316) (lf 918823944785068062) (lf 9002839848374808018958) (lf 8117414155484147122316)) (node (lf 1466523) (lf 85770363011100) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 9150539922645040398388) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 1062934734277804054) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 1130534361507938372) (lf 13221666949)) (node (lf 1417261) (lf 98966986276916) (lf 9002758795676143108132) (lf 1417261)) (node (lf 1468229558850879494) (lf 864777995108745246) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 7986815079) (lf 1135017065582280776) (lf 7986815079) (lf 7986815079))) (node (node (lf 918828891447050372) (lf 3539277) (lf 9002749773083725561864) (lf 918828891447050372)) (node (lf 12282405043) (lf 1117010366271782998) (lf 1107999869354557520) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 1135017065582231592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040935654) (lf 698139315229851656) (lf 16040935654) (lf 16040935654))) (node (node (lf 47830836371475) (lf 107215269134352) (lf 936845488912203788) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 100064014286864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667543) (lf 8264952088618760306734) (lf 7986667543) (lf 7986667543)) (node (lf 113039213253971786519593046) (lf 828740405016592398) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1843357) (lf 107214061027368) (lf 792723704303091732) (lf 1843357)) (node (lf 12953559221) (lf 7527136358968959959068) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 7822320307239519846454) (lf 6510338135) (lf 6510338135)) (node (lf 8523849849) (lf 882795697320525860) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 1099005862830047336) (lf 11208302727)) (node (lf 103915728511117) (lf 918839888039215168) (lf 7674728330355460833316) (lf 103915728511117)) (node (lf 44535120437257) (lf 1008893184392675358) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1008918473160114252) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044522893318) (lf 3318163) (lf 7674674271766769500168) (lf 81605370723245044522893318)) (node (lf 93091568025198314593337380) (lf 864776894657298448) (lf 8560226106682844512324) (lf 93091568025198314593337380)) (node (lf 44535523123217) (lf 116556688949288) (lf 44535523123217) (lf 44535523123217)) (node (lf 1657385143260479568) (lf 1044920334828765192) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 14429642887) (lf 13087260688) (lf 6051198666989325418510) (lf 14429642887)) (node (lf 106115288719541) (lf 109959619084304) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691900407449786155080) (lf 95665967972398) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 1117028512710705334) (lf 747682760227078164) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 55528894341157) (lf 123156241842216) (lf 8781478922788425629716) (lf 55528894341157)) (node (lf 8523341879) (lf 8265060165114212745244) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 1008906380545622070) (lf 15101321425) (lf 15101321425)) (node (lf 991329) (lf 936839992360697894) (lf 991329) (lf 991329))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 138004279984232) (lf 1138823)) (node (lf 127005875364007) (lf 1135001675037114412) (lf 6789149499130388987926) (lf 127005875364007)) (node (lf 12953526449) (lf 900806791724859422) (lf 12953526449) (lf 12953526449)) (node (lf 1925283) (lf 1008911876090347584) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3309881) (lf 7674476113383164837896) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 112161125417036) (lf 1107982276497424422) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 900815587817930792) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1135030259721961550) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5570207763) (lf 3162487) (lf 9076861008551869251592) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 123151745089552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 7527136367765052981292) (lf 16309199059) (lf 16309199059)) (node (lf 112434676557187076642734132) (lf 138000521592844) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1269907) (lf 1116999920441557020) (lf 8560036925811680657422) (lf 1269907)) (node (lf 1007659) (lf 7526983236581629083676) (lf 1007659) (lf 1007659)) (node (lf 2056415) (lf 9150449850652492824628) (lf 2056415) (lf 2056415)) (node (lf 8121032761) (lf 1130538756333289492) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 1130533261190987832) (lf 4630618117)) (node (lf 10920940896786378440740) (lf 864790095440904244) (lf 9076734915458884042774) (lf 10920940896786378440740)) (node (lf 112713432342661) (lf 7822230222052832739358) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 1116998269160849472) (lf 16443580645) (lf 16443580645))) (node (node (lf 80999653353768227677749252) (lf 3293509) (lf 8707529810309797806088) (lf 80999653353768227677749252)) (node (lf 8781505959783715651726) (lf 10939777102) (lf 882806693846089784) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 105558351282216) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598572) (lf 1008923972731666518) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14295408787) (lf 3473791) (lf 792723703766220812) (lf 14295408787)) (node (lf 135802102669479) (lf 819754091852234768) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 1008900880974069804) (lf 121510330671253) (lf 121510330671253)) (node (lf 9150688575524852891828) (lf 1130538755796418572) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10551960965571011592206) (lf 963857187447529502) (lf 8781695092272004923406) (lf 10551960965571011592206)) (node (lf 2056347) (lf 8264916049926136627228) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 9150593965840568942644) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 1098963531296833558) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 1130538759554515012) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 100066497511478) (lf 1044931881579905060) (lf 11068532865973856059428)) (node (lf 5436416069) (lf 9150449838557864919070) (lf 5436416069) (lf 5436416069)) (node (lf 909415) (lf 9150539933640156676168) (lf 909415) (lf 909415))) (node (node (lf 1171471) (lf 3539279) (lf 7674593206973476683784) (lf 1171471)) (node (lf 16308953267) (lf 1117015863829921888) (lf 7674728341350577111096) (lf 16308953267)) (node (lf 7449747535) (lf 1008918473160097832) (lf 7449747535) (lf 7449747535)) (node (lf 16040902830) (lf 738675560167014408) (lf 16040902830) (lf 16040902830))) (node (node (lf 10256632915856606773254) (lf 112163272884240) (lf 7231952416195958210572) (lf 10256632915856606773254)) (node (lf 66524279136309) (lf 954868679756480528) (lf 66524279136309) (lf 66524279136309)) (node (lf 122060220809366) (lf 8264961095818015064110) (lf 122060220809366) (lf 122060220809366)) (node (lf 113039213249465437307715638) (lf 1130517865209397262) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 303139) (lf 109962102112296) (lf 8560027921910960783380) (lf 303139)) (node (lf 12685058221) (lf 8265006121918684200988) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 9298059833138968330294) (lf 8523604055) (lf 8523604055)) (node (lf 1040505) (lf 1130531060825522212) (lf 1040505) (lf 1040505)))) (node (node (node (lf 747680011046158471) (lf 3522861) (lf 1071986464089030764) (lf 747680011046158471)) (node (lf 130304812884133) (lf 954868685058244672) (lf 8560226089090658467876) (lf 130304812884133)) (node (lf 7047094345) (lf 7896161313535881281566) (lf 7047094345) (lf 7047094345)) (node (lf 7047028777) (lf 9298113888429124780108) (lf 7047028777) (lf 7047028777))) (node (node (lf 86871016292486) (lf 3309923) (lf 9002839845076273135624) (lf 86871016292486)) (node (lf 99517816152213) (lf 85770362912784) (lf 9076861041537218084932) (lf 99517816152213)) (node (lf 5436448841) (lf 1117015860944044072) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 1071941932593037320) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237141) (lf 774708756574732316) (lf 7231799294908138962958) (lf 1237141)) (node (lf 136902151184567) (lf 1135019264605519888) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549304248956272712) (lf 8265105211006091182126) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8121147509) (lf 138000521658388) (lf 8121147509) (lf 8121147509))) (node (node (lf 88255274414891845003001860) (lf 10939777064) (lf 9002893894868871446548) (lf 88255274414891845003001860)) (node (lf 12953575607) (lf 1116978477548552220) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 900825483825446976) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 1062940781927301158) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 138004682637422) (lf 1204363)) (node (lf 1035923583015338118) (lf 819750800632234030) (lf 828759098526203926) (lf 1035923583015338118)) (node (lf 1728707) (lf 86869874638878) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 8265096213702441074752) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3473723) (lf 6051171642093026263048) (lf 13624254603)) (node (lf 105015240155303) (lf 1008918479804039244) (lf 8707691956389057855526) (lf 105015240155303)) (node (lf 44535388921869) (lf 864790088797028392) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389501005) (lf 138546921832526) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 3309943) (lf 792711609138135052) (lf 12013723795)) (node (lf 31339772698647) (lf 864785690750451728) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 8265006130714777223212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576181) (lf 936833944040112140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 51129237020685) (lf 107212987236382) (lf 936845489046421518) (lf 51129237020685)) (node (lf 1548459) (lf 9297870667660967264284) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 900818889976905780) (lf 1728667) (lf 1728667)) (node (lf 136905641238713) (lf 96767426347030) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 9463472261) (lf 3326231) (lf 1107986673805738040) (lf 9463472261)) (node (lf 7181017131) (lf 954862087988478004) (lf 9076870023447705403414) (lf 7181017131)) (node (lf 8412670172896167502018) (lf 7084369466302363254814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 7896125307828606435400) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093899) (lf 3227975) (lf 6125057697579801018376) (lf 112710479093899)) (node (lf 105564995961004) (lf 963886881576763476) (lf 1071957878195994680) (lf 105564995961004)) (node (lf 114912724033677) (lf 1135012667535654952) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 9298276029010826690656) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14295408773) (lf 89620801110032) (lf 8781388846397831544844) (lf 14295408773)) (node (lf 135801968418967) (lf 954862082686615568) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 954857687458938924) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69827109511283) (lf 738668406630473742) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 14966579343) (lf 1116982328389730334) (lf 6051207677487115059220) (lf 14966579343)) (node (lf 4362575917) (lf 7084360458003596869660) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1116991672091082804) (lf 15101304989) (lf 15101304989)) (node (lf 139104664527037) (lf 747687708499165220) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 1130533262801600592) (lf 1543626759)) (node (lf 97318390292645) (lf 963877534855512118) (lf 1107982276363206692) (lf 97318390292645)) (node (lf 663625) (lf 9150485867354883948574) (lf 663625) (lf 663625)) (node (lf 843815) (lf 963880279876485192) (lf 843815) (lf 843815))) (node (node (lf 43432789811215) (lf 3277145) (lf 828759097586679816) (lf 43432789811215)) (node (lf 31339638579221) (lf 123158389571680) (lf 9002893914660080746552) (lf 31339638579221)) (node (lf 5302214671) (lf 117653516173352) (lf 5302214671) (lf 5302214671)) (node (lf 7449976913) (lf 96767426232328) (lf 7449976913) (lf 7449976913))) (node (node (lf 84023517546408279781031942) (lf 117660831105040) (lf 9002839847275296391180) (lf 84023517546408279781031942)) (node (lf 35737953542185) (lf 1135012667535654928) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951382) (lf 900815588220796974) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775440055) (lf 1130533258372415502) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1351843) (lf 112163272884264) (lf 792724803814735892) (lf 1351843)) (node (lf 16980091037) (lf 7527172387765978988572) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 1008906378532208694) (lf 8523603999) (lf 8523603999)) (node (lf 1040449) (lf 1098968479434702884) (lf 1040449) (lf 1040449)))) (node (node (node (lf 40133315338245) (lf 3506479) (lf 1108015258624950299) (lf 40133315338245)) (node (lf 8707655931444491223180) (lf 1116998271643877440) (lf 9076734923155465437220) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 9150548917749667250206) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117020816129425608) (lf 963882478899740748) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 783713206178758790) (lf 3309929) (lf 8781532959386884407304) (lf 783713206178758790)) (node (lf 101716973625493) (lf 1008893184392282128) (lf 8781695128555888640080) (lf 101716973625493)) (node (lf 6510223433) (lf 136347898544168) (lf 6510223433) (lf 6510223433)) (node (lf 16309182643) (lf 1107970729612066824) (lf 16309182643) (lf 16309182643))) (node (node (lf 1515671) (lf 864780749122306076) (lf 792723703900438542) (lf 1515671)) (node (lf 16711622837) (lf 136347495546896) (lf 16711622837) (lf 16711622837)) (node (lf 1007709) (lf 1008901982499110958) (lf 1007709) (lf 1007709)) (node (lf 8121147497) (lf 882790749048438804) (lf 8121147497) (lf 8121147497))) (node (node (lf 125905692565637) (lf 819749701120606252) (lf 9076861015148939018260) (lf 125905692565637)) (node (lf 12819292319) (lf 8265105201110486532124) (lf 12819292319) (lf 12819292319)) (node (lf 13060808272824844976162) (lf 9150485886046581620800) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3260675) (lf 1098969578946330662) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 101166882185272) (lf 155655)) (node (lf 8412526040113556504708) (lf 94568939372588) (lf 7674584207470803320854) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 1008892086894460956) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 7896125303430559924288) (lf 1876131) (lf 1876131))) (node (node (lf 9740205152082650513412) (lf 3506485) (lf 1130537662861443182) (lf 9740205152082650513412)) (node (lf 25841409253391) (lf 918844288233209928) (lf 9076897052742051069988) (lf 25841409253391)) (node (lf 114362699776136) (lf 9298275992726942973982) (lf 114362699776136) (lf 114362699776136)) (node (lf 136355080077512) (lf 1135019264740130892) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1224988445433233416) (lf 3408241) (lf 9076734907762302648328) (lf 1224988445433233416)) (node (lf 134702859460757) (lf 95660598951952) (lf 134702859460757) (lf 134702859460757)) (node (lf 14027423944) (lf 7527082324569524437036) (lf 14027423944) (lf 14027423944)) (node (lf 68727597867093) (lf 1130484879725854732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1515657) (lf 89620667285532) (lf 8781388847497343172622) (lf 1515657)) (node (lf 516147) (lf 117656200593424) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 8264961099116549947444) (lf 1827037) (lf 1827037)) (node (lf 8121131065) (lf 1062934734143586324) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1089541) (lf 3408145) (lf 882806692436803640) (lf 1089541)) (node (lf 31338833174537) (lf 1008901984982138926) (lf 7231952421693516349462) (lf 31338833174537)) (node (lf 11953940565911115726917) (lf 9297933719155262193694) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7852630117) (lf 9150548936441364922432) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3408193) (lf 8707502788712033533960) (lf 1155085)) (node (lf 131403519221903) (lf 112163273293900) (lf 8707745999584586399782) (lf 131403519221903)) (node (lf 59928820162573) (lf 1135006070465789992) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 9298167936022699835476) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 29139004465171) (lf 3391869) (lf 792714907673067532) (lf 29139004465171)) (node (lf 65424633159703) (lf 1135001672419213328) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704818709) (lf 7822320301741961707564) (lf 5704818709) (lf 5704818709)) (node (lf 136905641205941) (lf 1062934733606715404) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 85837127663780156267462668) (lf 864780749256523806) (lf 7674674275065304383502) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 85767141785628) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1008905279020580916) (lf 6510321749) (lf 6510321749)) (node (lf 136905708339384) (lf 1130511268676403222) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 1062957274601717828) (lf 11074117765)) (node (lf 15772016811) (lf 1008913530995081268) (lf 7674593222366639472676) (lf 15772016811)) (node (lf 5839118409) (lf 819742002056183838) (lf 5839118409) (lf 5839118409)) (node (lf 9003074085041038983332) (lf 963880277192065096) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552966797) (lf 3391821) (lf 8560027915313891016712) (lf 112711552966797)) (node (lf 1466419) (lf 1135023667417153620) (lf 1098986073030033476) (lf 1466419)) (node (lf 130306960629901) (lf 963880277192015912) (lf 130306960629901) (lf 130306960629901)) (node (lf 61030076637231) (lf 698134917183275016) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7822230220957683957892) (lf 98966985670672) (lf 9002758782482003574796) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 963870381587218448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 712787) (lf 1008900882987483180) (lf 712787) (lf 712787)) (node (lf 65428660084791) (lf 96767426281486) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1843359) (lf 107212987940894) (lf 8559964871516177481748) (lf 1843359)) (node (lf 4094009373) (lf 8264961085922410414108) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 9298023804341949300790) (lf 14832738461) (lf 14832738461)) (node (lf 9335178535360133824700) (lf 138000521789476) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 319495) (lf 3326247) (lf 1130533264412213352) (lf 319495)) (node (lf 103915728511141) (lf 100066497904694) (lf 8781478931584518651940) (lf 103915728511141)) (node (lf 7047028745) (lf 8265060166213724373022) (lf 7047028745) (lf 7047028745)) (node (lf 16040911015) (lf 1117002667207360584) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 3473755) (lf 1098975075229401096) (lf 43433863667727)) (node (lf 64325255864341) (lf 138551552360572) (lf 8781695115361749106744) (lf 64325255864341)) (node (lf 5436465229) (lf 963886874261880872) (lf 5436465229) (lf 5436465229)) (node (lf 7315726417) (lf 1130511267736879112) (lf 7315726417) (lf 7315726417))) (node (node (lf 12282224791) (lf 138549404860432) (lf 8781695091172493295628) (lf 12282224791)) (node (lf 11511308765289750364200) (lf 963880277192015888) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8120885321) (lf 963865983540903982) (lf 8120885321) (lf 8120885321)) (node (lf 1117028513516142774) (lf 698140415546802196) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 29140078370853) (lf 116561319460904) (lf 7674674278363839266836) (lf 29140078370853)) (node (lf 8523358271) (lf 900805695837372444) (lf 8523358271) (lf 8523358271)) (node (lf 6510338129) (lf 963870384271835190) (lf 6510338129) (lf 6510338129)) (node (lf 1024097) (lf 1130504672680280102) (lf 1024097) (lf 1024097))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 114361021718608) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1008900885470511148) (lf 9002749780780306956310) (lf 88859811120682653817520134)) (node (lf 106115557171377) (lf 783713199668396062) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892515) (lf 918839885556187200) (lf 1892515) (lf 1892515))) (node (node (lf 13490004101) (lf 3178809) (lf 5534653800828964536328) (lf 13490004101)) (node (lf 11142112669538808283150) (lf 963880284506996808) (lf 1044931881714122790) (lf 11142112669538808283150)) (node (lf 5302231115) (lf 918828887084204072) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1117010363385823310) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250834952) (lf 3195253) (lf 9076842994153359736840) (lf 1225023080250834952)) (node (lf 9002857885867424759956) (lf 109955994943504) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728595) (lf 8264961094718503436332) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 1130494775330652172) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 253979) (lf 963856087935901724) (lf 6789149494732342476814) (lf 253979)) (node (lf 417835) (lf 136347898544144) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 7822284277342989189172) (lf 1810587) (lf 1810587)) (node (lf 991337) (lf 1098963531162615828) (lf 991337) (lf 991337)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 1044936279022436408) (lf 4630585349)) (node (lf 57728185999397) (lf 95668451393582) (lf 8707745990788493377558) (lf 57728185999397)) (node (lf 11953940565911115702276) (lf 9150368773764572102686) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852564517) (lf 9298167925027583557696) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 3195205) (lf 792714907404632072) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 117660831105102) (lf 9003056034351061729318) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 1008906378532012072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 1135023662786642004) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182981059645083369476) (lf 3359103) (lf 6789077436038792790028) (lf 10182981059645083369476)) (node (lf 101717107957911) (lf 1008901980485435408) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319301) (lf 7896125292435443646508) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513108) (lf 1098963530625744908) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1302559) (lf 918841536971112478) (lf 8560172033800502018062) (lf 1302559)) (node (lf 2056371) (lf 7084324429206577840156) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 9298113875234985246772) (lf 6241820701) (lf 6241820701)) (node (lf 2072827) (lf 1130533258909286422) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 1098986071620747332) (lf 13221798021)) (node (lf 24741897609229) (lf 107214464335924) (lf 828759099465728036) (lf 24741897609229)) (node (lf 1468229559387750406) (lf 7822284265248361283614) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 860263) (lf 109959619133512) (lf 860263) (lf 860263))) (node (node (lf 918828892453707914) (lf 3359055) (lf 792724803009429512) (lf 918828892453707914)) (node (lf 12148170899) (lf 1135024764781297750) (lf 1071984266475061352) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 109959619084328) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 1130484879457419272) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832446984211) (lf 109955994902544) (lf 1044931879969292300) (lf 47832446984211)) (node (lf 1515577) (lf 900825483422728208) (lf 1515577) (lf 1515577)) (node (lf 7986667543) (lf 810743598894448686) (lf 7986667543) (lf 7986667543)) (node (lf 113039213253971786519461942) (lf 882790748645785614) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 1843393) (lf 100066497314856) (lf 6789140490831622602772) (lf 1843393)) (node (lf 12953559213) (lf 864776895597117468) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 7896107283534492270646) (lf 8523620447) (lf 8523620447)) (node (lf 1040509) (lf 936838892849070116) (lf 1040509) (lf 1040509)))) (node (node (node (lf 10134610055) (lf 3440941) (lf 1130537662458789992) (lf 10134610055)) (node (lf 130304812916909) (lf 918841539252813888) (lf 8560172045895129923620) (lf 130304812916909)) (node (lf 7047028805) (lf 1116979577060179998) (lf 7047028805) (lf 7047028805)) (node (lf 7047274537) (lf 1117004865827618892) (lf 7047274537) (lf 7047274537))) (node (node (lf 96217938911371) (lf 3514795) (lf 8560117987306438590472) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 900805692213133328) (lf 9002947964452679057476) (lf 93091568025198314593337364)) (node (lf 6510223439) (lf 1117010363385823272) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 1130531058946473992) (lf 1990771) (lf 1990771))) (node (node (lf 14429905047) (lf 734173611149213724) (lf 6789068429939049660430) (lf 14429905047)) (node (lf 12416639157) (lf 112155421147152) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054145634376) (lf 8265096203806836424750) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1112522164304265398) (lf 1130494775867523092) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88253503491431971867082756) (lf 136350381572136) (lf 9076626827968315326484) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 918820094346887196) (lf 4228243487) (lf 4228243487)) (node (lf 15101305041) (lf 1116992771602710582) (lf 15101305041) (lf 15101305041)) (node (lf 991297) (lf 1130517866820010022) (lf 991297) (lf 991297))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 129754184507500) (lf 1204359)) (node (lf 127005875298439) (lf 94568939765804) (lf 7231871356900223533078) (lf 127005875298439)) (node (lf 869299194305118384) (lf 86866653413406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 1116998268757852224) (lf 1990851) (lf 1990851))) (node (node (lf 5033271307) (lf 3359035) (lf 8559919828922833928200) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 112163272900684) (lf 7231952430489609371686) (lf 11142328850567594819598)) (node (lf 15772246155) (lf 95662746484776) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 123153758814286) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3211639) (lf 9003083039456151584776) (lf 10134659219)) (node (lf 1499191) (lf 136347495235600) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 864785691690139692) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028083) (lf 828747552983023628) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1269899) (lf 89620667678748) (lf 8781397854696597929998) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 7895918118056491204636) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 9298023803242437673012) (lf 1826971) (lf 1826971)) (node (lf 136905775554793) (lf 738675561106538518) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2483200005) (lf 3162391) (lf 1071957876786708536) (lf 2483200005)) (node (lf 1400875) (lf 918833290969448500) (lf 9003056025554968707094) (lf 1400875)) (node (lf 117111478853765) (lf 8264952079822667284510) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 1135012667670364224) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000833945388945089052676) (lf 3342661) (lf 792716006916276232) (lf 81000833945388945089052676)) (node (lf 8781505959783715618958) (lf 13087260750) (lf 936849889374634040) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 954868679756480552) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 9298276023513268551766) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626131) (lf 3506559) (lf 6789140486433576091660) (lf 99516339626131)) (node (lf 135802102669463) (lf 864790088797028368) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 94566456344620) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 698139315632504846) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613777399830) (lf 963877533244899358) (lf 8781713106670514438158) (lf 10551960982613777399830)) (node (lf 9224227824150015983770) (lf 774704906270769180) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 9298167918430513791028) (lf 15101305045) (lf 15101305045)) (node (lf 8389566573) (lf 1130537656955863062) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1543577607) (lf 3195173) (lf 1044949473161969744) (lf 1543577607)) (node (lf 11068532857727317475340) (lf 107214598160438) (lf 1062946280089419812) (lf 11068532857727317475340)) (node (lf 598085) (lf 9298023791147809767454) (lf 598085) (lf 598085)) (node (lf 7449927719) (lf 9298113886230101524552) (lf 7449927719) (lf 7449927719))) (node (node (lf 17043571204107) (lf 3539285) (lf 8560036922513145774088) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 1135030262339436640) (lf 8560172056890246201400) (lf 8929043885775664726162)) (node (lf 5436465167) (lf 1117004865827602472) (lf 5436465167) (lf 5436465167)) (node (lf 131407344877742) (lf 1130493675550572552) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10256777031044682629126) (lf 10939383824) (lf 7674674273965792755724) (lf 10256777031044682629126)) (node (lf 35737953558569) (lf 963875879145439248) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951382) (lf 8265006131814288850990) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775538391) (lf 1044920335231418382) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 319523) (lf 109964249595944) (lf 8707601874500905631764) (lf 319523)) (node (lf 12685058205) (lf 9150449837458353291292) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 900819989488533558) (lf 6376054815) (lf 6376054815)) (node (lf 8523817057) (lf 1062939682415673380) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1122313) (lf 3359023) (lf 1130534364192292972) (lf 1122313)) (node (lf 130303739076749) (lf 1008911876090232867) (lf 8707800041680603316260) (lf 130303739076749)) (node (lf 5436416009) (lf 8265096195010743402526) (lf 5436416009) (lf 5436416009)) (node (lf 108807751456828358694338600) (lf 954875279644983372) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 95667109314694) (lf 3178857) (lf 7674728314962298044424) (lf 95667109314694)) (node (lf 134702322573477) (lf 864777994168942608) (lf 9003083072441500418116) (lf 134702322573477)) (node (lf 6510223437) (lf 1135030259721961512) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 1130534357481406472) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659209) (lf 783715955829489692) (lf 7674521152677973508110) (lf 10134659209)) (node (lf 16711622839) (lf 112158642372624) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248956256328) (lf 963865986225324078) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 8121147497) (lf 828747553519894548) (lf 8121147497) (lf 8121147497))) (node (node (lf 88255274414894044026257412) (lf 13087260712) (lf 9002947938064399990804) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 85770363322396) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 7822320312737077985344) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 1130533259983028262) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 3293453) (lf 134152231018612) (lf 1335435)) (node (lf 1035927981061849222) (lf 864786796906020910) (lf 882802294054748182) (lf 1035927981061849222)) (node (lf 1613893) (lf 7084324430306089467934) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 9150539929242110165056) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3506491) (lf 6124958618387998687240) (lf 11476787339)) (node (lf 97318524477583) (lf 1117004870861127756) (lf 8781478932684030279718) (lf 97318524477583)) (node (lf 59928551710733) (lf 900818886352863272) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389500973) (lf 9150548947436481200212) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161207443) (lf 3449251) (lf 6789041407241773760524) (lf 14161207443)) (node (lf 65424767508519) (lf 900814488306286608) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 9150449846254446313516) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 936825696562053132) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10478020865789331144716) (lf 774708756708950046) (lf 1044931880103510030) (lf 10478020865789331144716)) (node (lf 1548443) (lf 711654511487467548) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 8265060178308352278580) (lf 2056395) (lf 2056395)) (node (lf 136905708437736) (lf 138000521674774) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 1130538758749208632) (lf 10000343173)) (node (lf 11745468587) (lf 954870335466537012) (lf 9076897045045469675542) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 7379517371482252951582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 9150503904843137646664) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 3260743) (lf 792723703497785352) (lf 112711552835723)) (node (lf 11879694508) (lf 1008922875703066708) (lf 1098979475960266808) (lf 11879694508)) (node (lf 130306155323533) (lf 105561572507688) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1117015861346893920) (lf 1957999) (lf 1957999))) (node (node (lf 14295670933) (lf 10939072528) (lf 9076536751577721241612) (lf 14295670933)) (node (lf 135802505322663) (lf 1008905279020367888) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098995421161226388) (lf 9150548925446248644652) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69827109511255) (lf 738675560569667598) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8191210140077751713934) (lf 1116999920575774750) (lf 6124994653782087483412) (lf 8191210140077751713934)) (node (lf 4362575901) (lf 7822230220953321111580) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1135006070600597556) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054703836) (lf 1130494776941264932) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 1130534362313244752) (lf 2617368583)) (node (lf 97318390292621) (lf 1008906383028650038) (lf 7231952429390097743908) (lf 97318390292621)) (node (lf 7047094345) (lf 9298059819944828796958) (lf 7047094345) (lf 7047094345)) (node (lf 16040927463) (lf 9150593976835685220424) (lf 16040927463) (lf 16040927463))) (node (node (lf 43433863553039) (lf 3293529) (lf 882802293115224072) (lf 43433863553039)) (node (lf 29140480991253) (lf 1135043456478969976) (lf 9076680890955053170744) (lf 29140480991253)) (node (lf 7449731087) (lf 123151745400872) (lf 7449731087) (lf 7449731087)) (node (lf 909417) (lf 138000521560072) (lf 909417) (lf 909417))) (node (node (lf 10671546515) (lf 123156241842192) (lf 9076626823570268815372) (lf 10671546515)) (node (lf 66524816023605) (lf 105561572507664) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510272597) (lf 7896107279136445759534) (lf 6510272597) (lf 6510272597)) (node (lf 136905775308983) (lf 1071941932995690510) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1368227) (lf 10939383848) (lf 6789149498030877360148) (lf 1368227)) (node (lf 1564735) (lf 900805692616146972) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1116992771199713334) (lf 15101321431) (lf 15101321431)) (node (lf 8523620417) (lf 1107975678689460260) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 40134926016521) (lf 3375413) (lf 1108015261108060268) (lf 40134926016521)) (node (lf 8707709976289488486540) (lf 1135012670153392192) (lf 9003056033251550101540) (lf 8707709976289488486540)) (node (lf 114912455598217) (lf 963857190132301854) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355080093924) (lf 9150593979034708475980) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9346855575561) (lf 3342697) (lf 9002893888271801679880) (lf 9346855575561)) (node (lf 134702591025317) (lf 1116979577059786768) (lf 9076861048134287851600) (lf 134702591025317)) (node (lf 5436416017) (lf 138546921832488) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 1130538755527983112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416376969) (lf 878307490923020316) (lf 6789140487533087719438) (lf 12416376969)) (node (lf 16711688377) (lf 8456355856) (lf 16711688377) (lf 16711688377)) (node (lf 778315) (lf 9298276001523035996206) (lf 778315) (lf 778315)) (node (lf 66528440295481) (lf 1130511268542185492) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 810742502000967812) (lf 864785697394393132) (lf 6125057705276382412822) (lf 810742502000967812)) (node (lf 12819226783) (lf 9150548916650155622428) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 9298059838636526469184) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 1130537658029604902) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p37133 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x205c45188c328e649f433181df28ea51de2a5844f0caa49e4a389252a8eb481c1a0821ea8e719642a4844ea8e30a849d0546f809a0622a0fc1d7283d51b63c78676a8d7060c93054698dca49daa33c80f010d51960ba9206a8c709b412f83b6a8c3060c8e9854b0a4e113c21688d31175517e4768864a8bb164c264545b84e2033424d84c524da00bc21554598016005430f92770c4609c493684c50199515e30f86768daf19943b786110dad515633b844d27aa23daa29c4df24f1513e015944ea8a309b40d59418906318b4292842c8223195402d8811102e248c45188311186113426f9183037605cc0ba811123a614a401582e7025d513e0ba91d28ab706bc45f88130896021c04480dd28864ffc8c145598ab216442ad544d8de6190430d544b8302474aa24c5270859511ea1e943f02b123c620c88f0a88b015c0ac8005010d501e02281a9280d50ce1939432a88700b40149138a883113c0ab943f862a22faa1ec6590a9e113aa1dd42100b650e647e9437810e0d2e476881486930d241d1834aa86b18d43ce8682a79b07549e6543383ae50baa18c91910454fa60eb8227041a4fa4043542f8ca2018c107542d8de61e643b5542b83ae044c18e820f02b250a64318315920620e2188c31507360c4248bc5fd0e9a23cc4918916a84f11f4a12c6370cf9303e60787eb0fbe33fa607ccf70fa633e239cc1dd008e07fa399c0dd01be303a35ec7390c061cca35cc6bd0c021ae2a11c5030b72134a495c92b10e3242c4384875915621d2a10c64f0ced507e42f88b9041a037c9f9541d8c8a081a298c5310b45506e34686cea833026406440bd8832191410381370286009405e8444a82f0fec1a1541389e6504aa0ac82d0049504e06f86c5236539b6279850109f639b2a08c0b117d9503e45188fe83e70754019825103e5503604c80f28edb026406647698ed2182c3b653bd87ee4ef2a05c0f7048202641405409883216dc2dc844491430e5c45588a0911b247c44654078132032aa02c1970322032aa01c8bb2803248c48753ff813203d29fec1e1048200929fdd3dd01114fe63ba8ef8a7c3016c9f053f7863e083a9fac0190c354fce32e844ca7e3019c22753ef90b224464818910a7db0b341db53eb83be199c30d53e98daa203a9f3c39f0b45215e42b93e5924620429f1c6d511ed4f8622693df810a4f7645c8921101d4e7600b939ca7b708fc15753d9809a110a9ebc65f0cfd4f5649088b8a7a7163c2d084caa7a307540f946f58f621bd2235c62308d610aa9e7c261076d1bd637a85a2a79b0b8c312803703e94f2e311846f0ced223e1b3885f1242223a9e4c23f013e03ca9e3c72d0f8512b624785a909594f160b485e3037d033e067800d01a54f0e27c810aa78316fc21884caa77f063c1f780e703714ef611f82bb05694eee3d785c10e421f1a9dcc7cf0fc23afa9dbc7cf19094ed69da8e310f9e38ba9dac7dd27671fa476047c58b8a1f129d8c7af0f861f14379863b0c354ebe0ee80410c860bfc10253ad90221fee00487fb0ff110f631b843ca75718e434053a9a6ee204a9d3c62503e520d60ef8333043d200e40188348a67077c10e452f8a5e14cc2d153a58bca07429d1c6690f4d4e860ef866304394e7e28f84428553027c15480f2a73b007407a539b8b7e133a9ccc7290f494e5e9c08890a72b0f641ed82068fff1ffc46e85729127240c4495393853e4e129c8c41903ba013c012538f8a26168a182c2f7060a0eda9c6c51f0ae54e2e31e84c108894cfe0038001267d3d8649188309227200c4894f5f9ec23d7c2d15389a70223e29c3c645009e11029c2c1df04314cfe097933f0ae54e0e46d93819246215a9bfc5450ae54df60dd80f890bb17942ba4807900e2172052c19701494dee14e8299076d4de603b8486a6ef240c46e5375814203d29b9c52723c14dc62e885db1a694dbe00e8172a6db0fdc20b536b9012213a9b4c663043d4d9e0ef821ea6cb1a3436653638fce315a9b0c669043d4d7e0e381cd17254d7609a813d00494d6e2df853aa6b307145cc5357838a30929aac5b90a06132a9a9c7910dd9207648c881c919f24c44675351916620ce4818832a69f1bcc397534d8b72132a99fd33f10614d2e2dd83d926931ebc3e248d3924622ba404c80911a521b6494886ca6774cec62c81cb173d4d1e45a88ed10b54d162e284d0a65f0f3c99753438ae64d06457933f9246236a99dc1c526754cf6441891f10854cee0e08bdaa67322bc49188f8a66f064c0cb80f4a66b199436646878cc219f2342c6850bfe1a1a999c60b0c221b32998c5ff0c021b32484c809121123561d582b8905b07840f183b6901b15ec41684e1101a2352997c23f04fd4cb63d783db0d621f1a995c0690122003407a532980de03d2993c8091052042a420c8a7105724a4420480b901620aa992c8a7110324a44405323883610742d1495192a625440125321818a07e4140531f8d3e096298ec2cd263708fc1ea83b6a63306342da81a2a62f0b2419548f18c82110a36ac92110bd1b4e36986090da903e607c801501f51fde3fb88f10bf924d649a887b921621ea43bc93110ed4c56289853c924f24a4493531380d203d2988c8a5109724c4425485191de2142497c931125d4c3e4058846a61b063405681a52617042c984c8411252209a983c4930991) (ReplayFast.packedGroup 6 0x5f48e992070226152ca30844f24da22fc31b890310720564193891324f952e60898158a95f52bc92954b788260b12a57d47124f2198c9fd86db24ed52b607f9253294b460c345c29f2741034e34594a5004e00bc015944324da474c92984c5035209c406947478c1a183c012468b80b61d1c93e92770d16491ca549207289e5292a4ac1d7102a23b44329494a94b1d1c02d94a5010d52a6193943d28fe517ea2f88c0a94b49f440b89059146230ca59468b8e8e49f432c805b24a64e84a388285290e1bbc93c88c10d1623b448287c90d951d1e33093fb0e8d520626284408e8f5204923805924ee1d1c02c94a324c2060c043802b23a5528e02c8087000a156ca3cd44f240d156e32e8059063a152c0ac94411072240c2ad4747902a51e447683170e8d525e0159490a92b083414280f6a903077c330805b043a087c18b8341240e525404380050a96056441c8903117e5202a4ac05b102e228c4619481a4a61bbea38948724f2195422646278352011406541bd837a03d2088d2750dde17cc2fa811129021dc4a51927d0c4e49dca529261295e491c02c94950cbe49e4a3985490f9252a2a4ac059292d189ea4081110c4e49ec3ce949524c1528ea4094ad02215206a4181112902491c113926124fa01642fa85f328e6152446088b911da248448e880f296e49f402c83272946481aa5bc7790ea152d62a494a9918252a43a654838c3a244aa40c61d28ef198c33f4111a902520c3cd92610112205447688650be652d493b879724f651dc92380590bee083c18b885f240e083440b88a3118619842278545022151de04488171146230c33081df00b651daa5ad4830c4e49ec3cb9480a967016ca3954a786760cfc1db5483a906187433f54838cc25202377d2750dde529ca56927d294a4984a5792470cb601643ce927b0de21dc4a3985492906230432f88ed24f22474a58c7c90e99520ea4194a7295a529493094af248e49f432d80590f3a49ec3788771292f51cc2a488c111da2474a4b874ca95f49f40ef8663043e20d418b949b240d527602b949ca9371964a4d54a5844e491c33194a4a95b19843cd94a524c1529ea4194a724fa18cc03b805b0cb24fec3068663248e089c93092530d0a121ca3988c1117223b44908865101e52b420a83810106009c015944323a6131409f8444a95b075c18b821129570a149e7c41505851ef635986b70f7a4f3a3aac659287a153c4608755295323b448e54a78c66244e330867e916b244c45a491592422452a4ec02f1062524e9f28082a90749dca41877129261924331865f0cc2491c93c927d03ae089c34592610f3a49ec2a487c90de2245aa49c77100b65294930879b0f3a527493e927b248e1964a3985490de21edc45d88c1124623b4487891d0e1e1d4429483272926474aa52c05b044e491c92981df043a51c41429487053e49e48c18655089a22e445e89211232203c4118083000603aaa41d277292a4984a4e92472906182c2ff865f0cc249e4345927d0cba075c02d9473117622e4491892111e6203c2fe80830de200bc015927b24da474ca4fc53706021cd2a41c05b290649f4a3988b91242203ca4f5483a93a491c32e94a500b6520ca4fc083005e19fc31b926ca907205c45188c3293e520c22754a5862e016ca4d9207066e49f4a3988b91242203ca51c083005652860bc91d2a937016c2a5949b089d097e04c80f6813701140d4809b04be0322a4fc6030cfd527602d81df0cc620d410f9207062e0cd493e943d0a9e526e45c88bf1242240c4078839010600140ac5499803a0342a4ac227248e494ca3886db24f14f6628f93d8a7ef196c9fb5475862e087a045c68d0d6d0226044800101154fee319867e96330cd410f46ef963249d402d9475248e075c32e86ef290219843cd879724c249ec42f92070112205c40a88a311da230c432844f28fe08342a2831702230a14a0d811124f11d1e432947e8ddf197402d949524c21bbc01591d327f6152ca4946ef8cba075c02d808527c2204440b88151246228c47688f311862194227947f041a0a14377927d0e8e17f434486c724f2197c36846ef8cba075c10682850ddd525632e805b10be481ca27865d03ae016c04293e11022205c40a8923114623b447988c310ca51fc106831f050a5252a3ad47524e951de10f947324fa0d04a3b9206a92f1f249b29278a92b49f4377c661290a184437785fd0d8e1b4493c549382f2481aa48c18323a54f66292852924da4f648e9548f90562132a46c247076d4f969f288aea91706ac0a347538aea1f7c3a7c7530bf21d3aa44c02f10612c6658c9274a90f51c414f927909be460aa3fc1d70cba083aa3ec6631069217e0eb831d041e51f442f4b1980b62c643c99261290e491c0ef8663043e0cd4a3f5487a90e5202a3cc66128f1521e330877100b6022440b8815114623b44618865290a1bcc3c2927aa90b075c32e820f089e0c5ca41c5450ed54fee9fd844ea8f319740eb8811102e205449188a311da23cc4618865089e08342a2828528f21daaa40c05b28ff49f49fd9472a8fb24844078088a8f72304a2f820c963351d458c54798c221bbc36885fd0d1649e258cd2470cba075c02d8089102a23b4432820d050a205c45188c328e649f493b8fd124a62c5c3cb82c3057e49ec1e787b70f822c62a3ac05b0112)) (q (ReplayFast.packedGroup 6 0x149c01c812e8d0749d4341807890bf14a42b948378de61d92341c683248e1974862809b106e1dc43cd879d24fa49eca5985490de22304476891d0ea20c9ca5e4837813605f434192470136014c903865d0a96113c45f89031072060c8e9811302b20c9c93e866129751a0e04d80730d051d4e26f936f02b51a0e90390c511ba1dc43cd879d24fa49ec2a588f32965038e015811301c6020a04dc09b00da491c32e926100d6481c18e8053283d12de2a5868286cb035c004415b8caa137c22640e3901e248441b88171146230c40889230ff2113c0ab844b0bf6038c004409ba18a4984029809b00e601bc0b2816d02d6491c11380fb24fa056c3b8879702ea49ec930822723a600ac29482e7010e205c40a88a311da238444a85770fe60daa0add261218a089c8c180fb24fa19843b586f324f61e340ba927b0cba498411391d3062200ac1738c3927d2036c07393e08137431493080530016005c00a8fd11f9e481c0ad885f0312121c2a586370d06491c03888dd23061dc407f9253227206a404d80c9019609b41388431096e051c16c8dd524fa52cc19088c1117223b44908895123a23643a983649bab198c00c801b0f2e529c186821b0df60a8434a861a921f153c190944690bf481c862926100a60064005801510be491c33181890a96243c3b892531baa22e445f89211206203c46c8839010615d400294430bca055c0ac81a9035e0c5c06481d10576086a6eac44f0caa49e415086d2921f431442f924711bb198ca5d415ba40e4314930805311ba06242a5815b248e1a0e113936882b7481c2a580530032002c00a866300e2460c07f92532272026c0d480cb019209b41388683121e49f42ac94b3064222fc6e78903042620e46af80db02b5243e93b86631fa23f3c3cb94a70f8a49ec10d87b705424ef46ea8ccd06ae37fa341d2771fa21a0c3c986350f8a49ec3db8e6491bb481c029801b10be491c33193f70d061dc446e927b0f2e49f4190949a91bb152c9ec857311b6237446c89231206248448788bf102620dc2278089010617cc2fc80050e260d4c0ac53f78c6e18d4936949d24f5217e113865d10bd4da632e93f704bf0c74a3f407980f2431493a818702f6498412f920726d2152c032848124da521ca255369862e0c749b4425f84be498403280910022010c01f926d23a6520c3b89425248e152c331821f062e5112a41c091007e474c021926d002201942a59483248e0c74a43c7932889520e331821f0d060c5c30e8110a9031d7c1a454798fa215b29b4d2470a87077c9b4453f8a7e16242a154658a4e00e42b988db11be248c47688af123a10b42fa875081f7019c07d5451879e09e2a22c1130a4e05642b9883d907a228c4705425a4c20c7432e8065283f152c22788bf120620e40ac81132895505620c8442a7ef517c227536f81d650c445e49058b32164c2a9474f87560aba3a6d40d23051bbe01e809084bf05ec903414f89025092088c0390a4e044c2168159115a248441b4079a4ea01e408840eda6de03ca03dc31d041d01e6076877100b601e43cd879d24fa241493d4079a4c201e489c9443029d01e693080ed00b601e411392470e9a494a03cd26100f217d42f9825f00f649f212fd26104be494a0a7d4ad24a6491c113814e8ab71064024948081db03b4a579247044e498402d855b24fa51cc2a4818302fa22fc8e992071206044c193883902b1156ea41807881db494c0769261292e053e02d80790bee17cc0438811102e20544078923114623b449087f911862194227855b248e507c107820d23060a14a4a80930012053ca60455b8dde4e82076c0790c3a03b4002802b23a651dc923855b28c903b602d80790bee17cc04380ed102e491c45193a111861bba07dd47328be2172076c05b010e4fa440a880f050a23b44908865283e083c8c1831d297e03ea03dc05b28e615243c088c1117223b4490891d101e1d44043832128f101e603d80ed0e9e01e43cd927d0f3a49ec3b88905a8e61524479c8b9124223642b9852929211d3e076926124a6089c923807b295a44e403c874d8cc6077c10f831728e249e49d08299053a1dc437788c111da24743a6927d0a921d3a3a6cfd11f9e0ceca539463296d03b603d877124a6241407692610f361e7493e927b0de251cc2a486591176230449188ed11e6219448e874d0f9249e432f9471248e075c10685fd050a1a24367490580b20154a52924690bb075c9fb474f8f921d3a076d25300b6097c93e80ed120a491a1b4d18301fe44e2076c07b24a6097c93e805b0ee2077c33194ad043e4e843459139062e0a1437794872306230445c88bd11da248448c8895101e2364411805b06d2021c2018003005603b48e981af0352152442e81d084bf016ca2292470cba097c89c944301fe4fa48c182852985097e32e805b2946197402d8fd11f9e026412f94950546021c0138005005e00ac2ad926d23a6481c20c811728a25052a22c66100b6077c10f93a1062e0d043779207117222fc2a589211206203c41c9444a947460ca0f8921101e528a482c31f120a51faa61c65d00b2021c40b88a31186113c2a594c1a6fa481aa5fc1bb240d52f60be9206a8c322bc293892311b615da482c90510cd034e3bc8eb880f7034ca57807b00f25182a5dc67f0d0a18dc2435461a48e197411392610306) (q (ReplayFast.packedGroup 6 0x2226498888891cb240c48d481b9246206a3fac9210fe917f647a85fc8b0b23ac2c248e391ce161244fc8e30b0922764728584872f227c1cb489b91360e5a44cc89d072d1ff644c839680131ff400447f58fea0022400c801001120164028008a65b1974033931d89ae11320adc06102b549f6033947ea4f71194a59462b83ba50720f9c62b03e549e603393f2a4eb064c9e247c58f5e1f12936c5db277d498611793cca4a707749ca524788324e2a21ec419087920d60398834a40f198c9d542a980e20aa2091c19502451bfe3d886fe84970784125421b83be086a24cc41b093106b60c881ac840f0774103420583ba0812100c1dd0401080e0ee8202887f106421f44458832111234ac7b30d291f0e3d787c28f831ebc3e047bf8f5e1efa16bc1e305ad147620e851c83ff07740ff41bf832606fa3e3c7af0f8d110620c8440a3a701cca3e468b80e21a2a8c1c419270d44e62e2932ca18b0184033917a8eff12f422042f987560e941a240798a26154a001c00302f601e20afc15f00490866237877e841f19440eb8219041d0a0e17c83b680f3481c0328078843b01b40ef829f043909f613e839d05052ab641893410aed23a60d780f490cf16141cb886711d1247603181d7297250a4a17444388de110a48cc0390885243e00e80c88ab718f42ad48b987f64c72423c847072e219e477889e907b01b458c48399146219a03dc22900f501e6001818100f1208e24a84ce80f301e40c3800280f3474c03c864f24c220e49238229107a208a457c40306d520e603c926108c6474c327800303be01b441e92070226152c487844f24fa22fc3348903107251d4a5c483d82f6000a411d2070a9650aa3fcc68d0c351dfe01c93cb2672110a1b4c2290efe217410cd3e30ced038e3fd88ba8007431402d8002800b20f40ac40038432474c03c864f218a119c0718545089e22f448c88231172248440788bb124622bc002822b248e08cc93092530ff201cc03883690ab2460c041836500060a14150945301d51fe603c90c5000a08ac923823324c22c640bc8558843301e432790c508ce038c2a2844f1172248446c880f1176248c45780050456491c0ef823324c2494c336802b091a110c041926d08320da458c927d0ab21df419988350ae608642ff851f053e24721b4c079218a00141159247001601c4a0f836881c701e48628005046649840be80e286cb077c19a86690435038e90380e323a601e48628005046651aa10fc1df043e0874196937a81c701e48628467000a08ac92381df04664984929866d06ca01c48c180e324fa0cd4334821b091a0a842a5945a81c701e486280050456491c03891830016119ca1e854f1176038c49180ff115e507c89c4365a18a044c015807908ce193c002822b248e077c119926124a62c6493e943d0a9e22ec45c88bf2882248c49089030ff2203c41c808302b20c5c10f82190cce0a7c93c918309be2ab41b24b1983be2c62002d0c500f211ec00248158f3249d2221c6232891001640a80050a8a431403c866d091a193c02d844f118222e4476892111fa203c9fb93d924f6474ca079421279618749368419009a110aa07d3d923a601e43b8877d24fa49d4936802f010d205640a9260a4ef06bc0e84815a18a01e43ca80050a8a19b4246864f00b6113ca1c88c1117249b4476892111fa203c33b9457010e187493b855b28850016002944702f2431440a927d23a6016ca3993dd27b12056a23800529420014a0790c5005601e402d943b27b2188440a927b285a491aa23d447240d51a64208406a88f01e4336848d0a96331aa16c669066a50b2a1cc02f28724f2a9cfc1c505854dbe37a85a3023e14729b0c271058923fe00e81468a6b046c2d145318a6a14c2002d0c524c201e43ca866d091a016c002920726c249f46af924726de20560eb80790c9e205c40a88a311da230c47f8865089a515c1069277050a511a9b0c05b00f2193c3ca94730a92230445c8a8f11da248447e880f11b219dc9e580870ae618749368027273d357e03981df06824d82002d0c500b601e4336848d24a612dc2a59247000a357c14f82a12306516e93c84df1c8d5166295842c8e9b075c107407b83ae194403d4005850a01e432790c500b6113c45c8921101e22ec49188af0112021c013800528865104a0f81af01b61d32a27c3d9076d512e0eb815b051a51eaa23c6c524f25116332941aa84b03fc042541fa4a6431403c801528b2516ca34540f8f1e01e29fbc6210f1250829ecc02b010d4dbea278086a6d3152c22752758de61904a4f4b198cd22c627e7d40f102d3756031942a987316fc29e44438a6e110a48ed183088603fc024913880f301e42299275123a014c7e787711baa4314035806d00d2481c92391830cba30e4930879b0f3a49f493d84570a960c9c378926d0ea218dc48d8903117e114426f92791fa3197c3404c39923a3754862806d248e19740eb8069230601ac903805324ea0c747e8865f0cc249e493e828d09be153c61c4fd180f2114c93a845724da18dc3404fcf80f2114c34292749bab119403c491d80f2114c2328457218a24749364c398422517c228491d80860242480c62d0a561c4a479c227063e223c42e48219242208244bc91912011a0e4988897072d026e20a82c480f301e493a809b030e1a0a46ec113112b) (ReplayFast.packedGroup 6 0x4804a3e91cc9243114c00184d700c2391c001850109ae503c90688bb117e234c9bb89210ae9480e2a5920296f339ac03d806d02f6000c26b8b7928e251d2723d20523a251ec7234b798006135c0bd8b79241b152c371920ca8f7152c9024e6b830e39aaa35c49b0d654fa61fa8416a3b721c444c4e6b9cd6018400184d700f6025c2298485008651ec9f4925523b6193c22688bf26ee1b9c92b863d098a111428f817b28d615caa3ec54b1c8f391c225547b9cd6000c26b817b28eb2de4a35c54b24015186166830a9cd701ec03681812672000c04b8453090a05ec7359460a50719a42994e6b80c2135ca0788bf062a39ac931920923aa152ca5c831706424d9c33492809cd7135c08084fb0dce1b84941920d227a13142a58e6aa8c34ce426b8b790a964824370920ca8af149c8ea5455848e186aa0fc7290e4e1112a07c06102b6112c2a5920ca72b14dc22251ff8c9e188ca2a51db8f2a1df4927883d24b9431639485389e83197c9fd407b80f63d040c393949e8301ec04b8453000643142408f41248a135c030817b23fe152c22588bb117e3d8418a81870302490c8e588dd06aa52e28ecc54b23fd3d06862807b00be025c229800309ae4cb445d88bf11a60c549bb80970902114c0c3817b0302503c7a089218ee2000c49085010ade149429391cf23b21e0431a891323b53d063b88b791243152c71e91bd0cc23d0433f40d78cba017c0eb811300721fec06b8920a18b01ec0c3878f0f26498a03dc09708a601ec240941f22f64604862865d02f645cc2a5844f117e4ddca2b545b8a4e15caa2bc1810ae6149c8b65453a68210a2a0fc09700f612042298003283e491426b806102f647fc2a5844b117e4ddc0c085732897149c8e5541f812e01ec2298003283e512aa1fc415226d507e0bd8181265a22fc9bb941f0a9650faa0fd1bd0a4e507aa26c5270851512e04b845300064cb445f831500be1204a07c18702f60604a07920523a2511e2a594b8a85f18d448ec6610f2e19fa03dc09708a624748bd91850cba43140bd91730a96113c461883900f650baa1cd377117d4e36a39854928714cce999876e923b025c242804308a6000c48e924909ae0184327844d117e4ddc373924b0c7a05ec8ff854b2876040489984c5271a111248ec1871239510e2dd87bea8832194108491d812e114c001944124c64cb445f831500be05ec0c0920923aa152c48e54418dd6000aa1fc5eb0ae950ee2a58b78a87322fc9bb8574a85f061c8bf542b913e20faa14d4611155503e902831d24bd4e563c9917ea6bf1e4c92752118b6e14ea907c14d0ff546262dc84c8a25b18b4216511b8a9a4972546c04302af18dc2204097a81e025c01e817b02ae45cc2a580650302061c8b68c5d22fe45ec18e865d297250fc227491d863a52e20abd40f0006055c48e800302f6503c0c08097030e00f462e84d7237a480c8ff932d1176234c7a08fd1241a330c14685eb151a39241ab81cf1be93d0631b8635240a483c6e5c03910612a366e58d5d07f62a3248ec91d00da1bbc04b4e3d8a92484248ec187281e025c0bd81811c7a45cc8b6917f230a24748bd4f3d8a96375271ec0031c7a055c9014e3d82ae38f2723c8bf062a52e271ed1bd241247fc3ca82290ca24cb410c93d5240a23dc2ad9457241535466b381531aa12a3654682b898bb01b40484b3b8b2217c241bc6610f2e20da546c3ab06850d7e59d8b7d06be2d4a2f4c2d30245179e9af924e812f025c0bd800308ba317488d918122e6128c2a58e3d030245b42938e510b7e14ec2cc84ca863701b499c415789ae152c723409782f631748b9911b281e000c04b91850c6e152c7238fd12729025e8b98f3d1e82010c032854b0c9e2a3422788bb117e0c549bb912d0bce17a40c0818722da45fc089803129721e540ab87fb063615cc04b81b90a47148c4298584a25b15d42b787890a3e462262ed40f02f6000c26b8e4718ba152c8964c5d82022d8a48ec229063a152c48e4c3f8a6e23c260acc15187e0d6c62e541f8bd615daa0ec4950149002618a8008a81f117400153f7894610aa9f9c6330d014fa60809134a7c71fd445653cda4f24f1ea2f927ca78b1ea437987a6a70f4e1c93c53bf8c7a11028c4d4150c8246229d3c3170edd4e5626b84d5230d4e2e2c8853ca70f230c9b7c83904194d7e92a822924814ce6150931f8cce14ca986c833001124c63ca82189253019ca4247bd8c761ef2491d32326dd24860329440923f01649f4491b88ce50ea05ec1dd017924661e3930c86d319441b4490b8caa512a479c05911e51d560328754896f019c25b490387924c7a3bfc4190efd23d623193f691df1064a2648ed80ce52a212fc06704bd23ae0ea93a691cf1ebc9e344ad89ca12b2465c1cf26bd068e0c681a28367063c0d941b9831e06e23dcc7ab0f7107c60ea81f083ef07540fb41ef83aa07ba0fac1d503e906960c681a4834f06340d3419f831a067a0d0c18d034106de0c781b6836b063c0da421183ae0842106c1d704191f2e3d687ca915711bc48c48539156214a424c8ab1091228e47788ca900b228c40248179146205a400c8ed1001237e47688de918323b4460483b91da20ea40fc8ed103d232648588c89053242c4144883923e220a434c91f10d12276494889c8ffb24a43fe48c79252231a44fc931113d)))) (q (q (ReplayFast.packedGroup 6 0x21c207d3dd24190cbe23892f500924da2133c05f222a4e4c22d804925e9092e0dd806f27fd087e142938681ef4c0c02f9115210641fc125800b28b24c0423480f722d2011c9428223045a4acc96892eb0cc6087c207826d0589055623892f481ef4b44a2c9301004e002c006805f222a52cc95982230cae089c94292eb009e4bd40aa94b3256618e432b805f222a0164a5680832372204440788d30daa20c4982879d05fe03dc10082850576084418b838082ab017c88a8223250a012c8fe804f25ea18e411392eb00b2009c005800f001a420c83f80ff2372105416182c5050a0a8c11f81f904ce0edca5d860b05ae0c5c19782112476218c089831511d20552a5dc67f0f3a4c1441888ad27aa4834a5bc17d247552ce02f91150d164e848dc828500aa025407f8752a8b3002c006805f222a08ac11892b325a24a14027804725ea45a4239805f222a52b48dc829f01ed0cc6a2c930484974c0c125916908d20cc2a57c467260111a602f84652229102603984688663017c88a908320fe52b48dc8409260208ac119823125664bac968928500e20a7c9c28533065a0cc42ff820504060bec12e83b68813017c88a908320fe4b4434592b30446089c94292eb0c720814101826704ba0bcc1db82a308120b0aa56c02901fe528aa54c65500b600a426a8105294b5284226424ba606017c88a908320fe092c9428231044608b4016930125664b44975868b23a6198c8dc923b294a0934136821f2726056c45d88bf11a64e049bb94a302064bfc20a82c3042652a433f83810c3a0b640fb54a9a7261dc43ce93050a9620c42b992f50a3e12f423e843ea727017c88a845308c2116c9c954a380aa528aa52c05f222a092c94292d1045a026c975424b80be4454a5492eb04964acc11594a4a953017c88a8233294b4b44980827384d251fa125d08320fe4b44139826904061ce42ff860105e6087c9bd80150436092c19883b6a947056ca50d3dd010509ce17d8272a93f1e44980549d80720b8c0fa549b80c60c743a65497808252563218204a71300ec22c81f527125082a48c2cd07f60d1aa43c5870aad52160b18122a90701040368468a8ff18e41015431807618c4a2482e3116e201c0fa405f80be4b42139c27303fd4e4e97f92f526d318dc3bf531f8a96117422744698cc618e4088d3670a66081445c820281d71914102405f80be4acc03680eb022251ec9c94111a5fe03ac02f92b300da11d423493011e7a4bd2075c05f25660c6c981806d022246e4030815b09be22f4a18931f22d20254a3f92ff020203ac1429385062e4da2a3fc05f256601b4a3d92f5030247f498f9169006204448dc831b2606056c45d88d30a4e110c21693010c3a198ca3ec4830d0151ee021847f01214c7e08891b900be4acc18d930302b622ec469806d030247f401e8091263e120c23f930111564bd298fc05f256601b418d930325fe51ec79e931ea8f751f49b4d369022246e402f92b306364c0c0ad88bf062a06048fe811328f551f602f92b300da00f4048831726ce198c242547b80c2152c0ac5475822600260048158a63f1b84980518184d2080a02fc17b247606048fe931f022246e402f865d241a152c45f831529720c748c05465a41a152c3ffc7ff117d513608980950062038e071920ca81f19449c088f928d94c7e98f846326014c7e98f939388ae4bd2986c03902264c3446e531f88ba4bfc22981112372017c0eb818123fa010c31b8f3d0efe3f44340806b22d24c0c324923b012a00c426f81130a9620144618450822351d40348111263e4bd479e930100860244a26845302f648ec032854b241a22fc18a94b9062e061c975822927264aca98fd181022201a4841907f263e4a14020940f260208a4959821d053e17fc9c28203040a0b34133825d076e0ff407c540f80825194229868b090618e495992ff0406197413491690946503ca3ac18123f9503e71e940f11595196088806901220104942818725d64c7e117822126021a2c959518b90662162088c069030247f408893011e7a4bd401c918b00824a14318818725d60b8c0fa8859106623749b4518b80d20244229931e9e7b010c2408090822304448c049e98f1e0862088c17b289a06048fe879504324bd403480430122114c8c59169006248ec2ac8113241a01942a58f3d117622fc4f492b30ff60c5414f809302214c7e98f93010d164acc79ec65d030e05ec0c092eb24763cf48fe544d8c92194410e92b2a63f193c98f940fa7aa48349b4c17b24754c7e31188ad11ee22aca1091fd0f2a0614975518b80d202648c386df2605461e15380f6a303061c97551738ca208ac106432b9022203c9c086d503ea4f44106874d07820b7c11c83e90ffa222c19544d380b208ac9ec44cd899a162c2694e3d80725132490c2ab263d05762a58e3c82234e140798317035e057204bc64f11f223dc46993d508d613a4226407b924201ec04b84530222461c32a817b22e601942a5920d117e0c540368181030e45b48bf94b9062e0c849b386692315044603684530cce4d9c18b818102f645b48b980650a9652e418a88bf241a17cc3278111230a12048c0520d80ca4da2735c7170c35391e3c0946496f31bc4418875111ca22ca490c07b1cd601b43319367062e025c2408453000606040c3817b16f2135c030892128e2) (ReplayFast.packedGroup 6 0x392098c68310d6096208ac08129864acc02f91150446089c115928525d6516498040e581ca45a48dc805f222a04c4980946725fe040c22e8114826303948b4808129864acc02f9115237211ec098811502064b4497f81a9097a033c1268269250a00b4a0788ea822b0454a63413181ca45a4040804d0c3a18943109285260a0c24103826925a10456a6192b300be44548dc8055101e1b5419793010ca204543a6930302624baa197c80f27aa03948b494c3256646e4a3392ff08ba4cb208ac34b11fa530c959805f222a194423d946c81cb020402694c3256646e402f911501ca4c041158651022a30fc982862108f61e24a128fcf0ced0456a6192b300be445407293010ca246e41158453284a203c36a80550e9a04c408a92ea8263530c9598081063a05d491d4115a9864acc02f9115237203949808651045650941a588fd260651b2072d1b900be445407f802929864acc02a865d08ca039423e92ff29424c72072c6371fa203da05ac02b08e25122040c05f222a0204a6a92fe810302d48fe805f222a039497594c32566089c01591b900aa020407f9169022a021c19794ae810347f405a93530806017c88a80e525d6530c9598227005646e402a80811026224c098928508e60dac16c82e7260a1276321820088e703dc3b88791260218e49eb43318c8a013c10141319026224c408938100be445401580f705c649840fa836b260218c43b8865f284e4bd208ac8112702017c88a802b022a4a14171926103ea4c04318946725e904564088f6100be44540158047022a4bd432284bd0c56033c22282d90332147c098411590224e04469805f222a00ac074861d0c720cc4239930081d3011c10140b5a6a6100c8fe805f222a039497594c32566089c01581d72372015412680e925fe4b4408a80811022203c409881b2702224c0f7928504d245a404a81cf016a1fd458a81270fda0daa08ac24d0806017c88a802b01fe45a4134928505c607bc42c885b11260d2c1b5832f293d03a696891fd00be445401580e525d6530c9598227049a46e402a8103010220449c081ef250a4d4c1e7908320fe0aec12e8b07081a0a1c14583b7058e017c88a91fd0056530c95980e525d6089c8dc8055020602044099377101e2084408881b03ae41f4840824d04d245a404a80b9016a1fec24d84a3093a12940cd811502524bd445091830b0a114c26c80e90bae17442b75353a6a617cc8fe805f222a039497594c3256600ac96893f72956247a0f7c2e303dd4fde9a9861d01ee114c2318fd126014d4e8fe805f222a039497594c32566089c01591b900aa4fdc980935308f6021a9a9d4c325664fdc980865129ae4b448fe805f222a03949758227005646e402a80f70d7e41f48408811101e206c9c086d524c245cc3a69285050a0a1c1458319058209341349169012a03fc05a819b113224249a9891aa7ef535c97f92d123fa017c88a80e525d6530c9598227005646e4197880f0daa0b0c14294da865f017c88a805527ee021c07f8453065e45a2a6dd4c32566017c88a822723720154a6cc65d0419535e02f911529ab11dc07292eb29864acc02f9115044e47f401591b900aa040c04094d3901e4f5499654ab850a0b0a072c05f222a47f4072930125a2530c959847b09a646e402a880f0daa52ac8b953038c3a18943109285260a013ca5d44698c8a4c0a072d4c32566017c88a94d3250a088c01591b900aa0394234808681cb11a407b880f27aa1b5440894c32566017c88a94d3250a088c32f834f0056075c8dc805520fa420432e932d24f2083497f828501ca1b443fd860102264e1c195863125e9534e07b865f00be445401591b900aa18e4968846927ae1dc43ce93050a52534c04188111026234c9bb88310aee4bd42f5938725fd534e02f911501fe45a4134809aa9a30d2c04254cf80965162a66c6f705ad4c7602f911500aa114c98e548b808a522a198c331293a4a12a65c645009e0442198c61d0c8a190c19892f4a993012c32183090409530ea6192d0a98f017c0449114a98b19140278444a41f4f5490645fb889a112c07485fb241d530e07b82a129831b4c07b54bf8c22180439a54bd853e0afaa12c02900aa5092a5dc2ff04094c0e027941481ef4c0c07b86df260152de318842b27a2126c126876ca8cf18dc23e9466a967013461f546780921dfa471c4af1192238aa2cc63928170bf410240f781ee4b429c9c2e527254fde02f808122294e5e318842aa72718bc0fa48e9902e021a097c63127ed03de234805f222a04bc8b4802911d203dc9818655272603fc8dc868b2566519c36a93d5041a4834142937d24754e4e981865500be44540979169005223a407b808527c2203c26f86d523721a2c95986c50419195e32a8656a70f11f434046578052041426a93e084e704fc187426789261a52097c05f222a04bc013802d04e64a12097c8e901ee017c88a9387256604bc4078267010d04be9818657025e4bac47480f70daa526c106923b050a0a3415f91b904d209b4037940aa70f23a407b930300be445434591b904ce021c4079369a7aa056a8c5d39706cd23a602f911500b20154959868b237104be0c191fd082a0b14a5b8269250a093402f9115005603dc47481130f3a4c14317852905d24f448c5812e91d3017c88a805701ee4c0c34284530caa)) (q (ReplayFast.packedGroup 6 0x16743ce879b203e14e481185530a4a152455e44a7844e021a0a7c7210f8504be045843d086e18cc09784530d0104be2538edd1e2207747e1803303be3f841cf83b104f2022c21e84370c661d1c45689850442401c0a7900b025e20c4807901f090650d20a7c43d0b1e16740a784810f3a50540c2853c930b16840c8858f139225cc4ea80b30902120c26589da8e8f077c7f080670cba07747e1819503261b549ea920d28e6113c7ce90230a8a05cc19b8317200e088493e44a79e2207747e181df1fc20e7c1d882790322088c4e48973015a24fa21ec195032e1d1a045c4371e22022c2538edd201611c421e474d88e2204440788d327aa522493d901f0f2e408a21ec43d266e016c7a3809501fe4d947a383b1074e406c15a87530a660a347f0443d87620e9c32f866320363f841588059087a280c7a38095051a1d4a253c4370116402c020803f1ee20e7c1d882791e2206442c7859d0a4e14ec253900f27a6128c6838be9015a2dc2253c6330b2e167424186810cc2408c2a984570a923942045c4371e220ec41cf804f0086013413c8fc31dba3dc4253808a887b065c0c980ff1309022e0218edd004e022c21e86630cc23f848118549187d022e0218edd0c66114c21a847d201e52a4045901a887b010c76e804d0b1e16743a684bb284e10f435c87210a791d36807810508ee403c2cb858f0bd617c45b444a7845a088c8038fe11632474c331936720463e7418b80570a9a52e418a88bf24f510de1d8839f04fe129c80b8f111a4a402c0218edd08ca010c76e804d1ee2013c7e18251004e06442cb859d0e9a08c41168223086e404c8038fe11632474c33190230aae3e749b3854d176634e4095836f1a111d363a681f2886f010c76e804f1f8601342c7859d086e14f46468231045a088c80990071fc2198ca1a4d259e22405c25380270b4206442c7859d083e18a425484d11a4a09447e1804100963b747b8853b08e202d429388b717d2205c056805b010534962c785a1083e134478890170952129c1cf83b104fe34940259528aa63016c0828082aa533dc420f858f0b3a54a2692c58f0b42107c2688f11202e12a4253839f076209fc683805103063b747e184a9200e08b46474d079f8600fc7b88d0705c6061c8034d07873e0eb46834bb1963e2ec40578d24aa5f4cdc7ad552d85b22252a95c4530111341e6838187061554a629d85271a59549ea93804f00863b52a93cee500823f32501c197032603f24c2c0fd1e8d129e1cf83b104fe16840ca858f032e405c78889851f86094425384cf09a2106401281df1fc2183c30389c9044a4e1c80944a79f8609440ca81971406129c254900f2016106401281df0c0e3f84220847f1dba088c4e449859e22405c1cf83b104fe16840ca81910b1e065c0ee9391004a134480584a9140a26140568954aa4b06540cb820303ba18140124a03832a065c5018a0500490c9611c87ad04b204c4435892f10ee1f2c192829091cf17041ec88e68fff15243ff9472aa470bfc100552181660692a8fc41d0aa9545e27285a9016606948969516aa3b07840ef82ae828b0514394853e856f0c2415b551b848a0ad2a8cc41908361322a8bc5a92981545638e872b0c35544e30585ff0e6954462d5950e8187030c0d6425b8b32164c2ab425784b60e1412b550f878e02b40d2550da56a11c486e550b8b861c84a8355098d1e1262a83c3dd0f8553562e494d4aa0b04e41885503877a536a15bc643040d0ace15b83a505655406288889ea9ff1c243858e56a9fb4afc24e924ea9f716ec9a454f983ca094aa7bc669043553d628d8122a9e70f4c9a454f180e24e12a77c88305d953b631f820284ab1a0c4358254a9d71c8c18654e9a9c60a52a73c0732709531e1e082c906a6079c17594c704b5539631f8200a9c7214443e54e184160a3aa6fc38f05d9069e439930f034d5376321863f0f8d536e11c8258a9af1a8c2d887b8a9ab0f749a454c7910621baa60c48f095d52be39187c29003084ca0b45fd900217f2a4fc72127ed51662c984cea89f18f4a0a540f8b32133a9fbc3db27bb16ec3e144ab891e12aa9e1c13f0a794efe333821aa6a701c415a53438a2e048a999c223251d4c7642488d6a60b09e4981c63f04094c0609c830ea5ff144c2aa432984160ca297ac48f09c14bae332933291330b24105889910f60a42968c3ab04f54ace28985388aff15fc2575285a67a0bc2170c2e10d0548ee1e085ad016647f609581a6a37344b40d35173a6623f428b4c663043544b64648844a22b12642d150838a7a14e402693be83ff012c0ff50818c72080283ec0b101b606e49e18fcf9052213a61fc05908ca197404393dd089d2c1e293857726ee00e445994489243149c01c93430859228631c88798082080a42fd39305ca462a08dc11b00491e4639a872f059a513a3c1c11905ad03b603780ec894b18940168811101e4e0436a88eb03ea45cc1e0823909491d3642d834b0c57016c04344a58ca201648b984a50e99136643c8294894b0b241f4829501ef21ec44c405f81ee017ca6082a725a111ce01593d927ca110a197c78910bd0c163ce867e82ab14ac89641158f06246a04fc00d013e0c1410240e580e22482040c6510f2a4f2a02fc05f222a020407294c32566060c0ba92eb096e48ea072c05f222a0554040804d022a) (q (ReplayFast.packedGroup 6 0x64c83a84d5043e03e215bc0b71e4e011c0c88197202e09a406440898466022205bc0a7016e3d6c23b82b7086e3fd215bc2b71de2016410484790052041405b8f5b08da089caaf90330c7212940378fad010652a4407907527aa197ca1e867f0f3641fa252c0b72a5d11e615b8ef10052041405b8ec503163f5c26d906508f208c45788ff500b21b84252808495e302dc7ad80a7086f065c0c98071086e2a4e14f80f290430a7caae44db816e3d6c05384db1fea1a2c038808a89b73f5c23b82b71de2088c2364477856e11dc778446d856e3bc402c8029020a02dc7ad8085101e1b549ea81930cba49f498f844f041a0c5c7d68545050a03b215bc0b72ab63d6a05bc4d7016e3bc408085970b3a0adc0358fad0aaa50ea15bc0b71de2040427185a10b1e029c26782b7208e128c5b742b7814e0ec40ca839f0322065c5889391130e2a5414080b3140d02de08084e30b42163c05384cf07620e7c0c880b704fe2bc205bc02900aa040404a84e30b42163c05384cf191a40cc410907509b65594469881b174e324482384a308da2a4c21580b7017218b4a18824d20f20adc7c34c91a306114ca514ba7814e0ec41cf819105023f5c1168cd1174e02cc6484821a9a600a4080809508ee17ee02a933900e63eb426b80831022203c9ea88210bf5323608094d30052323483a84612945323602a84770cce0a8441a83651f5a3234a615565917611840ad54d39fea534c11390332aca405aa69c47729a63fd2ab4d4bb040a559e17e853ca9a7534ca12556589c60e7c2cb858f2692558e2f885eb082a4ed2578c4d715e155862ee81b8aabf3fd41159064aabb065c0c9807101f9556e0349336aab3303c65c5557aaae2d645c487d91719555eaab8b5f0fe22e3aaabc7df0fae2d6aaaac2b101f1554e26a900e9ea7119c8094b239fb608c48344af195e22c8c0598b6e9e3b3d4c78e80ff02023ba278ecec702063c727a9cecb1e0204147a955518b42165c2c7859d1ea613547af554f832255360c981d0aa973f841159012aa93082c6eb554786f2105aaa2c4610cad550e00c801b0cbe349269cc68d0cce0e9c1d686331a723d049f58759068d550626f8d66896f119425b553f8a9630faa96c02b03063c0a6eac79b1225354e32e8dd481c7022c1d88597074e167478880e31e8e03fc76e806b00da3e7415785550a96061c620cfe11f3a0e9c1d68193200e0d0c18e8be39882036c6a940e380a6002c0c885970b3a01a4038806f1dba3f847ce81050052075c32e900f2a5a1554232854b096e2f8c80380a90306038c0898f70aa5b00a4229865d241a152c25b88bb187e401c7b0822b0446060c8098fc31ee218e423e8205022654b4805553d88ae118c821412f8c7a010c23f812eaa77165c2c7859d030205ec0c3853b1eee15547d090272a73149ca9bc54b157954d6057953381ba3c025b0c66726c92c7e1bb816f0ebe0d1a588c195032e10640218024960b2d8457780b3163d2bae5758b1101662c12501c3b1074e280aa94c37d1e815496825946d206e0554a919084a8db3f6c81b94cf1f1550c646987fb025210a29efc7170dfd34e60ef8d258c660eb42ce868d1e82186c3ce879b0dfd342638b87c294070ac45014d079e363ccc781805b0a4e1ffa54ec39f075a4204a92804b061d275601680291e150ade02582b68ff3016c9ef927a8eef197c366462b8a4a279a269c7771df90c2602d844e83a70c240a340ab8d1a4faa045c4371e22022c80980ab200e1e540e98edd005208cc23d862b10220d2c469938111fa134c20c900b0e8f193c9e544d38f2a134c8058623106202049e58d09203e3f84324864b204618ec37981df0ff2406a269c195032e4e444ea8fc3004a18940ef86770ca23f820e9c08b202602ac8038795086e074c26981dd03be3f0c7f08625045e194433b874711ed134e04590130156401c21b81d309a61e540ca8197004a10648058623030205ec7b88f9d151f152c49044d38086010401f900b1f863dc4117943083a711bc69c946c8157341c0459013086e2a74a36817d1f3a06540cb818703063b747b88057022602ac01284190916152c54740ab9e223b74014901307620e7c0c881dd03a6077c13c8fc31fc20894269897301562722683cf110116404c21b8a9d28da05f47ce83b1032a0e7c0c88597032e547c01281dd03a6077c13c8fc31fc200cc1128063030e060c76e8f710c5625cc4e481130157204405587fa953b022c8098d251fc22c6481195291f3a118c2a6877d1a0e2a740c38edc953b2a740ca819704623f0c9c8804b20163dc405a934128b5341e54e8d071a1154a60ca85970b3a064c199c3330aa605caa36c45308de11d4a13d00b201e4f4e31e812e9a4b349423d846f1dba34e6021900a9a4b34943288a9d28da341e01388f911fa234c1a58d070c563b72692c22504563f0c0208edc9a1319343be86769a0f010c01f900b11563dc2646d4a128792a7631186252016013c7e149d5809e01347e192611ee104be25d844081173c442d081950b1e065c045812f004a106480589d5201e132c251900f0b2e163c2f885eb153927567888197032a022c0978025087a10dc31989d497d31e6c33f4b7180b608b404349d58d0219fc2418edd00b610648058457006a065c0c9874d010603fc07a8f46930b106480585970b1e) (ReplayFast.packedGroup 6 0x65c06b8fd72722013c32280e11f0e0454aaf823300e201cc8198f5b1f5a1554a5d854b289a41e429e85291571045605b905b00fa11fc77880e11f0e035c7eb8197032a4e44014805b08fa419432784531d8a062c0c88193010e204440786d527aa0c24906844d0ba6151c7d6806f00e63d6c7fa80ff012a13740eb927d041a1fec165828b050e039c574819d0336219a070c0d71fae013c05b905b00fa11fc778802900b611f48328453032a06440708087069623f447a90790a6e074a070c645009e02dc82d807d08fe3bc423e90650466081417e903281af02dc82d807d08fe3bc401480d71f0e013405b905b00fa11fc778802908fa4194118862501c2045483c40e181ae3e1c05b905b00fa11fc778847d20ca08c43128195032214dc0a3830120661e5448d40d7816e416c03e847f1de211f483282310c4a016c32784531d8a062c9ec891b101e1e243ca877d27aa41e4819907f061248342a2832b285a3fd203ec0e1024e01f47ad80690bf501f609380e100fa3eb403585fa80fb035c82380e1001602dc82d885d00fa3bc401680291fae3c9c322877e80fb2174403812701ae411c05b905b00fa12947788f270062136a403c80702923fd42cb83a7075a16740c3855520660d0c2a5831d168d2176070885d1de2201c7fa81d701ae411c02980b720b612947938095030e06048198f870a960c74a3a48e9894a3c9a42ec8070292038406a807700e9201e09380e100da17ee2328ef0824f038440380711eb617ec778812701ae411c05b905b094a3c9c07f8b0e900f17ec778812701ae411c07080b720b63fd44038f5b00de12947d68f27005254fa403cff50bf63bc4093819301ae411c0708053016e416c32e84a51e4e00a407f942527c22be440780e70daa08322fdc1270326038402985970b3a01a4036806b1eb63fd47d685550cba152c9068c5b16ce230c06d936e824f035c82380e100a602dc82d81271de201a4036806b1eb63fd47d684a50302075c32e8f27289a3e1a093c0d7208e038405b905b0b2e0e9c1d6859d0bf64194a338637024e3c9c07f93871eb6198c330806f1fea017c1a6855d1f5a153c1938dce8bf7035c82380e10016163c2ce823104663f5c8198645040a52ecab39414824f035c82380e100160e7c31b94150d0a4eec5b587cf16d9035e80b845701c2165c2ce81271de201a4036806b1eb63fd47d685550cba152c9068b671176035c26dc1811f0d049e22b841f01c2165c2c7859d024e3fd40398fad09b640cc0c185551f0e14ec2a585271ca1136e0938ff509b608cc1169065240e3f5a26dc1271fea115c07080731f5a165c2ce854b0aaa331a093c02f08ae038402981272066089c2538811101e0d2c46986d527aa23f4a44885d010241e483f90650cc21bcc3cb8928824f115c20f839f0b1e167420a818326923e1c29d85271bee1fa472b40e181c241942fd904708de136c79380e120ca17ec8238807266e3d6c04a8623006a163c2d084d107620e7c0c888e91de203fc5828aef129e0a0402581f91f0e2ce40958127085a01549f148e9900e17ec823858f0b42136c2688f2707620e7c0c8859d007e010429d8f870502149c5f08e3b0166349a403d3370bf6411c07090651eb6116426d8f27032a065c4a880ff01223bc22fdc4db1e4e038483283b1032a0e7c0c8819708324e4414085fb004a118c4a88981015a28022fdc4db1e4e065c0ca93911fae03848328191008601347788f87046217ec21d93371eb611ec02a80ff012a00cc0ea942515de2d94408812982521fea2fdc0431de20ec426d839f032e06549c882811e4e03848328191266e3d6c07f847b1609136e0709065016e416c25290470c4606440cb901709b617ec24d88e9019209341348fd700764e5c45b880727a208c43778ef091d3136c05b905b094a411c3118027007a011c2158ef11fae22dc02d823111d117ee26d80b720b612948238191032e032c01e8047008a3bc47eb8f8700b608c423944a58092129226dc0b720b6119c22c8ef1208e00f4252c4bd280911b61d8839f0322065c06580cf008e09ea070c0e1266e3d6c26f917320e90ade22d844c81c3405c05b905b01c23bc40ca8197266e141c28582b728ce411c22d8a891516009406281cf05890ade2d083b1032a0e7c1d3858f032e13449c88637270e0a0432f8663043f0ae415f40e18b42163c3778f3d09a2141a05bc0b71e4e11b402480e1094a024425280e1043e3d6c26b846d07620e9c0368ff5056e419431b8fd120ea0ae4146845d1ab90ade070806d1fea129410f8f5b09ae0adc7eb845f044a330a252c21f1eb6135c2cb80e108da0adc7eb859d090241942528b1100da01ac7fa8fad0aaa08942a58cdc894b114c10f8f5b09ae0184070846d09024194327844d118620e415b8fd70326077c4ab89b11fea036c112820c81c3405c10f8f5b1de2015408182b71fae00b426b846101c240cca5284798caa197432c90751fea41fc150836481c33bc4230821f1eb6135c80b8103056e3f5c0168193045a4f8432a865d20ea3fd41508c17192e03842fd446d89c6163c2d084c9016e3c9c0c8819708da11de01e80ca88db411c22a821f1eb6135c2718ef10206121c5b1421f856e3f5c99b80691de201c47fa8223202e064c10f8437854e03e210fc65d00ce4cdc0348ef108c2))))) (q (q (q (ReplayFast.packedGroup 6 0x24a435c494f80aa11ec1198f771e2e409c45580ff292524a6494839f075a0c3c39186df0b3a163c29d902f20863e0c29387931d5a1b0474544dd89ba3bb476c82291dc124a681b823320d123a67ab82331e951dfe3bf8ed51db20884770428b8322065c14548679ff2088c7ed464b8006088c7f645478c96151c776485d916a2402403cf5704623cfa401c6670542506a3fdcfa904623e5a2fdc26b0d69137626e85fa8eff1dfc11682271f791dfe7f282231f911b4681782311f91110e11984428c97192c7f882231fa5192e11582311f7917ee817822b1fc9151e76c82251da9137611982271fe1136e11782331da9110e776822d1fa50cae33193f28597065c0c98a92851709c406442878c7e09dc10140a982f6060414380a9030e06542cb859d032e0a2c22184830902155416581df00da009426d859d0b1e14ec0c38f671f4a149c7ce839f075a0454195830b05c628fa26dc59d0b1e14ec0cb819500da077c01281930a962af44ae89b709b60c6c3458aaf01ba554226dcf710a4e402a195c1150d1601ea165c5970b3a15540c383a7075a0d0c19582cb063a152c04684a5832a065c52d8a5d00490b2e2ce858f0a7606540cb8f6d05963fa2221c18701520a2c319839f0b2e0eb42ce8c5d012201a42aa832b08863db47a1854b1fc204547e8830b1f7a3fe4171847989be3692221c32b0b2e16742aa8187075a0e9c1a183b1063a088422182af1e8e152c6208b46888718cc1d883a7032604547e88f3f057206747ed432b9f3208847ce81151f2d0a2e1958c5d05163f92195cf771f4206542cb858f0b3a065c240853b204e1554165c5270a962af455d808d00490a2e7d0806303ae3ddc2cb859d012201a47a585550a961974145812f0ab640ac78b845d28990a2e7bb858f0b3a14ec813852708ae3942054c18700860a2c0548fa11eee409c7f280630a4e023c9f986850cc21dc422b87ff20790a2e3198663011e1a02054c59d0b1e010c29d803d073e0eb40c38041061601dc1d3834301523e5c7b58fbd2a4e149c18e808f08ae3732054c59d0b1e14ec0c8819303aa08847cc8f6d1fd23c3417185271b0a2cf45df8c3502a202a49864287830e0a1c020828b059640bc7e982211fe10b2e165822f04523ef2165cfc9044a3f92145c03d0082010c013828b05963e847bb800b007a022c18d90370c96010c8138027088611bc90788ac8597010403b822f1f2e3daca9386230f2a11bc547428b873e0eb41858fa91f0640bc7e98f2302260b8c82186311f0606442c7859d0a7622542938803167a2efc42d80ad03ed0a1e0c38195073e163c1d6859d032e0a1c7c1902f202604541858fd304420b8c7f881df00da2c4401290430a76149c51f4287830e0a1c1458fe10452401a145c1df00da2c4404581d3090a0242143c187032a065c08a8287045e08947f281df00da2c44a9d8024850f06542cb858f0b3a065c7cb8f6b1f9208a47de81df00da2c44012853b1f9a547ca9c41d3897e50120cec28d09be354461541558b2e0ec41d382b90b3a155479c8f991f623ee42a4828d2a810456020807c81c306540cb86130c2a009206bc597029216742ae83a707620abc8078f471fc2406c81184d7051a153c6b340b78cca1b4203ec26b29d900fe05b905b00fa114c06b904701c23f5c01d8631022a3bc424190650c9e00fc117903302fe3eb490688bb11a651240c28f86807f01f405b905b022a3bc424190650c9e035c82380e11fae18c4229803f115a234c9ea88f9241a50847d6879502fe40ca01fc07d016e416c08a8ef10906419406b904701c23f5c318803b08a606540c8842d2892147c7c3803f028e061416c90330f2a4e2208ac0d7208e03847eb8631007601f422981151f5a152c0aa8b712066405c23c83091176234c05a81831f0d055603e807701ae122c82380e11fae18c401d8453073e163c408880f11a64f54a44842d24f641e428f907f0c6a1bcc3cb819c824f01bc99b411580fa01dc06b848b022a03847eb8223045a3fd48e99032822b016c06b904701c23f5c318803b00fa114c0ba8f8728924f949ec40e181c20104778805b0016011c793802700fa114c08a808301fe54ba08ac0e100fa010406b848b0c72411c0258f870a4e3bc402d802708a6204440788d327aa055493d907920fe049c48940e1822a532403e845301c2419405b905b09063bc402d81151f0e035c8238527024e16742c7853b0c720e7c10282ff2066066c83f86f3033b4d24397419b8f021ffa093c7710f2e1ffc02f4115816e416c03e80e120ca120c77880d7208e18e4229839f075a41e4a4488ad27aa49ec83f8661022a08145f4830e822b01f405b905b09063bc422980d7208e41e4a4488ad27aa49ec83f88b7102e22cc9bb852500b600bca6790330f1a129c2b98ff50a960452070c1dd01ae411c03e81950b2e163c2ce819701c23bc409390790a7214940cd808d02ee00947d6951f2a6d066e03e80e11de2049c06b90470c9e188c0ee8453032a0e7c1d681971f0e00e4a2488ad27aa48347d6806b004a1814102817f061d049e03e80e11de2193c06b90470c46114c9d790330f2a53247c38219124208a42a4854b1fea41fc08acd5f1f59038606b80770cda122c03e40d7816e416c47480b720b601f423f8ef100b611f4832864f08a606542cb858f0b3a) (ReplayFast.packedGroup 6 0x1d4a165c063045a0cac229882101520a2c19991d305950cce31986630cfe018c410832b08a608b4054828b05960c140ec877106663d9479c8f630f921bc43aa433380b6114c0c88193295a0a2c79982cb271a0cbe20a93a485170644138828b019e012425f848683b30cac22986631042018c319831726ce086c00582a100fa07640ed832f1eca52b41458f32865f18cc0318663062e086c1509367001601f40ec81db0b2e167403985550cfe0cac2298821073e163c6ea87970f861dbc30886b504e20c4e165822d1e7e52b478542cb9e9652b478b41db9fb642241168dd5206d076641085a10b2e0c5c331821b05424d9c005807d00a60cac22980630c66163c2ce81d91ebe3f6c93d802d1186205c04180ff05163caa0ecc663062e4d9c03980530cfe1f242cb859d0aaa1dc40ed83210cc60e7c2c7854f03b23a443e184df060a3d2a0edc5970b3a155479c854909be3a420ecc54f1d761f9c9c640638c6602a41d6859d00c6077c410832b0cc63b2c22981d91baa474c1828efd1da21bfc02e81db062e4d9c10d801b2a860a1432c943d0c363bd445e86890f92137c44b86ca83b702a431981d91baa3bf40318663060a3be4378859723a63b442ce85570656114c41081db2a863bd43e4875483b3018c05488210b2e16740ec8ed100e6357c77e855303b73b2c2a494711dea137c3e48e9083b302a4770863300c6198c33f88211d960e7c2cb83ad0b3a05240ec831706a60c849b3821b1dfa155400582a10f2e152c03e8ef5061a11e20ecc14900c6198c05488211d96165c2ce818b03b2086c2aa82a10a963bd426f8dda83b302a41658ed502923b8431980630cc619fc0ca839f03220e9c2c783ad068e1e5c3af8ef9061a1f0c17281d9028e0134772852503b50766031832b0152163c2ce853908fa2d847748ef50a9613546d2418b82920622031c0a90c66062c0ec81891da23b340898ed900c6375477e865b064e15340ac883b082a2194a55821083b302a40c58ed11db218cc2cb83a7075a1674165877f1baa155c1a68efd0cb60c9c2a681d9094a550c77a83019bce1b046ed41d994b6297405486331baa3bf40cb800b004e0134772845703b219fc6f293f906024d74a89418b8152062c0bc877f0597012c03e41d98ee21e745bc8ef8831702a476c839f0b1e0eb42ce8ecd031606c43bf8ed503b20c4c77c853d0a520ba43e181db9b621f3c6d741d9815218cc6ea8efd0cb6165c2ce879d0d0a3d042a9845308fa3bd403385491dd251cc26a8e9111863a3c36188390e8208420d8c04f00f9062e0548ecd0c66163c2ce853b1dca149c22b818b03621dfc03e800b123a3b8476c8195074e0eb40c983451dfa05cc18f865b0a8a391a0d8c0a90c66165c2ce8dd50f3a3bf47a08ef50aa615243e48ea28317115c0548ecd0a4e00e476c81d70c663be43168831115a22cc48880b51baa3bf432d93f90de2240438787f705d21ed434485fb1da902d6054839f075a1dfc187826b2101015e01f80a9032a064c221805703ca18fc03e826b0096548c0058027009e080416c818b016a549c7768ecd1df2188c23794490a4e1e24459883326ee244446e89011da21bc477e833726fe05ca05ac0b5036205f47d441b1845605f47cc40b583623e0c83690430c5a02d20d8c22b08f63db47fe81b11fd1062e01f80570c7e09ac10082d90886548c03e804f009614fc013800b008e079405485970b3a0ccc4108b190aae0b2c0ec818b1eae3cdc7b18f4f08f606c60d8948883b33ea47d28f671f721b447da418b8316153483890531f26188c05ac0b503634d4446e418b831606440c9832f03b2076c505898f136a2b441e381b10f5a0952197c64d1f260cbc799464d80aa14fc0c987fb1f063e3c7be8f0308f619343be94890a4a2de404a88b718ea052c40247fb865e3c8c7978f1b0da311ec3be94890de22172197c05501fe02549869043209e11ec19793a901050b2e2cb859d0aae009ca938ecd1d8e3b447658efd11ba149c089809500ba15344178ab90fe9015e22180a90a8e015c76a8eed03aa02a416584db90423b2a165c0a906663b4416593390dbe3bd2165c05d00160a2c2318ec70c9e51340c18ecc80af110c054854706661fec26d8057001601c440382cb01fe0a2c79142cb888602a42a383330ff6136c02b846500e2201c7e9802d2946200c5914057888602a42a383330ff6136c7e9802d00ae2c6483882cb0da2203c23280828da34f5493d42cb888602a42a383330ff6136c0c882cb100e03fc0818f2320ae1ae613884bf019d0cce0ca85970b3a064c0398d5f0665136e11880a90a8e110c26d847b0d72002c02493391e162c8ca5682cb1e7d1ae602b82310152151c22184db0d723dac015841908f6077c0ca8197004a01c43278807241a230c40b808301fe0a2c78546b98c7a106423d81df032a065c026802500e6193c7cb854b241a22fc9bb86b9289e111425d848c8d73147c29b85730f123f7226dc2310a8e3f3426d81831ed5136e23d8231115622b49ea927b1fbe2c641b280710542201c0ad8b22888702a435c84db08861b4226dcee109b63bb235cc0a909ba079431f807d04d6012c023800b004e013c1009339297a1ae4a938ecb1d9a3bd477688ab08de4da445646b991d201544a78f2320863e0c23880ff0106205c45b8e3d0936)) (q (ReplayFast.packedGroup 6 0xe7c2c788210666198c9fd8ecb1dea137c67287c90f9e3bf467187970f85018e0318edd088600fc06b845302aa022ca0280b5098a0d920aac08d01af00fc2cb859d01ae022c071806b0aaa05548098f9d03a6152c5b341d3aa7a04bc23a900e82ab035c0458057007e0a2c1d3806d076201a415782cb1fc1035e221803f03a6156c22d843d00da01a403584612a7a197c33080d702a9118601f80b506c9116e01f855b08b61182207c631081d1186221803f016a54f41b2445b807e110ca0281970322032435786808887002c01e808a881f00ec20743659f86402c01d8460860b019c48542cba03601a47a3821f89be0a3464b40b7832a065c4e589cd004902d60c881970595022600d93f480c702d40318057007e087c1b2900f060a02dc22d901b08ce022c221808888cf00fc18280b7016a087c2ad900b08c3015c01f8191032e032c064849b049a09dc7e18631081d116e01f80b7060a0d9480780b5043e016c02b8191032e1954aa9865727c2113478881031176156c0648f4711a64e048058277296e3f0a221c6610032006c8078633073e165c1d3858f0d1a19f49d885f10f3617ac20b93b4816f00a405b8f10881f10ac9a393d08113408c04481031e8e01c40378fe111da3e72044d0230cb2016c04293e1101e135c9ea8f4700de0222182c365201e00fc05a821f00c601dc02b8487060a3c4432b828b20350c1601f80b506090d9601f80b5043e018c3198057065e402c0e9802f00b6038c04287f90e9a244c811432f88fa4f4a10fc45308b61184a1340b58016022c024900b08e2002c04580451ee2011c7e180492016009c01f806300ae016c10f9007016a0a2c7f0901b1406242c7a340b5963202d210fc21f286e216a10fc6312939018e10f847b043e018c01f84530ab611c4821421f843e404a182c4c52809087e031821f00160124022805720163dc41828f4700aa11ca182c19327fd0a1e379861a843f018c182832f007e06440cb80c9043e4d1c143432fa80a018a182c063016e00fa165c27701910a1e24d84bf098a403c235900a843f015c01f824d04ee23ac7e140b78322065c013802f005a402c7e184c504ee0342031c0570116038c029806300e201bc2329013016e3c347cc80290c9e103c04240b780c6087c045806f00ae54fc7ce40899f3a50f481140638116014c07180572026119c05b807300c600a4042880f27aa022c0398f9d0c9e4832031c64f08ce015c7808f09081e018c0448f16816f02dc10fc0291e2102de7a384670116014c0718057010a203c9ea83a707620abc01f815b20361a3405b87f92045020e311842a80c70214a12952c80af00fc02b80630596552c18281d9011601c431f800b0406093410f820505fe0bf402980e3073e163c7a98f47050e3dc4788809509be00ac80d80830d1a204440d87c328d602e2182d01304623f0a165c0a91db90a1e0318f532026016c118864f1f8611340ec88c301c63c4440b80290105087e8098233200d018e10f866126ca406c054806303b23b74143808b03b60c140388f4709be0b2a182c453240d0b2e32a80a900c6076476e8f110052022c02980e329490a1e10f86331ba9087e10f80a900c6076476e808b00e605f40ed421f80c6076404580a907620e9c0c9821f0cc6197caaa8074843f018c0ec808b001618cc102821f06fa19fa10fc63300c60764045800b040a006c0548edd03ba0ec41d383ad0b3a0d1c9fd81db00e2086c15a868d0c361c6c37f41db9fc2089c80341d9808e0a1a031c0a91dba02a40318fc3045a401c0ed80b507620e9c1b29353163102d62cb81db2036474c7ce81d50cc6077c31983ad0b3a408c05a86530f92157480f86ff0a9e1bc4317877303b1076e33181df1e82261469241d9922e2b4c344861a816b198c319830480c73f847e182231db9015e01f80a90b2e167402b806303b202d40ed821f0efe0b2c3ce8553065e088c0698fde865f4004069c5490f92034a165c06303b2087c2cb80b503b6167416586490aa60cbc1118fdf08ca15243e487791cba19e475c432f9ffa400437887750f9252d493d431389aa3a3a165c06303b2087c054877f016a18cc1cf81910b1e064c9f9867f0f860b2c325847d065e1dc4229818300b60c4c9c68fde8627088c7b68ffd1fd218bc58342cb8b2e163c2719562843f02d40ed86bf03b209ac03e800b07620e9c99b821e816b076431980a90cc2375433f877f0f2e01f402580b483b7076c145c68d0eed076e0ec80630c663fe443390890446089c03e826b036240dca3680270402412ca9182d908e24214a9286f10eea21720ecc28b0666076431986630cfe018c39d8dd50f2e076c03e826b00162a72145c1d9066602a4195828b0b4220842c785970b3a3d7c22980630596275418943338cc64ce4150801b00e634e410d431380aa3cac84480ff294251ca165c6330cc619fc1958453104216842cb858f0b3a01f4135804b0362002c100947126ce0dc47af90891f16412c81b80550a4e066a0ecc1d90c66198c33f87710656114c4108063059601f4135804b008e06c4005820126ce0dc454e87971a0e52b47a58f651e9e3cdc32985491c8d0b2e319832b1042018c1658dd508a602a4145831285970cac229882100c602a42cb859d05963cfc7ef80550aa60a2c785854909be03fc04a8e910d86) (q (ReplayFast.packedGroup 6 0x1c8c1ec8ded180e35f476a8d47015a11843e18697167236ba76cc69704b13b5660383bf0e4644e474083331056229c2038ed186ae33e22c0c4f30b013b3627d8e788b03242c06e8be8875b13ec2d683ac8647212c06d83230b0206e2763d48f06653b16a47890a90cf0efc74088671cbb51a41994e519a1e12946f14daf8b8a17046d74e478fde3afa722c0af261538f6279810a9bcf0e941404ddb8f5e3b026e7d54d1171373620384b5077e2ed26d7c3bf14020ccc2528d309b4b0efc1994d6799ee082c6bd4d5d98060ccc73f4d5187ca242a69cc8a51096242c74b4d278b1216642684d2583c624a266eccdd03a1341e2c3945899bb064c1fe8167068e1fe4648c7b304860eda646c3d503f61c9c1864323831e212c43b83230d05280e2ee8a0298eb351c4088c0682cb049498c415f82ca057a636c06901212ae643d8296818f031c55c4c5b9732036c5dc4c4183020c4261ac71b061d305e1ea83b7061607e49fe4be9a64e213a5f0c80b10e52f7e612881117312efe680881117712c6658c8d0e974f2e645b08bfc96f30fbc0dc4b718382314a5b3c0df1c2903c60ca82cf263503be07880ee828307e409d8310818705040614b65a33653c49444b63909a21b43fe8253058e07941854b6181b60fbc4764b39aa062c8e4388844963320445e34b11978e0ccc6ec4b0fa5761edc95f4af98e5e0c3a09bc13702820092546cc431bba176c6218a8d03712bc62798e88952708dc1db439d87560e741d88a9295df13cc08640ef81de0092574cd3501ba3092569c2d10dfd2b46186830f0096080a494c2cf004922f649488bc957749b41f794e886470a3c19181b2918f231c4134ab98b8e06b254ec3b7046e096251fc2b1147e0ad2549c82d28aa0eda547c3e501ba11e2546cddd01ba310a544c04728fd282e1f18a0a94b701c458c4a3f80e24d9a505c3e11aa9280e06d81b894032fe41998e7293ab35e406d8c80939b180c2ff876a936b326466f926d183126c61db882d0486186a4c2c9851ad20374616498f99aa0ccc5d4498581b6037c63647338e66337a4c0d311080d2546024844492531fa4494494f8df2186a494c7e106fa38b248bc06d2709242e06e85db03710bce17983b68287050c0d6477389d25302351c6a30ee524061218266917b22f46db48ed8bae06e245ec7e91b25225e121869490cf0f8c1f08d7d117237b23f2c7e51d7d21760239180905f054c2eb81b690431664264481b827e14fa408c5b52a1d201e218853e9007186c3fc821506891fee1d5828084fb09f4140823f05851fe63ac875d0c351dce05882588eab04e41eb81ac8ea7037c74b409f832e027a22ac3ef20f9025e22a80968aff17142bf42cb88b20b2a093c65d024d129e1e3951680b30164253447388de11ca3a6c46f28511b4622c91fe817b013405e42b780b60ada365c3d726010206114808083df00dc0f7468d80ca4c7a344c039289119f61e384da88c30f64230445b8796116a32dc06729b1195e23894888ca70f24a6b41d38c82074a326c3d329f5192e2e495068bf71204546457f8f5e12ec25893e72691155ea6f825289b716cca9044d38b6651a4a9044c187b204fc396830e896b0ef420344a58b5e543a199c5b3066511ee394853c88f306e47e7810c88eb123c2d6858488d71ca49e1446782ce0ff41a144618e461f0222fc3d525a20c3222dc5b50349110e27d810a887b16cc05783ad82162094413884b118e15fc0dc43658d621f12199c0af03490c6618c828e860312d426085a2859700bc311864f010e246c408880f11a64f5421685630611087e0168625123506ae02281ab2932522a0e9c04d272905563349366824f4834a2f949a81fb01b433494ca81af42848cf822b231902d68be918d04464282041c3f1052900ce05a8eed00ae035c324808300a6118c07e8127284223e447b80330daa4f54774844d0dc2135c77a8ecb0cce19940378ed91dfa50cc7684127816a3bb401f80d70c1217fc03186230c4a3b9476a826b024e1ada07ec0b51dda020c23180d700ae03f40198ee90dc23bd433284d281fb014c32488611176113422780fd1dea137c3628ecb041a01c476c4083816a3bb423180b51dda035c21e81550106018c0e9864900ae00cc43088bb11f21134227867701fa4cdc77a84df1d95055631186252a4d03f633386651db23bf43a1927c8067035c30485ff016a3bb401f88d32702055401986b681073ba405a8eed08be018c0e980d7087a03f404141d380ce018426d8ed881fb065c0c984d509ae3bd407e8eca8107009c06b86090bfe192405a8eed00ae00fc0c8844d1176234c9c080330d6e126c0418ee52a4e013421a843b0c4a07d47668bdf0256391207ec2a701f9035e06b81d31de9055625d815483a702d436f8eec82ab3b9424d84bf010600d47634033816a3bb40318057007e0934138826b1d8e3b5401988ea824f12ec3758ee8816b02d432f80d7a6ca00fa05acef5016a035c0aa81d30f36049c7708ed90b2e0e9c1d6859d1da20d0c2aa831d0a960c020e9c66127f600fa0aac0d71dea02d476c8597074e0eb42ce819703263bf40aa80f500de3b441a6855d064e153c3608de682ab02d40938efd1db2165c1d383ad0b3a3b441a6855d064e153c6ed40d79dea02d476c805707620e9c76582b9043d02d601f806300ae) (ReplayFast.packedGroup 6 0xd9474084fb0416036c56e8adb07d6072c6ec8c071d7e10f41ad86db253e10dc8c74f879e8e2b4a7b5c3d50e461184135830c9e8f0fac57780c7144e28a47a38dd987aa1c8c23086ad0d4e09ac18682d10f52186c33087a295a7031c1ea8ad3185a32143618dd927d2310a6eccc19185a0f5418b820b1ece4a241ad8c810e4644e420b8c670746376432580af17313d9e10d93bf122e198c87292bd04664b3a6ecc3d5251245041ad8c810e46118413b830c95a72b4c06383d503960d9420b83df07ea35546f68dd9178e036c50180af1d9713ec5f44ad3818e0f541f58ad319321ccc67c8a03109a213c415887b0d860a541b283850396263a569c31715a6082410d94f1122e198c7c34ad395a63d1c6be8ecb1d7d3d1e3ea83eb1af22bbe10588b895a7031c0e583eb07aa1c8c89c87c30f82105c2d2869707460c3c09281810f461cec56980d515de301c74084fb08792bbe1f585dd2ac221344278851105621ec49b87cb182e068c577838529c2359260bc6c317712bbe05781a095a7261479c41558ab201b40aa440b87960cca063c0c708160fdc9da4ab981ba3852299c3cb2631102e6ee840b1c621f3c55c440b818e102c29948e98f9e301a299c0c707ea23a4104853307f22ae47a5821b29e2245c33193b71eb6036c7b5492d8a321d5c38d8ad291d32ae406383f507f23d4c2998f4b11d24edc7ad820b01b64632474c0c707f203e22e1c17b0ab114ce20680c688cf05dc18740c7818e4ed21a0c0dd15dd0a1e2ce85970aa9031e1bc80c6842f0b341a140c7818e0aec7cb40c7842e031c55c82d91179085e1bc80c683f7082c8674169925a1ee2063c3411bba3e64063809f9aae29e453d83d519723d1c0b482cd08ce314c0e880db032204e43658c91061607ec04f8073042e0a1c1a3409f8a66198c7c7809f1ecd119e1668d570412119c03983471c2a38c439d83f10b85119e16685330cd2059c1a341699aae32e410d94f10cc62d9c7b340c79bba3e641a080c71b8a050e166834314f632e40bd8f4108ce07440b581610322305a063cddd1f32355c1a083d51972082c0b48c5303a2036c09c918d018e47740a1806f00d2062c90941439fc23f8c1ea93c9281a0edc13c814305ee3874a6292930a564a2a0b4cddd1f3232e46ab820b06824a241f481690e7623a20b4d295064238c4909874b02d238927ccc3411f2f0f5420b4f93a1424474082919c9ecf42847b3919a9f1f3b7c804823320293e2e3a192c09f0f26147b54f47922e01b41668f469efb4284848810121c13dae8508b651ecf08cc8cf4f63a19e463407f91409e833d04804409f813e03ca7a0cfe3044e3b7a79cd18d2142089c8cd4ecb84160d6c94448e99e8238c21a0d3cf15723d9c0ef8f7d059a3d2c9cf8341068e19a4299801b00e201b416683d511d23b2c33f81fb0c6a0c32765c8e9059a0f5476587971922015c7ad93b70f6e036c7b148e9859a0f544748c9127723b2e1668f3891d33d6c9db80db11d23b2a1a0cf7d15723d9c039834127423daa7c1c66900e214ca7becf6715723db610d94f70cc63dae3d393b89ecf3db47b58ab927720b341a28c8d06860f540bd8175061e0c2c3cb81dd09ba32447b34f7189061a127b6d39f15723dac7a98f5b04161f3c64280db0da603e474b86c5232d041e22d9309020d3d1639d87a282cb3d6c7a983e904161f3c7a28c071d6a321403b83cb16c22134415816503113d163e78eb5190a2d842eb80db109e11e443d86e3052d3d0e7a28f43076d3dae7a58ab888cf0b342334f678ff23d963e78adc9eb71f3c6be4f5785ea0eda7a9c7cf1bd92c1e3188b069e971f3c67c4f478a6619a40bd83469e83170c70a49358f9a38b22e1c6c90bb2170c49a87ca9e7332343fc4f3389e6385255ccddd1c5e0de46ee8e2f07aa3ccc6418ab9059a0fd420b82bb1af60fbc76085dd140622e43618851041224dc1a28f378e761f2a55ccf331906377471783d51bd60fac79b841707ee2ae279bcf33190637ac1f58ddd1c5e0aec55ccd7b1ace3b0445cc0db14061b0c55c884e818b22e4078819700c6038c0128697018a11b260bc3d5076e305c09d93fc9e6737740e28e2e9e5f01b49414f2780da4d9a78dc0dd1d293c4622986769bbb100c433410d821a37722e1c6c91e21050e2e1814289db53dc9c280730ab1043606f84ed02193c4606f82969da30b3464688b90f623b42786ca0319053bd60928ef49e1303742ed84789acf359c6f54f018d8653a259cc13907b22ce277ecd791406320277ccc25094a31da77ac0a7033d3bc6a478a029da30b3445c83fb0f66200a433c7dd10cd391e42588771406320c233820905221b2474a4ddb8e5204fc1884dcf894a3a9a66ec6650edd1fee1ea87fb06151f663ec8ebc90cf391c9d9872310ce192c66e4daf8d2e1f0266ec7231a8e301c05683d908c21f0c34b85a50b8a36bc740884511921dcc74b4867a7660f64723872306fa219c09c8b398b9254140d682770f8d219e7238b3927661fa46ed8c0710ce373c6f648678e4644e41ec87c30b1e3b444334b399c8e0df43f48b39059a3b0439183d909821b2c187830d024a077456e8c071afa3aa41df85af0346211443884610f861a5c31f85c51d0202bca818cdd1a8d2ce67238b3927663ba6391864a9dab21ac08586e929b52ce65058e472766)))) (q (q (ReplayFast.packedGroup 6 0x49b470a475583f60de49da42959fbe0a5464040e9864603a418544af8b921d52191c30b0c860c3a0fdc3230fca12bc191886703f6192c39183230faa38b23f2c8671c6112be25781c103f51b2e3f28e308bc71f4c49a44af813e0c8c0fd8abb1fbe2a4c2f184af10ce314a257c18f0472219c3658e2f1c620b1c3d583c9095e280a55dc3231b9d178e19187010bc52a4e68e8d450fa6351a2f1c1fb07ae027c43381391c5e355c68e8e310f560f2411c83f10bc638242e381c1035a314c053818f16c6280a481c23915750a5606d8ebf052a538c50148a38faa350a2c1c0db1e02280a257c851072d0eb64818d308647072c0fdca931e662a4c19181fb07b21f0c2e28bed013e2ed405887c10d2e239c5fc8bb9180e0fc41d693588263096409888730b06228c2574a939f722a4c19183d903f6239c3e087c30d2e17147f08f469f73373c549c09f1f720c8c1ec81fb11ce1f043e186970b8a3f846988d47015e027c4738d3b07e24d5c1d6c0db075924ae549892a9f73027c68080ad06460f640fd88e70f8235bc34b84a5108a21c412b81e5061a0e8c7dc4fe1878e02b411c8d691bbb2c8c12c49038ee634d2191c90306463cca481cddd120524ae1e3830d061e07940928fe1033d240e04f83231c5e355c4818d1c86473f940e2832283f707ec4958f3390ce2f52495c1fb12563ccc7a34d5d9aba3daa799c8671aae1cb470e85af16ce3ccc48c4f47813e219c68e4dcf90ce355a495c1fb27691a8e4088dce852b3afc1f886c30529194e3ea8e928bc70f24329892b0d4505c62f18171037d0c663d6831883f707140fd498587d20fc46f641fb930a07ea55dc6c515753a96435883f078e02b46b482591c8f1a5c3e249859c8e261439687231fbe3d1c7f680db04720f1c0568ea51d5216bc2528919107e211443b8871052a1b7412c4ea59406213441584a50faa3a927f6cc070faa300a6b4c3c7094a28024c2ce470e5a2ee46b780ad094a211441489851c7a35a276ac40d2291391e391809f1a861f546a34bdfa75a021a191c09f1fbe3fb41918bdf04723e941668ff1180a3b046418e471fba0f1c06d8ed49fe33fb44748903847202b4408884510e2240a191cfed1fbe2f7c1918c051d82320c7ee818d078e1b0c2ee80db02161ba419243239fda08e47ef83c9276e0c8c41f87cf18e93fb66a28fe98f9e351a18cc31914053f8659182528633213442787fd10f60c620fdc1c503f537a6117928e82d321240b441fb813e0afc1e6841707ea027c7f28fe11bd23e941e683a3061604fc0fd821b29ee182c2ff86631fa53f967ad8d7a9fc33f7c67b8c93175233e460c8ef19de220427efc3ef07e232127eecd45015a30127edcc07015a351a7ebd0d1217a08bc86b4fd38f4e1cba0fdc40d0302082c0fd9241045a4a227e6c18d108d3c36105918f045a45ea5efc82510962f7c7868ec097bf209c415882510962f7c5018c749bd3027c3218203001a002c02080471bd20f347dc4fbd8b0e14ea7dcc2bf082d3ed62cd858d0a753ec66bd8bb91a022efc7d6c0ad1f53211443882569f4b37ac58c8ded188620fc7d0c3f11f3b212c5014f99908a02b411c887104a537a61fa83f9270a03cc2068f631bd232645dc8d01015a452411390909bd33d8c6f4820b19262ea43998f39815a44726f4ccaf1886036c79c4dd99052043a6aec7ef0fba3afa59cc82916ce042a0d9d309021d027e0d98867013d09de13b92552666438a13bcd5d045608c4920409f8366027c0a1c37d1ed5031e1f58478813f027c0d988671ed606cc4338a7914f6376406340c580d201b4157409f8286027c0d980c70f5e219c53d8a7904ee0b34062843d82d6200213bc1b310ce031c04f814304ee38b40d98de884ef371453c8a7b0f5e03c411f872322722ce40a08e0903a203bc27d8193056a0abc93a931b0cce389416885091c621dbc3a592cc8287027c0d980c707aa0e8c1ff8276813f10f40d980c710ce32e46ab809f02863714105928906b638b439191391c1213ec284928c887b0e8c0d980c707aa10f41fe827783a2172409c81ad061609dca6a4f9781fe43727c3c0db16c910f61d283d5018e10f41b288e719aa0e8c0d988671972355c6e2820b1f0e3e5c3918e2d0ce60d6c95c947725113e5e1ea83651c12239c70e864b061a2f5413b80af22a614948a54f8788c23dae7168de98faa38c26aed0bf044a433a0d9c3790365335622294c5009209e20d9c3d5036632461fb82bb082d2b4e30686130d9929863ea8cf49453199c36749bb99aa37b20d9c1c5036526d642589b4887b0f5439586ad0f8106ce56989bb018e29847a380c707aa0d944dd8ad3081a072c51483ef01b629846ae8adb1bda2b747408c07059a13ec057843d02161a5c41287c129e6212c2c781b316c232440a48eb52a2a1d8c1a34d5d81b60fbc06383d506ca280c426884f105621ec3ea8d5d0d860e140414cd58faa37a2530cf6b03c60b345308dd89453031c5138a291afa37643ea8d78937733544dd89b915a6031c6ec8f47990a1f546404cd587d6031c1ea83651e8e32643998cf919aa280c3ea84fb109e33d441487230216192c0578ba89e8f0c5c5698f8703be086ca7893850c1a198c00a800b018e0f541b281cb1e8e376460380cb1afa3a0475f80af01b619cc8914f8795a63e1c6be80c707aa) (q (ReplayFast.packedGroup 6 0xa3c6c3835d1b890a3e1a983571b25027e64881c5013d041e99e82ee813f027c2fa823700aa1c543d58f531eb63f7c10580f7186e2e6464283c5031a1b0c44c40f78f56063c06d88bd051e0f1416480f6813f027c38080550e3a041c140869708b6329467b8ba9078a16d43dc89b51249116e34b805700aa1c547a9845b270a3d6c10593b701b622f41a98fe7231e0edc079801d299922f602a88a38f9e36e222dc71500aa005ca6683b70b3616547ad845b00de15540b241078e3a041a433c6e902151cae392861a820f029c02a85f50e2a041ca78940d00de01a400b877f299a0edc0b2859b0b2a1552083c0551ea63d6c105845b270a4edc06d8f0d231e041c1a98bc288b73d4c02a8017299a3db422d471d80aa5254006800f001603cca6693850bea1c7438acd7b1d820fc438a471d9ea63d6c22dc20b1e86036c9db409f8e0201541d283df07f210342fa87110d2e1c547a9809f04f2029c47481698b6a0f2c0b4845a813f0764a4a8041001a002c9c280f31ec6027c10583531a991c566bd8d671d8222e4641471184fe09ec02394948beb3d2c67b44c18bba06da257c01f0022032a1b6c41d083214e210bc2171d7e1d0c75a42178e821d2c75841fb9a3a02b45ea41438e2a17d438840e9a2ae43b407f91a6813f45247cb919a80ab0154433809f06da0f640a181c1095e03a46e280a715ba314a074c2cd06de03a20a1c05510ce050c04f805510ce34745ea80ad14f607ec0e883ff06da0f643d78193105a0b1410b8055013e219c0fd836d058a34745ea80ad03a23dac1ff83d90e461f0c55d85c50351085e16682171efa5454495405586f2015210bc2cd042a085c1a281bb0cca0aca0d4c5091cda4532074c1a901d1033600a800b01990a6e0108013019101560e581fb07ee0db41ec87af013e22f416684c1053601546a38cf9180e3f6c75483c7094a2114438871d0d2e015c54e471d813e33e41b683d90f8a301c6a38ea9094a21144388fdb1c5a3a04350915b045a095a02ac09f039622f456880551d4e027c0fd836d07b20fdc16687af082e1a5c0e28a6100ae4dec10b814902ea0c2c0f288a304ae21ac42587d5190211ce2ee83f3036d015604f836d07b2072c02a87c50ea901561b683d90f8a015214dc2cd01d204ec0ba80c9282e0d1c0cb8245294d015604f836d07b222f41668e9315a2072c0fd83f70f5e033c02a91491e2e424c9bd87c1042e0d148a18a6102de08ac41b915880ab027c1b688bd15a207ec0e580cf07b20b3474984c107ee1ebc20b87c129e61c74395858f0f224dec14d8217068a05d40b7830b106e0cc424585091c92448484a912b22c2459402a823308e522f604f81cb038a22f4642901b1bd922f60e58ad1013e3a9c56881c513761f5445e8c809d4f1f543f24e9383023a4a6b4c03d18b934d61f9956095a3027c0e581c506da0f643918ad1059a35a404f81cb06da0f6439187c30b8a1d540678ad1059a1694230869711ce1dc40e287b505b234d4753915d1fca0794016862f062204ec923915508e220c429288b312221c527f2c09f226e095c19882f510e64554894930f0a56543c5fc4ea7838a0db404f83d90e462b4416681cb0f8617143aa8d350b4a118434b8ea7108a21c412b822d195e30647528cde9d4f543c7534d35813e30946878ea51a6938b66a38ea91d02301c2529309204d35a604f836d07b21c8c3e185c50eaa239c7168d691d4f2f1c5cc8ea517e535a66b48845105239b40874e2d813e38b2724c4f309fe3922749cfe500820c2a56ecea51c2922f67528e9286db2b747fa81c515ba3fd456e8c8315ba22f41b683cd013e351416681cb1fba30141e38e9501ba13cc48c810b0b5e20944138ea7109621b409f890b06160e24a7c4add95ba4ed2815cefb0f6e3bca56ed3b9117a0db41e682cd013e2b440fd83fb059a027c7f48add1efa1a7c3e7805719f12b761fd87cf15b62b7438d4ad195a20c3431c87a8a04f13ec058810ea01f0f8420348bda01e027c16288bca01f072c0e2900ea04718e431a8310a01f027c807809f276e3d4c80fc7cf20373f6c7528e96a02f4ee475e87d51d81403e6f58fdd1e033c046414e2d984a343c9b8900f1a6922f680b8e2d05b2219c45e8e2ea02f0de471650138bb6403e06e84f3018d402e06e8e96a00f1844304876aa003144c7fec43126b53fe631d86b49feb219c7174ff1a576493c12891489fdb03d4a8e4fe586160c8c1014fe180d24ffa7dcc5dd08f13e4e31f86b49c5b38b49da47278e961f2a38dc2cd0e4e1c6c4014f7d8f6652327a3c5131e6716fc21885389e033a54752c0dd09e62fa45b34b6396ce2fca55dcb63157501ce5498073055d38b60fd8dcf879a4db25b3c3eb12152d8e022804706212a4e54982b4957750640648015048a546c549c2af126b199c9b347e59a8602b460147d987b252ba3e9c5bf271d131e3e184c7019d1d562e38bb5015e34c2365c7d317a9178e2f186ca8e073df47c980ff020645320fdc755013e1c0c0fd886703820dbc3f247558eaa1c0c0fd88671aae0dbc6e28cb904160fa404f8d1d04722f541ec88e71d4a21dc5b3828e8e070de40fd45c7815a50421ebc7030fed030e2e383d701851b2e76087d91c5d178e2f186ca90fb351c3e98d1c8fcb355c68e8c531b8a32e411c80db07de082c147887d10a2) (ReplayFast.packedGroup 6 0x160466f48858b661dca43ec69729e5219e2e087c2905f0f4c3e144d98d561c7c3df42dd8b8a1f143e186a50d5639aa16dc2db05b90b7e06d80ad04720b7c41384d90dc6042a2c1c3ef0b0515f639087be89b308e42be84d8900f1a5c3df457d815a20ac16f857d2a1d0b7605683c7031a543c0cf857d05b91ee66c987dd1b7104363dc810d180d1ee63dc8d570fba35f23dcc0ad031a0b0411c83e3105e171440387b910ce3c4c16d91488f730f8c11c80ad031a0f04252950f033e15e42be82df1266229c3dc887d05bb0b8c16e91db04a521f61f184b51c62357436187cb0e423d12433c0ad031a0f0402a8845105621c4453825904a61a5c3df8d5d0e42219c43e812b05c612d470e487da3c63dcc16d4867808a243ca45482f87c608e4056818d0782033c789914905b60ccc70487dd1d010b6e1e082da87c70f8c1f88e30900f08e405683c10b8a1f143e1869704b221cc98784a50f721c846ae47b99d521f7470e44dba9b62c8c26d47a18592211c26d471d8b821cd238ac6970d421f145f645f5930a35541f68d7c864b08e405683c7031a096419288730af24c3ca87445b8d2e1a843e28d9e85bf0f1c0c6882b10da1ff40cf82df04a50fa645284b485b720fc422868310e20e3c16d825285df01545d48cf7192632942da83c32a1e20ac45382ef069e0a2460c83e919720f9420343e999260a2460c82ef19ee2ea42da950f107e212c1b983e9195d0bbe14482ef03a10a2667b81c505110bbe2fa8083838a020a04fc6390409020e041805505de36dc6028c830786027c15d8d451fba079c74a80dd09e6042c4128827109621b4485838904a50be614c82f8813f027c1fa8417079e3f7476080551b6e35140f38f1b1a6a2134427886d1052219c12b42ef8106116c15d82ee88b7027c1fa8417079e0bbe47480551fd2228c0f381198d3e046214bcdb906c23afa041c1c5052e35ec6028c831d820fbc06d80551b6e0f0c36185dd14061f5445c884d109e214475e8881105221ec49b80830f960e3c39d87a30e02116c11382ee88b70d0474a429788b623a2149c29707120a4a22dc45b1eb61f3c9db80db01f21b4c74b86c52355116e04f88bd1eb64ee415e8fdf0b6a0f143e793b71d6a036c5b085d7109a213c415892710f64c6417387b90db61ba414b822708f10af63af816f0ab1027e22d955908b62ea467b809f079e324c408883f109632bc1f482bc8d97142c001445b88b64ed2351c88105d9116e04f8055079e104c22d809f08260f3c02a86a317862f1c5da835303ce493c24e94e5161d1a8e04f83cf07721a8c3658d0f1632079c056883f108a212c43882530712071454646cb838a027c1e786ca8d4701546858811107e212c02a8d87038a30dc5b38da688b736dc6f58353072d0fa65b38cde87930f0c2d7812b03450e5e6db8d451fba079c194d1490e72493a18cc3eb105d0af60e28c1885131fa465c409f8bea027c9da410d8fba2f5204fc09f07ee105c15d810d1fba07147808dea843719843b7410d813e0fdc20b82bb038a04320b4c4f31b4d0436365810c823302b47d48810821b01546c38bc71a1e2c6434f81e71f5903de7528da6813f027c02a80f7051e04346db8d7b180a37ac71782c907d20efc20388a511120ca439d8ec10e821e8c75e410d80aa03dc147809f0232361c6aa8bc71b8a0f145058407114e22a4415882916224c64092812b1bc6201c6e8807f0219046602a80f7013e0b0c08c40eb809e03aa08cc28f0232082c94494f70436198c3d085e282331fa46ab40f781ee071438a40f780aa03dc08c8d871a1e355458c8bc7078a223208cc0f7013e0afc08c41659086220c1754119882e0f7c1fc83190e3a4afc80287b70232082c1cb8b6525120a247b341199a02079c7d840f79ea6027c15e81c502d222f41e4840d1eb6082c1f493b9276e03dc11b811929ee086c33187a082331edc02b93b900aa3f9c94e83b704d6490c17491df02ea04640b287a30eae0b5a1e4c41707f23d6c9db820b1f0d0af604f8169057a3d6a177c22305d90af610592a129ee086c33187a1277105a61a988bc813f1c0404f82bd192633dc0b48ba8857b027c38082bd1a1e37ac0b48bc6857b015404f849d057a1c04351828f05de36dc6a28e2f0592079c1e083e1080e4c9417642ef80aa0a3c38083c905de0f14164845b10f91a8e380805507ee0f241648353113635147ee8c0503ce0f0417691371f923f2c4428887019e21c4987825704a61a8c0cf86e90dca08dc092800324c60edca3394cd02424d6a44dc70107920f141a982c911d2116c7f446cba03e4eda22dc1e7124a20421e4c0551b6e2f0c6858169815a1a7c0b442bd813e1c0402a83c90d960af4147845b2512359c44d8b191b8a20ac50588a71b99226e02a820b1a9a0b2449543c980aa32946498c9919ee32bc5d482c904720f2440883e90f563f32365c09f057e1b2a446c1e71f310e5e1e287ab0592226c1cb8899111a4c3c19487c918e924ae1e28d01177e079c492d4ef10851c7602a8db71786353461b8d0b1b723f7c77846cb813e015420b83df07f2116c36583192512082c6a68d011772079c056924f0e723b52365cfa51aa90c6602a83531786353461b8d0b1b7206341e380db04720c6222dd4f70436198c30585ff0f4e1cc2177c6cb180d027e04f93b4851f))) (q (ReplayFast.packedGroup 6 0x50140d441fb857a015410081fb05f20a3e495812b051d0be65f68bb91732316c27d83f11f710a564958107051f20fc6b78fa118ed09561f88a0283f742c40bd91c304aa07ec894425584e200f423b91eb002a1ba4372809123ce120c8f44201857a1ebc0c081751dc242e40d4909303f7152c54641a9a8c6011416981468107020c1444169a6d61382041c083202d03de3ee80f6825b1274a7287c081ef03dc09681cb1ab904b607b8055025a072c3dc412d81ee1eb402a81cb14ee32e41628d1d276a079c1e083dd0c9653540a7849d0d2e38747e081c118a60fcc0b4828f1b8a493c164817d03061e743cc82552402473492a925d047608f40a58151025a19bc33887450bf905a60e08c5307ba172468e8a7914f605a41bb81a9014e02c40d68e0902ea2fca0d4c3f302e3160470a41699a3a355c11c858316e103de07b8d5d0faa1f943ea81c519020fcc2c08652821b1c046d740f7821a01540b887b902d201546c38bc31a1602b40e280f682d301543e78db707a60a24685845b178602b40a78dab094a21144388257105206a41168169021d06a61ba80550f9e36dc68583d308b62f0c1e380ad029e36ac252884510e209641c4823704ae2424414883f10960a2402b87af148a291c0d48149180a033c6cf902709f608c411186ed22861f24a53915e835301540e284c1186d05c63e7828900aa05c40d4820117aa0a3c1628d1d03f637140f382c9052a387439085c10f7e1a5ca7294c7226a049406784c50a7d0a561e1812b02ca1292100c28907a6053c1008bb51a1e34ec16483530b5e0f2408388450e0223243e087c30d2e17143aa83ac84030f4c144805503ce0f041008bc705920d4c14a85c70b8a1f0c38082ed10fe212c0e28b6317310a561a982c907a61c541e081e70e66095ca72886f11060bb41bf8701098e44da100c3c10512079c1e9814f00aa02b4399869704ae21bc4398883261e069472885a505920d4c3e1870105d906a61448e2f01070dfc0414171821a0a2402a83fb052a0be41628d1d03f606a40f384d90b8a0ddc100913503a2059c70a920109e622f40018171097e38943df925722361b9441b925485f30f4c0a781c505f22ed469d8c25079220fc4258ae91a690be61e981c5124e0dd41fd828903ce0c94578899313222e641f985dd1016171c44482dd05f208543d3865f0cf20ae45f280d500fe13fc23c480b8bba0fcc14483d30e2a015c4c88993124e1ebc02a873304ae5394435887310da212c4058907036e052460280cf17da409c27d822704661bb489987c90532529c89f4c0587a60dd45f9c88905ba08541a44af18512079c0e283d3029e015405687330d2e095c439930f094a3be41f985811d111cce1e987c50f82033c24e913b0dd20ff62848002864b0f4c493837500aa0b6c4c9899117320c942e387c511120b74a72926b0f92499c32f87a6864b0fcc39942db829e015405682db0d2e539412b913710e61ae49878003094a2bc216dc7c50f82033c24e9136852b1f3c1448e2f06ea020a086c10d1aba1f546bc8d430472071414a410d857e01543e7810d0f7235346858bc31b6e0f4c49386c307e2116c1928d86821b1f3c15f82890f5a0b6c08681d107a6249c0a785f506fe0ff41a98d0f178e355416f8c4287fb0f4c20b828900aa2fcc3e285c529ca1f0c927870103ce0ff25f9c755019e3b52493c3d311330fd4493410d857e1f3c16d82890f5a04342fa81c517aa34746ab8dc5031a0f0c361823911310ff65da8d0f1a760e5e1648106821b0ff41cb8d1d06ee04321cbc3d3124d0b6e14487ad00aa30146a28e2f1af606341e182390d860fc416d8899072e0dd46f54be187a6053a5dfc54d036d2ea63ab85190aa52d9611c83c10ff92ce636484e096332f8412c4b11871e0b2462185831aa92c3e763890a95bb0f6c6844ad186a2260255dc01f00323fb254ec3db076d298631f86b2820f0f0c08347918c821e42083c10707911cce2c08bf285df35941f78c66851333e43998289153a0bbc1ed82bb07ee298455cc37f082d2a763ee8cb885131ccc1778cf70512074415d83f7079e1f3420b837f19e92a3673c80af17f928065e180af1b3d263e00e800f01951d4e28a853c8e3b1bdc38e473385de01543a98ba9194a1ccc67c8c19078634d4426882b131e2804505955894032ea402a8ca5078630643998d35109a20ac4c782ef079e0d943e78cf6936b1c04178492b87860f2450047278baa1c9a3a9c1c505de24ac4da8c071afa282c3a98e8094170f6c1b2484190820f223a9ce31077e02bc19984fb108a20a43a9810a936b07144da87dd1aad26d6177892b07b60d940e287dd130b01545ea8d931c120f0c057833309f62ce4422492b838a4ed2493c375082d053e2e0814e89c3123c27484e0820f04ac08342ef85de324a492c3e107ce37b21f4c84b07d10bbe1778cb90fba33e2487c4650cba247a07bc05501ee30da474c01f0022032226cc5c509b122f6a0c81bb008a00f40c442db815a063416d488d911a1f2a0d4c0cf035115ee2c0891902160e242bd8825104e233c43684e10db60962454cab918a5226e39087a2911b1afc15c48078e02201a444c75d05b90bbe1778ba8910f1bcc3b342ef838a0bbc60c80ad078e221c1c48cdf01ba13cc48c810b0b4a209ca79886d1db1221e0e28c19015a) (q (ReplayFast.packedGroup 6 0x1bee667856919d91bb670085691c4519c60ee86708d7f09dc17990151dbe08ac7f146a38b562462339c46904d21332024c049282919c60f0827a8cdf1a5c03142cf8a360b3a329d0e1044e4a322fac6372829171e5ed8e0f015e2d7a2c1c78b123515f630386150d7515e631f8878859f0b3ca42455786220c3c1ea820287e30f544d843e38c7a25421acc3e307e2306c1ac8c1089a7010404842fb808231b2179c2fb05e5131e26384db09a608941188fd689b7131c11982291fad134e860822b2485131e26384d3044208b47eb44d3a536088c87744c7a4c6492411390c6837706ec0c444c189824a249478233219d130626090e304524372260c22b044e4ae224fc0af175d116e4168929076d110e037806903110fc61b1835718890f8e6098c5506b630f21d6c32315f10e1e1e48385a91e0c621bac7190e550d962e0857c867b02cc3508fa90cf90ce605986a109b50cb62c7887d00ad0ca6095816507910be61648b6485e3079c6c942ef876e0cb415742a98552529a176c7930f0a46b2175d1b50dca46da08ec33d02390b7ea4a82050c7e1f0216dc18704ed0a5e006800b01e90a56991894f0b450a468ef91e9044a473a147d18f22fe08948d442898d5a1c7c3e04235893a53943df42178f1e49520d9c373082d047608e81a98df60b5a0b3c5d901be2ce208cc3c30b5e47f2086c18d031e2e6207bc72904e5020e02a80f71b7233e408c8c85010638c41dd83e506ba34e42034083839603dc08c8c8500aa36e460383c3010604345058e8109f60ccc05788451052402c085410d81ee046402a8cf901060f4c0968c07190a059c0d48297021906a607b8c0700aa020c1e98db919f2351c0f38fdb029e1ccc75486971f521292086c0551b7233e46a381e707a604b47ed8c07021a3afc33981a9019e50fc89a41a983ce0f4c1e185c50f8a1f0c34b870104ae21ac4378873109621a4441930f046a0bb40d28209058e0e1c16485791bda06dc1b98149282d043602a8db919f2351c0f383d3180e0dfc16d810c82cf01546dc8cf91a8e079c6428d7d057e3f7c7e282de8233070402a80f71b7233e40e28e3106ba0eec08c8193180e4ed43d78a0b07b63a0427d8333015e21144158829114e043c20380771aba0f7c492814f02ce0ddc2848189256e06a48ab41198382015407b8db919f2351c0f38fdb180e046476081c51c620b141ae8d5d036624941bb83288367301c7ed80551b72351c1e08dcd09a6229c740886d1102171412b88070aad04366dc8cf91a8e079c096814f249e3aa40c1812b239903de02a810d01ee1ee445187d51b6e36d450581c50396015461b8d9f079e28040d98d4d03f70fdc15d8ab883670fcc50180db1d9505c605781b3066504363ee80f7021a32e46ae93b514160f6c70484fb03f617243258217047e070462983f30bba0a3c14480a702e10a3e6298a7914f6192c38f94d50d4e172456e861b07b6282c13881ad03a60604454847900fe37ec33c848a851306b4a648278842f1c0470484fb1972355c1f181c118a617742c18a0301b622e41c2838f109a11e411182270d4507ee07b8a0b1c1213ec1ed814f1c3a2f540c683c3066602bc42288491052042c06a81fb03a21eb41ff92751c4a175428884751c2908061f6872683f726146ab410d839604320c5c0db08f1043607b83cf0faa020c1b2818b021a300c73f83c3066613ec057883f108a212c4978829021603540e28c8113aa0fcc2ee81b707ee4ef40a484170d7e0dcc3e589bb0e76156410b410d879e0d941448055029e249c1bf81c5082e0f7c1fb820105220f0c4958443051e20fc422884310ee2424441810d23c63b5402288ff0c4d062e07b83cf01060d943ea82bb0316300c73f8d7907860ccc1f8883f1096071477e418b81ee0aec1e7808306ca0a240a7837f038a0a440c585f5162208041e1892b051e20fc422884310ee242444181fb021b0d4c1168227046604346aa41fb86ca053c147844303f508061448bb9178e2bbc5cc41fb85120f0c495829510861c0444187c105d609c411187a922d2450a0c5c3cf06ca0aec0a781c505220dfc14483f503f60804116822704660bc40a7829100ee0f0c495828f107e2114421884b10ee2424441810d185a0fcc2ee818b036d0a4617c892b088620fc422884b1052043c27d82ef1aca280c6334201857a053c1b287af05120154092818102ea080419c82270522110c178cbb917320fc445c42918512053c19c8233044e08b422d83c3125620fc4228843109621dc4848883021a30b46ba83f30bba152c0db410d8d860fc41488293071e040c178810d0dd90ce617c892b088620fc422908f10520dd408784fb1ac907ee1bf82bb057a0f3c1fa81c5029e0d943d782890f5a07ec1d68339051e2fb460b8bb917f22e645fe8ba708b613ec2d683f10a22063c2ee88b9109e214c2c2822b1212127c376445b97da2ee462d8ecb174d0ce60a7836505120ce489480ff088645bc60b843723d90ce67bb80770f5e09a4a3191cf0446477c19c8188875b0a241fa837f05760154092817504020eb42218bb917322e9c1f888b90b0621341118385071e22041754443925602bc41f82ef1aca3e7463343ada25e0eb4412883f12562fb462d8442875b0dd42a58d7486eb24bc42586c307e2280c63d85d5064b15343e54201808a) (ReplayFast.packedGroup 6 0x50e45a81f3028600ec0f481ab10de18dc31c87970db6115c0f7842f058a0dac173818123a110be3cb86390c6e21bc0f4803b028607cc0d586db08ae07bc17282c506d707cc3cb86390c6e21bc0d581e90076050c36d845703de1edc38c41efa4e64bdc18d82c3058a4aa4142824d0cb621849c081ef030247d20f9c143007607a40d5886f0c6e18cc31c861d0f361e5c33087710baa4b6493892f305ca0b0c1628285049a07c442a88590daa224c32d8367124a0c5c793414380761e5c3cd861d0cf618e43198637035607a40f98891270210bc4c28457258e49443db82e5028507ce0d586370c6610bc0f481ab0c6e18cc31c879b0f2e1dc44c2845724a24b1c3db82e506d5050e92881f303e2452c12681428e3305144dd8ca683eb0a1432d41438dde5354a828ca6807707a40d5886f0c6e18cc31c86010c3a1e6c3cb86610ee21c640a1846503ea21a4439803b0d9a2422439c6db0d9a432a434c6db0d9a445a01dc03b0a4a0b94434939283eb1e5c3cd861d0c7218dc43781ab03d218cc38c877108ca43ac86190ff05ca437c0fa885911260dae1b587dd1952118467f41f592a207c20a1c46521e2444c86490fb0a4a0b9401d814327de07d238cc7cf05e31fa465f41e9835618dc31986390f361e5c0f482f10e32241c23888ff10e51c6617881e910de18dc31986390f361e5c33087cf0fd2175438c927110fa357c0369367245e1d7c2a58e2a8e331edc36d9273258e4bdc110831b2551175622b81aa85e31e5c3cd86330c6e07a40d58457125107a617881ab10de18cc3cd81e90e3217544c9807f16b917560f482f1035621bc31c89d509c62d7403f89b11c5e071c62b8a010ebe38a471b85d507e611e406e8e189403071c62b8b5d00fe371c8098e1893ab1c640f482f1035621bc31b8b5d00fe13fc22b90f68e330bc40f488b5035621bc31b87970e3226ec7108d970ac20d4c714875f1b8d26c62b485651c4238a43dc875f1b2e0d4c6e348b5835618dc31986010f36198422b92d90db61b3496d484185ca439a0f4c2f103d221043ee8d4a908321040d586370f3622d44c2c457256924ae95d86e9256d22d6178879b0fba24aa420c79b0c6621bc0d582f1058a26144d882f10f361f743f988b5125626ec6df81c710820f9464549bb8c721e6c3cb8c4090830eec0e68407108230324d8c7dd137624ae1ae83571b7e24ac6f849858f3618e431981ab05e226143ee8eaf136226ee5c8807f132526c61ae87b91b7d264e9988908930b1e5c31b82f10e321f7475748b581062e2a282c03b03ed07a60d5886f0c6e18e41268505130a0b140d586370c6619ec30e879b0f2e1dc40f4842f88ae4b120f4c1e903ce1a8412889932a1a08b486f90e7085e22d40a1499388ae4ad48a58221007a31749454985858a115c9284505849a21bc31b86390f2e14144c282c524a12616292895124b514163cb879b0c6e21bc4c2822d0c72141418889510302437c29290e6930b253c4a8c24d0589253e95f8525256914163cb879b0c7218dc4a882f108431f746df42f1835621bc31b86330c7219ec3cd879729aa11841b2814509b21efc2dd82f10a0a253c3f9842112a30d744c244219b3e108435082c52589253e4a787f31b55253e1ae81e724ca1a843f98e728a0b14143f98d3a8a0b14143f98d308a0b14141ae87f31a15141621084f50a0a4b52178c2f11a3215a468e42f185e2363c7028bd109fb079c19e42f185e21a846c58e0903ce13f4282800285e30bc421085691c110bc6938856905e106ae43786330c7219ec3cb894f12a237fc65894d508c20d940a287c109b22f2c6c48df71a2637cc09581e701661a848eb81ab227525464a786330cf61e5c4a88ccd0f7e16ec3f98cc892a31e5c3cd867b0c7218cc31b894f12a21fcc1ae899306ca05143df85bb1ca634a44c2c1e71309264e3ee8e6892a31f744a84985a4d2149492f49519cd211846ce494f90de19ec3f487cf1c0124ae1668c8c920f241c938822d21f524a696e87b725b1249e875852521e921e6420840690df21bc3cb863310f2202c5c881cf0fb62e2a437c1cf10dd249622b92a6921343c436d90f29153088486a486f924a020c3cb879b0cf618e4319886f10f2242427f807f124e22a428590ec915319ec31988790f2e24240418925101615a44548eae924f202c2b485651d5e3aec3dc875f1b7e0d4c6f849258fb6020a484c80b039e39843ed8e68920f1edc87f9273045a4b7247fc7b708ae43fa45ec3ef01b6174423c48b98bbe4bfa454c6370f2e1c660c0853e8ddf1c6437748a391464324878822121b1228e451822d044e492a451d26504464a72444c7e70f9e2e32440c7e7010521fe2df853890fb4b6411092a690f3073c3f387cf10ef020c5c648738ee2444c87d90c90fce00ec22b8525155921be0e7886f0fce020c58a486f8f2e18cc0e7880b19ee21ae3ed8cfe90d34fbc0a148538b7251742f8480b87a61f02299c533291e06da403c2cd06de09ca1b6c67909090b2e1e181a28513016c165421f8462087a0a2c3db0511046e394836d028a431408d853e8fcb0f1c0d247b986fa376a167c133059d012631b80488eab437c9458227256917362e785d10b9a31fa399c64108891cae2e785d116051c9e06d8b788e33005400580c887c713141f147159abe154a124c2490d29)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e24327858d0a7200bc0ce854b241a22fc47285f90a4a1b1a2fcd0551fd61bc41938750843b1e24327859b0b1a14e4017819d043a17e490688bf11ca1c3c292852920aa3dfc3788751062e0c8479390290bfe06aa387c54b0b2a166c2a986c78f3e3a7a2fcc5950b36163429c821d0aa61e2401785f902fe3eec2a4879f0f5e3adc74f870d0a4a14a46d982fd1efd17e62cd858d0a72087401787a50d8e17e208dc5950b36154c81f811b205117e62fc90248d8f00bc3d285950b36154c3c4858d0a72241c18d870f0db2422c826811b8a92046a10ec64f033a19a46af86c7241a3e7c18d821d1f66056c79d46c78b3616546af85550f12067445f93770d9224444eb85250d8d275e500904892231e2432786d928ca1494826831b20191b266af865b1f3e1b6418d8fb28d8f152c75187db0ad9196e7cf89071f5d0f5e67e87cf19f50cd6607891084234f5436a87b30f62275c667861b0cd219947f5904d24f21b2432d41d7a08a18b419a8ff300ce19740eb858d0f5e166c092852b1b96150445686d527aa291c0f492790cca15148358769062e084436486c71d5a0f5c75743358f6219a419a8766948f1ec43b287670a8a0cd40f48ff294531b947fb49f3999a33143868c9e922332fc65c87d11979218e7f5902906d3019c1b448318f661b3e1508a28869b291c77941ab8096502a044d03504663bca017c1ab0c7200bc1a680890a1a17e2315c663068917e62cd858d0a72165439d8553201a218c810411b8a4a3a7a044c5950b361cec2a986390f661ec42c681dd0cf2186c04480210026027c08d900d0a922af429385251eea5324810434d805e06ac3678639033a1ecc3d8858d03ba0d3433c861b01120084009809f0236403416c877100ee40943cb879b0bf2357c8108f410c5517e68108f9f0c5a14942fc434d8c7200bc4899024805f18e4483834d0cfe1984286802f0e1f166c2c685390b2a154c83d904910c6017a017c6390d9e241c9eb867f0cc21b6c017450d8f621ebca648fb50e5d00be0ce904d20ee422c017862924f622ec46988310d12421ca648f8c869b0d3448381ab0d9e18e40ce87b30f6216343d781dd0cf2186c04480210026080c04f826902361c3c2868911137627cc3e78aa293e700843d7869d13e60df453b8f2d1e324ce41138f0e94ef12a407f904d230e3d424ddc9690d3a2552488c7b313751c3e3d78aa715ce2b2c34e90490a4e14947c494c920f5143632a805b0d82113445d88d30a1a1e5c36d9049291241ea286c77100b61ebc2848a971566179434e938d00bd06ae36781ab0a1a0d34283450d8c723f440ce83b307521ebc34292070562143448880770d863d047f183772a91143666786c3192906ae31c8fd1203a18e47e886cf00b606741a68685035614343b8908b0bca4e32367c70f0d9e291e4838ede9223358c3e78d608d9f1c3c3678ef28e1f0104241809100a6067434281ab0ee2141c285834d0bca4e3481246cf8c7216542c6859b1dce18a43678efb0e1e19fc33085390aa63bfc431c5250eea152474f470f9df63b9c31c87b30f6216343d7859b03ba1c3c77f86610c3614e48158525158d1c3e77d8ee7033a1bc43878ecf299e3d12387c7711df6372c29588b3122240ac38746cf9dce18e40ce87b10f5e53247678fb50e5e1dc43cb8eff0a9224822aec7b30f5e1aca1a6c59f0b1a241c0f784d0833b0674229834d08d2240a264c59f0b1a132c0ec84c8869b15741a6804b027e027a2aec34d08a61a140ce847b01d6240a23dc58d0b3611ea1a6c463033a1194777419d833a03ac020809f08ae118c822419d88a606741a68a7709a7280c8c1434d833a1174808419d88c6134c034806b00da014c53c8a7b1fe63eac0ce8285148e197418e821110c60c540c094471f0906767d58ff31eb20ea42ca81bf0f660ebc2cd819d0d9e0b0c3328379069a41cc2ae90310a9e0c7c5f18b46833b3eac7f98f59075216540df83af0b3641ac0c383430aaa067253dc4d300da01a422983b3075218e47e882b90a16073c1614a7989a60ea4034859500d606fc03683b3075e166c1578a79202a198432f834d0aba40747a48fe3033a3e7a53cc4d300361ecc3d881dd10fa186c31c84572089134e22984d294ef115c22e9040948f061c8184a038b3e16340d881f3099d2806483900c93771b3483b490f8f2a40ea34dc6e12039109e34d8426860b11646e541bb8f1241420d0c849034103b61828f591f0a00ac4878285037603b205ec7b10eca1d9c2a28317137501be2a28465187e0c14013802f005200ac7ac90451e4a3e140378269017a50624eac7af1cca1f3c73349bba78e07a23b6c04704d21db24d8c02900563c1a484c9091ded264e3729034930b1b644a8c907206924a636c9038924b12a4215477b8ef623ca483c7b30f5e241a484c7b30f5e1b64779890784d63e4a481c45708ca3b9a47fc77d0f2a40fa45ac17b1f5522460338fe6911f019c7f7487d8f661ec40ee84190c8a186a439c6230c424142437c4690a065312434c06d09a51e0e350869f16e91d462a486590ea10bd617a878290c3039c48141ab8d0a06ac330868090b30f642dd94ae90ab00dc31781f68e33088409345f9a8ca152c2fc85730e26500446d45d5911e49f2217c52919450dae24984ce83e709a419841ef84d22a220f4c65d27e1) (ReplayFast.packedGroup 6 0x13243d987af024e128425180970c721acc0ebc639030b3ca442e9018812f128c25094c9033a06140eb8cc5084610940c0820f1e323cc47928ec90f16016c3a388fd012e5342107d4c903b240d4833907b0b063bca0ebc02f09090616a64802f033a1ebc0d582fd0c7e41ec4f98185091106ee84384d519a105fe81d89dd0f661ec41d483af03ba18e430d86630cc20d147ff908d063e32aa093c02f09921ebc66c8cdb13ba067466087b30f62077424286390c3619e43e68cd6817b00bc264819d1f02049c6608fb5017a334c2438525275e3e42093c4a109463e240ec8f06817b3dec017819d07421ebc1d781dd1f6a02f4321863906463e4424289f2817b1ecc3d885950b3602f42a98f950a921e044f58cc719de046e1b6861a817b02f42a5811b1ed219746af8f6e817b3ed43d987b10b2a166c09385551abe3dbc05e81e91f0a230447e8080817b1ecc3d886610c3602f44f387970a4a3e42093c9eb198e186c330848482371ec42a2854b1ed2357c7b78067023611349e688c1062e23f43b780810cc23e1208dcf810f66135499a8f8c805f06743d887af0236075c327817f0c8653242868fb50ee21cdc17f802f0c464f2c10c88f71ef61b549ea920d1ed2049c7ca8d5f1ede019c107820d03d20c5c14285450dae1b7c7c641278c9e1ecc3d885950b361cec2a483690aa627ac67984491ede4fac3608f8c805f05fc32187b10f5e53247da873705fe075c327811b033a1ecc2ca859b03ba3dfc814802f0aaa3e9c032854b241a049c4f588bf1fd6186c18a866929720c8482a402f82fe190ca6481dd033a00bc08d8f7f02f6122c773805b27b2203c9ea821124f641520bfc1d70c9e046c017819d0f6216343d7859b03ba14e443982890376414433b88f711f64f54449920d1f4e05fc2948f7f02ee122c77389f324f60c2416c82fd20aa1514814821106ce17fc9d3417fa0a2166c2c68539033a0e841d78cc5091605dc7bf817f056e40a2144c59b0b1a14e40eb864f023600bc0ce8289084e17e4662848b030a1b1c47a878911ee08649ea920d02fe3da2363c64f13d23e422fcc5250a4e3bec0c28f90884f075c08d82890c9e067421385250a4e40ec77d8f910f2a05dc9e58fb7241e23da213c1d710e6166c2c685390c9e046c017819d07421ebc1d78cc513c633ac24580410bf205dc1878205194618fc213903b12623e42213c64f11ea1e2438288f911ee08643fb88d3084e3e222fcc5950b361554673854b1f461e543d48ce883af046c017819d0b2a16342cd904503ae14e48378525198a122c2fc86c702ee15547d5854b19cd1b1e818906f07420ebc7c282b7861e0b9c65141d7805e411408d819d299214347da8f850a4e3314363848a823700bc0ce87b10f5e046c15b90451dde016c0eb86c90c8653247da8f850e6e149c17f81890ffe40c483982271abe3fca364c02f056e411408d848b033a16343d7859b0a7241bc2928e57202a241c3db906683af00bc15b90450236122c0ce858d0f5e166c3b8850d0a7241bca7f878d0a4a1dd46cd903120e60bf40eb8f848a1b190c28642b782360adc773822b1fd640344188907209a1b6482442b78d9200bc08d87b10f5e1d4415b864329920bfc7da8736856f00bc08d848b033a16342cd8539056e241c3d790210a4a395c3e78e58856f166c2c68539005e046c245819d056e40843cf9018856f166c2c685390c9e00bc08d848b033a1b9483d8ef30a4a08ac32b8e591fee22b441893d520ee1b0415b479f8f5e14943db8e568ea33e3c7718907045602247f386d9106240e2364c64f005e046c245819d0b3e16341a7823304521e547c78ee71db60d3448386c90c86532442e8fb51d9e13447648527095238ea364cee7069e122c2c6859b0a723bec29294651caa3b4c6af87a4823700bc0ce811b0c86532428693af0d8e1d443648f7b04523dbc7ba890706363e2436c8f8c8ea30674017811b2992190c28693af0d8e40a44eb82291fd6403418d86d920991b260ce802f02365324321850d275e1b1c364870f8dca254480446c9833a00bc020811b2992190c286949505b21b1c3b8864f115622b49ea920d0a4e080c2cf858d0d121d342f286c9204a241c13484d10a111b2611486c91fc6241c51446c78ee241147c2852702f63eac2a594650be62482344c549267e066a08dc02f033a16342cd85390236411483785f9116a40c43c6862d0a9624840c08f848bf31494316819d0b2a1ebc2cd81851f0a1a24459883326ee05fc2aa8fab0a96516c46e87091d41046e0ce864f10e6046c82886c7241a3edc0bf811b0bf11b1e0ce88bb11a61a247c881850bf340ec1148fff2042241c18d907b043b1b64843411b8c9e166c2c68539033a16543c4821d023617e40a4854b241a155445f93770d8e1c3c3d7900d0a4a3a8ca3c8ea08e1f0674327920d117e4ddc2a58907030a1b94824945b1f111b1e0ce864f0b3616540a485550f121ec41d483af06861dbc33286c7045240e44c290088d8f3fac29294648bf3046c10e85f902f6196e7cd82291f4517e63d9817f0cb61b6499a8fb282370874439819d0bf2046c29290551f4e05fc431411b843a17e42ca859b0aa61e242c68539005e046c38785490d8d1c3e0bf8fba823716542cd85530f12163429c87a502363a7c1148549200517e62ca859b0aa6)) (q (ReplayFast.packedGroup 6 0x41626a9076812f00bc03e80850dd2025c08281b10f2a40d2082c7952011025e017887d01f61d6c2718097017903ee03e80bd010a19b401780eb0b2a166c9cc810501f623fc2a98cee81f7041405e802f01d60214336807d27321ba42ca859b01f61a6c0d8805f20ee154c3be831283d33f8c114900881f701f404286e9005e21f40ce8667024e06c407d41279fee08a481a4097833a16542c68ccb0862335c2f88ce109ca33d203ec0bd00fa00bc322858d0b364ebc04b410580fa152c2a4817b1f7502f604284e3005e191420c87b30f62531450180bd27d61a6a05ec4e3005e531450180850d3600bc322887d0cca138ca628a03010a067405e81271eea06ac07d40bd805e191403e887d0cca138ca628a03010a19b407582d9033a1ec43d781050179049e017864500fa138ca628a03010a19b43d887af0a524084082d3af1fa503ee8048fe301f6409205ed0210c421e247f1902500ce0226378947328061c4a042c07d0dd200bc042848120ce06c480a408589c600bc075846909a6021409f83a1075e0c3c3948685202902160178469230601f4322859b275e049a03ec6e909c600bc43e807d09a607cc0d88ef31e52021481a80bd20ee5514044822720ce198c7fb40bd8cbe1232042c02f09c6280c05e94c480fb1ecc01784190f62191403e93eb10fa198c34d901480fb3b7c082805b0dd200bc43e80eb033a40647f181d91e2a00a40f490150d3601f4042880f0daa07d436941e98cbe1b8c80e41058dd2041480c81d91e2906ee23d8684830b1ca43d4415b8aaa1da207dc22901f5049e0d58c38817b00bc322804f0b1a166cab44097835614f203ec07707660ed41d486bf1f1d00be01784c900fa025c0c2812720b206ec83080bd03d207fc79080470e72080c10782fd1f020c1445693d5202206743b68f5502b64cc482f420f808e080c39c83a1075e084419141ff805e132403e8097030a049c82c81bb017a07a482e87b3041e07fc17e902d04523fbc80886d90d9e417a107c4a920c216343d7859b1f0215042958d2d0d3e39d205ec0bd202107a60178185024e416482e81e90db2417a0f4c185005e083c0f48f20841f0614017812720b201f43d983b30742029c13f86cf1fde08ac1148eeb030e40b20ddc7b3202202f482e86d920be1b3c7f7822b04523bac9d7902c824f00bc26486390aba18e40c28097005e06743d987b103ba41740dd861b0cc2198c831888f024e3c8454481e984d24042093c629024e22b49ea947283770614017905d03d2417c04b8639099206ec42e8f2109522a9c3608a96837706140dd41e98f661dda0c2c7b3030a1ddc0c28097005e1324375901502fe419c0f482a70da507a64188ff30c5206747ac9331265a217445d8f2511a6049a0ebc7b307660ea436686d30cce0aba0c2c185005e025c26481d720d6407431c817f20ee1284314819d10ba3cb401a8127115a22c445b93d5103a205c0f495311ded07a631c885d1e5a167c2ca858d0b36228412681e91ebe040404a80b883d3010404f8639033a0e841d7868b1ff6197403381e90a8a51cc346908b1f66375441b846683af061401784c902fe1b9c83b4185805e132404b81850dba05fc3709066830b13543d987b103ba18e40eb861b152e128425187b30f5e1acc0c241d78c7213540ce87b30f621ebc33186b30dba3fdc93c88bb2032234c42e8f29006a128c2148e39085619e428f862d0e5e41ea04bc02f09921ecc3d781d7208a18e404b81d7208a00bc82087b30dba1ddc82641d7805e4104264900d017a1b9c82440bd8f661ebc31f826b0d75025e359904880fb00bc03e84c90f661ebc04b8a612091025e017807d2082025c3739044812f18e4017807d20821ecc3d881dd0dba413432f8ad30c3501f601784c9033a1ecc3d887af03ba01f401c80bd0c52075c31c80970942330466c89dd13b2336c215861b115a192433c865f0cc2335c36e869921161cf43fb409783ae18e405e807d024a00bc264819d03ba025c7da87b10f5e1cbc39b87710f2e1e7416c9063205a149c3444097824a1ecc3d8858d0f5e166c2a09061012e14ac10c869d19d5075e05e807d024a00bc264858d0f5e166c0eb86430a820a2437390610a56083a144d05920de12842958cd283af02f4314807d007200bc264819d0f661ec43d781dd03ae41642508cd913ba276466d842b0d32186c45686dd0c921b5483587f727d619947f990730e8a49f20ebc0bd0dce193c05e8629005e13240ce87b30f621ebc0ee81bb10ba3c8436c84a9024e417c66c89dd13b2336c45688d30d32186c47c87f70cca1d1c39e9062837700bc808411b882e0cd205ec02f09921ecc3d780bd14c2417205ec07d024a00bc0ce87b30f6207747da80bd0c8614342938cc513ce046a05ec07d024a3ed4017819d017a19b42428527198902f603e81251f6a00bc264819d017a0a242958cc5090a075c0bfc7b30f5e298205ec1250742163405384a3035a334c5d2852b025641ec0dd906f194254a40bf407d8b1a166c05e94c90a7201f2144d07b03b23cc210cccd913ba334c30d87070cf2335a04bc7af0f6e333203ec09700fa02f2108c139019d01f601784c900fa4174a6490610f5e1494107cceb0d3a334a093c035124901f6025863f00fa06ac1d08595075216343d784170be20cd204bc0bd005e) (q (ReplayFast.packedGroup 6 0xa248c684d725190a260338719271a4892139c2bb265d0726010801b01ea26644c48971039224ea10ec21d15ce1fa40e78a84843b1f3c3ee81cf1501072627986c1033303748d940a98c261834302841905fe121428180a90332256449d819102361ebc366896d0d6626ec36090768333106417f848b0152061c0cc81c9038625fc3ee899883330bfc309860508321214281848b0152066408d87af0d661834366802f07660e841d7801b0c2e008407a821d054e09cc1408627041e0c2c39b87a90fc20a22153c6130c0a1acc30686cd056d06662718077032606444b889890bb6037423c83f3133102a620c82ff090a17bc245850301f6184c302801b0042066423b83090f5e046c0c9839f2ab6022c9a486b7022a02a412689e112822674a998193083202bc1538f4f081e3cfa184c41905fe1214281848b0042066423b86130c1a181435983090626046c1d083b3005e1b34140827320ce1b7c83b431388320bfc2428503091600840cc84770612184c30286b3007e073c34e87e914dd0c2630986050d662a8c4b480af0612046c01f86e51e450c2679486e51e490bfe07d82ff039e29aa182c5df0aa50bfe07d87dd15210bf6542896d151e271a175c7370f510ade57389c315661b0406e82ea854f2a5c06e89ae85131a7454f42738d3a1a7c502421d805e10647ae90491fb2419c83b903500c2137c11787950da108662ef855484230fdc9ed420f8832107490841ff8b76177c2f841bd803600840de40fb81f6114c00d8013012106ae3f981aa83eb115c23190f883d306ec7b28ad883771f6c3f38ae683571f6c542419d8b8a1f0a0cdcac10fb62b2a07dc45301f6142c20c890301f6115c2328ee5023506160578aa682ff2adc3ee8a728237106c20e811a824f16e4a8c411b8bde17b42d140fb88ca106422b845d21ed034e06e8d34817b13bc27b8a96812f17fc30486b68113144c7de92fe810b1e2c42f407d890201be31b8fd080b316ec417402f805e01f402c80850a3e01ba042c05900fa0214816802f10fa067404490590cc2198c04b408980b201f4042902d005e21f40ce808920be199c3328097911e066c831408980fa0164808807d00b200bc0d886d920b9021603e8059005e03ac322858d0b360bfc0d5853d00df5314501901080b300bc07586450f621ebc04294c905fe01643b8872f00de06ec05e406f805e021402c80eb05fe11f405e4059812e0224037866d00b200bc075808505fe0e841d487af03623e3c08d4097811201bc04b8059005e03ac04282ff299221f41988645083206743d983b30f620e842ca87af075e166c06994c5075a12f413f810501f608cc0c240fb81f6049c0bf87cf19e105fe2af80551629049e679855f19f104163ad855281f733b43e78cea81a70b643d7851f0e52034c67a80ed99fa1f4467d40d3846608a47678edb0d1219a477f408980de025c01780eb010a0bfc027819d0b2a0ea42c683af0b3611fc17d8869012211a4235806b19964bfc1a1865b037e396c6e98153182901be02c802f01d606742c687af0b3601bc23f846908d60222037c097005e03ac04282ff29920b6443e819d0f620e843d783af00de11a41d6847d01a64e8c7f940d39f0a3bbc01584b7044e23cc2ea8fab187e41cc18b85450cca03b4835406f812e00bc075808505fe532443e864905b2067428f872928ca034c23e8f851dde3eac34490730cca19a48358ff3044e175480a806f062e03b2069c059033a1ebc0444097805e03ac04282ff10fa067404b90310cc2198c23e903f112211a428f87fe812f021401780eb05fe1c3a02cc02f01d6021417f94c910fa0674437851f0e52034c8c1847f08fa05fc0828059206a40c4771805b0ffe03ec81f40598a3e179416c8059012e3b3c7798689024e3bfa04bc7af012d01667c28eef0056016c0cd857720e62384334881700b23fca082c19d005e03ac04294c905fe21bc39480d3230605fc23e887d0f2640d481880fb11fd034e28181bb13aa02f63c9878f2061022672f8e670fa23992042c02f01d60cc40428645035616342cd853d10de11a423f847d298a12f425d83b3074209fc05e887d083206743c780890dca0d32044c9b10f661ec4044907b0c3e246c1158fff27d60872044c9b105b218840698f070a52016c044891b1e6a08ac3348f0e81a710541be82c30f5e0cd4aab822b01fe1b947fb829f1eb902f62c6859b0a7a1ebc7c2906f20ce14a43c287b706fa3aaa042c02f10fa192407582d90c8a0cc420c819d07660e840428469298a11fc23e84bd097609fc05e906f20623bbc792878d0052034c7f9822700b2247c4098285112622bc16140d38f661ec42ca859b27d619a483587a50aa6034c83940bd805e0cc404294c5097a0ecc1d084bb04fe11a423e847f10de21f432284190f661ec405e8ee3069a04140c2c2291db64fac48441059df63b8c3c585950b360414093c6650db23bda05ec02f010a11a423e94c50976264c11980bd0f521ebc1eb41058f4a154c6748cef0abe33d207dc665125102f63c5890e812f08cc1eb4085805e03ac1d083af04e501f604286e9005e21f403e80fb0cd2025c09381b103d1025e01780fb00fa02f4042866d01d6025c08281850ed1041601780fb10fa199404286e903ea04140d8869a83eb00bc43e875d19c233943d787cd19c5) (ReplayFast.packedGroup 6 0x442a781cf069e077c0f18343068a05d40bd832f0022007c064834f03be0774162855d0952136c21f89e50b0704ac893455d8b76185430786070032007c340891d0f7e03d435b85030e05153e0e7834f03be00440f1894b12d60d441f285dd12920d0c0a48175036e0cbc2954541870a0e640a783df039e15044a584d31d8a29c22a0c3850732053c1ef852b0fba25ac4858ab48a57213441584d30a560f2422d452b8fba2b22270c4d306a225ec1e48a5889a725f41e48a74899305bca404385870a28f40e68979039e071c51a89a3128e0f9426984c9107d134e4a384a51b4a13821c2c4d3069e077c00881e3029e542c197839907720f6c4bc812513f6071c0ba89a3128e22e41a180ad148228cc1c2819e8a1b123c47144e58e424c52269c4d3038e268a269c1cf039a28d44bc894707ca0efc26989fb1416397451b44e193f6282c51b432f8b760d94390853f0f5214f41978b3a89a7071c4d1894707ca12d445284c99096242c51c44a983be077426389728943078c0ee8a6329d628ca244c1910f5e0f74416447b85c6462c9304477942227ec3848a1488cf261c06e896e88b71f744cb444d87320d0a21fc9c9015a25ca215c58b0d290e5e1a88396884f139c97a442587760d742034423816202bc5db441d8f062c8434e8b2688371424285847d09a102ae15a80ab055d106600a800b01950d560a983550e860fac98b440f8042460c3dc43f1859a2002019c03306650f5e2a591c0876b18d49a743ad8ba21c9a1cec0ad1bba544213ac3d90f8509961328275076d0bc617887cf0fba32f2178c2f119fd0dd6190831d25290c7e912831f24250db6041895e86d3023c046802486cf09bc1e982c4869b0f6c56e814526921a9c10743398dea14bc39b43358bbe01e204ec68f013a1262009c01307e10c8e0098d248627004c22d4137802604da187c01306e9057e009815e85bb004c16e42ff80261c6a077c01301dd0bf6009839c854f004c76840ab802602aa14dc01310050a2600987f884af004c9fe420f8026186a012c013004907260208204837b010c21f415b8b2a166c0ad41bb8cc63c9a0d5c05b08ca4e320cdc02f045608c47df41858bfe1d9201dc6850cc200ec34040fb83ce095a05ec36f292102a639195048027004c0d580bd12da073c3ed80a8817b071405e80fb030a0aec0de4185839e02a40e481cb039e02a417f81850fb6271a0c2c1cf0152140405e83ef01b606e44278829021606ec0cd87db1416061207dc1cf01f602a20dec0bd079e2264569860d07ee08fc51f419b8fb6266205ec1cf0152072c0cd80bd0b560a2205ec19b039e02a40de81cf015202f427181cb03360714144820f0fda24644df80dd15610a260e782fd0151066e0e780a9017a138c0e581c503362f8414d82890fb628644e389991232037455b429b8fb625b20f4c5e7062608846f4419b839e07a207dc7ed0fb62b8a05ec0bd03960a6a05ec0bd039e02a43ed80fa817b106424281cf03d2073c05480bd054e106424388a10006184c30286b7083a2f84a7984611016161c3cb819b0aa6157c18740bd839e02f4054427b876609ea189d289044a4ae2187c9eb1486079c506427b805e09ea184c3c706710bfe2e785d1138d0bf63f68994856f2fa40dc40fb81f62a42108c2bb04210a6e30986050836106414d84cb099a171435a42a78c1a181420c867f09090a262d585a7131908761ed9348841f1fb450941c98fb628c20c5c3ef031506f63f68964822300bc08841ad914e12d20ccc4e7298105fe0db948f0791049e1ee81ac823717143ec410787b20c3a009c0130153020c4b0403389c2233c41f40218e52206a00dc84908e9004e009821d0b76006c1cf93490d2e015c4a0401b8042041c10e4013804202a417f8483043a008417f85030b76184c30686050036106c20e811b0d9a004c0838597073e4cdc0cc93490d2e1adc01981271ebe03fc79541278d821b0c51182bb02fd046e01082ff0a060874009801b020e4cdc0c88193156e2a9c4e395351331041e3d7811a80271ebc00994050235008620d821d0b76106408384cb0042004c09386b1039a03220ccc01b0026501404541078c26183410e86cd0b7603ec2f885e1037a041c5458a91150e254c4d586c109ce0662083c1cd0832121c0838181041d041e10e80a90b7617c42ef86130c0a0a2435b83db0f8620dc38080130042032c20c848700ee06f42cb87af0c1a073c0c3817b030219fc42c949500f60a9c1618309056e0d249bd82c7039226245558a7314760d7408341c98bc2184c30686cd05fa0724189894d150a26a453783f3015e1602189c35d0fba293a17ec2fd09e6139c4aa42fd85fa4b8a15bc60d0c0a02a433f87710832121c03b821d0b7617c40de85e10bbe179400d936706260adc4ae8a5d155e404c4db43138c1a006c9b386130d9a08841898a7306ae295a189c31309be13548c942fd8bc2172c36082fc86274ab426b91968613274c3ee89f6856f03ec20c82b70612019c9c64309a3de2c1c96f42a784f208fc15342b7a546153c90a42a78c261834366817f054e25b43ee894c854f504c2798a310d824b2a144c419090e08742dd85f1037a177c30680a90bca181400d80130c2e19349a487bf07360e6492983db07b220dc0c3817b00f60b1439a83470ee24d9c0bf80fb1256)))) (q (q (ReplayFast.packedGroup 6 0x72c4c8410d9022257a068c30101361c0404583f707ea0fe41ef839917c21f0c32585c501a2283c56d8a5f144e29144c8810d157e2a6c3d682c904720f04423923a81a31c04180864b0022007c04583990f861714068802317c2051c1fb83f507f20f7c1aa82e1149a299c4e28a2f154a265c56483c10592063c11c923b016604ac41f8f050d050b860118011028e173c17089a3143628dc22a894685c31eb41e082e1135a26cc4d289a112de48ec16482391f990b861e087ad031e0b844c58a2514b22a6411c87a085c3063c1e087ad03ba10fc50e8a5312f608e491d80b3025620fc1709124887f0f444bb8a21025602cc89343d18592063c1e087ad04722d94341884d107e09541e4893886ab022c1fb83f9142e27ec4cf89f9141225d41e4883f109609544a143018e020c0402c8355142e0ea650887d7141d0d56180808b07ea0fdc1fc83df06aa292457089bd14c628ac3d6818f05922d94426825512c50d56380805907320d543e185c10fae29343858ac886ab1c04522870b10ce2afa180c70101160fdc1fa83f907be11dc26983d10afa0ea45728adf149627045328a2d0f5a0b240c78b6511161f5c1aa845b06022b3a1d4c3d107ea0fe41d48709087d0ea625784b509a6186430787670e0200640118ae10952116c1808173159a054c3a59224860316fc1d483a70a264acc2ef830087a318641fa860f0ece136c34f805f07a21f3c57044db95ca1f5456f44b594c61c2451944af937a1c244d143d18e1229343a08a328117073c1e8808b09522b543e68ada8117022c1e881cf0f5e2b9456f87d715ad12a63f187d115c110fe3e68a4c87a30f4404587af013612d404583d101361ebc21f8ae50fb62b5a21fc08b07a2026c21f81dd0f9e29340f38fc6887f1ebc4f889f508231f444f643d181160e84aa341918f9a27ba045c01103c200640f1801f03220f4c24483b700c6022c34b87c501a106461e881e10032078c208819087a312a41e88a15079a10fc508809b095d10fe50a87e3039e283a1e8c50d095210fc0ef81dd09b607a41e8869711d2148c2408483099a1a7c3508aa08a47004400c809083230edc0c888e90115136e1e883cd087e23a4291809b09b5148e303861903ba1cc4291869703ba3fc43db878715bd148e8a9825124b5143621f84a9079a14ac291850d039e136a286c3cd082214ac29183d10022007c28645238c0e186439881df03ba272423b85228a5710441e6809b096a0f3404d83d10022007c26d850d8a1a0324295450d83be0774128850c8a57077c0ee91412122088c89a44db87a225cc4f889ed0b6a24fca87883f109607144cd85d10e4e2aec4e544a983c2078c25483b689a7134c56f8a4b0e162b12269c4db147a1c1c524443f80c620b421f84d28a47496c949822321cd143685f924f044e4902270d24f21ba088c94444db8e121c3456144d3879a134c4b381cf12be1f8c4b144d392ce026c3f3895e887f018c21f882c896b2854257c7e7141d10fe30a86070d6a0f44008801f0192077c0ee915124ae4a4420892bb044210fa254c0110032007c0c880c90115119e0f081e3079e19c433783b688b72b54522870915ad0fa61fc83d31059026e0e7809b070b0e1453f87dd15c90e163f487cf15050d1606e8e3c8137073404d432f831e176c28640cb8a0617c204dc1c70136073c4d387dd1389026e0e38345070a032c04d832e86cf004400f80c9141612ba197c7dd12d5026e00c801f038e03d41c283450136032c1f2801106ce282c064832f08b6261c4ba83e912150cbe30781df002218640f1814f065e226c1cc8175068622e43b7445b8022008c0a3845b01ba2aa4503812b015a44a222dd11f22de02b40958a0886cf006400f81c701ea0e141a2809b01960f94008802306ce051c22d84d31305116e1f283bb031e136c2d6845b130e119c2ed890b091e3d34291916e88b70f941dd84a908b62c3c25a8a0689b7262c5878aa889a70eec43c8a9886cf1854303814f06ca0f6c35b409b86ee032c1f283bb0b76071c00c801f01ea0d9c49c894912ae134c3e193f70732101c452884b013649b4a8e894489a71c04390839712b50d9e1bb80cb07ca0eec1b384d312f6261c4c08b6689a70f941dd840709530f9445288a7109620ac4858da51529116e1f283bb27ee1c8420388a5114e212c415890b07922aa21b3c019003e071c07a81870c1e181c0088a0b0192026c22d8703087e140c340836688b7061c307860701361c0c281868106ce273c75289de86cf077c0ee82da8197073c0e3801103ba007c4be894b0786032c1bb89d114a20fac5388b67161e2134536882b1416134c06489ff029e0d940f380ad06ce44d2065c94b12fa004400c801f01ea29c406e845b1416032c53680af223d116e4a5897d0022007c06489ff015a447a1a2c385068a073c4d3835d13350d160e7834f0a820e142dd87af0022008c0ee801f0a9e0d149fb8a0b07b61c840659349105a051c34b805713a20d4429584a909b602bc22d44db83be078c5298aa50686052423944a99e060b8c78543458a9e073c0ef81e1068a12a42ee83f309c225f44ff8a51078602b426d883f109624bc2398d3504aa0c8406a888d143d138625483bb06a227f44bd80ad09b620fc42580d314a9136e1a7801109c2067c092832e89532a0c1a88a66868b) (q (ReplayFast.packedGroup 6 0x7ae0f581ed0bf9185e3ee8e7c8c2b02c435082588c271be408f851c8b831ab435380248b3f1fcc3ed8e2a8b0717040e785830b3e38a2307c3c30349078e27c81e28b83160c75987db1d75160e2e081cf0b05183603581728c0f10649ff45838fd2160a302c1d3031117e6041852a8bcf0aec1bc8dce8bc71f6c60045d581d613422e7d48f2a211706440852a8b6b140476645a78fb633ca2cfc7dd1d7516363ee8c008b0b0f9c1f28c7e8a47148ca0a40338bb6037401945838f9e38aa2bec5411c2515763ed8d408a9f1f6c63f45418bb61502295cb870a561f745ab452b839e14ac5c345418d8a039c936936b084d14ae3ed8b848a47003c28e42d585aa4f7a286c75b0eae0092282c6ad0f8d13961be87a289b7090c120911486e305d4045410786e2041a269c493004913263969138897316ec2f840cb8b72032a257c3bf161d0e162f183850fd61fc43ef8ec2870b178c1c28e330fae38da0dfc0ef037d104e02a8b8a870b1f443f18e34821b02bc0868726820f0b34083436d8d4a00921b4cbd90f9e2f6a1a6c5cf0ba231e2187c30f1cc61f9c73442b9847e0ae218fc3a311a90c3e3ed87cf1cc10bfe2a4922a85bb1984a3e81431ee1004600884ae854f00441b4429b80220d3214ac011052904de008813685130044187415f8022057a132c01105b9083e00882fe81df004407741e180220a9a0eec0110535032600882888137004447740258022083a011c0110049006613282028023004400c809a8023026c00880c90045004604d80111295026e1c281cf0825008e04d81e103ba514401142db87b21cd200fc3bb003d026e18f809b039e0db204dc09b05b5104e16d836c863f026c1c242db8fce1f6c57240198022006204dc011127e104c16d831f013612e218fc011127e104c18f82db8f5e0b6a209c41307b60b1225cc01112c61fbc4a544b587fe02da18fc011063e257a257c3d305b912a62e287c6822301b4020864302210176089805d0fe901a60348f3c868f1d6416a83468943164c2c893c11dea3ff2244c5f103064e2a23bc5b1091e161217fc37105fd0d56278835484cb00bc13241f588ca07d207ec02f01f91026017840888cf0ddc264445b8b82139222ac3cf192110fe318850488230ba442a42fd874a0bf21fcc02f2905027625c809c839318e40e4427b874209ea1f4c6a912010f460178ed6878b00bc7ea43a9805e3f1a177c3fb05dd0a6e1fd829a85ff0fec17f437584d619ca153c371054d0bce01782f281ef0df407b42fd87660bf21b3c7db19d90c9e3ed8cfc86030b5437f41df8f720cc4010419185a60584a0b40b78f5e2a7200fc3e515a20c6200cc7f30fde257c04d8962802306443d780110032007c1ed81df091220b40c9954f08ce0c0415d8a0b065a02dc28089db133625cc0f1c0af024d077e193840d03c603260e58366803f004400f81df019212241ba840d00450d5606f86a283bf06440ef835486eb06441aac31f0105077e3d783d303be078c2068301091220b4196899b12e627242d58501123203744ef432786020c7e3f987db15050c060c8836c85f3174422a42e187860cca16dc40d065a20b20c8c1910136073c53e87d51505064604d819084ab13ec127ce451b49082e16d81e88137216404d41e383c207741e982790045077e0c987af07d106463ee87ef15c1049e1d6810d81b62fa2079c18d114a229c341882b049e1f92068c2251db5022e2e481268047022c011810d0732078c0ee837b061a0c2c0ba872301a2077c079879703d227d44f881cf08210436068802301160fd41cc860f0c32078c0ee8767021a0de40ba830a821b077c1bc80f381e6043418f921c821b0c9c1ba928881e74b041ba922481a3008c04583f514ce0b641cc80d10ee20dec2508a650fa2073c52f40d187ea299c3ea8a628047022c1fa86070c32077406880230f6a043439880f313fa28cc4e781e724b503ce04583f7032229340798a168323181c30c80230f6a0434398808b07ea183c3b380d107ee07740c889f9143628ac4e581e70e824a1a0c8c6070c321ed4398819103be082c949410d8046026c3e787e715b5008e04583f900460fdc4d0899f134608e41e083f5134a0f7c16489c50f5a24f40e781cb137225bc0c688472a21008e04583f707ea008c5268a1714ce03ce51789f503be077410581e72481008e04583f70032007c1fc80f3031e0fd41ef802305c2073c0e58301021a0be412a89630fae257a17cc2c90f5a21345b283a885c3008c04583f70032007c1fc80f307ea00440e580c906020b844fe894905f225ea180c011003e03244fd894712f20be606d8f3885c31eb40c7808b07be0b24170884d04aa259c4a18be107a2256a170c08b07ea0f7c1708b6517c20d52011c08b07ee007c008802313f228b450d894505f22f840e58a25028e25dc06480ad0b050be61fb8a2b0fae073c51342e194ca285417c8a4a821b298c3eb8a5e81a3022c1fb83f507f20f7c068810d142a2b9452589c114ca28b411c87ad0782063c16487fd109a09544b3410d821a022c1fb83f507be1eac170818f0602293450b8a67145e0f1411c82c90ffa21341d6896a86031f4408642e1821a022c1fc87d11389043606883010136022c1fb83f507f20f7c5078adb1372297c5138a4515ae08e416483c5031e1eb4341883f021a) (ReplayFast.packedGroup 6 0x149c18794c9129e439c1139292861f42bc8f1822723b90bd632992b6813f027c3d4428f8bca0c3a13dc37f017503863d8867704f5004e05d83cf0bca10ac00986d3082a090c070867905360a3c148c7c10cde1e8a147c58b0e2e1eec44b867081c31b4c1218a0b0a1203e40a287af0e661a043d186090e46156407094f304e210340bd82bd02c6533478e87bc81c316242c38104813f1214396848c802702ec2f286d30026027c284850b07d21c6c32d867906fe1e9a04fc0bb0b82004c289842b01f21b4c1e7840d082a0af4276809f07d2185c32d855902f605d42f580eb26b5027e289850101c20a042f5802f04d6097413486391e3a0edc04f8679051e184434a82f50b1614f40c4846b02c65332147c50d05121e8a04fc733081e1e8c04f800f29990a062fd817b03020222070c5130e3e1ea4135825d051a5324394869501d6162c29d40138da6179400983e901c2142c372828104d609a414686390ce211f42868ba9120a161c268428d8f4e1c1c3d44281817610ac2f282bd09da103437280e10a16114c27185c10da6004c1f480f90ee20f3c2a2841b00ee120c23f817b0302023c04687a7278a095c3ad867729ea0eac14080a7021e209442586f70c460a44147872f051a1cc237bc70f075a1c1220dc50b0efe131c33d86710a1a1ec45d489050f46161c37b83b728c6098420d40e181761704369801307d210ac07c841501c209ac12e826906ea50742668433086a1434060855881c30af427680e10bd605ec3a3867b0a1a170a3a3c7330ab117ae2f582eb8ea2000a070c2bd09da140438f4013885603e405d85e50e12142428085c1081a105415e84ed05d61d1c33d86790e82000c017825d04d25314243817b011e170c04681c904b61d5c28680e10646004a3a0c7510902170ca1787408ea31d44876822325311d4611688a88e8f1794321c569061d0bae15e84ed0a0210542e087090bca1c7c3d493c505d6097413486430e6e05ec12d82cf0ad20a9c18747418e821494293818123ed1d0697781810a5247c239ec2270e7a14948a380ff23311cf68c880ff22891cee493873b0a4a46b407f915c8e77455407f91a48e731ce439d873d044242b429390d28e7b430c29390aa8e7708b4113944b24891ce63978731044643ac29390b08e631cc48ef472f8e5e473a399c75b02861a02398c527252d188e3988229045e49140c0862323951cc60c0873104424dcc9524731a8ae49ba397c52724bd1cb60218732851b089497392d7051a149c387471f8006137626e822f04424aaa26ed2e1044a4a62175c7a9079e170426384dd005e0974321840d05d60bde17b83b68e373d1c1f482888b831f9c435442b838a02ea121c1450f4e4f143ad850d0b820a6c121842a8d9f19dc3674273857608fc1e7930504e51c66301860b0d01188e311892085d74f14175470f9ae21f446b9470b8fce37c2384c7e70fb63aba383c6430a191c163ed8c788dff1f6c60e46ed8a1a1e9a372c41501751b8606e8d6c8dbb1b0c63946d78fb636c236ac0df01b631ba05dc0bb0fe61b263ed8b5e817702ec50586998fe61b5205dc7f30da21fcc05d861b0da902ee3f986d10fe61b5405d84e5925a1c8c364875b09c902ee28085e50a121fcc05d87db1c36383c2e386bb108a20a446484ad083e1bb49bc810e81771fcc36a86990176156236ac7db0fce38da368c7db0fda38d2367c3d526411b362c488208d93170423046c78cc2123235fc3e707c2311a32dc75b0cb51aee7118d9907922f6a35acdbd1d5a0f2460546af9bee2f2c1e48d88896b08fc25a46ad9c1602bc5eb469b87922cda282c7db17050e5e1cb8b4c89df0f6c38f850484af095c05f802287eb13bc27b8b6e86e30dc41fa8b0886e30d741ab8b34817705b40b180bb06e11a662e4875b05351a3e2c494868d171a5401246898bfe1984222848a8cef1abc354802484af095c01145d5a6061752339c02f1ead096e052825b092e1432338c6790cf60092278c4f109f239c20dfc3ff037d19be3ab85c08cb7144c144850d087221fa12bc257283917e628c86fe817b05bc05e40c182da17e205dc0bb018118a627884f91cdd185e28985bf08d517e60b180228b9b1f9c3f68c868b6b1f6c3f38c8a8b1b1f6c3f38b9087eb0d4458541b387ea06ca2a7c66f0b1a14ac2c18a0b0c9207b42a7845506e616d42fc86290fda185c73d80af1d4916d63f68bfe8b1b160c0f683d303f6153e29586490b0619bc2f185cd0a9e282c2f285b50cb604342c6466f838a07b232dc7db1cf919260e581ec8c531fb46f246278fda34fa30bc7ed1d1d17e63f68c7c8b1b1f6c6bb458586ca226c35280c883db185c0f685830c4e17e450585850a56163431480ad0fba3a442c08c7e8c5b02b42c046298fba350230cc5030862121a2fcc1c70bf1185e715862717a607b42fc85830a56282c68d80ad1c26071c62883f30b0107b60f686190fba1fbc75c41ed8b0617e430c852b0c4e185c0f681c70b0907b642c81ed0fba30047488b0f038e31fa313c1cd0bf1186e1ed814e8c3314ac703861918a2384c715816981ba176c06986c102d118662958e070bf2160c0e18bd31c56384c30c87d51c4d18662d980af0b7621646c882e1108a23243b986970d424d241ed8d1a8bfb0fa401240c18182008a2fcc59f0bf107b61df83bb1781))) (q (ReplayFast.packedGroup 6 0x371a337c5c50fb20382333ca0b02360ce232dc697035103de1ea80f68ca71f6434c46438d8a3a6a120c2412839086e11c81a881ef0df439480f7100e1ea43d182d1043518fe1f285728c670bac37488a28c5308ac8bd462381f62c8c0d244d3899a4e6c21c84d28c0f181c866927f04564932308c00f001605ca303c607044a08c486d4607a55e088c88645c988c6440a226c04d08810b4e1cd844c826b0b4c09a93428b0b0ddc26c8584802f0f742e494dd002d17e624785cc8ae70efc2b94133826604ec01145eb82fa484a0fcc1f9004517362e995008b872c8c07d45c18b6e14f223bc4770631101e1ab8406835b03ec1ae886d035915ce1e4835d28d1153e2d986a1016619f489681988a771fcc70344238fe6108a278c7ed1cf513b62808b2a89331f6c57a430f8fb60c3a24bc7e71c5111ee3ed87e71d3906860d088d688ef214449b820088db0e0c199440d848a10321dec3bd07763432235cb1d0cfa2bb2083c723020d10ae1f383e518d5035e3f980d688471f9c70642f783ce0ff216fc2df05ed106e3ed87f31a4510663ed870a865b17943ed832c86731f6c19c42ed8fb60bb2207c7db165110361fd93ec87eb1f6c6e443cf8fe61f6c62c43b58fe61b421d1c7db18190b7e3eb82de873b1f6c3f38d82871b1fb43ed8d8086731fb46a4432d9102352a193c30918510c3e3f68c0a86071fb46f742f58fda36f2177c7e71d0d0bb63f687e71d850b9e5ce8c71184e0d5458041b79096063c24785530ab2143c0a4889f071a06da167c2cf09310b562118af501662ca2167c693076d0a4e61586c1186104f606f813c85231eac23b40198c7e0062143c7330d090a0628083f484e70c0c339425d8c661a1a0d9c795036502a61be80a884930f9435f42118026153a103c75905a907f63cb83b481e70f1c07941d78c820ce20d9c22f08f506a61e3839c810b08bc04241638a82385a0adc7db17b504de3ed8e2281af1fb470540bb8fb6383a05acb2d0d862dfa025c4970491011e09b808a802f081c02580470115004e05d83cf00260aec1fb8417038a179c0e581b306fe02d406b8016816b0fdc15d823f016a2a4c005841904e504f65998b0301ce2dfa071c0e31665014659880e716f9004e05d81c500260142070c7db01c103a6187800281c72dfc9368b0280a30144505858c81c31fb45c74051813e1f6c02840db8fb62c0a04fc7db166501465bf8b030a822dda009c0bb00a2004c04f80170856035e22a817d079e0aec0d985e707ee08fc2ac815b273a035a00bc45507ee0aec11f83cf277a0844333883501c2179c0d98a930ab2005c06bc1a9050e0eda04fc0bb00a211540c3809f0856072c05ac2970c0e179c139409f80a202ec9de85e50a120aec381845500c60fdc11f83cf03ae0bbc54981cb083101461d1805100ee07f4505801301d202ea028c1fd00a2282c00980bb079e038c12e81c50366027c2e684ed01b6035c8c680b50c72089c33f919b01db05f414640e9838a027e12e85cd0a0222f2028c1fd1416004c12e850100a201dc21588bd0b99014600981fd141602ec12e80e301d210ac07c85cd01b60eb4427887b082a027c0e58050813f097410482930fda1b141934051941609741d6884d10560fbc2e8850101b60adc053847900a2062403a80ed013e04d409e825681db0b3c09d8256813f282c04f405182da058c0ba82572002003421a80ed00a207e435e873d0e75062e17385291b0903a605d81fd1416004c2f286850a161404071825d038a03e42e685d101b6049c0c591b1014e01dc119841501d1027e35e82ed013d07f600980bb038a07f414080f90bca142414842df8fb63222148c3a5233909763f6829083fb02ec0e280f90a0217942848013081a10540e5825d05ea0c041d2832d03fa469c0018221045e464c8d8806d2741097607c85010bca142417a8301065a07f400183a5214608b48d341fd8f5e0f3c135825d05be53cc3e083b703fa07e438e43ab8daa35ac06e8c2e874b1f6c06f42f78fda322216fc7af04d6097417b82de874702ec0e280f885ef0bdc3e043279d361f4474c430fa51a089496440ffa33e438c07f914e86031fb419342f58b9a1fb43f38c091afe078c74140ed8fda03b2028c17502f6014406042918fce35fa076c7e71d55038e3f680ec80c7018c071869708d90a363308558850313c43eb862884f71234243863727ad090e050950883f714643b08300813f1f6c35a401381760f3c0fd80bb013e2f845058013079e09ec20b83a50bca140428486d304860a043ad86790cc615640bd82f50fb61bea140c1450536162c14887170f761a2a12dcbe70ad22fea06fc0df01b61b8206fcc7301be30c204fc0bb079e004c44c85e504f6105c1d186d3013e03dc12d84ed0b820a3433c871b0a02142414082f4851b1ea426081e9011e525212dc0bb079e004c13d84170746179404f80f71132142c28084ed0b820bd40bd87470f52525c0f4409f8176004c1e7827b038a03e43698417074a0e8c44c87710a8a0eac22984ed0b82027c24d83e904b619ec338850d125a17e42e187110a020bd423e84bf0eaa1564a0e82790182009c18794530ae5096e14681e8813f1794280850905ea05ec0c0808f011a53d4011809f0cf6170c286825b092e1a540ec80030e821c221d5c5e50c861c22187c7550a4a) (q (ReplayFast.packedGroup 6 0x34cc05783451a6d03ee06d817f06fe11541478be10352189c4218883108a21c441481c5078602b410d812b01f61bfc3ed825a81f7079c07d82530d2e0e3c4da880a84b702b42d5850112320d142b5847519c9086e06d817f06fe11541478be107a606a416c812d0bca086c1b384f905ed06a614781c517c20dfc00881a906560f242af883f0aba212c193875b0ab2052406b84730ad234aa0d4c28f07a61f1434b81c517c20dfc06d80ad2a2206a441f88450712212c43880fb0dfe242c1b3855f0ad2169c1938cc282ff16ac14783d301b60c040bf835505c220fc42584750672084422a8373038a0c0c18c82de82ff1f145058697067202b42e1951081bf036c14780df061e2f840e280e302fe1f6c5dd8b9f17de0be42af8211176d05fe06f87db051e0c3c5f080e306fe096c2af83270bc5038e3ed8bfa81bf036c147840301c62f840e2817f01be0afc3ed82ef0d2a30a2177c3c9107e212c1d686951a050afe1a682ef04360b8441f884b0e4e1c1210dc7db1ced037e06f87db092e0c2463540dfaa2220fc42583ad0fb60e942d580df123105fe14780e3038a2f841bf83d314161f1426c86a504360cac2af855d0a1a0afc20b855907be05240bf80d686571f6c69e421b851e0f4c3e2869701c62f841bf80db04360bbc2af85690fb6358c1938d7685df1f6c6b940e381b60a3c1e9838d01c60d54170883f10960eb40d2c1c505bd038e3e28a0b0d2e086c19c40db83960a3c0708be10a0a0714395837f07a60b6424c80e308aa103c09680db0846033c05985e50502142478f8003034a079c58940db81c20a3c1e981c501b612645f08505079220fc425837f00221f142af852b064e1d6c3d3832b08ce15640a4817f08e60fac5a640e389320a3c07081c517c214141e4883f10961f6c071428f83960b9c0e2828e859710645b3847a851f1634176837f051e115419685b50c9211ea147c5b50ba216ac2c682ed073a1c9c426882b05c20b2ca88860f07920bbc092832d014e1c241088565051e10c47fe84f10a2a145c07c86a90ce20904153848a893f127c68a46b596ce35446e443bb86a20eea337c5ab1f32543a313c2e12a22189a32dc6b5171d194e1bb80c90f4d0e16594838515e9042e06e810b1f9e06d22d4c5a901621dcc46383448c9303743684627879234b21ddc3bb201d0c0e3ed83028bd31f6c6d445cf8fb62eb223ac3c301661a8431141a5878e16a405981a5108a2324424818d08e912b62d487db0d42066470d4475895a11d20b2c165059517163f387db1b7d04de2af81368a4305842f443b5876a1b8225ac3c91ced12b629084ac892f125c618413386de04ca1dac5c50769129e32983b486530f0c194410d89f60432244c5b709110fbe1da8d5c85af0f941f74193832612d2054c2d90151048609082d6848302fc120438596ee129c5bf4293870a0a4a193c3d3002213643e286a50cf21bb20bfc5d102fd01c603883268afb060c045456b9ce203745bb453b9d1a1c346d442afaa1e0aba1f7c3f307de356a09ac161026914d63ed8c3a87cf0f9c63944f7828e065429a44f19a4e4d6a276c2d516ed13962a592208953152c91a4497838a356a235c6c1016910361ad8f8a8747173c5b0410786fa0f643d78133020d02f63af80bc864f4d9c331848c847308e49b34133859a10f40998307832e1032141c30705050abe2358b50847319a42ac41638b12503a093c2b3055e197c17e40a98422027c34580a9024e058c11c81cb0ba213dc1938bb3021a14aa193c2f90a5508e6345809f0152049c0b18583039608e45f58d2f09e2118434b821b0a5508e632483cd02361f1434b82390a56086c3134239976621845f84163879a19242958583172e084461183090436391c63241278152058c04f82390026072c3ed84f7064e0b5409343278fb62ca41848af48473058c054809f0d1616d40e582df09ca1f6c1938b9e82c7058c0548239013d0bbe3ed82ee86ab1f6c3f68e848473004c11c842303960e8c1aa44238fb62dda1d1c5d10e4e213441595110fb634ca1aac7db17dd08e600985d1039608e42c68727065a2134415951105cf1f9c1d14239879a199c337811b0f8a08e432d830e82c702a404f868b05be004c0b180130396046c17387d118522e7c581835518e50e1636286dc82c72bec61081cb172a0d5463140d78fb630a2061ce8d0ad63a6a054c09f0d16035c3f980a9092e314408d857d0a7502a63f387f301520f3c06184230a823862061c7db0fe61c8c272864b1a4602ec1848bda81531fcc08d9363002617940b183d90e4612a40e880a9018653b20b1c6bf0fce218469040d7813e1a2c2f283850fe61fb462a84ed02c6035a276ca0b1a3e218470b409f813e1f6c6a7409f871a1a2c37484ed0fb6027c6c18be109ca35cc2af8d7689db1ed41ce43a589ee13b204fc6f7013e14041d285ab0fb6246468146f783961f6c5dd46e98fce1a2c2f281d1071a3ba43f98d588dcb05bc3b185588d171a2c3f981c50fb6356a345c68b0fe60714370c7db1b310b5e37e82d685eb1f6c17a46d58fb62f12368c5010d451afe3f38e188b8b1a642e286528d171fcc34581c50da11ad63a18b4c8d1707143f9868b0fb62d7c34c88e708c2388c34b821b1a461a562af82108d271b1c3b7468b838a07040ad46878e7e1d2c5a546738402) (ReplayFast.packedGroup 6 0x4a84112815e83bb0e646f341c18f4600ec3d441a79ad61b046c0419d8762136a09dc3e1080d04e645c817508b503ce1a882c9065216bc07983ba81bf0ddc14d84ef0c121d7406f8652826716ec13a411b8fde1f7473340ab8fba1fbc6c040838a0612e2023c047175e1f745db4047839e0842008c0a5010607941e987af02720aec10981e3082a011c0e581f9078e046c099821b03ce0d8419e80ab03820bbc5f0801109b21a940ce828f0c160774380812b07920b1c942411b839607e410981e305ee0d4c1ad821b0382046c177854f03bd04e612c8415008e0aec10981e30272086c0f3926503be06a43ea86c10382499c9b2865f0cca1e9a09cc415008e04e418881e50e460c3a09cc1e5034e04fc09d8139079a105415d87c1051e07e410987c3033a491c17780cf016645742929154834f04e40fc813f051e16bc1e682bb008e105412c830d024a078c02b821307ee0a0c11b8299048e069c05982ef064e3fe408d830f861e06a2193c18111450c361d787af0f6640d47fc830c86071f3c0df42598576084c34b83030d3e06fc1e987c4826704cca3041a7878e069c12c4047814a0aec023849d29ca202c0f24047808e01540f2c889037d011e02a81e5079a011c15d821301571f14a6a82ef067a07e2023c0550352011c3e780aa808f01540d482bb042653b4005800d03b2079402381f9067a0bbc08d830f8faa07020cfc10f2612067a0b8c4fb02e10c261c48b18860f0b540568bee8607107432682ef0d42084a168c2d106fa30d2180c4810086505217cc79505f10b9e294841127060b9a0d5c46f11564d041764013802606aa17cc0130e990bde0098b4885eb004c59742ef80262dca176c0130add0b9e009857085bf004c2ba42cb802615b215fc0130aed0abe0098dd0851f004c5c04281802631da132c0131c39096e0098afc84a7004c6fd421b80262cfa109c013164908460098bb48417004c5f241f980262bca0f1c0131629077e0098b7a8383004c5c441bf80262e2a0d4c013171906960098e628333004c72f419380262da20a0d203028208942a5922882ff08bc114924c82bf4abc93f822125d1056e2a58faa8283152c90a41378fd232ea096c7dd1bed03263f487ef1811030e06487e1018504363e78c56820f1ec43d9802481f703ec5d080b1174903ee05680af191d03be2dd829a81c705ac01140e18e42420c1b240db830e1ea206bc01316b21f745c640cd87f6084c3a7843c812f073404b40c981921fa43e78e3481933b0c3ee8e32817b1f8405e40c38faa1fbc71b40bd8fde32f204bc1cb017a1f7404b40bd802621da05dc4f301621a842d68199065e23341ca88750c2902ae009841280ab004c02a408788a6021a054c6870cb5020e0098083165d02960098082813f2dfc27f8e4e812f004c0418b5881170f24702401787aa0dbc1838133059a518421e81f88027179400b80130d320fbc0458ee90fe61b82045c7f3002e022c00983cf0d160ffc34c87af0bca0fbc37084a70e4611842c3858b06fa025c0a28193047e03c40a082d1037e03bc055815f04e2029204bc01302b6005c1da80bb012e02bc2d5841b055e211446484ac812f004c364408b8fe6005c00986e10bca0fbc34c8ee924ed004e009808b012e0714473809f04221f6c2af8c78813f004c045809f0236025c0e284030fb631ac99d8c290a9e31ca04fc1a5012f004c045809702360a04009808b012e118408d80bd013e179c1bd81071dd2033c34b87db01522edc5f785a917ed02a605480af0bca14248ab80c31a223a9469b40c3815e54442a7833d108a33941168dd8815334cc2b586a2813f004c0458097017a005c04f80a902363ba4473855f0fb62fec0f18e76817b022c04b80bd00263ba42f3811b08c21a5c3ed8384817b004c04580a911ce1f6c2af8b82812f17440458013002e03840e58379061e025c19c866708aa0d54086809e812f038428080e103960c3c35180dd0116004c47387db0185004e00981c50b69004e045809705da004c07b80c90421025e045858d05da0cb404b81df03961c2417384a5107e212c0668583017a0b2a066c08b05da077c064c55f0e11025e045858d002e02a404f83a303960b9a045c08b038a005c29a408b812e08442af808b01922f8400b86d6812f025c00b81cb0daa1f6c2808d0d0d4603742f440c9802e0bd204bc0170fb62d02045c5c5002f035c34c87f3002e106c009859f0bca0fbc30d8136802f1f6c3f980d7197e035c00b83cf0382079c06b87f30fb62d7c2808017079e0f042f283ef0d32056c2d580ad1232188c33780d50d2e356c1b283ff026e49d40f6401785b2093406b869901b6005ca6a864b0fe61f6c5af85010bca0fbc1628cbf03ce000c04583770afa1e7425f80cd0416025c9b3408b81ae1fcc3ed8b5f0a020b64126869901b6005c65f81e700060b142f283ef0c961c04a7e835307ea1424a6a864b0c760f743528265097e032404587a702ea037e331834881b706bc2f281d101af072c06f80d7061e0dfc22a80db0fb62eda06dc0d7051e0c3c1e982d901be0dfc22a812d0b9e036c2f281e701c614041fe40e3851e0f4c06b830f01be173c0f382d906fe115409685e517c2038c06d85010006157c2f183270a15035e14780df01b605fc1bf8be1038a11540d480fb01ae1f6c31388451052))))) (q (q (q (ReplayFast.packedGroup 6 0x83492d8117005648042a5805b0f1a0b7c47088df102e23f4043952b03a600a41d59134841b0cdc928811700564804052838500ee0ea47e186410de6072c40a853708fa19843cb924f03fa1cd40e38003096e08341ec92412a56221c154810322f9045e01592010a960cdc928805b067211f410b402b866e494402d8077075a11f40528117039647340158087069623f40e9834e822f0eb419b925108fa0294281925524b6188447a878911f6246c9bb8027005600a415f91cd226a025c28f811702f20f8c067845f028d0eb60ba833980b64734015808710264ddc19c83ad24b614a415f878d069d0ce602d91cd0056021c40793d500060e1403b92010312152ca9f83392482135c52d917c875b0e1403b812d041a0d3e0be924e841b204c9bb879305be151441b41d383a621941a78385066e494402d807708fa4954052864f0f2a23d4788925b0c3e072c92b81891abe490436f820d24b20a14a2241d3866e494402d834b010e54ac0158029239a44d41d5847d097a49540e988f524b50eae19b92510006040c8be8175280e480426284c30a96082c1d2c0a50747074410c439d82fa48021cac795071d085e92a8217071f193c1c6c2df071350e41a64337866e0e161c2925c866f01dc20f848b066e1dc43cb925b0a4a195c9a082be866f01dc20f848b0cc250bc33f925b0a4a195c4599377057e0bb43c685450a96493c4e6833724010e163bc801286ff05ec90040e58caa197492c80e524810c963ea87ef1c1d0bfe2a582fe8023073c00842818502313c3ee8c788503073c14040f187f603c217bc2f7057600441928b5506fe177c2958b5316be178457b86c108ee16145a1437f85762d445a984e706520c945aa837f00222d4c2c385910e42542c0a7949f06ca14e42e08aed07722c7434b841f024a02cc8dc84aa86ff16c42d98b5d2a162bb2192c0110bbe14ac2f08af716be0fcc5a985cb0d820e141bf893306490dfe04b837f15d90e16008809715da2d7c2f08af708e621341bfc32910560a5434d4197972602bc6254195832e0654153437b8b120862084c0af01ba13a40848825104e212c415837988da242a1b9c2d524dd09fe1ea827e86db152c2a4923e86cf0b5496142ed88a60bb216fc45305bd0d86229842c86ab114c21442cb88a60b2a15fc453057d0d36229844e867b114c224433988a6112a06cc47101b10cbe33a80d880ff01fc06c430f89d60362186c4ff01b10c1e2b380d88607158406c430188ca036217ac46301b10bbe22e80d885b7116406c42d588ae0362085c5db02150b3e06986b482cb0f0c0b241c585aa07120cec3b303390abe2a88612826718dc18040558266015214ac85900a906de2ed81b683d707540f5425b8782188a129c1070529086e31b844c842707b45f0858284234d2416d87be841707b4a79858281af073c06b41f58a96152491241df859e168a0e5c48b025a140c0e941c5860e34ca0dfccb3182632fc0b48cb4816b11ac05a86c5166501461d5805115fd06be65b8ba3025632720d3c1a70d86190a0d4cc550fba32220ccc4f501b1064e3f78210829b111c06c40a9815214aa096c48d0436036208dc1f501b10296052801080ab0154008c097002103c6078801681b305340c98e01029a064c3e78dff023605340c9825303322d3c09681bf293e344c09c80ad038e03642c28c4903523a946fa4199832605341298199038e31220ccc193029a2d3c0d781c5109a06646fa41c5823604b40a6819310561abc12988590f9e37fa0d2c0af1109064e0e78192833305340698c48829b1f740d2412d839a064a08dc7d5025a046c6fe412d839e066206cc1cd0fba073c0e38c49037e16ec42c81cf03be36246f98df905c216cc06c883f070e212c0d48473029232c406f84751a2503660df83c3031a16ec2eb81a50f5a04b41b2949f01c21a5c28781d10396138c3ee8a691be6344c0ef85b311c611d433e891902e2124441f80d9067a00b44258bdf029a11ca0d2c1a5038e082c7008c61012e2db40df83e5038a393c2c087e9015a39a45058d2a8417073c0d241c5838a390a0efc1cf169d07462c48b3a83970c345d841c587ca06bc3f48097037e0efc6d2882b03961f7445380a5038a16ec3ec8d9d084a333a0e5c7ef07ca38fc0e581bf077e2c3c72541cb839a06620e2ce4118be2dac5878e4c837f2f9c10581cf0fba2f2a0d4c1a91b82073c15741a98fba375a0c9c0a50325035e0e580a500230c3c00881c501ad00460df82ef04b6077c0e881a900220bd20efc54103bd06fe12d81a906060bd43e781bf1416084a181c1d103520a14008c01107ee2ae41e983028427084c43081de856b0e6415a40a381460eda196c54b243906163018184860f093418384ec861b09341868b05015a2f72195c7af06530bdc163c7e90fba2e4215dc2bb058e2d6a193c299093e02b45e6430d85322c1217bcb5d0f9e2d7a163c7dd171d0aee3f787d516bd0a6605780b1008d06ae29381aa85271aac1b6428f808651ba141c7d518b109d63ee8c8a84b31f3c70741378fd23a0a05ec0bd026e33ea073c29301ce325c3618ce481cf039c3608c9a844b0894852919504464612112c259213e089484e4259846218a2123ca0b0185086e22e821a846f01d412b421b88ca1722108c7dd181507e63ee8c0c83cb15242a5923883c7) (ReplayFast.packedGroup 6 0x6041b3809b0ab2061c0e380d70a8a002c3ad8f2702b105fe0ff817e82b34cac0bb82d505ea018495292d7245a1974089831d067a0564161883b050a5102005c17b013615640c381c701ae105c005833726560d6220bc09118da01b41acc17705aa0bd495292d7245a0c741ac8793169603746ef438d801a0054048436785aa0bd48f9432587360dea12cc2811b46037459e4109821231520ffc7e904b107460ff81d1204605f41d241d192260e6c0e8855283ff05d41d241a18b5e068429640c98736105c064842906ce035c1c6832501ae0d9c15d80d706ce10a4064838d083a07fc3f08e18883b1a5c2148379012e035c064816917b50de60d288c5119a212c4248378871b382c5ad8e1702d238d209bc137002213cc701413789f6139c5a941099c162d6c5eb81091c2d03262148367012e10740ff813701920f941df8b0f0fd20e32216c0d70575108e1cd841686cf071c06b839b07fe04341b3841d07360ffc06b80970846303471b83e5077e3a7458784171d0d108e1b3841d07360ffc06b837b060a1f742118e0c86cf1f3c3f4839b06f60c1406b83670852107404b85c71b923a9470d442987360ffc0e380d70219108e0b48e18883b0e6c1ff841b81ae0ca220cd167213608c489e4417860a0dea15ac2b519a9050e17a82ef25f9029631a81430f45026604c80a4839f073c052416382c602921e7c3cf01490e8e1d180a4882b22e4052421984320292106c20d0149072e0e580a488274d340524411a3120292207c5c10149101e9ee80a48197032c05241d183a2029209cc139014907fe0ff80a48107020c05243ff89720292077c0ef01490ff6a2180a487ef12240524335866a02921fac8530149016602c80a487df21bc05243e3a7ee02921eed40901490f66a1180a487a3232c052439b8bbe02921ccc5e10149071e0e380a486ff140c052437b8be202921afc5ef01490d562f680a4869f16f405243438b760292182c5b9014909d618280a4816702cc57641bf837e2c32086c2750219066618681990021046e245811a852705041178221243103461e880d11ddd099630c80a483f700a42708221045a433a050d169122e04b2043c857010d0266050809926a9077e91086eb2445070e708826516aa0f6c2dd8a0b2692381434b8e2303862f440d288cd10920b840ef8d8e8387099450581fb03860a020fdce2316aa05a470241cd83f607320efc29503bd07365aa828107e609940e68bd1015a160470841fb838e09920efc7d51c3d073e28d821882ff38343ee8e8682bf077c0bf815e81370a4c2858293039e026c15e816f03f615643b18507069e030a149c0d7014a177c1bf85f084bb0c34187835e83fb14ec74e409b814a05bc2ef92ff05260af40b781fd06de52fca8994350ab2026c08d41fd85260af40b781892966046c0fe825d0ab107f62ef86350ab215543b081fd0b120842149c35502de177c0c385550b3215643b1876111720dec15e83d905264d24108839b073219041a18d6926890f660b785df06f6141c2f8435582de22e415e86bd02de15643b083550dca177c2f882bd0a0e0f64149934a87b3073c06141f18a9e2ca2008c01116ee1f745a8416382c608620f1c62503e1077e0f192688147028c0ef43d38962013429885f4879f16e441143cd9b761fbc6cb43ab875634121dbce1f0fd23aaa1dac5b701490ece16a830121ed01e601d807887631f7474d43af8a9248f213ac7e904e904360868c5885071f7460e41a983521fbc14143ada41242ec111921887571a846c543a9860243f21cec2f507390e8e2ef871504310e761809108871b1fbc74c40a38146168a1c4c30105aa43ea1c2c2f525f504de3f7813686ff0d9c05285bb01850d9e3af816f0d1d0d562c4816f0b0e15521a7c29328850d2e18082d521bd0cf617a836683cf079c014410382064b3219cc54909510b2e2a482ca866f357c11c42cb8a9645e2155c69703490aa62a59176842f0bd48b241d385ea0bbc8d8417785aa0bd48d7411785ea0b548b140e584e6051a01ac2d52201001600282de805300d401490be806b0aa401a848124aa193c0e980e5240205dc927879505be23649ea811682ef0e74072c2a9006a12040e98065042d00d601a817701c9092e033834c82ef196432e925d248220f49af40e5855205dc92881d3000605ec900868d117e4ddc072411783a605dc00182a9067a0d3426b84d500ce45f492c924105564df2072c1170113149c176403583a60aa401a91350112039419c88be81cb074c0bb800305521a3419e920109ae092c8be4089855205dc92884850006196432e925d248201b40dd93a1030205ec07283fb067647348be807b163e149c26b80891d1500d692882a903a600d40bb800309460b2c293811685970cdc16542bf857e0cde9a0835482ef0aa4241847f24aa49440c3924f05f2473419b82a9090649540c3924f0f2a11fc928864f05f247340bb920105be01941c44339a6ee0b7a19bc54b02ee4802154c2a905de1b2a154c2f524aa0b5492885fb026616fc1778003096204bc1d48fc3041a074c105420d8bbe1f4a0e9c54b06fd045e0c091cc80530c041c28029022e152c0e99200822f016c10b8029070a045c0e9cd5f2482089c1a74117866e494423e80a5039e0e8c0f6402b8c9e1e241c64029822e00a40c1924e8053)) (q (ReplayFast.packedGroup 6 0x71c37181f316360ca415d8295141608d45a082c503ce2ca20f9c1bd18b2386c06e83410bb6404c4128dc91096026c0da854d03d906f63f787e903560a140d9c3051d3a339474d8295141608d46d482c503ce34da0d5c305191230746458295141608d461d82c503ce30a20afceaf0fd2388a0abce1b1a462f6c2a78e0e828715242a59130826f19041ee949503622174267941e826b1a5c1bc413382f60bfa08fc1c715ed02ce193801101662c7207dc2ef042d03a617783012129039e1b88b43161a0d4c59b40e381c60d8c1ab8b4a81c72d6c1ad8b4281b703ec575409f9976306c6708bab19ae2c5c1df80328017027c273800a813f035c09b87dd16fe13ec738402381ae008c186830f00cb027c3ee8b52804705ec1d281ed0672008c33080790cca1b7c0a1402383da0ce40c0802301b604a403240db808604cc071941480cb036c0f683390ede06040c38023038e010c21c84d306ca04d40128fe100ca0fa412b86d300da03348b9885d0e3e0bc2011c0db038e07b419c8043289e131431e9365023e04a43b78025010a04d434882a9283a008c03685790d020b1407481430566039a094c5150de6103a08fc30507d219dc144875281b7010c0de815708821c9406d40e3a6620e140a186d900f3152c919406f9c361f3c70c406185ea42ca02fc39b00f1012e16282b9058500c6180803105de4412018c30107120e7431b803100c21dc43ce879b2226017c02586f10cb2152423485f52192013431790b50a520ba4389890d1fa22454a58911080c31a141ce404b876a017c19a8549041500fe5e287dd177900c6283803f1de60e241ce8355035601bc8888189038e025c06b90b506be519c84c84b10b46012c01f8ef30b4600c432a80e308d217d415790c9052e017c0ea90a70a92018426f809508a22fdc74681291175038e3e9815f0416053470d87e91d39012e08f8637007e1f2402f8661055e154437c825308761dbc02580e280df0e24037839c83570f4c10d418b9a0e0dea0b8cd190fba34f20b1c30105ea438a0afc7af0a5e1efa0aac69d1c1d045616a83a882270d0c9a441118fd21f7474e40b79c361f5470b40938d6e1acc13080b6811315242a59230810b0e340e39312810300e40bd83f5010219849f9408181ae4d84182837b0736019e0fa81ec80cb025c377403985de0eca00cca0b0589002603586110121001e00c80070602198c32f8661007200d40c3800102f6035c0f682ff00ca08840ae8115001101962a5921a800f0c040038661003200d47b8800101ae0b1417881ed0c360c0c0e187dd19d900e616a92f88033001c28380070602197c33084bb003244647b88043026602441b2800100d6160c2a583ae803312ec004c6db00bd001e177866106020b5488392f102663cf43428335042601ac19c400585ea0b5496b40038662531405f83ce8003006401c800702f610540998043030e06040e385450002000c0338c6d08d223c418882f5232a492495782e30a520962001d1bf23c201941ca82f4800300640bd8007043214642ce859b0ab2105409981cf0086061c0c080d70a8a03f403681551e5e0cfc048947b00460c5c15e82450192024c3c88311000a1e5432782df11b24f541a6800100ca00240d980030dce482a004d1bd010a4722002c545000a47ec8ea878d05ca36f43ee8d94800b0024904927f00ca044c3c6800480130b8c00492370f1a14a46d6400980ca044c0ea8037001100660bd8007003200e4003817b082a04cc0c3809b02aa0bd494d403982f6001c10c8589082a04cc02181870302035c01c806705ea513c23488f123d24b9493192e906221ea43df82e90f6e0f32033c17b0032001a01cc65d00ce05ec00384150266073c0c080d70a8a00e423f82a7069a032445f88c3062a4ddc41c82df0f1a1e54040831d04be52e411091e523f6475439681f302c5020623f8415026648dc3968163017e0b149114039800e05ec20a81330086061c0c081c70a8a026c17a8c6d08d223c41888039238e482491b82e3044210ba01cc31104120c7401c822102be062c8ea4039863a354c5858c11195a03748b8401988fe0e92005c4f30021001e0bd818101ae1514005808d011e07fc0448019010200e429382ed11b6234c1b086310c3a17cc46c93d51ec206ac1a6800700ca225490482d9040902062a28081238e1e4c03282df11b24f541a686550cba47e48f0933923c902062a2879505be236446f93d511fa0204327834d00c201948e0916b237e0a7c16140198112002c0ff817b0302151400c91f3238a1e4c032838e8033022400581ff02f6151400c922d0f26044c0328005062e0c740aa92a48033022400585450f2a0b7c46d88d927024f54930808f011a05ec10c859d0ab2035c2a2864f069a01840338065242e48148ba8239067e3e0c19d82150222006415e83fd0185022600581ff090a0dfc271817b039e0a9c04981870302025c0e380d700ee1514044878f05be042446c82bd27aa05540b881ab244e193c032834c82e3477c328824a81134b5c8f492290a4e00e4044811300ca236c470880511a617dc1b0410982120a1c57f8b9b02e231a2143c2bb07ca0a1c7848e6e850f0a145fa8171877e05c2142c3e51e1107fe0bd800b043216241cd848306f5002e0bd8559050e002a0acc2f505de0b54976400b82f6) (q (ReplayFast.packedGroup 6 0x8c01381ed006e00ec0e385f500920a5c074803502fa0ce4165830f0202019201ac005004600dc34280270c6e1a0433180d70bea013430481c7031207ec0e0861100320b0c1078736804f00ec01b83050192017c4828049099d008e00280d706fe45cc3428023022a009c01a81ed00be026c0b6854302ea05f439c81fb014a0064340815f0f92001a01ac00500460dfc01d805d006a00141bf802300ba45cc08a80d703cd017606b807f029a2d4c021c7dd16fd009e1bf917300460454342803b01ae15640f6815d0112009c3ce81830a7e010c3e481e700fe0c0c5c1404381b200d2013c0d70ab207b41bf82ff045a079c01a402386fe00ec06b86370d02198c011855903da009c0fd803d8a92001a013c37f0076008c2ac80d703da18dc3408663097600c425e91730d0a138c1bb879d038e0ff41b68027058a077402580d5065204343db807f0bae031c23c83e51b8d009e06b855900cd008e0be837f0c6e1a0433184bb096212f434280d7060a1dfc0fd8019058a0d540ba827d03821fec1d081d6800b0014011812d097a046a011c17b01ae00040f68187000a00f40e38fe1004601b4048837f090a01ec21984c5004e0bfc3348f2f05fa009413393390309009e03680d7000207b4117818503ca0b1499c86690bf9008e0a080430045001606b80610002061c0f68005004e05ec0a08043845e08a48ec402781ae01840c3800103da05ec011c0230a960a4a011c54b241100160308185000a0dfc242843300c2035c00081ed030e0b0c162829f013e01ec3348023045e04ca011c0d7000207b40bd81e4800b01840c081870002035c24d80bd065e008c0368091001e009c0218117000a05641b3837309c60b8c0ea824505860b140e39339053e09341f48177012a02e440c881f00ba216c0fb843f0c3a48b401282150c19008e05e832f01ae0cac030800103da061c0f482c3058a03440bd814101b601e4011825d01e2038a06dc061030e0344021817b18da07a4197835501f5034600280db045e08a416d9244817b01841c680d7000207b40bd81c7262602f42718355065e079412280fb00da0344a3d817681f7035c1628a0b00c200040f6815b03ca06040c383050282036c09784b10ff609f40ee839f05a6012c0eb86650f521daa06dc37304420b5495240d181ae0b14161823f000207b40c0818700da0c6c62e866928f60fa401286770d9e00141b383730eca191c39282e30606096205ec18702b203ec0e9807b0086040462e84dc80c3035c096837f023612ec0b182c504fa0f6c03082c3054200c4197841b00fe1b6c8854061825a0dfc08d84bb0062035c18082f5218e425c1288163058a09f41ea83db01a2035c096837f06020bd48638097098e02f42a3811b09620c142c1839b041a026c0eb83810c0e1dc41738061009a13da068c2f5098e152c0be83ac817b03440cd83c504463fca04fc305004a19dc1b54087860a124c98381d90825016e2c980ca80ab09ac13483d880a700941f482028073091c1624037890e00e2016c0d702fd00ae01b802d030a016c0e3802b0cda058c096837f02360d7c02a84c100a501560b6816f01ae0e8ca739367126a144c28c85ff0c12030c22282110d6e0a5c11f82b4806f00b40c2805b038e035c01580970cda058c096837f09c6046c0c48415039e0a3c0d38147298a015401480370179016e06b802b012e00b40c2866d02c604b41bf84e30236071c0be8415298a00a401b805381ae025c3c786df013d00de118878f021100ae01b817d030a19b408d803706fa03ac01481630ee200b4312854505be237c47e805b046209dc15e85590f3208e487380530055016e3278f10806f025c0168771030a19b40b1812d06fe046c3d387a90eb6069c6af835f098200dc09c829b298a033c06d8029043e424201bc0d705e100b60c2866d02c604b41bf811b005a013c075803706fa507c3d44037806e0614336811b025a00b41f780eb11ce035c05e4037830a19b408d812d005a0fbc075864501ae07b401b822b0466035c0f681850a96152402d808703ea05f49604087827e04a46af8669031200941be836f200d016e0c285eb098100de0c2854b0a9242dc874817d1abe1302016c0d703da19b40c28029005a09dc118854b0a9242dc6af90e8805b00a40ef824d0c4a035c0f681850cda058c2a5802d216e016c0f188eb006e42bc0bc81cb1082437202dc64f270223e43c78f10805b00b402d808711d5077e04b8029030a19b40b1812d06fe033c06d90910f1e087a0c2c0d7000207b40bd8245030a138c2a581de848b061c06b817b000207b4196817b0302061412280d7000207b41eb826105f2152c9114245848a035c23f817b000213940f64245830a035c00081ed05ea152c0bd9222830b035c125818505de05ec0fa82dd09c906160bd8481048a120c2a281f5050a19ec0c2428584c213940fa86610cfe1dc4005852709360c141fa80cb0b26132c0ec8029006e0afa130c54b243d097e24080230d09092e00081ec848b035c0c0800103da05ec1eb421b875a153488792b104464a0210bc09701ae06fc3ee8249175a336c60e84af19c9084e0c383488417035c104c7cf0fba3862102cd49015a302a0ffc3e507cd069e1bf847f0c0901463698051034e42a48d591bb0ef6465a0f9cc6b015e2e7a0f3c3050f92) (ReplayFast.packedGroup 6 0x14c68b805906ca38442528055107e1b6c425892f177e1f2a02cc09700761f745e7804f0412014c68b80ad0b0e164434b80551c221c8429e85390302016407084bb0ab603a202cc721052a363404b8bcf0b223ccc02484fd1969015604b803b0fba2f3c027820900a6345c05682951b1a16bc12d8cb480a70a546c6839b012e2f3c0f685870536186c0a2821d0d4e070c1c383031b86014633c8652809f009c3ee8e1680770fcc4858851126e172c360804f0f9500261628009030a00ec0b1404f873615240f6404d9ab6386c025c35528250126008809702fe2f340e38c4b1c1e0fcc70180d30faa16044268e0b064e20ac14a861b0116362a020c0070f51004e1a18234800f004c00381870259001e0c380d70026141c0208a0b000d0106009811b00920fbc28384bd00810126009811b0a0e12f4258830508760df42ea804180c20bc2017c02f06d100f65a187dd169900e60af87dd0071004e3cd871901ae1e74012801302fa00f400181990a0e0ce201ec01305e20f8c00440398f9e388201bc719006b000c178402f8fd207e2013c7710fde02da011c4b1004500960be855880471bd432085a30a5e148a010c2f506023bb200ccaed02562cda00bc2f501ae07b416a854b245a05ec08d401383da01642c14009858a07d2003c2c502c500161bf842280070014003837f038e000c2428037010e18e44508671032a00941fc801700aa4f5c1594003800e0dfc002802f0c8a013c075833100060904004809f002604b40008187030202340ca83230aae005c00c80f101fa19943b482b300b604da00cc33101d60f5400b802f26360614152937b0cd5005e06b82c30309004e00380050c8a0cc400180eb009e00bc240801301e20062009c0d7000a19141988007000600241bf809f01d619e40e886630cc2197c24080130096049c38180b501524b4a009c0d7000e0dfc18281c7000a002420080130362062a004c003000e001419880eb009e19141bf81c701ae217400b8185025a0024200801986fe0dbc36980530d8e198c1a4816102d6095a004c00706fe0014322885d002e061409680eb009e1b4c0048053059a0dbc363862a8013005c003837f01420014322885d01ae061409683310006090407582d90862013c18281c700121b4c060805303da1b1c33c817d00a201742a4840d0ac6468c0818b44802f001419882630c8a217400180eb060a001c1bf802f01ae03c400b8a93018a01cc0044017800a191442e800706fe004c0c2812c80270e9c002802f01d60cc407880030482013c182800706fe035c24080090812030415981ed04f64bac3b8837d00ba004c96082272529002619281ed0d2607d2001c0070862001419880eb009e19141bf81c7005e035c9ce80f9002e08fc004812d00e2006400180f5265200840f78023055a014c363828d00cd008e04b82b104f60df40c480e503b63b72010c23f060a133c13f85a1054609cc17984428033001c1bf80050662002409680d70cee1ac433c80c280130c14003837f038e00140468fe126ea133c0d88184800f001400482fb0032046c31c86810696046c8b9811501ae001a004c0050012009c01b8159004621a48b9868511420724159802106e9009e00c800480130014004801981d611a419884c901ae030c30b80f68013001406b80230012009c08d81150c72481c34082b3000f001c00c832900fe079a013c0d700ee000443481ed05660b145058027007a4eaa013c1c709c605dc06b8329021a037410581bd1c3500260049173023600040c3802719ba1e9a013c0d700720612004c023000a035c04d81ed001245cc08d8041030e060404880cd00d60fc4162949514161ea429f830706060eda011c0d7058606141a5400987f6002408d886900960aca004c639240e012c0934005800a008c0c380090cc6009c34280a50d01009e0118005001206ec0e3806d1e7a198c0c080d706fe023c0128027058a19dc12b86cd0a41009e0c280228013008c0048184804b0264989400980460014012837f010a0dfc8b9802705ba035c161800103da071c02583fb00120b54044402781ae0b1425e812f00d207740254025806a0094330825f038e035c16282c3000207b40c08187004e09c41378413092a4c4c0bd831f0596084c19c82ff02860c2c08080e6804f071c06b82c50586060436684cd1fc202fc040817b063e048c153402581ae0b1401380250cee18dc1fa4035851601f41fa40278c02182424983e90d5251f403e84108047001406b83050046071c01b8637004e10d406583250b2a165c0f6804d0cf219c4024879b0ede00d40fd82c3058a0fec0c883e9013e005ca318437023a08da01ac79b1abe00d4014832d045a152c85b4049800a009c011804d0ce2035c182832503da012401a81f502fa00a402e822d0a924b0202ec54921d1012601180d7060a0c940f6805d009207ea02ec02301ae0c14013832503da001402686710cf2032c2cb8595006e10d41328637038e0b0c16282fd07d2282c04f8677054a10dc13680bf021a01740be863280bb035c19482cb00ea0374189873706da08240fe404d81ae00e401b86370cfe198401b863728ee19fc06b81fb01da07b4024c17d03e900d606b82c3058a0a841f44027800a008c01380370c6e1a043318685006a0bbc17540358f3a0fda013c0d7000a)))) (q (q (ReplayFast.packedGroup 6 0x28402040ab8fba1fa404f807d1d39028e06b80118186035c0e38011035202dc03e85db01b6002c04b80ab0145004650581a901b602dc0458011012e0322008c7dd012e00445eb40b7876202da06dc3e507e638d206ac3c700fe03441848094815702ac0c987dd00f23a1203ac07901224c2403a4085810a356a069cd19039a388a05dc7cf1b2d02163e78d5880ab021489680ba807b09d401e850d092601ca002c055000903463168004819b07cc00240cb9e120012064c2050009031e10b8004818b0de400240c1832e001201dc03b07fd02fe1278004817b0a6400240bb834a001205cc03b033902d60cf8004816302ec00240af82160012056c03b09ed02ae3568004815303fc002406380c60012052cd510009028e15b8004814305a4002409f84aa0012019c033000902661708004812b0d14002409380760412048cda50009023e01d8ba8811b059c002408b8b020012044c40b0009021e2528004810b0ccc0024083807615fa040c03b124501fe056800480fb0374002407b8162001203cc0af000901d6087800480e700ec2d1407192320012035c4f30009010e01d837a8083055471b4011800a02b410287dd1a3d001602080d7023e025c02080d705760ca414a8b37000a004457680710a56010c0358b1d09fa2c32035c04101ae0aec194861b00d5010e038852b01ae0104576804306520aec002801116a61b042a78477163a2d0c028c0ef028a017c353805080e300ec002801101ae010457685b3008617741f982bb06520a5459b813916aa0f2441f892f16a61b0479b81b68087010406b8b5e8083010c02087dd170501063ee82c7012e01c430d804116fd01c620182ba8087010c04b8403057600ec00282c707fe0a5428380710226101c31d870100e603bc35386790ca61f7457a8397168101ce3ee8041800a01040084071858e001400883db0fba01060f88af48047212c45283ba802f00ec18280170082008401140198f2e1a12002c019000a100c15d832900db00ec182814f06ca1c8404184d907fe0e7c3528041000e12cc44d866104a5006604b8005038e00645c18b0308062bd415d8329052a2d0431f8b1a80331f74002c0d7057600ec002852b0032035c06583290b0a01ae1818b54800b001404d801981ae2d7c21680d716a61b045a1801916aa071c57b847703da04e4194401996a61b040e38af7031e17641f687ad012e2bb42d78329052a282c59b8019163a0b241e483c3107e212c497868308e61f2c11e823b02a2052c3a283210e9207ac0b240698076032a033c34301bd01961a18adc80c3035c024405f8686087202cc63b0125014e18284d0809f0f84079404d8076533428e80a2807b00ec2cd8105020d00ee06b8399007600f40d4404b8c360a0201ec3990076043404b8587007a012c3ee8c73173e01346358da50a9e211461488c905560872026c3990076012c3ee810d0f6a1dc40d5401b831a144400d8118809700ec1cd809707322e4c086829518660f0c0c68c590f5a313401e81ed0096312c2d9848f0a9e0ccc60f883f0c361734140404b873200ec626809717260434025803d00760e6c04b8399172604345058c1f015a313462c86c103da16443f2883f125e080461e82070006304a025c03b073607b41cc85910b5e0a040a687211e6500f601d839905ee1f74581403b807600f402582bb009a02ac01e839900960aec02686d301f20d543f794131d35012e0278399007a0b5c2e5813d0372213c404804b16fe02d4213832914160042025c399007a025c36980f900a62fdc0258bba80a700f4029804d87321b4c07c804c80a7014c3b8804f073200f416b85cb027a06e4426882b1b4a01741cc86d301f20e6c0f687e91d3a360c0a6837f2825014e3b8804f073200f416b85cb027a06e4426882b00a6282c6d2805c809f0e6401e813d0da603e416091a106aa1b8c8ce403d8736025c0f685910076013c17b8b7f15ea0aec194829516820164594854f003e004401e820700062c6a02cc04f00760ca415d829516820e6c04b8af503da161c10e829b028a186c3538b83070e00f40288302809f025c01d804f1c36009c5fb83e50fd23a6c74e82951b52016430d8e8d0ae6339202cc03b009e386c3f48e9d004e3a6c14a8da907ca025c5fb8d37015a016402dc1ad19c9016669b8e1b0fd2009c35081b31ce1013e04b803b0b960374279805917b6013c69180ad078e15ea027c097007601645ed8587009e383c1bc86970d3a087471b404f80b203741cd803b03da172c50580c31c6e017c02788ed036a0b3c1ef814906ee0d1c02d404f8736025c5ed83cb03da213441586bb009e053202fc0590076282c71b80c30736025c5ed81ed0b96165407883d51b92054c1f58533024a0b4402dc003197d016606e803b0b2a0f946a887e90fde2134425882b114a016c02c83bf04aa0174505805f01e237c409d82f080bf1fbc02c825500ba282c3f48421084a0bc202ece8502fe0a5430d84b51b41016604b802f00b2064a02dc3e5012e00ec6a8884b114a16043f787e9038a081402a802f00b30a5401f8425175901566a8884b114a213441583e50c5a352c14a8d0d07760f2468885851a79014e04b8bdb1c360bdc2c38a0b043a04d4707403b80761f7417b404f86fe128201dc03b009e0fcc1cd809703da172c3ee8209179e) (q (ReplayFast.packedGroup 5 0x163c2d283b5005a00bc01c818d00f2144400285d3091e00240098119002e1eb405d889d11c624cc46886a1011a021400c8d210d82078433940198686022401640179c6e01043d588e28027174c288883f109217e414887ad1c6d00261a180d7000600b4005834f005e001405f807d000f071c0864003800e000c03480d7006d001e0018069000e035c9e28034800b0444037400389b2282c3d780010a8a01a4182804301ae01b4001817b002e0b1438c834b0a46020a001c0d71416000403480088003000404b80a3002601a400380ab09b2035c0f68139052a1ebc1a180228003028c009806901ae07b405580010272001404b800709b20a541a181890042023c00181af0031008603480070f4e0084014401981ae07b40558001002601a4505803b003200c425d82c50695006605180d703da02ac000801300d2001c0c48149038e282c09c800501a6025c26c803b09c60d0c34b811307fa0ee41cf8701003200f4482850f004a029c029841f0bea0fbc14b803f008a011c5c9825100fa45b2022c5af03464c74296403f979e01fc68b4025807e02bc0128bce807f0f44012c1a101b202d2002c097004a028c0098069000e02ac26c8a0b01ae07b409c82950f5e1ed41a181c701360014011c17504321664056828f008a014c352850d0ab100163ee803f000a2e7c5e48023014900160348007000a0a046148c470256013c1a88f78807f1f7406b803f000a30ea014c5510079009605580131416028c03480d703da04e414a87dd17ee34dc6d48e8d010e20ac45383bb01363782009c0a301560a540128065012e004c3ee8e7117ee34dc6d484fd19c9004e0128065012e028c05581c701ae0a5402480cf0fba0714009818301ae0b148a4840506ba022c1414013852a035c04982c50056004c014914f05d20b8c8a9879d2291024e06b82c5224d012601f87dd1a1a153c6d04025814602ac06b81ed02720a54012869729aa017c059815707561eb402486a11a2e011c0b885d90126123c0c681190b5e143ca154025814602ac01d850701ae07b401281c70146035c05b8d171c0602ac14a8d8d012e2f3c27e81be816f035c05b8065012e055a032c0a301ae07b4055803b0a0e009602f86a701de05140328024816f028c055803b0a0e035c0f680930a3202dc02f86a701de0514012c6710eb6009437640b78126143c05180ab0076138c06b81ed02720a540e380490bb21eb4050848f18660a0460f85ad00f60f04471839307160e440984093814602ac06b81ed00c2028404980ef038e307c2a783d08157028c05580d703da023c01a40ab81ae071c0868097005e00b4055806f018a) (ReplayFast.packedGroup 4 0x2fbc06b8c6b08560294068884d1a6620ac02e4007800a0a543ee8097000e0d9430d8697077a02f402a81c7173e0f940454007812e1f7400282950002001c1fe83e30d2e0ef402a8bfb008e144405881c7173d001e04b87dd000a0a540008007077a071c0058bfb173e011c28880b08017027c2a7807d1851001e002805f012e004c13586a707b603bc3ee80030012010c283800b038e0144124800700ee01d40658b9e800f1a5c00481c70006010c28380c700ae035c1618679000a1c5c00382950f5e00042a2800f048654240068015003a1a240b9804d053a0a9400b400f8d2e00240e38003018e015c00287af00e600240e380030086141c33c80050e2e001c14a87af01ae00042a2859d0a3a0484040800f273a01643448401053a0a940638017844a086c03e86df019a1062009c0030012010c283800501de19e438b8007001600042a280130a3a071c122939d005602a2009c00300c6002400283db00be1c5c00382950f5e02e403982792a120034a4a4007800a1ebc0048043000600042a2898f019e147402f86b9013a018c03940058006035c01680050026025c0178091107e212c05280068027035c0098097005d004e001802d01ae001400983cb0d3a0152009c0d7000600b40028e370142001a004c0030016035c0008343069e))) (q (ReplayFast.packedGroup 3 0x1fbc3ea809717b5001600080d7004d000e3b8800181ae004404b80070006035c0008e0f000a0a546cc800902ae2f6c02f83c30d2e0152000c1c70012001c00282950006035c0308001014230ca000c7ad000200242e98007000a000c06b809700c202845c980c10a9e006c0258c1e8013001c00282950006035c0008e031c3636340e38c4d012e2f3c03c85b3013220fc4258473063205246e180671a2e06fc350825a800f071c00580070fba002469b86a100f6001414a8da903fe016a004c0070fba001414a8da90006002402185070002071c639801f00a23782005c00700061f747384007838e000c00387dd012e) (q (ReplayFast.packedGroup 1 0x4001800500d6035c003807d0bb61f5400480610186282c691807f01aa01c404a86db10190026003800500f2031436d80330706022a003c0d70002) (ReplayFast.packedGroup 0 0x1c70006035c0d480010fde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37133 : (runProg 6 (evenMask 217) (s37133,get4 s37133 0) p37133).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h35 h44 h56 h64 h72 h76 h80 h84 h99 h103 h108 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s37133 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z6442,(R u1 Z3 1)⟩,⟨(R Z931 u84 84),Z4330,(R Z7308 u24 24),(R Z931 u84 84)⟩,⟨(R Z1604 u127 127),(R Z5182 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),(R Z5716 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3564,Z6683,(R Z162 u12 12)⟩,⟨Z1146,Z4548,Z7555,Z1146⟩,⟨Z1860,Z5304,Z1860,Z1860⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z5810 u127 127),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z357,Z3821,Z6846,Z357⟩,⟨Z1349,(R Z4782 u72 72),Z7835,Z1349⟩,⟨(R u56 Z2050 56),Z5426,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2946,Z6030,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4150,Z7085,(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1461 u84 84),(R Z4884 u72 72),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2304 45),(R Z5585 u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u44 Z3062 44),Z6204,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,(R Z6484 u24 24),(R u65 Z30 65)⟩,⟨Z991,Z4386,(R Z7335 u24 24),Z991⟩,⟨Z1723,Z5213,Z1723,Z1723⟩,⟨(R u49 Z2524 49),Z5736,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3596,(R Z6736 u24 24),(R u65 Z233 65)⟩,⟨Z1181,Z4614,Z7585,Z1181⟩,⟨Z1936,(R Z5343 u84 84),Z1936,Z1936⟩,⟨(R u56 Z2750 56),Z5841,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z452 65),Z3866,Z6893,(R u65 Z452 65)⟩,⟨Z1370,(R Z4804 u72 72),Z1370,Z1370⟩,⟨(R u44 Z2138 44),Z5462,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2984,Z6072,Z2984,Z2984⟩⟩,⟨⟨(R Z693 u16 16),Z4198,(R Z7114 u24 24),(R Z693 u16 16)⟩,⟨(R u93 Z1488 93),(R Z5073 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R Z5624 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3100 u128 128),Z6250,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,Z6540,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4446,(R Z7489 u24 24),(R u93 Z1076 93)⟩,⟨Z1761,Z5252,Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z5759,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z290,Z3649,Z6795,Z290⟩,⟨(R (R Z1251 u72 72) u120 120),Z4656,(R Z7641 u24 24),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1967,(R Z5373 u84 84),Z1967,Z1967⟩,⟨(R u56 Z2795 56),(R Z5868 u127 127),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z502,(R (R Z3988 u72 72) u84 84),(R Z6959 u24 24),Z502⟩,⟨Z1406,(R (R Z4837 u72 72) u127 127),Z1406,Z1406⟩,⟨Z2187,(R Z5498 u127 127),Z2187,Z2187⟩,⟨Z3006,Z6115,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4246,(R Z7176 u24 24),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1505 29),Z5121,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z5653,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3206 u128 128),(R Z6353 u24 24),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3500,Z6620,(R u35 (R u1 Z101 1) 35)⟩,⟨Z1125,Z4496,Z7514,Z1125⟩,⟨(R u35 Z1825 35),(R Z5276 u127 127),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2603 113),Z5781,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,Z3732,(R Z6821 u24 24),Z314⟩,⟨Z1316,(R Z4726 u127 127),Z7706,Z1316⟩,⟨Z2001,(R (R Z5394 u84 84) u103 103),Z2001,Z2001⟩,⟨(R u56 Z2846 56),Z5986,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4032 u72 72),Z6993,(R u76 Z541 76)⟩,⟨Z1428,(R Z4859 u72 72),Z1428,Z1428⟩,⟨(R u44 Z2244 44),Z5549,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3041,Z6156,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4284 u84 84) u103 103),Z7221,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z5150,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R (R Z5686 u103 103) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 (R u56 Z3275 56) 64),(R Z6402 u24 24),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3335,(R Z6452 u24 24),(R (R u1 Z18 1) u33 33)⟩,⟨Z936,Z4342,Z7314,Z936⟩,⟨Z1637,Z5190,Z1637,Z1637⟩,⟨(R u113 Z2511 113),Z5720,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3572,Z6694,(R Z166 u12 12)⟩,⟨Z1164,(R Z4558 u103 103),(R Z7567 u24 24),Z1164⟩,⟨(R Z1867 u99 99),(R Z5311 u127 127),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2681,(R Z5818 u103 103),Z2681,Z2681⟩⟩,⟨⟨(R Z375 u16 16),Z3829,Z6869,(R Z375 u16 16)⟩,⟨Z1353,(R (R Z4786 u72 72) u84 84),Z1353,Z1353⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5437,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2959,Z6038,Z2959,Z2959⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4160 u103 103),Z7092,(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1474 29),(R Z4895 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z5598,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u44 Z3066 44),Z6216,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,Z6496,(R u1 Z36 1)⟩,⟨Z998,Z4404,Z7347,Z998⟩,⟨(R Z1734 u33 33),(R Z5221 u127 127),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2528 49),Z5741,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z249,Z3617,Z6744,Z249⟩,⟨Z1186,(R Z4622 u103 103),Z7594,Z1186⟩,⟨Z1943,(R (R Z5351 u84 84) u127 127),Z1943,Z1943⟩,⟨Z2770,(R Z5846 u127 127),Z2770,Z2770⟩⟩,⟨⟨Z466,Z3875,Z6906,Z466⟩,⟨Z1382,(R (R Z4812 u72 72) u127 127),Z1382,Z1382⟩,⟨(R u44 Z2152 44),Z5468,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2988,Z6084,Z2988,Z2988⟩⟩,⟨⟨(R u80 Z708 80),Z4212,Z7122,(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),(R Z5083 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),(R (R Z5631 u103 103) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6270,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,Z6552,(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),Z4458,Z7495,(R u93 Z1088 93)⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5258,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨Z2575,(R Z5763 u103 103),Z2575,Z2575⟩⟩,⟨⟨(R Z294 u72 72),Z3675,Z6801,(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),(R Z4670 u127 127),(R Z7661 u24 24),(R u29 Z1255 29)⟩,⟨Z1971,(R Z5377 u84 84),Z1971,Z1971⟩,⟨Z2807,Z5956,Z2807,Z2807⟩⟩,⟨⟨Z512,(R Z4002 u72 72),(R Z6971 u24 24),Z512⟩,⟨Z1410,(R Z4844 u72 72),Z1410,Z1410⟩,⟨(R u44 (R u35 Z2197 35) 44),(R Z5507 u127 127),(R u44 (R u35 Z2197 35) 44),(R u44 (R u35 Z2197 35) 44)⟩,⟨Z3017,(R Z6124 u24 24),Z3017,Z3017⟩⟩,⟨⟨(R u80 Z813 80),(R Z4254 u84 84),Z7185,(R u80 Z813 80)⟩,⟨(R u29 Z1509 29),(R Z5137 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),(R Z5662 u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3216 64),Z6358,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,Z6658,(R u65 Z115 65)⟩,⟨Z1133,Z4513,Z7519,Z1133⟩,⟨(R u44 Z1829 44),Z5282,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2616 113),(R Z5788 u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z322,Z3739,(R Z6827 u24 24),Z322⟩,⟨Z1327,(R Z4751 u72 72),Z7720,Z1327⟩,⟨Z2034,(R Z5400 u84 84),Z2034,Z2034⟩,⟨(R u64 (R u56 Z2854 56) 64),Z5998,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4044 u72 72),Z7029,(R u76 Z545 76)⟩,⟨(R Z1438 u12 12),(R Z4863 u72 72),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u44 Z2253 44),(R Z5561 u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3048 u127 127),Z6172,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z895,(R Z4289 u84 84),Z7242,Z895⟩,⟨(R u29 Z1564 29),Z5158,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u44 Z2446 44),Z5699,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z6410,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R Z6464 u24 24),(R u65 Z22 65)⟩,⟨Z962,Z4358,Z7318,Z962⟩,⟨(R u80 Z1644 80),(R Z5196 u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2515 113),(R Z5725 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3582,(R Z6719 u24 24),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1170 u24 24),(R Z4588 u127 127),(R Z7573 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z1880 45),(R (R Z5319 u84 84) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2714 113),(R (R Z5827 u103 103) u127 127),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,Z3847,Z6874,Z406⟩,⟨Z1357,(R (R Z4790 u72 72) u84 84),Z1357,Z1357⟩,⟨(R u45 Z2084 45),(R Z5453 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2969,(R Z6054 u24 24),Z2969,Z2969⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4170,Z7097,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1478 29),(R (R Z4903 u72 72) u127 127),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2318 109),Z5602,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3070 64),Z6224,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,Z6512,(R u1 Z40 1)⟩,⟨Z1005,(R Z4420 u127 127),Z7360,Z1005⟩,⟨Z1749,(R Z5234 u127 127),Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R Z5746 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z263,Z3635,Z6753,Z263⟩,⟨Z1196,(R Z4640 u103 103),Z7621,Z1196⟩,⟨Z1951,(R Z5363 u84 84),Z1951,Z1951⟩,⟨Z2780,Z5854,Z2780,Z2780⟩⟩,⟨⟨(R Z485 u12 12),Z3881,Z6930,(R Z485 u12 12)⟩,⟨Z1391,(R Z4823 u72 72),Z1391,Z1391⟩,⟨Z2171,Z5476,Z2171,Z2171⟩,⟨Z2994,Z6092,Z2994,Z2994⟩⟩,⟨⟨Z741,(R Z4222 u103 103),Z7146,Z741⟩,⟨(R u93 Z1496 93),Z5092,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),(R Z5637 u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6278,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3465,Z6560,Z87⟩,⟨Z1114,Z4470,(R Z7502 u24 24),Z1114⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5262,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u49 Z2579 49),Z5768,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z298,Z3682,Z6807,Z298⟩,⟨(R u93 Z1287 93),(R Z4689 u127 127),(R Z7680 u24 24),(R u93 Z1287 93)⟩,⟨Z1975,(R (R Z5382 u84 84) u103 103),Z1975,Z1975⟩,⟨(R (R Z2836 u103 103) u120 120),Z5966,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z529,(R Z4010 u72 72),(R Z6977 u24 24),Z529⟩,⟨Z1414,(R Z4850 u72 72),Z1414,Z1414⟩,⟨Z2231,(R Z5524 u103 103),Z2231,Z2231⟩,⟨Z3023,Z6132,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4270 u84 84),Z7205,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1529 93),Z5141,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z5667,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3267 64),Z6372,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,Z6666,(R u65 Z126 65)⟩,⟨Z1137,(R Z4522 u103 103),Z7526,Z1137⟩,⟨(R u44 Z1833 44),(R Z5290 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u56 Z2641 56),(R (R Z5795 u103 103) u127 127),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨Z343,Z3765,Z6834,Z343⟩,⟨Z1332,(R (R Z4760 u72 72) u103 103),Z7746,Z1332⟩,⟨Z2039,(R Z5406 u84 84),Z2039,Z2039⟩,⟨(R u49 Z2895 49),Z6010,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z557,Z4124,Z7047,Z557⟩,⟨Z1443,(R Z4869 u72 72),Z1443,Z1443⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5570,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z3052,(R Z6186 u24 24),Z3052,Z3052⟩⟩,⟨⟨Z905,(R Z4306 u84 84),Z7249,Z905⟩,⟨(R u29 Z1568 29),(R Z5166 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z5707 u127 127),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u64 Z3283 64),Z6426,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R Z6476 u24 24),(R u65 Z26 65)⟩,⟨(R Z983 u84 84),(R Z4368 u127 127),Z7326,(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5203 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R Z5730 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,Z6726,(R u65 Z221 65)⟩,⟨Z1175,Z4594,Z7580,Z1175⟩,⟨(R Z1920 u103 103),(R Z5335 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2736 56),(R Z5835 u103 103),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,Z6879,(R u65 Z440 65)⟩,⟨Z1362,(R (R Z4797 u72 72) u84 84),Z1362,Z1362⟩,⟨(R u109 Z2121 109),Z5457,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2975,Z6060,Z2975,Z2975⟩⟩,⟨⟨Z671,(R Z4188 u127 127),Z7104,Z671⟩,⟨(R u93 Z1484 93),Z5068,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R Z5607 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3082,Z6242,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3427,Z6520,(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R Z4438 u103 103),Z7386,(R u29 Z1044 29)⟩,⟨Z1755,Z5244,Z1755,Z1755⟩,⟨(R u113 Z2552 113),(R Z5753 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z270,Z3642,Z6768,Z270⟩,⟨Z1200,Z4649,(R Z7637 u24 24),Z1200⟩,⟨Z1960,(R Z5368 u84 84),Z1960,Z1960⟩,⟨(R Z2784 u120 120),(R Z5861 u127 127),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z497 76),(R Z3978 u72 72),Z6951,(R u76 Z497 76)⟩,⟨Z1400,(R Z4828 u72 72),Z1400,Z1400⟩,⟨(R Z2183 u108 108),Z5488,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2998,Z6106,Z2998,Z2998⟩⟩,⟨⟨(R Z748 u16 16),Z4234,Z7165,(R Z748 u16 16)⟩,⟨Z1500,Z5110,Z1500,Z1500⟩,⟨(R u109 Z2357 109),(R Z5646 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3183,Z6286,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,Z6608,(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),Z4486,(R Z7508 u24 24),(R Z1119 u24 24)⟩,⟨(R u35 Z1821 35),(R Z5267 u127 127),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R Z5773 u127 127),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z305,Z3725,Z6813,Z305⟩,⟨Z1307,Z4704,Z7692,Z1307⟩,⟨Z1986,(R Z5388 u84 84),Z1986,Z1986⟩,⟨(R u56 Z2841 56),Z5978,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4020 u72 72) u103 103),Z6986,(R Z536 u12 12)⟩,⟨Z1420,(R Z4854 u72 72),Z1420,Z1420⟩,⟨(R (R Z2239 u99 99) u108 108),Z5540,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3029,Z6148,Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4277 u84 84),Z7212,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1533 93),Z5146,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2396 45),Z5675,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 Z3271 64),Z6384,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨Z147,Z3538,Z6678,Z147⟩,⟨Z1142,Z4534,Z7542,Z1142⟩,⟨Z1837,(R Z5297 u127 127),Z1837,Z1837⟩,⟨Z2662,Z5802,Z2662,Z2662⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3794,Z6842,(R (R Z350 u72 72) u103 103)⟩,⟨Z1343,(R Z4774 u72 72),Z7764,Z1343⟩,⟨Z2045,(R (R Z5411 u84 84) u127 127),Z2045,Z2045⟩,⟨(R u113 Z2933 113),Z6018,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z594 76),Z4138,Z7066,(R u76 Z594 76)⟩,⟨(R u76 Z1451 76),(R (R Z4877 u72 72) u103 103),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2297 45),Z5578,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6191,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨Z926,Z4314,Z7279,Z926⟩,⟨(R u93 Z1582 93),Z5173,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),Z5711,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3319,Z6434,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,Z6444,(R u1 Z4 1)⟩,⟨(R Z932 u84 84),Z4334,Z7309,(R Z932 u84 84)⟩,⟨Z1606,Z5184,Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z5717 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3566,Z6684,(R Z163 u12 12)⟩,⟨Z1147,(R Z4550 u127 127),Z7557,Z1147⟩,⟨Z1863,Z5305,Z1863,Z1863⟩,⟨(R Z2678 u84 84),Z5814,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z360,Z3823,Z6857,Z360⟩,⟨Z1350,(R (R Z4783 u72 72) u127 127),Z7844,Z1350⟩,⟨Z2067,(R Z5430 u127 127),Z2067,Z2067⟩,⟨Z2947,Z6034,Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4154,Z7087,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1468 29),(R (R Z4888 u72 72) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2310 45),(R Z5586 u127 127),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3063 64),Z6210,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,(R Z6486 u24 24),(R u65 Z31 65)⟩,⟨Z992,(R Z4392 u103 103),(R Z7337 u24 24),Z992⟩,⟨Z1729,Z5216,Z1729,Z1729⟩,⟨(R u49 Z2525 49),(R Z5737 u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,Z6740,(R u65 Z239 65)⟩,⟨Z1182,Z4616,Z7586,Z1182⟩,⟨Z1937,(R Z5345 u84 84),Z1937,Z1937⟩,⟨Z2754,(R Z5842 u127 127),Z2754,Z2754⟩⟩,⟨⟨Z455,Z3868,Z6895,Z455⟩,⟨Z1374,(R (R Z4805 u72 72) u103 103),Z1374,Z1374⟩,⟨(R u44 Z2140 44),(R Z5463 u127 127),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2985,Z6078,Z2985,Z2985⟩⟩,⟨⟨(R Z694 u16 16),Z4202,(R Z7116 u24 24),(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),(R Z5077 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R Z5625 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6252,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,Z6546,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4448,Z7490,(R u93 Z1077 93)⟩,⟨Z1762,Z5253,Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R Z5760 u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z291,Z3651,Z6796,Z291⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4662,(R Z7646 u24 24),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1968,(R (R Z5374 u84 84) u103 103),Z1968,Z1968⟩,⟨(R u56 Z2796 56),(R Z5872 u127 127),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z504,(R Z3990 u72 72),Z6960,Z504⟩,⟨Z1407,(R Z4838 u72 72),Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z5500,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3009,Z6118,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z807 80),Z4248,Z7177,(R u80 Z807 80)⟩,⟨(R u29 Z1506 29),Z5122,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),(R Z5655 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3207 u128 128),(R Z6354 u24 24),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3503,Z6624,(R u1 Z102 1)⟩,⟨Z1127,Z4502,Z7516,Z1127⟩,⟨(R u44 (R u35 Z1826 35) 44),(R Z5277 u103 103),(R u44 (R u35 Z1826 35) 44),(R u44 (R u35 Z1826 35) 44)⟩,⟨(R u113 Z2605 113),(R Z5782 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z315,Z3733,(R Z6823 u24 24),Z315⟩,⟨Z1321,(R Z4728 u127 127),Z7708,Z1321⟩,⟨Z2030,(R (R Z5395 u84 84) u103 103),Z2030,Z2030⟩,⟨(R u64 (R u56 Z2848 56) 64),Z5988,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4038 u72 72),Z6995,(R u76 Z542 76)⟩,⟨Z1431,(R (R Z4860 u72 72) u103 103),Z1431,Z1431⟩,⟨(R u44 Z2245 44),(R Z5550 u127 127),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3045,Z6158,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4285 u84 84),(R Z7227 u24 24),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),Z5151,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z5688,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3276 64),(R Z6404 u24 24),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3337,(R Z6454 u24 24),(R u65 Z19 65)⟩,⟨Z941,Z4345,Z7315,Z941⟩,⟨(R u80 Z1638 80),(R Z5191 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2512 113),Z5722,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3574,Z6696,(R Z167 u12 12)⟩,⟨Z1165,(R Z4560 u103 103),(R Z7568 u24 24),Z1165⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5312 u127 127),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u49 Z2682 49),(R Z5820 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3830,Z6870,(R (R Z377 u16 16) u24 24)⟩,⟨Z1354,(R (R Z4787 u72 72) u84 84),Z1354,Z1354⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5438,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2962,Z6046,Z2962,Z2962⟩⟩,⟨⟨Z618,Z4162,Z7093,Z618⟩,⟨(R u29 Z1475 29),(R Z4896 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),Z5599,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3067,Z6218,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,Z6502,(R u1 Z37 1)⟩,⟨Z999,Z4410,Z7351,Z999⟩,⟨(R Z1735 u33 33),(R Z5227 u103 103),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2529 49),(R Z5742 u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z255,Z3620,Z6750,Z255⟩,⟨Z1193,(R Z4624 u103 103),Z7606,Z1193⟩,⟨Z1945,(R Z5354 u84 84),Z1945,Z1945⟩,⟨Z2777,Z5850,Z2777,Z2777⟩⟩,⟨⟨Z478,Z3877,Z6909,Z478⟩,⟨Z1383,(R Z4817 u72 72),Z1383,Z1383⟩,⟨Z2156,(R Z5472 u127 127),Z2156,Z2156⟩,⟨Z2990,Z6086,Z2990,Z2990⟩⟩,⟨⟨Z714,Z4216,Z7124,Z714⟩,⟨(R u93 Z1493 93),(R Z5085 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z5633,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6272,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,Z6554,(R u65 Z69 65)⟩,⟨Z1091,Z4462,Z7496,Z1091⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5259,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u49 Z2576 49),(R Z5765 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3677,Z6802,(R Z295 u72 72)⟩,⟨(R u29 Z1266 29),(R Z4672 u127 127),(R Z7663 u24 24),(R u29 Z1266 29)⟩,⟨Z1972,(R Z5379 u84 84),Z1972,Z1972⟩,⟨Z2813,Z5958,Z2813,Z2813⟩⟩,⟨⟨Z524,(R Z4006 u72 72),(R Z6972 u24 24),Z524⟩,⟨Z1411,(R Z4846 u72 72),Z1411,Z1411⟩,⟨(R u44 (R u35 Z2198 35) 44),(R Z5508 u127 127),(R u44 (R u35 Z2198 35) 44),(R u44 (R u35 Z2198 35) 44)⟩,⟨Z3018,Z6126,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4258 u84 84),Z7202,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1510 29),Z5138,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,(R Z5664 u103 103),Z2382,Z2382⟩,⟨Z3237,Z6360,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3527,Z6660,(R u65 Z116 65)⟩,⟨Z1134,Z4516,Z7520,Z1134⟩,⟨Z1830,(R Z5284 u127 127),Z1830,Z1830⟩,⟨(R Z2626 u99 99),(R Z5790 u103 103),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z323,Z3741,Z6829,Z323⟩,⟨Z1328,(R (R Z4752 u72 72) u84 84),Z7725,Z1328⟩,⟨(R u56 Z2036 56),(R Z5401 u84 84),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6000,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4046 u72 72) u127 127),Z7037,(R u76 Z546 76)⟩,⟨(R Z1439 u12 12),(R Z4866 u72 72),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u44 Z2254 44),(R Z5563 u103 103),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3049,Z6178,Z3049,Z3049⟩⟩,⟨⟨Z900,(R Z4292 u84 84),Z7243,Z900⟩,⟨(R u29 Z1565 29),Z5159,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z5700,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨(R u64 Z3280 64),Z6412,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R Z6470 u24 24),(R u65 Z23 65)⟩,⟨Z979,Z4360,(R Z7320 u24 24),Z979⟩,⟨(R u80 Z1646 80),(R Z5197 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2516 113),(R Z5726 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z194,Z3585,Z6720,Z194⟩,⟨(R Z1171 u24 24),(R Z4589 u103 103),(R Z7575 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z1905 109),(R Z5322 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2726 113),(R Z5829 u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3848,Z6875,(R u1 Z408 1)⟩,⟨Z1358,(R (R (R Z4791 u72 72) u84 84) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2110 109),Z5454,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2970,(R Z6055 u24 24),Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4172,Z7099,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1480 29),Z5062,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2319 109),Z5603,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R u44 Z3071 44) 64),Z6226,(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z6514,(R u1 Z41 1)⟩,⟨Z1009,Z4422,Z7371,Z1009⟩,⟨Z1750,Z5236,Z1750,Z1750⟩,⟨(R u113 Z2549 113),Z5750,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3637,Z6758,Z267⟩,⟨Z1197,(R Z4644 u103 103),Z7625,Z1197⟩,⟨Z1953,(R Z5364 u84 84),Z1953,Z1953⟩,⟨(R Z2781 u120 120),Z5855,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u76 Z488 76),Z3882,Z6946,(R u76 Z488 76)⟩,⟨Z1394,(R (R Z4825 u72 72) u127 127),Z1394,Z1394⟩,⟨Z2179,(R Z5480 u127 127),Z2179,Z2179⟩,⟨Z2995,Z6094,Z2995,Z2995⟩⟩,⟨⟨(R Z745 u16 16),Z4226,Z7148,(R Z745 u16 16)⟩,⟨(R u93 Z1497 93),Z5096,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z5640,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6280,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3467,Z6562,Z88⟩,⟨(R Z1116 u24 24),Z4478,(R Z7504 u24 24),(R Z1116 u24 24)⟩,⟨Z1818,Z5263,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z5769,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3684,Z6808,(R Z299 u72 72)⟩,⟨(R u93 Z1292 93),(R Z4692 u127 127),(R Z7683 u24 24),(R u93 Z1292 93)⟩,⟨Z1976,(R Z5383 u84 84),Z1976,Z1976⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z5968,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z531,(R Z4012 u72 72),(R Z6979 u24 24),Z531⟩,⟨Z1415,(R (R Z4851 u72 72) u103 103),Z1415,Z1415⟩,⟨(R (R Z2236 u99 99) u108 108),Z5526,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3024,Z6138,Z3024,Z3024⟩⟩,⟨⟨Z830,(R Z4272 u84 84),Z7207,Z830⟩,⟨(R u93 Z1530 93),Z5142,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2393 45),Z5669,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3268 64),Z6378,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3533,Z6668,(R u65 Z128 65)⟩,⟨Z1138,(R Z4524 u103 103),Z7528,Z1138⟩,⟨Z1834,(R (R Z5291 u103 103) u127 127),Z1834,Z1834⟩,⟨(R u56 Z2646 56),Z5797,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R Z347 u72 72),Z3767,Z6835,(R Z347 u72 72)⟩,⟨Z1335,(R Z4763 u72 72),Z7760,Z1335⟩,⟨(R u56 Z2040 56),(R (R Z5407 u84 84) u127 127),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u113 Z2921 113),Z6012,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z564,(R Z4126 u84 84),Z7054,Z564⟩,⟨(R u76 Z1445 76),(R Z4871 u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z5571 u127 127),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u64 Z3053 64),(R Z6187 u24 24),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z906,(R Z4308 u84 84),Z7251,Z906⟩,⟨(R u29 Z1569 29),(R Z5167 u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z5708,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z6428,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R Z6478 u24 24),(R u65 Z27 65)⟩,⟨(R Z984 u84 84),Z4370,Z7330,(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5205 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z5731 u103 103) u127 127),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,Z6727,(R u65 Z226 65)⟩,⟨Z1177,Z4602,Z7582,Z1177⟩,⟨Z1924,(R (R Z5339 u84 84) u127 127),Z1924,Z1924⟩,⟨Z2742,(R (R Z5836 u103 103) u127 127),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z441 65),Z3855,Z6887,(R u65 Z441 65)⟩,⟨Z1366,(R (R (R Z4798 u72 72) u84 84) u127 127),Z1366,Z1366⟩,⟨(R u109 Z2122 109),Z5458,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2976,Z6062,Z2976,Z2976⟩⟩,⟨⟨Z688,(R Z4190 u84 84),(R Z7107 u24 24),Z688⟩,⟨(R u93 Z1485 93),Z5070,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z5610,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3087,Z6244,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3428,Z6524,(R u1 Z45 1)⟩,⟨(R u29 Z1050 29),(R Z4440 u103 103),Z7390,(R u29 Z1050 29)⟩,⟨Z1756,(R Z5246 u127 127),Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z5754,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,Z3644,Z6773,Z281⟩,⟨Z1229,Z4650,(R Z7638 u24 24),Z1229⟩,⟨Z1962,(R Z5370 u84 84),Z1962,Z1962⟩,⟨Z2785,(R Z5862 u127 127),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z499 76),(R Z3980 u72 72),Z6954,(R u76 Z499 76)⟩,⟨Z1401,(R (R Z4830 u72 72) u103 103),Z1401,Z1401⟩,⟨(R Z2184 u108 108),Z5489,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2999,Z6108,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z755 80),Z4236,Z7168,(R u80 Z755 80)⟩,⟨(R u29 Z1501 29),(R Z5114 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z5650,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3201,Z6288,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3495,Z6610,(R u35 (R u1 Z92 1) 35)⟩,⟨(R Z1121 u24 24),Z4490,(R Z7509 u24 24),(R Z1121 u24 24)⟩,⟨(R u35 Z1822 35),Z5271,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u49 Z2590 49),Z5776,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z308,Z3726,Z6815,Z308⟩,⟨Z1309,(R Z4706 u127 127),Z7693,Z1309⟩,⟨Z1987,(R (R Z5389 u84 84) u127 127),Z1987,Z1987⟩,⟨(R u64 (R u56 Z2842 56) 64),Z5980,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4022 u72 72),Z6987,(R Z537 u12 12)⟩,⟨Z1422,(R Z4856 u72 72),Z1422,Z1422⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5541 u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3033,Z6150,Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4278 u84 84),Z7213,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5147 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2397 45),(R Z5681 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z6386,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨Z153,Z3540,Z6680,Z153⟩,⟨Z1143,Z4536,Z7543,Z1143⟩,⟨(R u44 Z1838 44),Z5298,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2668,Z5804,Z2668,Z2668⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3797,Z6843,(R (R Z351 u72 72) u103 103)⟩,⟨Z1344,(R Z4775 u72 72),Z7803,Z1344⟩,⟨(R u56 Z2046 56),(R Z5415 u84 84),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2934 113),Z6020,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4142,Z7082,(R u80 (R u76 Z596 76) 80)⟩,⟨Z1452,(R (R Z4878 u72 72) u103 103),Z1452,Z1452⟩,⟨(R u45 Z2299 45),Z5579,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3059 64),Z6192,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z927,Z4318,Z7280,Z927⟩,⟨(R u93 Z1590 93),(R Z5177 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),Z5712,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3320,Z6436,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R Z6449 u24 24),(R u1 Z5 1)⟩,⟨(R Z933 u84 84),Z4336,Z7310,(R Z933 u84 84)⟩,⟨(R u64 Z1613 64),Z5185,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2509 113),Z5718,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z164,Z3568,Z6690,Z164⟩,⟨Z1148,(R Z4552 u127 127),Z7559,Z1148⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5306 u127 127),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R Z2679 u84 84) u120 120),(R Z5815 u127 127),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z366,Z3824,Z6858,Z366⟩,⟨Z1351,(R (R Z4784 u72 72) u84 84),Z7846,Z1351⟩,⟨(R (R Z2077 u103 103) u120 120),Z5432,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2953,Z6035,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z605 76),Z4156,Z7089,(R u76 Z605 76)⟩,⟨(R u29 Z1470 29),(R Z4889 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),Z5591,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u44 Z3064 44) 64),Z6212,(R u64 (R u44 Z3064 44) 64),(R u64 (R u44 Z3064 44) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,(R Z6488 u24 24),(R u65 Z34 65)⟩,⟨Z993,Z4394,(R Z7341 u24 24),Z993⟩,⟨Z1730,Z5217,Z1730,Z1730⟩,⟨(R u49 Z2526 49),Z5738,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3614,Z6742,Z244⟩,⟨Z1183,(R Z4618 u127 127),Z7591,Z1183⟩,⟨Z1939,(R Z5347 u84 84),Z1939,Z1939⟩,⟨Z2768,Z5844,Z2768,Z2768⟩⟩,⟨⟨Z459,Z3873,Z6903,Z459⟩,⟨Z1375,(R Z4808 u72 72),Z1375,Z1375⟩,⟨(R u44 Z2150 44),Z5464,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2986,Z6080,Z2986,Z2986⟩⟩,⟨⟨(R Z695 u16 16),Z4206,Z7118,(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5079 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z5626 u103 103),Z2329,Z2329⟩,⟨(R Z3102 u108 108),Z6254,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,Z6548,(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z4450,Z7491,(R u93 Z1082 93)⟩,⟨Z1763,Z5255,Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R Z5761 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,Z3671,Z6798,Z292⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4666,(R Z7647 u24 24),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1969,(R Z5375 u84 84),Z1969,Z1969⟩,⟨(R u56 Z2797 56),Z5935,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z505,(R Z3994 u72 72),Z6961,Z505⟩,⟨Z1408,(R Z4842 u72 72),Z1408,Z1408⟩,⟨Z2189,Z5501,Z2189,Z2189⟩,⟨Z3012,Z6120,Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4250 u127 127),Z7178,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1507 29),(R Z5126 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),Z5658,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3208 u128 128),(R Z6355 u24 24),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3505,Z6654,(R u35 (R u1 Z103 1) 35)⟩,⟨Z1128,Z4506,Z7517,Z1128⟩,⟨(R u44 (R u35 Z1827 35) 44),Z5279,(R u44 (R u35 Z1827 35) 44),(R u44 (R u35 Z1827 35) 44)⟩,⟨(R u113 Z2612 113),Z5786,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z316,Z3735,(R Z6825 u24 24),Z316⟩,⟨Z1322,(R Z4730 u127 127),Z7718,Z1322⟩,⟨Z2032,(R (R (R Z5396 u84 84) u103 103) u127 127),Z2032,Z2032⟩,⟨(R u64 (R u56 Z2851 56) 64),Z5990,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u76 Z543 76),(R Z4040 u72 72),Z7010,(R u76 Z543 76)⟩,⟨(R Z1436 u12 12),(R Z4861 u72 72),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u44 Z2247 44),Z5554,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3046 u127 127),Z6162,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z883,(R Z4286 u84 84),(R Z7232 u24 24),Z883⟩,⟨(R u29 Z1556 29),Z5152,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z5695,Z2435,Z2435⟩,⟨(R u64 Z3277 64),Z6406,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3339,(R Z6456 u24 24),(R u65 Z20 65)⟩,⟨Z959,Z4348,Z7316,Z959⟩,⟨(R u80 Z1640 80),(R Z5192 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2513 113),Z5723,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3575,Z6704,(R u76 Z176 76)⟩,⟨Z1167,Z4565,(R Z7570 u24 24),Z1167⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5317 u84 84),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z5822 u103 103) u127 127),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3842,Z6871,(R (R Z378 u16 16) u24 24)⟩,⟨Z1355,(R (R Z4788 u72 72) u84 84),Z1355,Z1355⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5442 u127 127),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2965,Z6050,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4164,(R Z7095 u24 24),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1476 29),(R (R Z4897 u72 72) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2316 109),(R Z5600 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u44 Z3068 44),Z6220,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,Z6504,(R u1 Z38 1)⟩,⟨Z1003,Z4414,Z7356,Z1003⟩,⟨(R Z1736 u33 33),Z5230,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2530 49),Z5744,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,Z3632,Z6751,Z261⟩,⟨Z1194,(R Z4625 u103 103),Z7608,Z1194⟩,⟨Z1946,(R (R Z5355 u84 84) u103 103),Z1946,Z1946⟩,⟨Z2778,(R Z5851 u127 127),Z2778,Z2778⟩⟩,⟨⟨Z479,Z3879,Z6918,Z479⟩,⟨Z1388,(R (R Z4818 u72 72) u103 103),Z1388,Z1388⟩,⟨Z2161,Z5474,Z2161,Z2161⟩,⟨Z2991,Z6088,Z2991,Z2991⟩⟩,⟨⟨Z722,Z4218,Z7125,Z722⟩,⟨(R u93 Z1494 93),(R (R Z5087 u84 84) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z5635,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6274,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,Z6556,(R u65 Z70 65)⟩,⟨Z1095,(R Z4466 u127 127),Z7498,Z1095⟩,⟨(R u35 (R Z1788 u33 33) 35),(R Z5260 u103 103),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u49 Z2577 49),(R Z5766 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3679,Z6803,(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),Z4682,(R Z7665 u24 24),(R u93 Z1281 93)⟩,⟨Z1973,(R Z5380 u84 84),Z1973,Z1973⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z5962,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z525,(R Z4008 u72 72),(R Z6974 u24 24),Z525⟩,⟨Z1412,(R (R Z4848 u72 72) u127 127),Z1412,Z1412⟩,⟨(R u44 Z2199 44),Z5516,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3020,Z6127,Z3020,Z3020⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4260 u84 84),(R Z7203 u24 24),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1527 93),Z5139,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z5665,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3265 64),Z6362,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,Z6662,(R u65 Z117 65)⟩,⟨Z1135,Z4518,Z7523,Z1135⟩,⟨Z1831,(R Z5287 u103 103),Z1831,Z1831⟩,⟨Z2628,(R Z5791 u103 103),Z2628,Z2628⟩⟩,⟨⟨Z326,Z3756,Z6831,Z326⟩,⟨Z1329,(R Z4757 u72 72),Z7742,Z1329⟩,⟨Z2037,(R (R Z5402 u84 84) u127 127),Z2037,Z2037⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6006,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4048 u72 72) u127 127),Z7039,(R u76 Z547 76)⟩,⟨Z1440,(R (R Z4867 u72 72) u127 127),Z1440,Z1440⟩,⟨(R u44 Z2263 44),(R (R Z5565 u103 103) u127 127),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R Z3050 u127 127),Z6182,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z901,(R Z4294 u84 84),Z7244,Z901⟩,⟨(R u29 Z1566 29),Z5160,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2470 80),(R Z5701 u127 127),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z6418,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R Z6472 u24 24),(R u65 Z24 65)⟩,⟨Z980,Z4362,Z7321,Z980⟩,⟨(R u80 Z1649 80),(R Z5198 u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2517 113),(R Z5727 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3586,Z6723,(R u1 Z195 1)⟩,⟨(R Z1172 u24 24),(R Z4590 u103 103),(R Z7576 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5330 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,(R Z5830 u103 103),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z415 1),Z3850,Z6876,(R u1 Z415 1)⟩,⟨Z1359,(R (R Z4794 u72 72) u84 84),Z1359,Z1359⟩,⟨(R u109 Z2115 109),Z5455,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2972,(R Z6056 u24 24),Z2972,Z2972⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4180,Z7101,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1481 29),Z5064,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2320 109),Z5605,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u44 Z3072 44),Z6228,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,Z6516,(R u1 Z42 1)⟩,⟨(R Z1011 u24 24),Z4426,Z7375,(R Z1011 u24 24)⟩,⟨Z1751,Z5240,Z1751,Z1751⟩,⟨(R u113 Z2550 113),(R Z5751 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z268,Z3639,Z6759,Z268⟩,⟨Z1198,(R (R Z4646 u103 103) u127 127),(R Z7633 u24 24),Z1198⟩,⟨Z1956,(R (R Z5365 u84 84) u103 103),Z1956,Z1956⟩,⟨(R Z2782 u120 120),(R Z5856 u127 127),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u76 Z489 76),Z3884,(R Z6947 u24 24),(R u76 Z489 76)⟩,⟨Z1395,(R Z4826 u72 72),Z1395,Z1395⟩,⟨Z2180,(R Z5483 u103 103),Z2180,Z2180⟩,⟨Z2996,Z6096,Z2996,Z2996⟩⟩,⟨⟨(R Z746 u16 16),Z4229,Z7159,(R Z746 u16 16)⟩,⟨(R u93 Z1498 93),Z5097,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z5644,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,Z6282,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,Z6564,(R u1 Z89 1)⟩,⟨(R Z1117 u24 24),(R Z4482 u103 103),(R Z7506 u24 24),(R Z1117 u24 24)⟩,⟨(R u35 Z1819 35),Z5265,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z5771,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z300,Z3688,Z6810,Z300⟩,⟨(R u93 Z1293 93),Z4698,Z7689,(R u93 Z1293 93)⟩,⟨(R u35 Z1983 35),(R Z5385 u84 84),(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z5974,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4016 u72 72),Z6982,(R Z533 u12 12)⟩,⟨Z1417,(R Z4852 u72 72),Z1417,Z1417⟩,⟨(R (R Z2237 u99 99) u108 108),Z5527,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3025,Z6140,Z3025,Z3025⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4274 u84 84),Z7209,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z5143,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z5670,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R u56 Z3269 56) 64),Z6380,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3534,Z6674,(R Z139 u99 99)⟩,⟨Z1139,Z4526,Z7540,Z1139⟩,⟨(R u44 Z1835 44),Z5292,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2647 56),Z5800,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3773,Z6836,(R (R Z348 u72 72) u103 103)⟩,⟨Z1341,(R (R Z4767 u72 72) u127 127),Z7761,Z1341⟩,⟨(R u56 Z2042 56),(R Z5409 u84 84),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2927 113),Z6014,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4130,Z7058,(R u80 (R u76 Z592 76) 80)⟩,⟨Z1446,(R Z4874 u72 72),Z1446,Z1446⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5572,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u44 Z3055 44),(R Z6188 u24 24),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z907,(R (R Z4310 u84 84) u127 127),Z7254,Z907⟩,⟨(R u93 Z1580 93),(R Z5169 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),(R Z5709 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3317,Z6430,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R Z6480 u24 24),(R u65 Z28 65)⟩,⟨(R Z985 u84 84),Z4374,(R Z7332 u24 24),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5207 u84 84) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z5733,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3594,Z6734,(R u65 Z227 65)⟩,⟨Z1179,Z4604,Z7583,Z1179⟩,⟨Z1928,(R Z5341 u84 84),Z1928,Z1928⟩,⟨(R u56 Z2748 56),(R (R Z5837 u103 103) u127 127),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3856,(R Z6889 u24 24),(R u65 Z446 65)⟩,⟨Z1368,(R Z4802 u72 72),Z1368,Z1368⟩,⟨Z2133,Z5459,Z2133,Z2133⟩,⟨Z2979,Z6070,Z2979,Z2979⟩⟩,⟨⟨Z689,(R Z4192 u84 84),(R Z7110 u24 24),Z689⟩,⟨(R u93 Z1486 93),Z5071,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R Z5616 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3093,(R Z6246 u24 24),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3430,Z6526,(R u65 Z62 65)⟩,⟨(R u29 Z1051 29),Z4442,Z7393,(R u29 Z1051 29)⟩,⟨Z1759,Z5247,Z1759,Z1759⟩,⟨(R u113 Z2554 113),Z5755,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z282,Z3645,Z6793,Z282⟩,⟨(R (R Z1248 u72 72) u84 84),Z4652,(R Z7639 u24 24),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1963,(R Z5371 u84 84),Z1963,Z1963⟩,⟨(R Z2786 u120 120),Z5866,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u76 Z500 76),(R Z3982 u72 72),Z6955,(R u76 Z500 76)⟩,⟨Z1402,(R Z4831 u72 72),Z1402,Z1402⟩,⟨(R Z2185 u108 108),(R Z5493 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3000,Z6113,Z3000,Z3000⟩⟩,⟨⟨(R u80 Z759 80),Z4242,Z7174,(R u80 Z759 80)⟩,⟨(R u29 Z1502 29),Z5116,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R Z5651 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3202,Z6350,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,Z6612,(R u1 Z99 1)⟩,⟨Z1122,Z4492,(R Z7510 u24 24),Z1122⟩,⟨(R u44 (R u35 Z1823 35) 44),Z5274,(R u44 (R u35 Z1823 35) 44),(R u44 (R u35 Z1823 35) 44)⟩,⟨(R u49 (R u35 Z2591 35) 49),(R Z5778 u127 127),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z309,Z3729,(R Z6818 u24 24),Z309⟩,⟨Z1310,(R Z4708 u127 127),Z7694,Z1310⟩,⟨(R u35 Z1990 35),(R (R Z5391 u84 84) u103 103),(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R u56 Z2843 56),(R Z5982 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z538,(R Z4028 u72 72),Z6989,Z538⟩,⟨Z1424,(R Z4857 u72 72),Z1424,Z1424⟩,⟨(R Z2241 u99 99),(R Z5543 u103 103),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3034,Z6152,Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4280 u84 84),(R Z7215 u24 24),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1536 93),Z5148,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),(R Z5682 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 (R u56 Z3273 56) 64),Z6390,(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩⟩,⟨⟨⟨Z154,Z3542,Z6681,Z154⟩,⟨Z1144,Z4542,Z7544,Z1144⟩,⟨Z1856,Z5300,Z1856,Z1856⟩,⟨(R Z2675 u120 120),(R Z5806 u127 127),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z3799,Z6844,(R Z352 u103 103)⟩,⟨Z1347,(R Z4779 u72 72),Z7804,Z1347⟩,⟨(R u56 Z2047 56),(R (R Z5416 u84 84) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2939 113),Z6022,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4146,(R Z7083 u24 24),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1455 76),(R (R Z4880 u72 72) u103 103),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2300 45),(R Z5580 u127 127),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u44 Z3060 44),Z6194,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z928,Z4322,Z7285,Z928⟩,⟨(R u93 Z1591 93),Z5178,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z5714,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3323,Z6438,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R Z6450 u24 24),(R u1 Z9 1)⟩,⟨Z934,(R Z4338 u103 103),Z7312,Z934⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5186 u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2510 113),Z5719,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3569,Z6692,(R Z165 u12 12)⟩,⟨Z1160,Z4556,Z7564,Z1160⟩,⟨(R (R Z1866 u99 99) u108 108),Z5310,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R Z2680 u84 84) u120 120),(R Z5816 u127 127),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3827,Z6861,(R (R Z374 u16 16) u24 24)⟩,⟨Z1352,(R (R Z4785 u72 72) u84 84),Z1352,Z1352⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5434,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2958,Z6036,Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4158 u103 103),Z7091,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1473 29),(R (R Z4893 u72 72) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z5593,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3065 64),Z6214,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨Z35,Z3393,Z6494,Z35⟩,⟨Z997,Z4402,Z7343,Z997⟩,⟨(R Z1733 u33 33),Z5220,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2527 49),Z5740,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3615,Z6743,Z247⟩,⟨Z1184,(R Z4620 u127 127),Z7592,Z1184⟩,⟨Z1940,(R Z5350 u84 84),Z1940,Z1940⟩,⟨Z2769,Z5845,Z2769,Z2769⟩⟩,⟨⟨Z465,Z3874,(R Z6905 u24 24),Z465⟩,⟨Z1380,(R Z4811 u72 72),Z1380,Z1380⟩,⟨(R u44 Z2151 44),Z5466,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2987,Z6082,Z2987,Z2987⟩⟩,⟨⟨Z696,Z4210,Z7120,Z696⟩,⟨(R u93 Z1491 93),(R (R Z5080 u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R Z5627 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6256,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,Z6550,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z4452,Z7493,(R u93 Z1083 93)⟩,⟨(R u35 Z1770 35),(R Z5257 u127 127),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨Z2574,(R Z5762 u103 103),Z2574,Z2574⟩⟩,⟨⟨Z293,Z3672,Z6800,Z293⟩,⟨Z1254,Z4668,(R Z7649 u24 24),Z1254⟩,⟨Z1970,(R Z5376 u84 84),Z1970,Z1970⟩,⟨Z2803,Z5954,Z2803,Z2803⟩⟩,⟨⟨Z510,(R Z3998 u72 72),Z6968,Z510⟩,⟨Z1409,(R Z4843 u72 72),Z1409,Z1409⟩,⟨(R u44 (R u35 Z2191 35) 44),(R Z5502 u127 127),(R u44 (R u35 Z2191 35) 44),(R u44 (R u35 Z2191 35) 44)⟩,⟨Z3015,(R Z6122 u24 24),Z3015,Z3015⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4252 u127 127),Z7182,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1508 29),Z5133,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z5661,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3209,(R Z6356 u24 24),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3506,Z6656,(R u35 (R u1 Z104 1) 35)⟩,⟨Z1132,(R Z4510 u127 127),Z7518,Z1132⟩,⟨(R u35 Z1828 35),Z5280,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u113 Z2614 113),(R Z5787 u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z3738,(R Z6826 u24 24),Z320⟩,⟨Z1323,(R Z4732 u127 127),Z7719,Z1323⟩,⟨(R u56 Z2033 56),(R Z5397 u84 84),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2852 56),Z5992,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4042 u72 72),Z7023,(R u76 Z544 76)⟩,⟨(R Z1437 u12 12),(R Z4862 u72 72),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u44 Z2250 44),(R Z5560 u103 103),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R Z3047 u127 127),Z6170,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z894,(R Z4288 u84 84),Z7240,Z894⟩,⟨(R u29 Z1557 29),(R Z5156 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u44 Z2440 44),(R Z5697 u127 127),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z6408,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,(R Z6462 u24 24),(R u65 Z21 65)⟩,⟨Z960,Z4350,Z7317,Z960⟩,⟨Z1643,(R Z5194 u84 84),Z1643,Z1643⟩,⟨(R u113 Z2514 113),(R Z5724 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3581,Z6715,(R u76 Z182 76)⟩,⟨(R Z1169 u24 24),Z4568,(R Z7572 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z1873 45),(R Z5318 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),(R Z5825 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3843,Z6872,(R (R Z379 u16 16) u24 24)⟩,⟨Z1356,(R (R Z4789 u72 72) u84 84),Z1356,Z1356⟩,⟨Z2083,Z5449,Z2083,Z2083⟩,⟨Z2967,Z6052,Z2967,Z2967⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4165,Z7096,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z4902 u72 72) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z5601,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6222,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,Z6510,(R u1 Z39 1)⟩,⟨Z1004,(R Z4418 u127 127),Z7357,Z1004⟩,⟨(R Z1737 u33 33),Z5232,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2531 49),Z5745,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z262,Z3633,(R Z6752 u24 24),Z262⟩,⟨Z1195,(R Z4628 u103 103),Z7620,Z1195⟩,⟨Z1948,(R Z5358 u84 84),Z1948,Z1948⟩,⟨Z2779,(R Z5852 u127 127),Z2779,Z2779⟩⟩,⟨⟨(R Z483 u12 12),Z3880,Z6921,(R Z483 u12 12)⟩,⟨Z1389,(R Z4821 u72 72),Z1389,Z1389⟩,⟨Z2170,Z5475,Z2170,Z2170⟩,⟨Z2993,Z6090,Z2993,Z2993⟩⟩,⟨⟨Z724,Z4220,Z7131,Z724⟩,⟨(R u93 Z1495 93),Z5091,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z5636,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6276,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,Z6558,(R u65 Z71 65)⟩,⟨Z1101,(R Z4468 u127 127),(R Z7501 u24 24),Z1101⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5261,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u49 (R u35 Z2578 35) 49),(R (R Z5767 u103 103) u127 127),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3680,(R Z6806 u24 24),(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),Z4686,(R Z7674 u24 24),(R u93 Z1286 93)⟩,⟨Z1974,(R (R Z5381 u84 84) u127 127),Z1974,Z1974⟩,⟨(R (R Z2835 u120 120) u127 127),Z5964,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z528,(R Z4009 u72 72),(R Z6976 u24 24),Z528⟩,⟨Z1413,(R Z4849 u72 72),Z1413,Z1413⟩,⟨(R u35 Z2209 35),(R Z5520 u127 127),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3022,Z6130,Z3022,Z3022⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4266 u84 84),Z7204,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1528 93),(R Z5140 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z5666,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z6370,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3530,Z6664,(R u65 Z125 65)⟩,⟨Z1136,Z4520,Z7525,Z1136⟩,⟨(R u44 Z1832 44),(R Z5289 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 Z2635 56),(R Z5793 u103 103),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z340,Z3763,Z6833,Z340⟩,⟨Z1330,(R Z4758 u72 72),Z7745,Z1330⟩,⟨(R u56 Z2038 56),(R Z5405 u84 84),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2893,Z6008,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z548 76),Z4122,Z7042,(R u76 Z548 76)⟩,⟨(R u76 Z1442 76),(R (R Z4868 u72 72) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5567,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R Z3051 u127 127),Z6184,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z904,(R Z4302 u84 84),Z7246,Z904⟩,⟨(R u29 Z1567 29),(R Z5164 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2476 80),(R Z5706 u127 127),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z6420,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R Z6474 u24 24),(R u65 Z25 65)⟩,⟨Z982,(R Z4366 u127 127),Z7322,Z982⟩,⟨(R Z1654 u128 128),(R (R Z5200 u84 84) u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2518 113),(R Z5729 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3589,Z6725,(R u1 Z201 1)⟩,⟨(R Z1173 u24 24),(R Z4592 u103 103),Z7578,(R Z1173 u24 24)⟩,⟨(R u109 Z1917 109),(R (R Z5332 u84 84) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,(R (R Z5831 u103 103) u127 127),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z3852,Z6878,(R u65 Z434 65)⟩,⟨Z1360,(R (R Z4796 u72 72) u84 84),Z1360,Z1360⟩,⟨(R u109 Z2116 109),(R Z5456 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2973,Z6058,Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4186 u127 127),Z7103,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),Z5067,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z5606,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3080,Z6238,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3422,Z6518,(R u1 Z43 1)⟩,⟨Z1042,Z4434,Z7385,Z1042⟩,⟨Z1753,Z5242,Z1753,Z1753⟩,⟨(R u113 Z2551 113),(R Z5752 u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z269,Z3641,(R Z6767 u24 24),Z269⟩,⟨Z1199,(R (R Z4648 u103 103) u127 127),(R Z7635 u24 24),Z1199⟩,⟨Z1957,(R Z5366 u84 84),Z1957,Z1957⟩,⟨(R Z2783 u120 120),Z5860,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z491,Z3885,Z6948,Z491⟩,⟨Z1396,(R Z4827 u72 72),Z1396,Z1396⟩,⟨Z2182,(R (R Z5487 u103 103) u127 127),Z2182,Z2182⟩,⟨Z2997,Z6102,Z2997,Z2997⟩⟩,⟨⟨(R Z747 u16 16),Z4232,Z7163,(R Z747 u16 16)⟩,⟨(R u93 Z1499 93),(R Z5101 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z5645,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3169 64),Z6284,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3489,Z6606,(R u1 Z90 1)⟩,⟨(R Z1118 u24 24),(R Z4484 u103 103),(R Z7507 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 (R u35 Z1820 35) 44),Z5266,(R u44 (R u35 Z1820 35) 44),(R u44 (R u35 Z1820 35) 44)⟩,⟨(R u49 Z2588 49),Z5772,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z302,Z3715,Z6812,Z302⟩,⟨Z1304,Z4702,Z7691,Z1304⟩,⟨(R u35 Z1984 35),(R Z5387 u84 84),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R (R Z2839 u103 103) u127 127),Z5976,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4018 u72 72) u103 103),Z6984,(R Z534 u12 12)⟩,⟨Z1418,(R Z4853 u72 72),Z1418,Z1418⟩,⟨(R Z2238 u108 108),Z5537,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3028,Z6146,Z3028,Z3028⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4276 u84 84),Z7210,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),Z5145,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),(R Z5671 u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3270 64),Z6382,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z141,Z3536,Z6676,Z141⟩,⟨Z1140,Z4533,Z7541,Z1140⟩,⟨(R u44 Z1836 44),Z5293,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2652,(R Z5801 u127 127),Z2652,Z2652⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3793,Z6840,(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,(R Z4773 u72 72),Z7763,Z1342⟩,⟨(R u56 Z2044 56),(R Z5410 u84 84),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2928 113),Z6016,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4134,Z7060,(R u76 Z593 76)⟩,⟨(R u76 Z1449 76),(R (R Z4875 u72 72) u127 127),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z5576 u127 127),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u64 Z3057 64),Z6190,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z908,(R (R Z4312 u84 84) u127 127),Z7269,Z908⟩,⟨(R u93 Z1581 93),(R (R Z5171 u103 103) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z5710,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,Z6432,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3378,(R Z6482 u24 24),(R u65 Z29 65)⟩,⟨(R Z986 u84 84),Z4378,(R Z7333 u24 24),(R Z986 u84 84)⟩,⟨Z1712,Z5211,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z5735,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,Z6735,(R u65 Z232 65)⟩,⟨Z1180,Z4612,Z7584,Z1180⟩,⟨Z1934,(R Z5342 u84 84),Z1934,Z1934⟩,⟨(R u56 Z2749 56),Z5840,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3861,Z6890,(R u65 Z447 65)⟩,⟨Z1369,(R Z4803 u72 72),Z1369,Z1369⟩,⟨Z2136,Z5461,Z2136,Z2136⟩,⟨Z2983,Z6071,Z2983,Z2983⟩⟩,⟨⟨(R Z692 u16 16),Z4194,(R Z7112 u24 24),(R Z692 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5072 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z5620,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z6248 u24 24),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,Z6528,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4444,Z7395,(R u93 Z1070 93)⟩,⟨Z1760,Z5248,Z1760,Z1760⟩,⟨(R u113 Z2555 113),Z5758,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z3647,(R Z6794 u24 24),Z283⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4654,(R Z7640 u24 24),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1966,(R (R Z5372 u84 84) u127 127),Z1966,Z1966⟩,⟨Z2787,(R Z5867 u127 127),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z3986 u72 72) u84 84),Z6957,(R u76 Z501 76)⟩,⟨Z1404,(R Z4833 u72 72),Z1404,Z1404⟩,⟨(R Z2186 u108 108),Z5496,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3005,Z6114,Z3005,Z3005⟩⟩,⟨⟨Z776,Z4244,Z7175,Z776⟩,⟨(R u29 Z1503 29),Z5120,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),(R Z5652 u127 127),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3205 u128 128),Z6352,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,Z6616,(R u1 Z100 1)⟩,⟨Z1124,Z4494,Z7512,Z1124⟩,⟨(R u35 Z1824 35),Z5275,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2602 113),Z5780,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z310,Z3730,(R Z6819 u24 24),Z310⟩,⟨Z1315,Z4722,Z7695,Z1315⟩,⟨(R u35 Z1996 35),(R (R Z5392 u84 84) u103 103),(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z5984 u24 24),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4030 u72 72),Z6990,(R u76 Z539 76)⟩,⟨Z1426,(R (R Z4858 u72 72) u127 127),Z1426,Z1426⟩,⟨(R u44 Z2243 44),Z5545,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3035,Z6154,Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4282 u84 84) u103 103),Z7216,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,(R Z5149 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R Z5684 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3274 64),Z6394,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z160,Z3563,Z6682,Z160⟩,⟨Z1145,Z4546,Z7554,Z1145⟩,⟨Z1857,(R Z5302 u127 127),Z1857,Z1857⟩,⟨(R (R Z2676 u84 84) u120 120),Z5808,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z354,Z3800,Z6845,Z354⟩,⟨Z1348,(R Z4781 u72 72),Z7810,Z1348⟩,⟨(R u56 Z2049 56),(R (R Z5417 u84 84) u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2942,Z6024,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z599 76),Z4148,Z7084,(R u76 Z599 76)⟩,⟨(R u76 Z1458 76),(R (R (R Z4882 u72 72) u103 103) u127 127),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2303 45),Z5584,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3061,Z6196,Z3061,Z3061⟩⟩,⟨⟨(R Z930 u84 84),Z4326,Z7307,(R Z930 u84 84)⟩,⟨(R u93 Z1593 93),Z5180,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z5715,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3324,Z6440,Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37133 ok37133)
