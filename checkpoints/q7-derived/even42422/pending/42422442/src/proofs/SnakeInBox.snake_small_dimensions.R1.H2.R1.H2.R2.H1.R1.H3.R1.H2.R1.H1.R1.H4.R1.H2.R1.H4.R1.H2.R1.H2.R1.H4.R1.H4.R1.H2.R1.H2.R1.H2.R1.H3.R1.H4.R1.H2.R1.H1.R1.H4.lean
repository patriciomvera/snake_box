import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s28256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 8781442908838841073806) (lf 131955757334552) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074081079438) (lf 1044920335231418382) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194343) (lf 7231871355800711905300) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171597) (lf 1144000075715338268) (lf 1171597) (lf 1171597)) (node (lf 31339772698647) (lf 7896071241543333707806) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 882796796832153638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249001657) (lf 882795692824231972) (lf 17249001657) (lf 17249001657))) (node (node (lf 1302683) (lf 954863182198366262) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 1080969475362652206) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 1130531062973005892) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 9002893910262034235440) (lf 3162391) (lf 3162391))) (node (node (lf 1450151) (lf 819741997224149016) (lf 1450151) (lf 1450151)) (node (lf 125908377247941) (lf 1144046259633373248) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1130538762775740532) (lf 16443547813) (lf 16443547813)) (node (lf 3490125) (lf 9445777908613570691140) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 107212987154456) (lf 4630814725) (lf 4630814725)) (node (lf 1450159) (lf 8264916049926136627228) (lf 1450159) (lf 1450159)) (node (lf 16174948557) (lf 1130533258775068692) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363537) (lf 1044916484390453268) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161207443) (lf 1008895937332641822) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1080987066475216926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210304249880) (lf 1130538757541249062) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7852630077) (lf 1044925280483475492) (lf 7852630077) (lf 7852630077))) (node (node (lf 122606218043535) (lf 1008913531800387648) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 9371765743541136310324) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474257) (lf 1130533262130511942) (lf 141302345474257) (lf 141302345474257)) (node (lf 3227943) (lf 1098975073886994480) (lf 3227943) (lf 3227943))) (node (node (lf 11745452171) (lf 963864884028997656) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852103) (lf 1080987070233313366) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 7674674273965792755724) (lf 16577847527) (lf 16577847527)) (node (lf 3277145) (lf 9445795924111591833670) (lf 3277145) (lf 3277145)))) (node (node (node (lf 42334217805837) (lf 112155286855704) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187603) (lf 7896071240443822080028) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726246480931749908) (lf 1130538756467507222) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 9445525681745670045718) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 918828892922937388) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 8264961094718503436332) (lf 1515703) (lf 1515703)) (node (lf 1728715) (lf 1044931880975925296) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106302) (lf 9445561719338782097446) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1297089473536049176) (lf 131955086876748) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 17114325167) (lf 9371954894725486215220) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1130538760359821392) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 9445624779629170049080) (lf 3424565) (lf 3424565))) (node (node (lf 103915728511117) (lf 918833285130780696) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 882790748511567884) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974505) (lf 9445795892225754628108) (lf 1974505) (lf 1974505)) (node (lf 3309923) (lf 1153051255569743960) (lf 3309923) (lf 3309923)))) (node (node (node (lf 25840603750407) (lf 711654507528044572) (lf 25840603750407) (lf 25840603750407)) (node (lf 93089501971846011145191444) (lf 8264916051025648255006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 90165859352603) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975031351) (lf 7674593222366639472676) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1677910037) (lf 1008901980485607470) (lf 1677910037) (lf 1677910037)) (node (lf 1564851) (lf 1080981569856520236) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 138001058037816) (lf 15101305037) (lf 15101305037)) (node (lf 1157564758318907584) (lf 1153012772662607910) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 15369347237) (lf 139654083887171) (lf 15369347237) (lf 15369347237)) (node (lf 1153027620096901296) (lf 131954280824896) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852597349) (lf 1130533264412213352) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 8560181070686570725444) (lf 3375425) (lf 3375425))) (node (node (lf 61026184060967) (lf 963875879145439256) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 1153006726154289164) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 8560172033800502018062) (lf 132507057627309) (lf 132507057627309)) (lf 3195253)))) (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 1450033) (lf 139654083887128) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1071941932995690510) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 8707655917696434176020) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027202703) (lf 783715955963707422) (lf 14027202703) (lf 14027202703)) (node (lf 65424633159703) (lf 1008893184392626206) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 936839992360697894) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443580601) (lf 891802892078989348) (lf 16443580601) (lf 16443580601))) (node (node (lf 1946329101) (lf 131954483052598) (lf 1946329101) (lf 1946329101)) (node (lf 499757) (lf 131953072865326) (lf 499757) (lf 499757)) (node (lf 2089183) (lf 1130534361507938372) (lf 2089183) (lf 2089183)) (node (lf 3490077) (lf 891809489148756016) (lf 3490077) (lf 3490077))) (node (node (lf 1515685) (lf 954849988058529816) (lf 1515685) (lf 1515685)) (node (lf 125358554259650) (lf 131955623100488) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449944167) (lf 675616915825278988) (lf 7449944167) (lf 7449944167)) (node (lf 3293521) (lf 936857580050448454) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2617434119) (lf 95668450738200) (lf 2617434119) (lf 2617434119)) (node (lf 16174686383) (lf 1080959578549895196) (lf 16174686383) (lf 16174686383)) (node (lf 16309199059) (lf 1130493676490096662) (lf 16309199059) (lf 16309199059)) (node (lf 132507057856721) (lf 7674584207470803320854) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190542357) (lf 1144003926154002462) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 783720897994670124) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 828759092217905179) (lf 680011) (lf 680011)) (node (lf 1711438234393477180) (lf 1107975676206186532) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 999903581552459918) (lf 1144019869408149568) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 7896071253637961613364) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942032) (lf 1130538759688732742) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375405) (lf 9445795912016963928112) (lf 3375405) (lf 3375405))) (node (node (lf 26941055131685) (lf 810743593928343576) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 138004279394331) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 882782498684698636) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 1071971067906162768) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10537246859) (lf 117653516083224) (lf 10537246859) (lf 10537246859)) (node (lf 16308936883) (lf 1008892084880998428) (lf 16308936883) (lf 16308936883)) (node (lf 134705007206597) (lf 1130494776941264932) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 8560172038198548529174) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371463) (lf 1008900880973979692) (lf 47830836371463) (lf 47830836371463)) (node (lf 1581241) (lf 7896071249239915102252) (lf 1581241) (lf 1581241)) (node (lf 1663131) (lf 1098975073886666779) (lf 1663131) (lf 1663131)) (node (lf 2105473) (lf 8560172046994641551398) (lf 2105473) (lf 2105473))) (node (node (lf 319523) (lf 131955623747668) (lf 319523) (lf 319523)) (node (lf 35738222010417) (lf 8265006136212335362102) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 127553751547992) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 9445669815625443835960) (lf 3424567) (lf 3424567))) (node (node (lf 130303739076749) (lf 131953475354648) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 936833944040112140) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 7674584203072756809742) (lf 15906726059) (lf 15906726059)) (node (lf 3228009) (lf 9076861061328427384936) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1215997190170861578) (lf 878297595318222876) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 134702591025301) (lf 7084360459103108497438) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 1062939682415673380) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880247) (lf 7231916400593078714404) (lf 16577880247) (lf 16577880247))) (node (node (lf 5972893719) (lf 819754099167117364) (lf 5972893719) (lf 5972893719)) (node (lf 1466539) (lf 7084360467899201519662) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 1130537659237564472) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 7231952435987167510576) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 810733698323546136) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 8265060184905422045248) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1130538761970434152) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 8560226106682844512324) (lf 3178821) (lf 3178821))) (node (node (lf 61026049777679) (lf 117653516124184) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 747682759824424974) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855504637150434525356) (lf 9445624756539425865742) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3252619)))) (node (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 167129056133164) (lf 6715326497336932417564) (lf 167129056133164) (lf 167129056133164)) (node (lf 15101206733) (lf 1130493676355878932) (lf 15101206733) (lf 15101206733)) (node (lf 16040911023) (lf 882786896731209748) (lf 16040911023) (lf 16040911023))) (node (node (lf 1712305) (lf 864780749256523806) (lf 1712305) (lf 1712305)) (node (lf 93696104730989123407757334) (lf 8265060166213724373022) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106505241) (lf 137999850078246) (lf 48934106505241) (lf 48934106505241)) (node (lf 140753999134904) (lf 9445624768634053771300) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 990878240020267148) (lf 918839888039215168) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 1080980470479093806) (lf 12953559197) (lf 12953559197)) (node (lf 53332690018385) (lf 936857584546742342) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178789) (lf 9076689893756261417008) (lf 3178789) (lf 3178789))) (node (node (lf 1908921) (lf 1144001175226662936) (lf 1908921) (lf 1908921)) (node (lf 12027736542807803314182) (lf 1144037459110920264) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927751) (lf 9445471633052583362572) (lf 7449927751) (lf 7449927751)) (node (lf 3490133) (lf 9076734941847163109446) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138699) (lf 100066497314840) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 1080962877084827676) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 1130511268676403222) (lf 1744981) (lf 1744981)) (node (lf 141303419117745) (lf 7231871356900223533078) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117108525670547) (lf 878297596391964716) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405158271937331252) (lf 810742495758942252) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810643) (lf 891809493645049904) (lf 1810643) (lf 1810643)) (node (lf 14093889002893308969054) (lf 6789194543922755797030) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 6509813789) (lf 16107462728) (lf 6509813789) (lf 6509813789)) (node (lf 12953575607) (lf 918833285130944564) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 138002668650576) (lf 876645) (lf 876645)) (node (lf 3522861) (lf 882806687940509752) (lf 3522861) (lf 3522861))) (node (node (lf 26941055082509) (lf 918829986595848216) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 738675560435449868) (lf 5167996939) (lf 5167996939)) (node (lf 1621353597059760200) (lf 8707754992490189996044) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3318163) (lf 9076843033735778336848) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112710479093899) (lf 123151745310744) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 1080976071224557596) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 828752501791981604) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724904574675183108148) (lf 8560226081394077073430) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985488019) (lf 819750800632234030) (lf 100615985488019) (lf 100615985488019)) (node (lf 417835) (lf 918828887084433452) (lf 417835) (lf 417835)) (node (lf 794717) (lf 1153018270220419099) (lf 794717) (lf 794717)) (node (lf 8657838145) (lf 8560181054193896308774) (lf 8657838145) (lf 8657838145))) (node (node (lf 1466531) (lf 131955757965398) (lf 1466531) (lf 1466531)) (node (lf 8657575985) (lf 1008906378532159542) (lf 8657575985) (lf 8657575985)) (node (lf 1990891) (lf 138004682096728) (lf 1990891) (lf 1990891)) (node (lf 3211577) (lf 1153022668267257912) (lf 3211577) (lf 3211577))) (node (node (lf 8707709976289488486540) (lf 918834384642424856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 1044920335097200652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742765) (lf 747675609374965774) (lf 7315742765) (lf 7315742765)) (lf 3195245))) (node (node (node (lf 1171595) (lf 864780749122306076) (lf 1171595) (lf 1171595)) (node (lf 9002857885867424759956) (lf 1080962877219045406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 1130537657895387172) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 9445525689442251440164) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846101) (lf 1008905283517022260) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056363) (lf 819750794525327406) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 891820488761327684) (lf 8523620447) (lf 8523620447)) (node (lf 3424519) (lf 8707691961886615994416) (lf 3424519) (lf 3424519))) (node (node (lf 10847144912193109418018) (lf 918820090991050776) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663171) (lf 8265096213702441074752) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1130537662727225452) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 9445669822222513602628) (lf 3342661) (lf 3342661))) (node (node (lf 131403519221927) (lf 963882476215304216) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027382927) (lf 882790748645785614) (lf 14027382927) (lf 14027382927)) (node (lf 1957999) (lf 1044913185855569934) (lf 1957999) (lf 1957999)) (lf 3449251)))) (node (node (node (node (lf 2483134469) (lf 85766403489816) (lf 2483134469) (lf 2483134469)) (node (lf 106114751783085) (lf 8264852999531353325596) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843409) (lf 1130511268542185492) (lf 1843409) (lf 1843409)) (node (lf 141303419363565) (lf 936830092259754004) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 918821190502998046) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1080980469405351966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287234073) (lf 1130533259983028262) (lf 53332287234073) (lf 53332287234073)) (node (lf 2089211) (lf 8781587017975575740452) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 963875884313002048) (lf 1302559) (lf 1302559)) (node (lf 864795044384964764) (lf 7084369478396991160372) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8657838169) (lf 138001997561926) (lf 8657838169) (lf 8657838169)) (node (lf 3309861) (lf 8707800048277673082928) (lf 3309861) (lf 3309861))) (node (node (lf 7181017131) (lf 864785690750451736) (lf 7181017131) (lf 7181017131)) (node (lf 126458200121538) (lf 1144046260438679628) (lf 126458200121538) (lf 126458200121538)) (node (lf 6912794663) (lf 7674638245168773726220) (lf 6912794663) (lf 6912794663)) (node (lf 3490135) (lf 1071965570348023878) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13624254603) (lf 105557613084696) (lf 13624254603) (lf 13624254603)) (node (lf 16174817457) (lf 1080963976596471836) (lf 16174817457) (lf 16174817457)) (node (lf 64327135043605) (lf 1130531059885998102) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464106941382832) (lf 7231916392896497319958) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 116558702747794) (lf 864785690951942188) (lf 116558702747794) (lf 116558702747794)) (node (lf 12416639157) (lf 1080962878158569516) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 1130517867491098672) (lf 1827027) (lf 1827027)) (node (lf 14093884494345342271550) (lf 9445525690541763067942) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 4362313753) (lf 954875276826345539) (lf 4362313753) (lf 4362313753)) (node (lf 12819292335) (lf 131953475518516) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 1130533262801600592) (lf 942183) (lf 942183)) (node (lf 3211569) (lf 9445615772429915291704) (lf 3211569) (lf 3211569))) (node (node (lf 90673421238059478307651620) (lf 1144009971319816216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1925323) (lf 792718755963994124) (lf 1925323) (lf 1925323)) (node (lf 1908967) (lf 1044912086343942156) (lf 1908967) (lf 1908967)) (node (lf 3490145) (lf 1071984262045827160) (lf 3490145) (lf 3490145)))) (node (node (node (lf 112711552966797) (lf 16107724824) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638464533) (lf 1080987066340999196) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653250196) (lf 891802896575283236) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443547829) (lf 1153003976569585686) (lf 16443547829) (lf 16443547829))) (node (node (lf 100066162565266) (lf 107214061240366) (lf 100066162565266) (lf 100066162565266)) (node (lf 1548467) (lf 8265060173910305767468) (lf 1548467) (lf 1548467)) (node (lf 761933) (lf 1130511270958104632) (lf 761933) (lf 761933)) (node (lf 141304358904001) (lf 9445669805729839185958) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10773348927599370608674) (lf 131956429316192) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 9445602264933595545776) (lf 1080987068085829686) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990819) (lf 140746079010843) (lf 1990819) (lf 1990819)) (node (lf 3440955) (lf 9445804923614265196600) (lf 3440955) (lf 3440955))) (node (node (lf 26941189349415) (lf 1144014369366392856) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 1071941932861472780) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 828740402667782158) (lf 132507057873069) (lf 132507057873069)) (lf 3244399))) (node (node (node (lf 96217938911371) (lf 1008895937198424092) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 1080963976730689566) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 1153059504323035172) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249001717) (lf 828752497295687716) (lf 17249001717) (lf 17249001717))) (node (node (lf 253979) (lf 864791194952532022) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 1080963977804431406) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 107758045659163) (lf 8523603999) (lf 8523603999)) (node (lf 3162383) (lf 7305793455477668479024) (lf 3162383) (lf 3162383))) (node (node (lf 15503646887) (lf 1144000075715018776) (lf 15503646887) (lf 15503646887)) (node (lf 42336097181701) (lf 1080981571198697536) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443613413) (lf 1153059509154873452) (lf 16443613413) (lf 16443613413)) (node (lf 3342663) (lf 1098986069003272260) (lf 3342663) (lf 3342663))) (node (node (lf 131404458746023) (lf 1008922871206674456) (lf 131404458746023) (lf 131404458746023)) (node (lf 14966907023) (lf 936833944174329870) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735787) (lf 9076861011850404134926) (lf 140203907735787) (lf 140203907735787)) (lf 3391869))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 8781505959783715651726) (lf 1144031961552699416) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159822) (lf 1130531059349127182) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192058031) (lf 7674593213570546450452) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879440525) (lf 774708756708950046) (lf 11879440525) (lf 11879440525)) (node (lf 65424767508519) (lf 8265006123018195828766) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108003719927611542) (lf 1130511269750145062) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577798329) (lf 8560172045895129923620) (lf 16577798329) (lf 16577798329))) (node (node (lf 1269907) (lf 1008906383028650038) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 9371810776238875213870) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 1062957274601717828) (lf 1827031) (lf 1827031)) (node (lf 3277079) (lf 9076680886557006659632) (lf 3277079) (lf 3277079))) (node (node (lf 1515687) (lf 864777994168942616) (lf 1515687) (lf 1515687)) (node (lf 1026937276964839618) (lf 954875276826345544) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369543845) (lf 1153055655428358260) (lf 15369543845) (lf 15369543845)) (node (lf 3539277) (lf 9076861041537218084932) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1543626759) (lf 94568939094040) (lf 1543626759) (lf 1543626759)) (node (lf 16174686383) (lf 1080958479038251036) (lf 16174686383) (lf 16174686383)) (node (lf 16175079633) (lf 1130537656821645332) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363505) (lf 1062930883168370708) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7748434236364146507923) (lf 1008893184392585246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 9371954882630858309662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761931) (lf 1153012772662198299) (lf 761931) (lf 761931)) (node (lf 1711438234930479196) (lf 1062939679261392932) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 855771350710796430) (lf 131954281570368) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 864790089333997620) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942032) (lf 1071965573368102982) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260711) (lf 1107982273275953200) (lf 3260711) (lf 3260711))) (node (node (lf 15772016811) (lf 1008900880973791256) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 1144046261780856928) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 8707691942095406694412) (lf 16040911047) (lf 16040911047)) (node (lf 3293529) (lf 9445831952908610863174) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9887652997285959254020) (lf 112163272884248) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7717953587) (lf 8265006121918684200988) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400518164) (lf 1153006726825377814) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 9445561710542689075222) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650343447) (lf 918841537910636588) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526453) (lf 1080963977670213676) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 1130531061630828592) (lf 2056403) (lf 2056403)) (node (lf 9445881521099733975230) (lf 7305793449980110340134) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1297089473536032792) (lf 1144026463994478659) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 17114325151) (lf 864791188845625398) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 1153035864219058256) (lf 1990885) (lf 1990885)) (node (lf 3506485) (lf 936849883469054008) (lf 3506485) (lf 3506485))) (node (node (lf 130304812916909) (lf 954862082686615576) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710733) (lf 1130511268005314572) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 9445831921022773657612) (lf 7449976939) (lf 7449976939)) (node (lf 3342691) (lf 1108016358136594520) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9961448981879698046982) (lf 774708756574732316) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93091568025198314593337380) (lf 1080958479172468766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003799) (lf 137999715860516) (lf 65426781003799) (lf 65426781003799)) (node (lf 13798700558169410289718) (lf 747687704002871332) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759301653) (lf 131953073610798) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564843) (lf 1080987067414741036) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 1130531062167699512) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 9076861025044543668262) (lf 3187075) (lf 3187075))) (node (node (lf 15369412773) (lf 711654505045000216) (lf 15369412773) (lf 15369412773)) (node (lf 1597507) (lf 1144019866924679232) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 1071984265065775208) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 8707755023276515573828) (lf 3408193) (lf 3408193))) (node (node (lf 61026184060943) (lf 1008911876090232856) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 1153059502712422412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 9445615749340171108366) (lf 130307497500845) (lf 130307497500845)) (lf 3277173)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 35737416622125) (lf 6346391615862070296604) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 1130534357884059662) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 7231952420594004721684) (lf 17114718443) (lf 17114718443))) (node (node (lf 1450125) (lf 810737553727979550) (lf 1450125) (lf 1450125)) (node (lf 93696104730989123407855654) (lf 131951999123486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603545) (lf 1130517866820010022) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248886969) (lf 8560181053094384680996) (lf 17248886969) (lf 17248886969))) (node (node (lf 85837127663780156267462668) (lf 105564055601216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499741) (lf 1144009971320029230) (lf 499741) (lf 499741)) (node (lf 1826975) (lf 1130537660042870852) (lf 1826975) (lf 1826975)) (node (lf 3359007) (lf 8560181059691454447664) (lf 3359007) (lf 3359007))) (node (node (lf 1908901) (lf 963857187447488536) (lf 1908901) (lf 1908901)) (node (lf 1026937276964839618) (lf 1144030862041055304) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7986815079) (lf 7305649320498383061004) (lf 7986815079) (lf 7986815079)) (node (lf 3375445) (lf 8560226107782356140102) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4764917767) (lf 107214061027352) (lf 4764917767) (lf 4764917767)) (node (lf 12953460909) (lf 7084360458003596869660) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 1130494776001740822) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347153) (lf 738672808166719510) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46732801155093) (lf 1144001175226966046) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 1080959579623637036) (lf 35737953558553) (lf 35737953558553)) (node (lf 679963) (lf 1130504673351368752) (lf 679963) (lf 679963)) (node (lf 1711431637323710524) (lf 1153011673150980132) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 8191210140077751713934) (lf 1144019866924638272) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 8265006135112823734324) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668560) (lf 1153030366660919366) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391789) (lf 9445831940813982957616) (lf 3391789) (lf 3391789))) (node (node (lf 24741897609229) (lf 819750793317302296) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745221) (lf 639588114712608780) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 8560172032700990390284) (lf 15503777959) (lf 15503777959)) (node (lf 3440987) (lf 1098992666073038928) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11610988683) (lf 117660831105048) (lf 11610988683) (lf 11610988683)) (node (lf 12282388627) (lf 131951864905756) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 792723697592205339) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679221) (lf 9445615753738217619478) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447049751) (lf 131952939393068) (lf 47832447049751) (lf 47832447049751)) (node (lf 499739) (lf 8265006130714777223212) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 1130537658700693552) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8658083937) (lf 9445615762534310641702) (lf 8658083937) (lf 8658083937))) (node (node (lf 1351843) (lf 1144030862041055299) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 1080969475899523126) (lf 4362543153) (lf 4362543153)) (node (lf 1990887) (lf 138004279394392) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 1044936275599753272) (lf 3506487) (lf 3506487))) (node (node (lf 6936768500368374268044) (lf 1144013269854748696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 1130517865075179532) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 738668410120208398) (lf 16040943787) (lf 16040943787)) (node (lf 3260777) (lf 9076870070726705397868) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1215997190170861574) (lf 810733699330375708) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702322458773) (lf 810734799177547806) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 1130533259848810532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 7305703376888051138596) (lf 17114783975) (lf 17114783975))) (node (node (lf 48932092846103) (lf 864790095440904244) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466523) (lf 8264952088618760306734) (lf 1466523) (lf 1466523)) (node (lf 1008927826794610844) (lf 1130538758749208632) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3449251) (lf 7305739412282139934768) (lf 3449251) (lf 3449251))) (node (node (lf 30239724199943) (lf 819740897712504856) (lf 30239724199943) (lf 30239724199943)) (node (lf 680003) (lf 1080976073640476736) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 1153059508886437992) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 8707800059272789360708) (lf 3195205) (lf 3195205))) (node (node (lf 91276186993368266130636814) (lf 123151745351704) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 1130494775464869902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218401956012) (lf 936826793724870670) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3277175)))) (node (node (node (node (lf 1335443) (lf 10939293720) (lf 1335443) (lf 1335443)) (node (lf 167130062790702) (lf 7084261378811794538524) (lf 167130062790702) (lf 167130062790702)) (node (lf 16174948557) (lf 1130494775867523092) (lf 16174948557) (lf 16174948557)) (node (lf 17114718383) (lf 8560172037099036901396) (lf 17114718383) (lf 17114718383))) (node (node (lf 114361021612172) (lf 864777994370547742) (lf 114361021612172) (lf 114361021612172)) (node (lf 101717107859607) (lf 1080976071358775326) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 1044926383417786406) (lf 53332287332425) (lf 53332287332425)) (node (lf 135256306679992) (lf 936838888352776228) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 990895282651873428) (lf 918839882200670272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 8265105211006091182126) (lf 12685058221) (lf 12685058221)) (node (lf 8657838175) (lf 1130517868967493702) (lf 8657838175) (lf 8657838175)) (node (lf 3195173) (lf 9445624775231123537968) (lf 3195173) (lf 3195173))) (node (node (lf 1044936280432230564) (lf 783720896249823256) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 98531217821732469624815622) (lf 1080980472492359756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927719) (lf 6789194529629104635916) (lf 7449927719) (lf 7449927719)) (node (lf 3359063) (lf 9445669823322025230406) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1006739467) (lf 100060054863896) (lf 1006739467) (lf 1006739467)) (node (lf 132504104607917) (lf 7084369465202851627036) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327403610181) (lf 1130512368188047382) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445818464107210014928) (lf 7674593214670058078230) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117110136283283) (lf 810742501865848876) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405154423445291032) (lf 7527082324569524437036) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810635) (lf 1130512369932877872) (lf 1810635) (lf 1810635)) (node (lf 14093889002893308969022) (lf 7231916401692590342182) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 4362330137) (lf 16107724872) (lf 4362330137) (lf 4362330137)) (node (lf 12953575599) (lf 954862082686779444) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 1044949473161969744) (lf 942181) (lf 942181)) (node (lf 3359023) (lf 8560172056890246201400) (lf 3359023) (lf 3359023))) (node (node (lf 59926672416805) (lf 963865983540641816) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679563) (lf 1130493675819008012) (lf 1679563) (lf 1679563)) (node (lf 1621353597059760200) (lf 9445624755439914237964) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3375457) (lf 9076861048134287851600) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11611119757) (lf 123158389325848) (lf 11611119757) (lf 11611119757)) (node (lf 31339638579237) (lf 9371864809538799108124) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 1130504672546062372) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662549) (lf 9445669796933746163734) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171532435) (lf 864786796906020910) (lf 118208171532435) (lf 118208171532435)) (node (lf 417819) (lf 963864884029227052) (lf 417819) (lf 417819)) (node (lf 6510321693) (lf 1153018272033013808) (lf 6510321693) (lf 6510321693)) (node (lf 17249067249) (lf 9445624769733565399078) (lf 17249067249) (lf 17249067249))) (node (node (lf 1351717) (lf 131955757334595) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 131953609736246) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925315) (lf 138005084799064) (lf 1925315) (lf 1925315)) (node (lf 3277113) (lf 8707908139066776682552) (lf 3277113) (lf 3277113))) (node (node (lf 8707709974640019669132) (lf 963870381587218456) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 1130531059214909452) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 9445525677347623534606) (lf 7315497005) (lf 7315497005)) (lf 3244397))) (node (node (node (lf 11745353871) (lf 864776894858919964) (lf 11745353871) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 7084369466302363254814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 1130538757407031332) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 7231952429390097743908) (lf 16577781943) (lf 16577781943))) (node (node (lf 5973155865) (lf 1008905279020490804) (lf 5973155865) (lf 5973155865)) (node (lf 2056347) (lf 7527091332868290822190) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 1130512371275055172) (lf 6510338079) (lf 6510338079)) (node (lf 3178765) (lf 9002839867066505691184) (lf 3178765) (lf 3178765))) (node (node (lf 10847144907794593103878) (lf 963856087935844376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 1080980471687053376) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1108015261108060268) (lf 15906709733) (lf 15906709733)) (node (lf 3162439) (lf 1044942872669519940) (lf 3162439) (lf 3162439))) (node (node (lf 131404458762415) (lf 1008918473160097816) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730767) (lf 1130511268139532302) (lf 16040730767) (lf 16040730767)) (node (lf 69826438324271) (lf 1098956382189322254) (lf 69826438324271) (lf 69826438324271)) (lf 3187075)))) (node (node (node (node (lf 4630618117) (lf 107212852920344) (lf 4630618117) (lf 4630618117)) (node (lf 11879702701) (lf 1080950782456741916) (lf 11879702701) (lf 11879702701)) (node (lf 1974481) (lf 1130512368053829652) (lf 1974481) (lf 1974481)) (node (lf 132507192107217) (lf 8560226080294565445652) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 918841536971112478) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 8265105202209998159902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438565912) (lf 1071947981182058534) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2056435) (lf 9002947946860493013028) (lf 2056435) (lf 2056435))) (node (node (lf 2080563215) (lf 963875879145463872) (lf 2080563215) (lf 2080563215)) (node (lf 1564735) (lf 819754093060210740) (lf 1564735) (lf 1564735)) (node (lf 8657838161) (lf 1044943975603830854) (lf 8657838161) (lf 8657838161)) (node (lf 3326245) (lf 9445669811227397324848) (lf 3326245) (lf 3326245))) (node (node (lf 11745468587) (lf 94562832187416) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 8265105231896812109908) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 792710506137124876) (lf 16577798375) (lf 16577798375)) (node (lf 3539287) (lf 1153030364848652358) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11476787339) (lf 107215269134360) (lf 11476787339) (lf 11476787339)) (node (lf 1974449) (lf 864776895194464284) (lf 1974449) (lf 1974449)) (node (lf 102762974726248130400632900) (lf 1130533258909286422) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818463007429755056) (lf 7674638250666331865110) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 116560313360530) (lf 878307491996762156) (lf 116560313360530) (lf 116560313360530)) (node (lf 12416639157) (lf 9371756731943835041836) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 96762929217563) (lf 1827019) (lf 1827019)) (node (lf 141304358953199) (lf 7231952430489609371686) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 6509797401) (lf 963882476215304259) (lf 6509797401) (lf 6509797401)) (node (lf 12819292319) (lf 1144013269854912564) (lf 12819292319) (lf 12819292319)) (node (lf 942187) (lf 1071971070926241872) (lf 942187) (lf 942187)) (node (lf 3244337) (lf 7674737348549831868472) (lf 3244337) (lf 3244337))) (node (node (lf 90673421238059478307651596) (lf 819754091852234776) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 1130500272888872972) (lf 1663115) (lf 1663115)) (node (lf 16175145189) (lf 1062926485121859596) (lf 16175145189) (lf 16175145189)) (node (lf 3514795) (lf 1153049056546455640) (lf 3514795) (lf 3514795)))) (node (node (node (lf 918828892453707914) (lf 139648916504600) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864357) (lf 9371954881531346681884) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 1130512369127571492) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 9445777883324803252246) (lf 16443416757) (lf 16443416757))) (node (node (lf 117658348609682) (lf 918829992434565166) (lf 117658348609682) (lf 117658348609682)) (node (lf 1548459) (lf 1080976072298299436) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 1130512370469748792) (lf 6241755165) (lf 6241755165)) (node (lf 17248952545) (lf 1044926379995103270) (lf 17248952545) (lf 17248952545))) (node (node (lf 10773348923200854310916) (lf 1144037461594194016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 9371954895824997842998) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 140747891277912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506491) (lf 9445831945212029468728) (lf 3506491) (lf 3506491))) (node (node (lf 61026184060971) (lf 105557948629016) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323589) (lf 1130534357749841932) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 9445561706144642564110) (lf 130307900154029) (lf 130307900154029)) (lf 3285391))) (node (node (node (lf 10671480971) (lf 1008892084880957468) (lf 10671480971) (lf 10671480971)) (node (lf 31339772796967) (lf 864777994706092062) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 792724797103849499) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896681) (lf 9445561718239270469668) (lf 16577896681) (lf 16577896681))) (node (node (lf 221203) (lf 864791188510081078) (lf 221203) (lf 221203)) (node (lf 4362575917) (lf 864786790799114286) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 107762542116932) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 7674728336952530599984) (lf 3211535) (lf 3211535))) (node (node (lf 127005875364007) (lf 774706000279355416) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943860034904130) (lf 9371909865326282195008) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676933) (lf 1130537662861443182) (lf 15906676933) (lf 15906676933)) (node (lf 3375437) (lf 1107993268392230980) (lf 3375437) (lf 3375437))) (node (node (lf 131403384938639) (lf 131955623100440) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 1130517865209397262) (lf 16040648847) (lf 16040648847)) (node (lf 16175194347) (lf 9445795893325266255886) (lf 16175194347) (lf 16175194347)) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 8781505959783715618958) (lf 131956428505112) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065127054) (lf 1062934733740933134) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114734831) (lf 747678907909849108) (lf 17114734831) (lf 17114734831))) (node (node (lf 1450127) (lf 774706001822973982) (lf 1450127) (lf 1450127)) (node (lf 65424767508503) (lf 1080969474288910366) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553853078) (lf 891803996086911014) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17248985321) (lf 9445615761434799013924) (lf 17248985321) (lf 17248985321))) (node (node (lf 1269899) (lf 1008906378532118582) (lf 1269899) (lf 1269899)) (node (lf 499765) (lf 954858784151896110) (lf 499765) (lf 499765)) (node (lf 17114587351) (lf 1130533261996294212) (lf 17114587351) (lf 17114587351)) (node (lf 3326231) (lf 9445615768031868780592) (lf 3326231) (lf 3326231))) (node (node (lf 1908903) (lf 86866250678296) (lf 1908903) (lf 1908903)) (node (lf 116561924366530) (lf 1008918473160097864) (lf 116561924366530) (lf 116561924366530)) (node (lf 9003074085041038983332) (lf 1153059509691744372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178833) (lf 9445804930211334963268) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617368583) (lf 94562496643096) (lf 2617368583) (lf 2617368583)) (node (lf 12953460911) (lf 7084333436405832597532) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 1130538756333289492) (lf 5839167571) (lf 5839167571)) (node (lf 132507191877809) (lf 9076861015148939018260) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 131952335372318) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1144046257351671838) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 1153012774474874918) (lf 761883) (lf 761883)) (node (lf 1711438234930479164) (lf 1071946878650351652) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 999886538786652302) (lf 131954280783936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 7527136372163099492404) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095056) (lf 1130534361642156102) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309863) (lf 1153018270220746800) (lf 3309863) (lf 3309863))) (node (node (lf 8633859947400709554314) (lf 131952938418200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 137999849668635) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 9445561705045130936332) (lf 16040911015) (lf 16040911015)) (node (lf 3342681) (lf 1044949469739286608) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9887797112474035109892) (lf 116559171977240) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12282405043) (lf 1080969474154692636) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 1153059503383511062) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 7674728322658879438870) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836387863) (lf 963864884029186092) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526453) (lf 864785691287486508) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 1062946279485440048) (lf 1728667) (lf 1728667)) (node (lf 9445881521099197104318) (lf 7674728331454972461094) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1335331) (lf 963886874261880899) (lf 1335331) (lf 1335331)) (node (lf 9371810785588483047582) (lf 7527136373262611120182) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876163) (lf 1153059507275825232) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 8560226100085774745656) (lf 3359031) (lf 3359031))) (node (node (lf 130304007577741) (lf 963869282075574296) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 891797947766325260) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 7231790287708884205582) (lf 16040960235) (lf 16040960235)) (node (lf 3178857) (lf 1153052355081388120) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1215988393071165446) (lf 878296495806578716) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 93091568025198314593337364) (lf 6641611579735509680158) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 1044925283906158628) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783987) (lf 9445480653445977653284) (lf 17114783987) (lf 17114783987))) (node (node (lf 48929945346069) (lf 131954482987054) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564827) (lf 9371954890327439704108) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 1130533261190987832) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 9445795906519405789222) (lf 3285391) (lf 3285391))) (node (node (lf 125906229502117) (lf 774704900767711256) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 7822338327135587500096) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 1130534363923857512) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 9445624786226239815748) (lf 3522881) (lf 3522881))) (node (node (lf 25841409253391) (lf 131954280759320) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 1130485979371716622) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994218402152652) (lf 891790797451083790) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3342709)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474381430828) (lf 6420178592157042720796) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 184723389907016) (lf 1130538755930636302) (lf 184723389907016) (lf 184723389907016)) (node (lf 16040943791) (lf 9445561709443177447444) (lf 16040943791) (lf 16040943791))) (node (node (lf 1712269) (lf 819744752982736926) (lf 1712269) (lf 1712269)) (node (lf 93696104730989123407855638) (lf 7822338308443889827870) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348809) (lf 91265370996763) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753999134952) (lf 8707755005684329529380) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 103914386137229) (lf 105557948653632) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 8265060175009817395246) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 1130538759554515012) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 8707755012281399296048) (lf 3490079) (lf 3490079))) (node (node (lf 1515697) (lf 1008893184392282136) (lf 1515697) (lf 1515697)) (node (lf 1630279) (lf 1008923970718318664) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 7674584201973245181964) (lf 7047274567) (lf 7047274567)) (node (lf 3391829) (lf 8707800060372300988486) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4765048839) (lf 98966985670680) (lf 4765048839) (lf 4765048839)) (node (lf 1450157) (lf 7527082315773431414812) (lf 1450157) (lf 1450157)) (node (lf 16309215443) (lf 1130500273559961622) (lf 16309215443) (lf 16309215443)) (node (lf 141303419314385) (lf 9076536757075279380502) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46732801187861) (lf 783720904101576748) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542169) (lf 6715425585324827770924) (lf 35737953542169) (lf 35737953542169)) (node (lf 12765570287955020955674) (lf 882802294390292528) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2089087) (lf 9076861023945032040484) (lf 2089087) (lf 2089087))) (node (node (lf 2080612377) (lf 112161125400648) (lf 2080612377) (lf 2080612377)) (node (lf 8523341871) (lf 1080969475765305396) (lf 8523341871) (lf 8523341871)) (node (lf 140752589652176) (lf 1153059506604736582) (lf 140752589652176) (lf 140752589652176)) (node (lf 3457325) (lf 7305793459875714990136) (lf 3457325) (lf 3457325))) (node (node (lf 59926403964965) (lf 864786790262095896) (lf 59926403964965) (lf 59926403964965)) (node (lf 57730333810761) (lf 698136016963354636) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 891789697939456012) (lf 1908841) (lf 1908841)) (node (lf 3473755) (lf 1107999865461997648) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13758472331) (lf 123151745048600) (lf 13758472331) (lf 13758472331)) (node (lf 16308953267) (lf 7896125283639350624284) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 792723704772952100) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564533) (lf 9445624760937472376854) (lf 7852564533) (lf 7852564533))) (node (node (lf 84023517546404981246148614) (lf 131954482970668) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516147) (lf 1080969475228434476) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 1107982273275625499) (lf 6510321749) (lf 6510321749)) (node (lf 8658083905) (lf 7674737338654227218470) (lf 8658083905) (lf 8658083905))) (node (node (lf 1368227) (lf 1008923970718318659) (lf 1368227) (lf 1368227)) (node (lf 70922862534705) (lf 954863182198407222) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892547) (lf 129752774836312) (lf 1892547) (lf 1892547)) (node (lf 3522871) (lf 1062950674377670712) (lf 3522871) (lf 3522871))) (node (node (lf 8707709976289488486564) (lf 864791188308672536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 85221547114508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 9445471634152094990350) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309929) (lf 9445804952201567518828) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10671480971) (lf 819744752848519196) (lf 10671480971) (lf 10671480971)) (node (lf 6936804533563976614036) (lf 7527082316872943042590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 1071946881670430756) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17114783959) (lf 7674638258362913259556) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410069) (lf 864790088998453300) (lf 3825410069) (lf 3825410069)) (node (lf 2056371) (lf 1080962878292787246) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1153022670079524920) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 7674674293757002055728) (lf 3514795) (lf 3514795))) (node (node (lf 56628540203047) (lf 864776894657298456) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 9371864829330008408128) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1071986464089030764) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 9002947964452679057476) (lf 3227973) (lf 3227973))) (node (node (lf 91277957943850287122169894) (lf 16106717208) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 1130500273023090702) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1067481769849749676) (lf 9002947934765865107470) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3309943)))) (node (node (node (node (lf 1597587) (lf 123156241842243) (lf 1597587) (lf 1597587)) (node (lf 167130062790700) (lf 7526983236581629083676) (lf 167130062790700) (lf 167130062790700)) (node (lf 1712333) (lf 1130500273425743892) (lf 1712333) (lf 1712333)) (node (lf 9372026984762366017710) (lf 891794095985967124) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1204243) (lf 878307491057238046) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 9371864810638310735902) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 1130531060959739942) (lf 53332287332377) (lf 53332287332377)) (node (lf 140753999036600) (lf 8560226089090658467876) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 990895282651873420) (lf 954868685058244672) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 1080987067548958766) (lf 12685058205) (lf 12685058205)) (node (lf 53332555800657) (lf 108857557303323) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227941) (lf 936845485422542896) (lf 3227941) (lf 3227941))) (node (node (lf 1400875) (lf 810742494416699416) (lf 1400875) (lf 1400875)) (node (lf 12027736550504384708614) (lf 1080987069562224716) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798663) (lf 7231916387398939181068) (lf 7986798663) (lf 7986798663)) (node (lf 3408215) (lf 1044943972181147718) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9597722763) (lf 105557411520536) (lf 9597722763) (lf 9597722763)) (node (lf 16174686381) (lf 7527091322972686172188) (lf 16174686381) (lf 16174686381)) (node (lf 48933972254741) (lf 1130517865746268182) (lf 48933972254741) (lf 48933972254741)) (node (lf 8892402629997261095088) (lf 747680007421476886) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 117110136348821) (lf 819749701120606252) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937331224) (lf 7822230229749414133804) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056413) (lf 936845484885409819) (lf 2056413) (lf 2056413)) (node (lf 14093889002893308837950) (lf 7305703377987562766374) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 6509813785) (lf 139646433034307) (lf 6509813785) (lf 6509813785)) (node (lf 12953575583) (lf 963869282075738164) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 1130531063778312272) (lf 827459) (lf 827459)) (node (lf 3457327) (lf 8707746009480191049784) (lf 3457327) (lf 3457327))) (node (node (lf 59926672416781) (lf 1008901980485435416) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 747682759690207244) (lf 15772262603) (lf 15772262603)) (node (lf 197919140266056) (lf 936825694213242892) (lf 197919140266056) (lf 197919140266056)) (node (lf 3408225) (lf 9445831958406169002064) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13758603405) (lf 16107462680) (lf 13758603405) (lf 13758603405)) (node (lf 29140480991253) (lf 8265096193911231774748) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098995421161226388) (lf 882795697320525860) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662517) (lf 1044917583902081046) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782145171) (lf 864786790463569966) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455200006170) (lf 1008900880974020652) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820749) (lf 1153059505128341552) (lf 6241820749) (lf 6241820749)) (node (lf 17249067233) (lf 936839987864404006) (lf 17249067233) (lf 17249067233))) (node (node (lf 29140078338053) (lf 131956429054048) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197695665) (lf 8265105215404137693238) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925283) (lf 135247849783323) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 9076861034940148318264) (lf 3359035) (lf 3359035))) (node (node (lf 8707709976289488437388) (lf 1008906378532012056) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 1062934733606715404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429720636300764741676) (lf 7231952417295469838350) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3162479))) (node (node (node (lf 1302671) (lf 878307490923020316) (lf 1302671) (lf 1302671)) (node (lf 9002857884217955877012) (lf 7527091324072197799966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 1153011673150554139) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577650871) (lf 7305739405685070168100) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330573028832560988180) (lf 131953476263988) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150015983770) (lf 7896026214343152943150) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 936856485035114564) (lf 8523604055) (lf 8523604055)) (node (lf 3195149) (lf 9076626843361478115376) (lf 3195149) (lf 3195149))) (node (node (lf 10847144912192639614982) (lf 1008892084880637976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 9371900858127027437632) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1130538762238869612) (lf 16443580645) (lf 16443580645)) (node (lf 3260743) (lf 1062957271447437380) (lf 3260743) (lf 3260743))) (node (node (lf 131403384971407) (lf 131955086163992) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681671) (lf 891797947900542990) (lf 16040681671) (lf 16040681671)) (node (lf 69826438291503) (lf 1107963581578280974) (lf 69826438291503) (lf 69826438291503)) (lf 3219847)))) (node (node (node (node (lf 2483200005) (lf 89620801110040) (lf 2483200005) (lf 2483200005)) (node (lf 132503030849709) (lf 9371657643955939688476) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353741) (lf 137998642118676) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363561) (lf 9076734914359372414996) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161191059) (lf 954849988058832926) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1080981568916996126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691760790363645214744) (lf 1130534359494672422) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056427) (lf 9076734923155465437220) (lf 2056427) (lf 2056427))) (node (node (lf 86441664369572064459407374) (lf 1008911880586788928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 8264961099116549947444) (lf 4362592311) (lf 4362592311)) (node (lf 106390194929471084095537232) (lf 1130531063107223622) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3162407) (lf 1044931877553242160) (lf 3162407) (lf 3162407))) (node (node (lf 11611234443) (lf 918828887084204056) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964805) (lf 1080987070099095636) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 9445525676248111906828) (lf 15638257863) (lf 15638257863)) (node (lf 3178841) (lf 9445777909713082318918) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7453250302387237781643) (lf 10939334680) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817457) (lf 7527136358968959959068) (lf 16174817457) (lf 16174817457)) (node (lf 102762089264516544363790356) (lf 1130534358420930582) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 792716003695263766) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087519248530) (lf 94568939323436) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526455) (lf 7084369473998944649260) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 96767425839152) (lf 2056415) (lf 2056415)) (node (lf 141304358887615) (lf 7674674288259443916838) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6510092317) (lf 1008918473160097859) (lf 6510092317) (lf 6510092317)) (node (lf 17114325175) (lf 1080981570393391156) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 1130534362313244752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309873) (lf 891813887195267128) (lf 3309873) (lf 3309873))) (node (node (lf 90673421238057828838834188) (lf 864790088797028376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 828747552983023628) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 1152998479011446796) (lf 16175145189) (lf 16175145189)) (node (lf 3162467) (lf 1099008059235991640) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1171471) (lf 139646432993304) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 1144046257217454108) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 936838892849070116) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 9076861016248450646038) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117659959222418) (lf 918841538044854318) (lf 117659959222418) (lf 117659959222418)) (node (lf 1548443) (lf 1080980470344876076) (lf 1548443) (lf 1548443)) (node (lf 761885) (lf 1130517868027969592) (lf 761885) (lf 761885)) (node (lf 17248952513) (lf 1062940778773020710) (lf 17248952513) (lf 17248952513))) (node (node (lf 10773348927598900822020) (lf 1144037459110920259) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231151792) (lf 954868679756546112) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876069) (lf 140754333728856) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7674737355146901635140) (lf 3522875) (lf 3522875))) (node (node (lf 34637904994343) (lf 918839882200645656) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 1130537656284774412) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 7305793436785970806798) (lf 132507057823949) (lf 132507057823949)) (lf 3342703))) (node (node (node (lf 11745222795) (lf 131952335355932) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796951) (lf 7527136360068471586846) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951430) (lf 1130500274633703462) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577896633) (lf 7305793448880598712356) (lf 16577896633) (lf 16577896633))) (node (node (lf 221195) (lf 100066497462326) (lf 221195) (lf 221195)) (node (lf 4362575901) (lf 7896071250339426730030) (lf 4362575901) (lf 4362575901)) (node (lf 1843423) (lf 138001863344196) (lf 1843423) (lf 1843423)) (node (lf 3244303) (lf 882802289893998640) (lf 3244303) (lf 3244303))) (node (node (lf 1035927981531652258) (lf 783713199668314136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 1080987068756918336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 1130538762373087342) (lf 15906676901) (lf 15906676901)) (node (lf 3391821) (lf 1153029265337024580) (lf 3391821) (lf 3391821))) (node (node (lf 7010555477762724118670) (lf 1144030862041055256) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159878) (lf 85221681332238) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507192090799) (lf 9445831922122285285390) (lf 132507192090799) (lf 132507192090799)) (lf 3441021))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 8781505959233624260750) (lf 1144037459110920216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770662473870) (lf 1130533258372415502) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203907735727) (lf 7674638249566820237332) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1712271) (lf 878296495940796446) (lf 1712271) (lf 1712271)) (node (lf 65424633258023) (lf 9371810767442782191646) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348821) (lf 1130512369261789222) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248985273) (lf 7674737337554715590692) (lf 17248985273) (lf 17248985273))) (node (node (lf 1286173) (lf 131953610481718) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 1008901980485648430) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 1071964473856475204) (lf 14967038111) (lf 14967038111)) (node (lf 3375385) (lf 7674737344151785357360) (lf 3375385) (lf 3375385))) (node (node (lf 1450149) (lf 918821190502694936) (lf 1450149) (lf 1450149)) (node (lf 125358017388738) (lf 1008922871206674504) (lf 125358017388738) (lf 125358017388738)) (node (lf 1892455) (lf 1153059509825962102) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 9445831951809099235396) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764852231) (lf 107213926793240) (lf 4764852231) (lf 4764852231)) (node (lf 132504104607919) (lf 8264925057125391384604) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 1153059503249293332) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 9445831925420820168724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 29139004497941) (lf 131951999082526) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 7084333445201925619756) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 1153059504457252902) (lf 778267) (lf 778267)) (node (lf 1711438234930348092) (lf 1098968476817227812) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 999903581552459926) (lf 131954483134528) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 7822284277342989189172) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668572) (lf 1130537660177088582) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326247) (lf 9076861030542101807152) (lf 3326247) (lf 3326247))) (node (node (lf 1417261) (lf 1144008871808172056) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 16845045787) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 7305793435686459179020) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 1062963868517204048) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9887797121270128132100) (lf 116553870237720) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12148170899) (lf 9371810766343270563868) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 747687708499165220) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 882787996242837526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447000599) (lf 1008900885470511148) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515701) (lf 7527136367765052981292) (lf 1515701) (lf 1515701)) (node (lf 2056395) (lf 1130533260654116912) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 882796792335859750) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 303139) (lf 1008922871206674499) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 127550328864795) (lf 1876131) (lf 1876131)) (node (lf 3408183) (lf 8707800052675719594040) (lf 3408183) (lf 3408183))) (node (node (lf 130304812884133) (lf 1008905279020367896) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 1130512367516958732) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 9445408583757311688718) (lf 15906726091) (lf 15906726091)) (node (lf 3211625) (lf 1153055653616320600) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1215997189164187654) (lf 783715955829489692) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 93091568025198314593222676) (lf 8264925058224903012382) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215151174) (lf 1130531060825522212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880279) (lf 6789194542823244169252) (lf 16577880279) (lf 16577880279))) (node (node (lf 3825410071) (lf 1144009973803499566) (lf 3825410071) (lf 3825410071)) (node (lf 2056383) (lf 1144046258291195948) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 1130534360702631992) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 9445831935316424818726) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682631049378) (lf 783712100156669976) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 7896125303430559924288) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 1130537662458789992) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 936856480538820676) (lf 3547567) (lf 3547567))) (node (node (lf 61026049810471) (lf 1144019866924613656) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707800064226900869260) (lf 1130493675953225742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080994218402152620) (lf 8560181040999756775438) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3162487)))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 1369129474381430828) (lf 6641539521041959993372) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 184724396580936) (lf 1153059502846640142) (lf 184724396580936) (lf 184724396580936)) (node (lf 17114718439) (lf 7674728321559367811092) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202701) (lf 819741998096760862) (lf 14027202701) (lf 14027202701)) (node (lf 93696104703966975552176150) (lf 7896125284738862252062) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348761) (lf 91269867700262) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153056760913526968) (lf 9076689887159191650340) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 846763051944411276) (lf 107215269199936) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 9371864819434403758126) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1153059506470518852) (lf 1843297) (lf 1843297)) (node (lf 3211553) (lf 9002902917461288992816) (lf 3211553) (lf 3211553))) (node (node (lf 1908913) (lf 131951998779416) (lf 1908913) (lf 1908913)) (node (lf 12027736550504451858498) (lf 131956428505160) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 738667310608580620) (lf 7047274535) (lf 7047274535)) (node (lf 3424597) (lf 9002947965552190685254) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9666409167489918418951) (lf 98960543219736) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 16174686381) (lf 8264952078723155656732) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 1130504671606538262) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314353) (lf 9445471638550141501462) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 99516339626131) (lf 783720897659125804) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511056563710617616408) (lf 7084360466799689891884) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827037) (lf 1130511270421233712) (lf 1827037) (lf 1827037)) (node (lf 70927023792239) (lf 9445795905419894161444) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 4362330141) (lf 112163272884296) (lf 4362330141) (lf 4362330141)) (node (lf 8523341855) (lf 9371810779537410097204) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 114359611883600) (lf 843877) (lf 843877)) (node (lf 3506477) (lf 7674728341350577111096) (lf 3506477) (lf 3506477))) (node (node (lf 33538393350181) (lf 95662343831576) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 698139315498287116) (lf 1663051) (lf 1663051)) (node (lf 197919140266084) (lf 8560181039900245147660) (lf 197919140266084) (lf 197919140266084)) (node (lf 3490139) (lf 1153035862406791248) (lf 3490139) (lf 3490139)))) (node (node (node (lf 95118293049483) (lf 123156241842200) (lf 95118293049483) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 8265060165114212745244) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364932) (lf 1130500274499485732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852433461) (lf 936831191771381782) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517546408279848181766) (lf 1144008871808360492) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 516123) (lf 9371810775139363586092) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 1130538758212337712) (lf 6510321741) (lf 6510321741)) (node (lf 70927023611969) (lf 891803991590617126) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1400995) (lf 1008923977362178134) (lf 1400995) (lf 1400995)) (node (lf 8657575993) (lf 963870381587365942) (lf 8657575993) (lf 8657575993)) (node (lf 1892515) (lf 138004547862616) (lf 1892515) (lf 1892515)) (node (lf 3178809) (lf 1071957873766629432) (lf 3178809) (lf 3178809))) (node (node (lf 8707655931444491223180) (lf 100060390408216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 137998105247756) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 7674593210272011567118) (lf 1941613) (lf 1941613)) (node (lf 3342697) (lf 9445831973799331790956) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11745222795) (lf 819740898585133084) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 8264952079822667284510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1130534359360454692) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783927) (lf 792723700276658212) (lf 17114783927) (lf 17114783927))) (node (node (lf 5972893717) (lf 954862087988478004) (lf 5972893717) (lf 5972893717)) (node (lf 1400987) (lf 7084369475098456277038) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 1153059505665212472) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 828759094365454384) (lf 3547567) (lf 3547567))) (node (node (lf 10846928735012479320070) (lf 85766739034136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630403) (lf 7896161332227578953792) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1130534364192292972) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 9076734940747651481668) (lf 3293509) (lf 3293509))) (node (node (lf 91277957943850287122169870) (lf 954875276826345496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730823) (lf 1130504671069667342) (lf 16040730823) (lf 16040730823)) (node (lf 1080994217999302828) (lf 9076734911060837531662) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3342711)))) (node (node (node (node (lf 106663500726410) (lf 89620666875928) (lf 106663500726410) (lf 106663500726410)) (node (lf 11879702701) (lf 7895918118056491204636) (lf 11879702701) (lf 11879702701)) (node (lf 16175079633) (lf 1130504671472320532) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 9445624759837960749076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1543675923) (lf 918823944785068062) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 8265096195010743402526) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972287513) (lf 1062940781927301158) (lf 48933972287513) (lf 48933972287513)) (node (lf 140753864818872) (lf 8707800041680603316260) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 8117414155484147122316) (lf 954868679756505152) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 9371954891426951331886) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 108862053744710) (lf 6510288977) (lf 6510288977)) (node (lf 3260709) (lf 8560226095687728234544) (lf 3260709) (lf 3260709))) (node (node (lf 3154485291) (lf 819749693805658136) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 9371954907919625748556) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 7305703363693911605260) (lf 7986798631) (lf 7986798631)) (node (lf 3424599) (lf 1062958370959065158) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11476770955) (lf 105564055535640) (lf 11476770955) (lf 11476770955)) (node (lf 1581233) (lf 8264961085922410414108) (lf 1581233) (lf 1581233)) (node (lf 64327403610133) (lf 137998776336406) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445818464107209818288) (lf 9445480645749396258838) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 98966516703378) (lf 864785697394393132) (lf 98966516703378) (lf 98966516703378)) (node (lf 1405158271937314840) (lf 8264952087519248678956) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810587) (lf 936845489918836784) (lf 1810587) (lf 1810587)) (node (lf 14093889002892771967038) (lf 792724799788285990) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 6510092319) (lf 139651063988296) (lf 6510092319) (lf 6510092319)) (node (lf 17114341567) (lf 1008905279020531764) (lf 17114341567) (lf 17114341567)) (node (lf 827427) (lf 1062963871671484496) (lf 827427) (lf 827427)) (node (lf 3178801) (lf 9002893914660080746552) (lf 3178801) (lf 3178801))) (node (node (lf 59926403915789) (lf 131953072652312) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1130494775330652172) (lf 13758980235) (lf 13758980235)) (node (lf 197919140249672) (lf 8707800028486463782924) (lf 197919140249672) (lf 197919140249672)) (node (lf 3440993) (lf 1062977062656868440) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13758734477) (lf 16106676248) (lf 13758734477) (lf 13758734477)) (node (lf 64324987412517) (lf 8265105201110486532124) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1130511269615927332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 1062931982679998486) (lf 16443547861) (lf 16443547861))) (node (node (lf 118209782210711) (lf 95668450951214) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 131952938647596) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 882806692436803640) (lf 761941) (lf 761941)) (node (lf 17249067201) (lf 8560226090190170095654) (lf 17249067201) (lf 17249067201))) (node (node (lf 55528894341157) (lf 131956428505155) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305118384) (lf 1080981570527608886) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990851) (lf 138005219033176) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 9445795916415010439224) (lf 3391803) (lf 3391803))) (node (node (lf 1433647) (lf 131953609588760) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 1130533258238197772) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 7674674275065304383502) (lf 132507057873101) (lf 132507057873101)) (lf 3211631))) (node (node (node (lf 1433743) (lf 918841536836894748) (lf 1433743) (lf 1433743)) (node (lf 9002857885867424645268) (lf 8264961087021922041886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 1153011674963247140) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372058511608756486326) (lf 7674674287159932289060) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 237595) (lf 131954483036212) (lf 237595) (lf 237595)) (node (lf 1548349) (lf 8264961095818015064110) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1130517868833275972) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 9445561724836340236336) (lf 3244301) (lf 3244301))) (node (node (lf 12282355879) (lf 131951864545304) (lf 12282355879) (lf 12282355879)) (node (lf 46734412161093) (lf 8265105220901695832128) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1153051255569743899) (lf 15638241477) (lf 15638241477)) (node (lf 3293511) (lf 1071964470836396100) (lf 3293511) (lf 3293511))) (node (node (lf 105015105872015) (lf 1144026463994478616) (lf 105015105872015) (lf 105015105872015)) (node (lf 13624729743) (lf 1130512367651176462) (lf 13624729743) (lf 13624729743)) (node (lf 1648378493627318318) (lf 1152999578523074574) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3375485)))) (node (node (node (node (lf 4630683653) (lf 86865915133976) (lf 4630683653) (lf 4630683653)) (node (lf 12953460911) (lf 7084324429206577840156) (lf 12953460911) (lf 12953460911)) (node (lf 15101206733) (lf 1130531059751780372) (lf 15101206733) (lf 15101206733)) (node (lf 132507192074449) (lf 9445669795834234535956) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 963857187447791646) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 9371909846634584522782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210438467608) (lf 1130537658029604902) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8658002029) (lf 9445669804630327558180) (lf 8658002029) (lf 8658002029))) (node (node (lf 105014031999119) (lf 1008911876090257472) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 1080963978207084596) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490641) (lf 1062958374113345606) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 1062946276331159600) (lf 3211559) (lf 3211559))) (node (node (lf 15772000427) (lf 954857684640038936) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 9371954912317672259668) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 7231952416195958210572) (lf 15638257831) (lf 15638257831)) (node (lf 3211609) (lf 9076861042636729712710) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1155085) (lf 4832387096) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 7822284264148849655836) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 1130537656955863062) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 8560081966206000955414) (lf 16577896691) (lf 16577896691))) (node (node (lf 116560313417877) (lf 107213927022636) (lf 116560313417877) (lf 116560313417877)) (node (lf 12953526455) (lf 819749695013699628) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 138000521166896) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 828753596807315494) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6510092313) (lf 1008918479804039244) (lf 6510092313) (lf 6510092313)) (node (lf 12819226783) (lf 1080987067951611956) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130537660848177232) (lf 1892581) (lf 1892581)) (node (lf 3375413) (lf 8560181064089500958776) (lf 3375413) (lf 3375413))) (node (node (lf 97318390292621) (lf 98960878764056) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 1130504670935449612) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908965) (lf 9076861010750892507148) (lf 1908965) (lf 1908965)) (node (lf 3195235) (lf 1108015258624950360) (lf 3195235) (lf 3195235)))) (node (node (node (lf 25840603750411) (lf 734173611149213724) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 7084324430306089467934) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 1130517866685792292) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 9445831926520331796502) (lf 2023543) (lf 2023543))) (node (node (lf 117659959279767) (lf 1008901984982138926) (lf 117659959279767) (lf 117659959279767)) (node (lf 2056381) (lf 8265105209906579554348) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 101160975794203) (lf 15101305045) (lf 15101305045)) (node (lf 17248821441) (lf 1098969576328855590) (lf 17248821441) (lf 17248821441))) (node (node (lf 12148121765) (lf 139654084190334) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620231119024) (lf 1008911876090298432) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315726437) (lf 1062977065811017832) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 891820484265033796) (lf 3350935) (lf 3350935))) (node (node (lf 26941189316623) (lf 954868679756480536) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 1130538755796418572) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 882783598196326414) (lf 132507057823917) (lf 132507057823917)) (lf 3482023))) (node (node (node (lf 11745353871) (lf 131951864864796) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508531) (lf 7822284265248361283614) (lf 65424767508531) (lf 65424767508531)) (node (lf 999917328870719638) (lf 1130504672680280102) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249001705) (lf 7674728330355460833316) (lf 17249001705) (lf 17249001705))) (node (node (lf 1286299) (lf 918834390481076278) (lf 1286299) (lf 1286299)) (node (lf 532541) (lf 8265006131814288850990) (lf 532541) (lf 532541)) (node (lf 17114603743) (lf 1044942876092203076) (lf 17114603743) (lf 17114603743)) (node (lf 3293455) (lf 8560172052492199690288) (lf 3293455) (lf 3293455))) (node (node (lf 1368229) (lf 810734797835190296) (lf 1368229) (lf 1368229)) (node (lf 97926681115941660810297348) (lf 9371954901322555981888) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 1153059509289091182) (lf 16443547845) (lf 16443547845)) (node (lf 3457357) (lf 8707908145663846449220) (lf 3457357) (lf 3457357))) (node (node (lf 8781505959783715651750) (lf 1008923970718318616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 999913480043151502) (lf 137998239465486) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 140203907735783) (lf 7674584206371291693076) (lf 140203907735783) (lf 140203907735783)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p28256 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115425884588a6710d400f849d0f3e1e8c3fa87b10ed61fb41bf85330cc544e674381851cc239dc749818f224e3a7433f80f31cda39dc74f834d06be276a893c02d224d44168828726a26f0c3c0e5513581d63a4a899cdff1cee3a6c139825d137d44c60778dfea25f0db41c4512d81e63a4a87dd0fb072544ae2738110a25305cc1099081a1021c7288ece771cda0d2c73089db010237240ef89af06660d5c16d81fc8e031fcc38045378a6e14bc88bc28102e943961b6911c8a6b14d4299852f08ca43941428777222e198a893c59521f6425a892c3b30805425e0a49096a21b0a0c140910d1d39448e2e185d4a24315342a78016a23f0d9c14490e5221243ee87d8776a23b0f841c3511b8a32127a88cc6650ab51efe3fa87bf0a79445e3d887ec8fcf1fcc3f340038006019a88ac0050199442e218910aa12f165c84b51138b8a17a2888c34b0569443e0f08e6ca21b11ec714510b88660e2473f5109829216640ba510783be05ca882c75f0ef21af2881c34b042516561b3859508ba0e4a880c34321ff143409350fd838205ca873c63d0cc507068738726837f07040df82f484d309a405d50fb8f621c9287cc5510c2943de2af85b2a1eb16cc83887c4a1e707840b950f186ca15b4219837ea11306140c08e951cda41241a59089042512161b783888907120c25c8484a1df109c240463f8c7e15fc2ad50ed886a0dfa875c07101253f961b68fe4a1d30a2487150e78ebe1f3c2d750e58b2a11941c942a18b4e0e6214fc29f05c20a82832c14720c9438e0a490d8a1c301d406f50df82920a0c0ba90830b6943760a481df02e6018c86dc7210fd21bf286cc58f005205d2071c149012e038c1408175019a1c8c3ed870284ef1064833427384ee0b6413950d789be435627d8524a1a7105c27e8528a1a3142430286bea02b0d0480a504d8cde4132867c3b307fd17be04c80b68bd7137c29245418bde15042f550cd8376432e3ff872d8fbe1cb2398c7670e6143262c685b2a18f19e474f50c58b06059a861c447099504a616e82d70a0204a2860c07b002d05f619d833f02f942fe19c8298a17b026406d50bb8a7e150430a50b98dbe14aa85bc11b131d3f7e7ef81eea16b15ec801415b828e00640db815aa167026405d50b1816a09c2857c503099541ee16a907b0fed427e058909ea15b16a40be50ab89c2419a853c4af214d42a627e8525214f12cc1fe452d85920d7a295c52d095e14aa852c8110ebb0b543b3875ca1470a34850c80b0e931fc43a4509f89ce044a80bc33f202d1b8e37187c4822b03fc08a509d8a02149284dc4290c8d1f863fa87e0a133053c0ce8016a12f0a0c0ba509586660d5a849c77307211af62cc839186ce0e420f9c1f30d7a1852848c367005a0e4a847c7170fc71f6c3f1508d829a16942ad508b871a0ffa371c6e30ee60e42844c7c90e771fa439d50878b6242160b990839fc21f123c4c7b10f1142063f987368f0b41c43c2507f99d20964611443b887641f63fe878f8fe21e3a321c55b0d36190c265507b900e1d5283cc31f06a541de17f86a4a0eb1344351437d86ca0df2839c367071d41c63f98772a0df2d84545813313d941b60a3815aa0d70d942b183a906f941a61d983e4a0cf13f4292506584b2159400e815ca0c7158c1d585b2a0c30524014828102e6417e159905d8e3a1fcc3a7505b813202e282cc50d06861b121eac3090ba61aa2093c101024d0f3e1e784a307a9415e26684930a3941565be86cd17450d861dc869d0a12182c36282e30b990d7e1b082d706bd414e40287b29ff708647fd505186821b1a827c56502b5413619e86c0a097112426550498b1216d2372c74f0ea61b8c37287e70f96409633185330b65002600480012049411e12682f4a08b13941f450438cb61a4a820c245053540fe3898750a07b1fcc3e2503b8dca1e8424e503981320372363c6990d8d40de3ed8752a06b0db4819c14b002d40c621384caa05f15ec1ef838aa05b1394265502ba05216ca3eac7f30fa930266058c09099540a638987c6a04f160c1c3476f8f621dba389c7f50e251c6e04d82f484d7026413580ba8dd31ba438d403d820a00f2812c5630b6640141bf50238fb61e82810c3f107de080a80fc14d02f9407604c80d8a03701fc10150198162005a80bc50b020201fc094500f81fe403a80ac6990a12184c3625013829a16ac0be501186220d7237bc7e90ded403607f900c8fa71fa43e947998fea1daa3c9c8070f251cae3fd872a8f2f1eec3cc46eb8dd61e5a3a5c7990f761d2a807c4e9201b0c4408a500b8ede1ec438c4fd389d23f4a360c6990d81402600480010ac60df4803c5b3200b1dac3fa87c6a00717142f350018e821fc43fe4fff833607fa7fec8050fed3fee18783569ff3053c0a882f49fef066c0e84fe7863a3f9a7facfeb06a53fce0af831303953fc61b8837309953fbe212846a9fdb09140cd831305e93fae3fc87629fd30454088831501753f9e11f828c9fcb15fc1c44fe38e223f863f9871c8ecb20441a986ef8dde1d923dec6e30f7a14f27efc6b7101a1cd63ef87348e67201c3994fdd8132005a7edc10102513f6621384528ff31fec3fc470b900e1c2a386c7bb0e19201640388049faf0b0c18683569fab0c4c0e64fd381fe016418b81148ddb1bb4384411381fe044a7e8c3b907f9) (q (ReplayFast.packedGroup 6 0x25c14090e30e3e1c9c38e87230fea1d7c3f987db0dea1e943a787031d2603ac1d582b5056639fc12884a101c6033c0668dff012a00140058137025e126c2188385090a02f41de8547008a005c0288d8c89430dbc25040979d2638a41c5836f01ca39dc07580971cc205242c7828121b21c9c3af87a50f9e418c2d98e7f0aba1214218849d0943116c23082a11d3907e688880e4812f039473b8e931c5203ac0fc858b08c20a14372915705661d7c1288705012e03346ff8095017610c424e87a10f461f6c3d887cb0fda40920fcce77071616ac7498e2901d60dbc74e839908ea19d480981d700ee07e48448e9883f337247148c5d03f204ac08d898487c3007c876438b89423a4c89887731c52039462e8099210a15742b0855f0ac63a6c74b8e7f089a0db405c838b205e0f847f450858ee638a404c80e51d0e3a4c1d28e952109430e257903d89660ffa74ac58d1d2a40f4864477381ca3a1c74983a5210a12840758773223e458473b50ad8af643923b9c1490b1a0d9c86487c50fe61c743b9910502e93fb619c8fec8e131c2416a875b8f761d6a842ce61030645442504e9f84a202ea29ac75f0e4d12860728e871d260e942c68367094238a422f83930eee1ec43e690c289433a1c74980e5074a14d4250858d01323a543f987c50b693a560a483670e3a1dcc0ba83930b2b09e422d80dc8a6b39840c18e871d26128473b85951c5203942c68367074a117c1c987770f621f340a68e952092418c86480151d3239fc29a85a522be3a722cace931d0e02642ca87770f621f3474ac0e5074a163483190c91d2a43dc8248e7f0aba3a6c74b8e9906da11342e280bb0caa42322cac0e5074a16341b383930b2a116c74e829701b91e7604c905b002e015427483b707d11b8e0a4904903c24212250ce871d261b8c6ff879d1d3a1a0433e8e9f1d3610dc07283a50b1a16d43e587db0f421464250479d81ca0e9422e85950ee61fcc3ce849d086e3a6c343911b1d3d424e1d983e8a10f05240f09086a0a3141482846e39d0e3a4c072858d1bfe0e9473b86e31cc245b473f91271d3a424c3f9879d0f8a16cc74a855d1d3644bc21884a10a32431a849c0e50b1a424a371c0e5074a37fc2c68367029a45ac74e85a90dc638a422f83930eee1dcc3ba87b10fe61f6c3e6879d0e06127404b843504f239fc856836d22a91b8e6ff916b1d3a16a40a680e5074a16341b3915922da39fc1b686e322a945b600f9063200a43b28b5c0e5074a11742ca87730fe61e7424e8431086e10d474d8fe51cfd45a684b9167a10616ca0bec14d02fa048a8b2c7010f89458e3da878d8ff61e32876c3650ac643b28b0c5611d3a19f474d515386ce454a861c5b501c9112e22590c2a2bf03942d990f70ac23a5c74d863f0b8a412474c51578b16455a8aec36506fd456e0a48174a22f05242c79116a2b3053414b90aca2af1f3c3f79024a2ab039483191551cfd01f603e8016a2ab039482485b31d321584306863f1d35444682487538f961f6c3a99110a2a7117c1c9514f8b56168c7308e9921e70524879513f8b1e441a01cc0390995442e2b185890b613a562b090c88c2717142f244058c264142072ce950322101204bc09701ca03323e1c7270a7a1d7c3e1445986de11ec1cc44059d2a16fc89f8e6122163a742cb8e7708b23a542ce836f0732443422d8149229e1a1474d863d0cc61fac3ed87230809453e89f8e6122163a742cb8e7708b23a542ce836f073244340a48e9f22a2453c0ba8171004a37241fd8e99221f021488751519d2603cc73b440582ea05c40128dc907f63a640f08404a29f39dc89f8e6108b23a542ce836f0732443438e87f30e9e0ad41a68404a29b00a4071514b89ca114a885ce9308b20dbc74a867b1d36442c73b859d073211ec71480eb227e3984014867f1d3e443422d81492296164c74c83fb1b92063c73681df069a05bc82e82b4a29703ac014814902ea1c9c3af87a50a32126a8a3c7eb0fb61c8c84b514387120e1c2259148a27f061474a513380ee100a37ec7210fd21bf489947d18fea1f4222cce9503223a1c74a818f1cda1164749839d1cfe0db474a8577071239dc0c28e61005a166489f8e9d08ba0a0c84b87270e3a1d7c3f987ef0e9e198c31e8e9b0d0a113474f8dff069a03c415a513f9cee3a5422c8e93073a39fc2bb836d070e0e2473681851cc244fc71484e50cfe19ec8a18447013239b474f834d18be31748a3827901ba11e48a4c3b30995451e01691090e3a1fcc3a7914581e60ad28a1ce6d1cee3a7c1a68e9b1d2637fc229827304ba12e4291835f0a322caa202c18f1cd9100620084bb08091be63f986f88fb31fa43ec5141a102084289dc599005a05240f0913aa2530524894513f805a0a0407590eb227b1c743f9874f222144ee2e18173227317dc89ac7270ebe1f72899c11b00d51d56403875505a9447619b86d906b9441e0a49106a20b031c1c950fb88be0d9c2cc90fb21d70a048844533805a441488444599d2a11640c88e770b3a0dbc1cc85bf030a063c730910d226a11ec7498e9d0b2e14cc04c80f3107a44748758016a097436c033453388f63a742398e770a06116c1b78c5f18ba37fc078883d107e44cc4e7853301aa39fc00b84850776412a89ac1851cee38a43cf9135139d1e7e33a829e88b33a540c8913888ab) (ReplayFast.packedGroup 6 0x1e1420747af804a077c3d6c17321b601aa3d5c3c720d51ea601387788a6b14d41c747a78af607ea3d2c0990eb51e8e19c829a8efb1df44f647a18092005a3c8c6df06bd1e1e2808fda8ef30e3c2cc81df0a6b1de429a81728f03419c27e80948eff1dfc744839b1d011dfe1d383a11cf91df64ed87778dba0d7a3b9c55f0b5d1dae28583431fb51d9e4f1898d025e25d23afc977027a27923adc0db01ba0cec2858fda8eb31a141af47578b8644e23a9c5ab04d11d362ce82688e8b419c27e903c8e830db48a14727804a437238ec0ff1fd11c162c790868e0700b487d40cd86da033229bc0290a6d18fe1b6863e8dff00b487541f38c4607ca37ec147209d05660a3815882bb051c0ae410b81ee042a1bdc36506f51bd61538fe6823b03e408e416f829205ba1c9c367072505ce0a4817282e305240b8439586ce0e521f0c3ab07c11bc63b3874c88b31eec22c46e78f761ee2372c7bb0f211b8e3dd8780801b1ec400646c58f621dda361c7b10dfd1afe3ef877e805f1fc401746bd8fe21d02224c7fb089111163fd84448c8f1fec3be4471900e11c22e6c8070e8914f63ed87ea8a631fa43c344ad8fea1bd2250c7c10a79126e3d584ac88ef1eb425644718f4e12b222cc7af095911263d484ac85ab1d6416a44458eae0b52017c6f1005d0036373800c886f03fc895440589c642721fcc02d22110fde0a590c487bb1a6c84d415b8ad6056a1ccc69921a10e3e01686bc87170ccc7fd40a38206028a1c4c69b0c8d06960a781a4870f1a6435f43858d321b0a1c1c6990d89043e07f810e822303fc088411781fe045a0b3c14b02cd0a861b6838485271a742e6426986de0e62127c151049d049608081248257040409541238202048a0fdc36d070d07561b68382839f1424202417d8b4e11620bac69920b103961b69026819f05248258172819b0f741c340a185d20b8c14d40058142140c0028e92801716341b390f5071d001622d800500163a1c1c580271b9200b473080e50b1a0d9c1d2838f0eee1ec43e690c920c641242ae8e7f1d320db40fd838922b2109c23e40a180163a1c1c580271b9200148708e93000a002c743838b005a398414b8e9d052639dc07283a508ba03cc4f4400b8016060c0508e76801739840508e771d2603942c7800b019e0fe41fb83fb1d3205d473f83ab20c645b43e38dff0fea1dac0c680cd1cda00043714175800a317462f807501de37fc04c901d08960ae405d40cf800a3724067847702f9033e6e4802501ca163c1b78399031a033c2d18e6d0a623a640ef9139229d0286896800b86de0014072800b029a16ac22c8e9d1d26162c0ba80a11cfe0eac8b68dff013207520bac0e5000a002c2d584591d3a162c1b783991d26116c0a680a11cfe0eac831916d0f9606046ff87db01321e8400b849d0862416c0248092814300142d5845906de0e6423b818301ca16b462e8c5f088a1a4a005c0e51cc2163c0028c5d18be028423984771d26002c73b817d1b920fdc26581cf1cfe0eac8b682c71bfe02640ba41cf87f63a6462f8c5d07ee132c1b780e50b5a063403b8e6d03c226dc31a857b07be0e1a0bec02502fa03942c78149031a39b40ef90fc8017001423d8e9d1d2611dc22d80e51cc216b4152910d001600940e78dc883f30eac8b641cf810a064a005c0e502fa163c62e8c5f22d2425c1d587271cfe1d7c22287ef001502860508e92819f0dbc1cc80e50b1e37240c680251cda07048a740a1800a0dbc1cc85a31d3214fc1508e9d01ca39842c781cf075639fc1c383b301423724201802503d2142c0fc8e77019e425a0fcc2c101bd0286002836f073214fc1c383b3090a13942a78c5d18be0fe426580a103a9073e1b783990b463a641508e9d01ca163c0e78dc9004a1b8c736818d21be39da0e7c00506de0e642d18e9905423a74072858f02920fe40be81cf1cee0a0c2d987c50fe61c748878170839f0b04870417d98ba039462f85610ac63a6c2228e7e82eb17bc27380ba819b001404c80e50ac60d9413440458b1e05248b38174800b38a40668e7701ce3a4c0668e771c5201140158e87000a008c6e485ab030239b41b783990a060fec74c817d039d07560388016839f03942c48c5d18be073c73f84451d3615843a985ae839f03941d581f882fb38a4022802b1d0e00140118dc904f201dc8094045808a3a4a04bc1cf05b60752022c437008a372462f8c5d0716033404b80050b560dbc1cc850301ca0eac73f84451c5216b40be811b130219d43494437808a0014066809701ca0eac73f818118be31741c585ab06de0e6428184451d3639dc71485ad04f20a148098e9d08e210dc6ff91430af60dfc6e48005071616ac7148c5d02fa42da21bc0a5086e097413989c31392114c30480958966100a022c005019a025c07283ab1cfe317c62e838b0b560dbc1cc8503088a3a6c2b0845b029a38a41fd807700e23a6480980170b1209e404a80450b5d11161b7857f090a0e1c224844522910dfe3048634819b060c0024045a2ca0332002ce291cc20114002426986fe43c421882691d35038e25682d50eb61eba022c029071603942c78149031a39b40228dc907f63a640f08173019f1c9c3af87cf0fba01462fb85310b5d011607280290b1e05240ef86fd02e5002e8738e9a800b38a4730802907160dbc072858f1cee))) (q (q (ReplayFast.packedGroup 6 0x457e03b81fca2af1b7486e5155860a193c353446b8f2e11aa8a9c2bd06ad4476119911ca2a31064294514f883e13842925143a21a2d8289fc04b002d44c68868a4aa25b01c401e512b89760fa2894c57b225d116622c8800a23f3fd4353511b81820a7a3a5c3531fd61aa2371c74b05190f3637183cca1430a3485086b4a21b1b6c88650f5862e43d288bc23f22230c1480086a6a2130c5c884510f8856028a886c4230a554426271903ea20b138c87650fd8b9e1aa2843c15f04dd08661878219210d43ee1cb855aa1eb014c08750f3883214aa876c4fd0a4d43ae1718ff2a1cb1b741ae50e390021b9c28e50df8bc2015c0e850dd858a0d7a86dc33721b31b5c1ae50d1a19606e284dc661047e426a15fc331057e0d6a835c33f20d540068008264a18f0ba40e650c585c6073285bc0b5022542be1bb84891ef5426e85286b8a1130894843c33306b9421633086b4a10708fc3aa506b80e61e1a82cc4df0a4d412611b835e8f2f1e5c40746e38dc6200281fc053022940ae0bb81fca00f138c08a4fe58ae21f026bacd8d04b635d27e5c0211b1a402c8784fc98b3205ca04dc09b049d37260d3820c887310e46e44fbf8b1e16ca394c7550e5206ea7d9c3ef07d11a963aa87f70d493e7e2c1912e9d3b15c474e4f838a0e3f6a320c641049d3d563ca84669e4f15943e04ee38b0607522e5c73b042106962e581a49d5b15942c4902b0f8139762bb80cc9c4b15bc3e04df98b2643ca6c6c25b1b1936fe2b8837c9b1b15bc0ae4d75a07e0aca6b9c3a30f5116c61d185b095a7046c539499da00e0df245ec0250ef91f0600c81b120d90e5622d83948f3b00a4140915a8efb00cc067470f8f1e126a207c34d05610abe0ae90290b69050e010839f0e1e0572034c4af090101160348ead1f7e0114793817f0312062c7718f551f92050c1d68fb3010e37e41a5904a82870114793814300d23ab40c58fc91f7e06247aa817f1dc616d43e28fe10f7637e404383fb0c6a03cc4f641439f3e01a47568fbf008a3c9c0c4818b1eaa3f24079834b074a1df20a0d1072106418a034cfbf081e021c7d98069010201140a980971e4e36fc0d881411f3e0e8428b836d055e22f456a8e5d028603bc71289c321ae1e741504141808a0fec3e0857718ba050489747c19f663f2431a83ad15ad103e03480451e4e37e42078fb3011a36fc00c81b1133a3f2437e87110e2a3f8439d87bb042a3b8c1a587c0933b105462e470f8e261f1c864440f9bf201a47df8517081e1c3c7e4440f9f7e0eb420747c183063d52387cfbf008a3c9c6ba8d730aee317489784e50766120c3a68f9f07421ea48244483884e42ba157c0c11f7e3e7c241845f07422b4a0a1cfb313360eb41d08fc91f3e15dc62e8485028313948494069828239747df80691f6603a40a14069828239747c180210ae2054c7df80451e4e02346df8097036203a483687110e2a1be437b873b00d2266a0a1cf831f7e0e9c0a08e5d008a050c0408df90236145c6c6414388123e0c0a98f271b7e025c1f381b1078e26720a0cf831f7e01147938fcb1b7e02040468df91f660e9c28b87c11eaa0d2c0798fe50e1e1d440a18141020e046421a82af1c4910d60108571086a09643b886e902b90abe2f7901d04a209e41574fe5804215c43cc8713086a45740ae8e250862094485947c19f063efc7d983a70f82060c77147c1808a3c9c3e081911f91050e1a580f302853f2e0228f27004215c47df81b120da1c4438a87190df21bdc39d876f00d210d48ae837d1c4a10c41e3905b1f66041c0438043006637e2034cfbf008a3c9c1ce83a71fca3e7c7d98df900660fbc0218fcb03c608340978068886b10d48ae504f83c60842825c02503be163c8945049830a3b8a81ec57120da402c8ae503ba0561bf2817d0a50d651dd6749845f20761dd2813c565205540968328ffb8e261f1c2d74045808a3efa74fc50308f901160428df90122022c7d98dbf031e06040c68187046e3f247718f551d5a0eb4012858f01e6159400c8e9f13b601143e382a70e2605727f4c50b024d3f961d3839d1fca3eca7f3c4e902253f961f88f9e9d3f061c75685650b653a76010915d02ba10c474f47c18b1e1f021f6c74705190f9e1f384b307d93a6e2cc802d03c214d274cc5e10c693a5e2d2901e9387026486090bc88cb270c22f84648f9f1f3c3d54e2b9c5641ca749c02b22a501ae122826c80d301ac00380689d1f078c2fb4e878ae6184a73fc38d080100de01b81a49cef1eac1e3840c9cdb0cd41ae47858a2e1e12730c44f017538b61e2906a9c57408c3ba4e2985b604526ffc029222d114626f84508f831f043dd49d381d60a1423089d28f1341c41c7476d89c20f8a298c7c70b6910363b685310819103e20787890b691eae00d87aa9b9315b48ae4d8d93d61fbc4c24c5f867604aa62ec57703f5033e0ef80ce98b30c4408949e9866a048a232c4651d51270e715845d1c59201e19d81228ff7091c05147f5829a005a3f9c4e90221019637c80648fe3117c2308e8e8b6f07ec150857f08a516d62db852f0b691fbe28081248fdb15ec849444d889a3f923f5c50d02551fa662c8c5b09951f7e22686928fbb142c09247db85020a0c71647cfa00a1ee23e0d0830f711eee012913e8f0b1e141c747898f121f323dcc5630b611ec62d182688f0b) (ReplayFast.packedGroup 6 0xbbc08182dd01fe041408081cb000a06c44318017110e2194096882690c703fc080888310c604b441151bb839617a2890c18b1a663ece1cf8a8a9adb12b40234d3b8c2e179a68fc1cb0a8133061a5835119d9033e01280ce996315442f64c69899212fc1fe4821829605340c9481b81fe040440d8821025e20ea5f4ccbd17d233041f5810115160eac1d68cad196e30262bd8c08989b162c2d94c0987b607ea5f4c10502062fa400b836d195a0dbc6588cbd073a22fa5f4c3eb02960b7417781cb0aaa15cc2e085e697732284097891c925f040c08291208a9315242f648bf82022a2a3e6c033008d1de638987388b97172c38a4705a27205ca1f5c2dd05de07442648103096e04143bc88bf0296054c81a87cd002e0fac4978bb9036a46fc38291d2977312dc26483eb05de03fc1728bd51ada05fc0ff8c9703c223740208868925f0b7417781d1117e0414081814b002e15140b380ff05ca040444388651fae04bc45d48bf8ef20b7417781d102060b94082892f238e2ee44618c0903fe053400b836d17d22ee445f4c099772230c0818105237a30246268d6d03c2325c0a688bf002d31368de88c30992040c25f81050792313469d83fd03c20dbc3fa8c88989b040c082841b119a232c00b4c09a37a040c0828bd517b207845da814d002e0db45f4c8cd0836347a5dccbb923762f525dcc1b1036a31a25d6cbad03c6077c64d4bad899212fc25b84c517d20784604492f85ba0bbc0e884c9096e33144978bb88ef30b7417781d1099212dc3bc8cc517721f34497d1c5189a06dc081810511860f2c8e78cac8f9b2ee466284c9020612dc082814b206a005c1f58cad06de0f2c658892f073e062c660477985ba0bbc0e884c902060b9425b810523861f348e581fd1f66052c81a801707d60dbc8e88bb5175a2f045e280250ef20e7c8e9c18b17a147460da91d323793ece17282dd05de07448e191cb03fa1f342648103096e04148e881b51f6646f400b836d07d6474e46183cb1902077c5f851d1976a2eb45d881df036646f27d9c2dd05de07443e681b51f6606d420d88ca9f670b7417781d10f9a472c2a384c9097e12dc1f483ff11863ecc68f51cb8f9a0b7417781d1099212dc1f983e907e6040c08291cb036a47428e5c3f3020604148e58bb1036647464618d1f239f0db400b91cd8a8e07ea8e5c3fb178a0fcc5e48103020a052c81a80171782347c8e4c39b125d230e08181051182230c00b4d1f9a3e0f241e28bc09a3f2f241e58cf48f9b0b7417781d12386040c08287cd002e347c681854703f6471e26484b7238b10541f44fb3899212dc7d981fa9a3f0b7417781d1192e052c6348bd50362132425b83751fca0fac38888c11fc20f1c69b91c507de347a8e2c599005a47123e6c2dd05de07448e18c9717aa132425b836d06de0fac6818d1f0036166401687cd18d206c42b888c320da0f1c3888d371fc2471688383f318091f363e6818b1abd1f3664b836f1a3e00b42cc836d1a060e7c2b187cd0d8a0e423e6c5990e4a1f343dd85b1180a021c69b51c3820604140a6801723862f548e2817f18d147160d888bf917e06146af48bf86de347c1b68d03073e22fa8e1c4b709920db41f5836f237e06cc2b588c323862f045e28021238a2f442c6839f2075471625b84c906da0fac0d988c323862f041e291c51791470e0d9836d00320f2c1e48cf5238633fc8e2c61f1199470e0d9836f06da33c42b5858d23833fec37e51bf86da46fc0da88c3079605fc62a51bf82fe2ec2382cbd917aa157c16e82ef03a22ee408182e5020a2ed40ff81e1237a06cc5d8814b206a005c5e0836f178a00b41cf8704a37b040c08288b1115a005a8ddc1b31761175e2eb85dd0ab546e62bd8579089d46de06980168343068410151b58676141c06b8126a36713bc2788b7aa363130425d8480a357088c8d551af882644928d6c4f109e62a1a889c61b222546ae0bb8200a2f70c5401f9006a0df135c32786ab20fa10fa545d17b151646a483791a6887f1094245843ea35304d409b89daa34f2d7c09989eaa34b19bc19e85090709468e25784b32265468616b82db2331464e17d820b2325467e20a9068a33b16040b344a98b821a521dfc4a9077e10f28cdc341040b19b42828384840308141718200a33301dc30482290405465e369866d0731465633681ce87ab133c87183d4a327065c0dd51918c0e46328c7c177014207fa876c6c921d946361a08382a317202c35a518980aa0442051c42f0145461e0be8753053545ae8b587fca30b0cbc27c86b6a307094c3aa5181877600f28bfc333044a0d5a87cc6df21e5152e2a590f8a2fb138c13b517b951614b482486df171e04d44f6516d858a0d6a824c2c92091403e33783848a5b1b7411e852c84ab09540854a8ba01e2a2a869c4e321a52a2e545916d14f608f43bb500fa2da0b2453d474386220294087473f882a024a397c72f0dda042a372c055201d089e199822706b912ae132873f0e861d5437284ab087d45e62e984d90d5545de26c83d484c70b440d48262a2eb08fc8b9c64f222144ce20d9132a2e31b4c303904ca2671824899516f814a10f227dc4fb0a5145b61a38985027e2a24837d10d20dd454627186d509fe45428b5c78f087d44b61dd912ca2d3003425051658bbe17642ad516186461ad2855c41f2155)) (q (ReplayFast.packedGroup 6 0x13bc5e24c978b1243da3e7c56f0f9d1dbe182876e992708d486f4c8f804240f2644c025220d2ff627c8bfc97eb0ca45fa4c8589fa2fa21c3c509070d32060108dbe98db00b47e4443989ae455200fc01f087131a6184917898cb0c5c81f4c5589ce42da628c3350f0d311e2c88c0583c6170c2fb412b8a1604aa166c57d05991fd61b787f49803044c08a803520312ff619786b497f305dc85f4bf589ea42125f8c6690ce6175a095c33f00fe04aa3f6c7ed07c90f7e11a83de979b181c3698174900f2f3c5e684ca81af035c4034be989c210442914bd9900a1adc35984a7050f0a1c3aa4bd584620d725e8c50b179301d47ed4bc5890e3fba5e0c33920552ef6286834307092ed6302817497633f6c5454bad86262eb25d7c313058e057c5d6d0c7210d0e1e307866b070d24be17182d7045e17840e848dd889644a246dc4e902292366305855a91af0d0430386c0918719ac88c47eb868614340ba83850bfe44621efc053062e057c1638ff305d209b4057909887af0d0c3f542cd8392059a148c3d707be132a147c291059a0a3a45fc7990e263a7245dc57703f644bc3a6889b89ca0ecc24147cf84be05723bec5650b5d13268b38172897f1df41f588bf09920bbc08184bf05ca12dc08280bd011a42b4292889b06de1fd400b81fd08061f3c45d8cad19f62fc4640851703be237a45dc2e505de07f41d483a71a9232f45fe8c8f0c2e077c47147cf85ca0bbc0fe80ff02021f3c46f88890262219a44dc89b1a2e34441d38cf09137226c67d83a119e9226e1ce839b1a5d225602b85e48a6b00b429a47cf8f9e32da443c0210ae241b243ac5730bc921a609e813712c52196098896c8a6b166429a486383ae05ca3e7cc8903be2fe23bec081010a02f21f5c7cf07d61df40488d36903710540fd47cf8efa023469b477d899212fc20487cf07fe1df41b687cf180a1024177810301fe0b9408281010fea325c00b892f04d2151c897881b198a07f40ef88671112435c09681311369206e45f818f1abe0eb46a647f5820604143fa477d9036102425b84c907c61df45ea82ef05ba03fc082808b039a016a40dc14b0812132408184bf020a005c1b783ff0f9f1df40408bd48efb1f3c602803f0ef91f3e20484c9096e00fc1f484bf00ba0ffc3e78d03078e0fac1b78103020a005c496818f0752357a3e7d1cd11351df604283ea8e33137418586a88bd320dc0968890898b172c793440783c245046fc437d804215c41be8fe4817b02f420a8103020a101c2a28547002d101e1f580bd05de040c16e8105098a005c2a984070c52062c8dd44078e32041408184c5002e154c1b783eb017a30245f482dd05ca101c88985e90c561df40c1817f06b21f3c40d8863036231946288c77073e0d3448747cf998222ea3bec2ef01fe0b940ff8087175a21a48de804111b9101e38c81050206131400b836f07d602f46048be909920bbc16e84bf034e072c0bf88650f9e33c4640858d005a101c6048c8107e61df45f8486586de324c68d8599005a21941f9877d180121961b784c9097e101a3e7c36f05de0b943e781ff010e2eb446c839f190a2fd469187bb2102413a3e7c36f0c360fcc499839f190a2fd43dcc58f11791c660828103098a005c2a9836f07d602f460482ef05ba04045e08bc50f72072c0c587188f7330245e081010bd218a438ccfb317a113161f580bd18122fa417782dd01fe0b940a5814d0aaa072c2f491130c5207fc0438bad237a235c43388db103601045e883ab1799101e0438406817b1c6405e84c5030a34ca262c719029a226c05e8cf50ac62f245f48103020a05fc00287c10e261f1c00b836f1a220e7c2c687b8817b1c640a6889b17d2040c08280bd030a05fc262836f002d13162628cff18ca346c1e3801b036215c4836839b06fb402c1be44c5899212fc25b84c510ca21d43d587cf0ee216343748f270fd121d66788c550b1a409c793486587460ea467840bd8e32053444d8bc1030a060c0bf8bd1177a2ec401085630752040c07f8105002e0dbc5e2858d0b621f1c3cc871322ba0574832843104a202f45d7481b90ea2f023b7c0ab20dd1c6617782e50ede1c640ff8c6906de040c07f81050202005c4448867025a20a238cc09307d62fa4432881b05ba0bbc0e58895110e1c62431c4c9097e12dc2628bc503621fa23b7c093112a0b74177881b039621945f483eb176a221c5f4886510360b7417781cb10c6132425b8bd903c2311c0d8876f07ca230c6404bd9899212dc63681b10ede0f9468388c3878e230a5dac71910c62ed462381e118d92ed60d8876f176a324c6408c9b07523ab25dac1e11a0e358c1d4858f0f9d218e5da81e117b11dbe431889a8e33132425f84b7098a0fec5e287e91a3606c479387150e321cec3b782150f560d446788d2b11361864465489b820604141b68016912b0e344328c69110e22fc1d183a11a91221e1f585c505ba0bbc40d81cb0ae634ea43bc5550bd921d60d88c54903721940828103206a132425b83e50296005c43b8be90202206c5e0839b1515206e08281030296005c81a888703120b7407f82e502020d5c66b834b112a21d4096881a910f0f1c8e4487786de03fc0808bc519e20f1c43b889b025a210a432c103020a221c688836f20662192443c103020a219481a8cf502024482432cbc917d2) (ReplayFast.packedGroup 6 0x10e4327916aa44b0cbc08e51cba44a1002168c2c705a140ae19391ca9a9313446a447cf803a1f3a5eac30f17a91836306902a85df0bbc25f85cf05ba074274ac02d1d29426e194909a80a31624028523ba4762d7424a89daa477126424989dea4730ca45775237943a04ec4c841658aea059291ad04102fa42c2508c98102762842919c44d04d948c618486a6a45f04fc40e5213826e484a90ac2d70539409e8139214953f13c427984ef153d48b63a98400a45712f42638402a453140c23f52278b56156a912c60304d10a4e2ad819f0525488e29f826885c30b8416b826ea443027405c521d8296487290fc45d0015425618690949a230c546884cbd820232f290ec14f0399486e7cf83e6a433173c25f4db7836606c46db4b6fa432277c2478b6ea433125424389e09963150c6585217862a3ffc138826f029636fa43bc54710ed152629f8548a42b22440988870a04f04dc09e885e94270b5c3634869a04e3d1a432c86910ca21a44c1813b142521a609f886890cb04d4432427585c20b5c13a4413862a03fc123cff9048e0bd202cc5e10826016246dc05511b5484e09a8836a423366c0db8e6ea41f3bbc75f81e11e9d483627783d4a41713bc2335209933245dc4ee520789ce31928e5c4f701960472329c653239548161d98057082a4112901c33b17a148061918321154547fe03a876aa3fb139c7ec4e6d94c204b44d141bf837e39b28fdc50b066a2f228fccffd0d51474e11f84449a9b0c448e94b559a9a2d528dec4e702292f06160817701422f02863c57d02cd35368de8d4c852b15142f2424f8686421c10280dc837f2ef418890c70686143409382950ed605d407f8699049e0bd401d81bf021e081481c518d8a0a4632127c09f0c8a093a3b2c76517e947de17f82a708723fae7f59078a0df142c8374d5f8196473269bc5071abd1f0e18b8d368d730ca435c46a58a0e43ba0d5c3010356096c12986a48c83027c32044a782921f0c0b841e7900a129c0f351f585fe1aa2800d00123e110b621684caa3e7199c33891648c87169c321443f815610fa222c19706021112736c3111cd947c618286aaa3df14fc2be91548e57061434a41b98e56111412b81b8a3db129435451eba00617148ef51e986220cd41adc2c906b546fe8df8ae2a3cf0b0414d416182c2025a86dc2a9051908ae187822b21b5420e1929082812b12bc04a51e586521ae433080c7214542be33090aea3c7193c26b80ab22211ac62f886b0a2a70cc48a946b989ea1ae28f0c4131d31477e29f8614a3bb031c8e651db863a0c8c5ad519da33a064a8ecc1ad2149475e16b828aa3ab0cc48e9c2bd06b147462ce855a870b1b5c1c251cf8c1246aa3bbc2bd0eed07d63699086807707d401d51cd865219848518bf4849b09341eec65307b9195e32b8696a2e713740569172a397195c2ad51c989760f928e3c2fb0375471680e8112a38718248d751bf8ba62e5237dc7130df546f606380c3153546ee2bc85e692b72474366895aa063053c0a681fe80fb01f481851a78772120a865d0cb03791ae633086b88c231834308855aa2f3034400b50318342005a691c69b1a4506962729030807700ec0d24ff18d9a2a8a359c50b1fe21aca8b4c14b02a209ba87dc40308020ee487d500f8cc22fd42458425018e11aa6b1c65b1ac533d619e900e997b091467a4249816a358c13982491979459e2e08192a2ab407c0c94d078d92341a895c16304dd2f66196873317b105b60b6816b22d1079e19288050b9a079c3aa50df866e437a890c6d7210d446619a8fdaa22713941f151078b8218ea360c5ff0d811c260cb8708a1bf1b6414542178336085c0e650c5a18a0d62863c33506b516962d28614a17f43043ee50b7882618da1c4c42d0cce19541c44293a2ca0a4c2ad50b1848a0a6246cc7f7100a2fd20f2c27b03c90e0e284838711b20e0a0f2c32505060794817416582ca2eb2843c66f177942162198f38a06b0cfc81a4fef89163fba837c0c1024d34462738d10a0a3181474e504f81820a8a826c4d907921aa202cc0591fdb13a48494fb38da60a2a660c2451f663fb434d8cc0a07f0bfc353503d8c0a1b1a253c4a70d6940d6304901a8d6743047ed41e783ce1aca660c2451fda0ce434e8cc0a067178404b47eb82ea17e43f5502b83460a4a145c605051501fe285860900fe46ba7ffc151048d05ee0bd8ffea04f0f2c797500b895e44aa7e4c69d033e0bd27d9c31302ca19641374bd997b207b266bc5cf19ad34de02c8d369d3b1b4c82642d18b8208bc0af8192851714241c141e785a2079c1454dbf815e005a6b1c3152161357e8db81269a9b27fc065898c80f301e400b4b5593aa2d540628a76871309241c4495992aa25642ad4d4989b213745274d3b8cda4142149c3b90525091e12380169a6f13a408b4d338da62ed2691c24905e9346e00780dc9a2f14341a186c69a2302d408b4c0189ce3002683c66f0731340e3699014839f19bc0e74cfb8be205d267ac33b05e933c6396919298ab0c5462a4cd7845e2eba662c24502ee0a6a660c55b196e05ec14d4cbd82c6156a65bc6690ce6156a656c5fb0c02156a64dc3150225180e28184028bfb17f4301855a8283163c0a044a3a352469a1dfc4a3077d098e1808262828715c40a145b18b1a16c23f6c3b30fd92f5619a8bd4978b)))) (q (q (ReplayFast.packedGroup 6 0x1d346e68e7107de19d40ef82011355081e7be8fc71f5e062c0c78eab1e4a00846c687111fc2081c0be8f9b0b3200b46448df91e25081e6c687111fc2396437f828100523e6c6ba816f07e2077c6e94121881236940c5818f030a1d340be845b0242081c7be8fc71d563c9472c8021050200a46c687111fc237e40b78fc503be0fec6fb4207874e3e1c74292571c961d3c140802901d61c0488a8d7482433b2c1d38ee0808f19fc02383db0242081c0c28ee0840f081c1d08291030a3b4a148c185194a22ea103c1851db104861ed8047004616fc341867b0cfe081c0c5818f18ba44bc21882dd02423ebc7da8005248a3e4c78d82910706394c44d83d8870703ac1c143d9a07209e407987d285233ed47d78e1f01e23d043e741218cfe011c10382dd18ba16fc89784e5031e062c1ed80230cf604847e38f9b1d563c9412d856f07b21c447f083f90dfe09e472c829108a63f6421580dc85230a4481c43d982b21f040d98dbd215a3f02148c67f0cf63f1c0c58eab0046096c0c784310b8216fc2cd8667052211e472c80e707050a462238c5d06da112c14883d9076a3f046de80970ab616544654121808e19fc1038c5d0b7e44bc2728431031e062c1ed80230cf60e847d18cd31d22096c2b785370e221c5c7f087e30ca214e43ce8e4d024211e423a8fd882430e847488fa304b615bc29b8717206e048470b80f1056d0486748825b0ade14dc8978431024211d229bc1590f8206cc6d990ad1f41048638887171fc21f8c32885390f3a32247268de9024242f223ad12f088e1d0416ecd431a560e846ad420787b619ec33f82dd040e11d40c58c7688eb0f6c45d438385020acc3a784751fc214da16ecd831175081e33f83db02fa0e0c10382dd117511d63a8874f0fc23f8492a4383988622ea103c67f0b3619ec34185bf07b605a40a98023040e0e0c140853a87070db413982e104de48d489781fb088e0bac32284e50ab60ed42658475070619da29dc74d0046096c2e08675163d081e0a9817d02a209a489781fb0cea226c16e8d83188609bc12d820687b7011c1b680230b7e1a0c33d859b0cfe0b7c34d869d1aba36146a2855b0742052c0a691691a5a31e4653874d02fa096c33a8c45040f0a04474404786da16fc2cd867f1cba011c1f8853b0baa0b9c16f869b05e21a7460783ef0ab607ec6bf814b029a0f6c0e98c79194e081c6bc81b703d222b22eace5d0baa063c05e45d59176011a29dc0471cba19fc5f18be11175011e72e80230b7e19ec33f818b031e302462e912f077a10c40238dc31b2236746e0825b0ade06cc29d8158808f16fc897843118ba0ef4604818b031e19fc33d8023030a011c7738eb91cca3b9412d856f0ba9011e62e83bd1812062c0c780230cfe011c3ba80f31e49374e6fb80eb1b8d1dd60798f9b1f823aac2cc81b700323a6c0438df6808f3974604818b031e025c01186830cfe011c00c8eaf1ce206d41af834b1331011e62e83bd1812063c33f867b00461dd40238fa31f9e3cac2cc81b71d36021c6fe40479b1a1c5437b8f491e5206dc04380470066374a7a4c25b1b1a3d0638b8f39a06e0ada3bacc5d077a30240c5818f0cfe1dd47578e710b3206d474d80871b993c4e6fb8ec187e63f1215bc34b056d3a6e64487cd0dee1c823e9d05f07f117560ad81b10a771c5438b87d30fc6194429d85d49b4b36947c98f65074e3e6a73dcf251e260e747824e0d83c6164c0b991351d1d376e01681e11bf242041074da59b4a3df41cd8fae9b4b0e341d0925c99db439c7554cd39e26334c66a88ba8eeb31e463b88bb1d2116560db818b1d55008e2ca80230d0619fc7a88ced19de22ec0c5818f030a3d0473d8ef71d820e8401685991e92302472e8f571b4a056c3888fe1191237e46ed83f31eb1165601186830cf619fc7ad8ced19de16fc62e88bb225e3d043ba8e430316063c0c28e7b1dee3b042b78e0d01323a6c6d287c10e223f8483883f90b2a39d274dccef19da22ec7a080810f52376a706c4e51eb638348a58fd90f9e10ac06e871104f23f841fc47758cfe1a0c677802319da22ec7a085bf1ea23a6c0c28ec10b3203a43ba4e9b886244ba011c67f0d06008c0c78ef69ceb166484840238cfe1a0c011867b1eb63ce47a88e750b7e498c7ab818b1cf6008487887690ee23f8437485c1030a323c76081a720063d6474d8df91e8200a40be9258a4c719fc34192630cfe19ec3418f511cea3ce40118c8f0366498e0c58e7a80471a0c33d867f1eb63ce42b68f51074e0e747a48f4107e205f46ed8e4307de008c7ac818f1dee062c0c28e7b1d8237e438f87130f8202346d252619e820e7479c525f9e760e74797525d9ee20e747c9525b84b606cc0ac52579e723e1c7428e4b24ae3b2a92cce5f1c864944717525781d60a0412d82b2a4ab194429c879ca4a73a8c7a68fbd24a300846c6469f9d563a8c34f8ea6a11f423c0ae524f84b63de2842c343024d39d68428f5a9ce739cc1ce8e7497273b4c1ce8eca89831304259844e8a472b742e98b92897312e4291524d861a0b841ac524b93ea26940208976a49327ec502849313d9491e272844ea48b00147da825b1e91490e048835ea4831a7c790523f9d4e1a7c755523d9dc21a7c76f50c5861e4312873ce91073a3a12232cea908ca439a69bc3351a6d477611f91dca2d7) (q (ReplayFast.packedGroup 6 0xbc2d38ca1192212044e9402f82d60dbc34e869b0296159c2ad8c830b02327c0178ca1050a18f43318461192100be34d8699005e19da0b5c36f0d3a1a6c34c814b0b0e162c2b3855b1942320c2c08677193e00be22d8c91086603ac24e401f82fe16d43e38799005e161c2c7801f0a7500be0c5817f030e06240ec80090b6a1f2c8118fe10d361a64017816b0f76456c13c826b04f6169c16ac47b0ced09ee8388fe11bf2456c13c827b0f761a6c34c82d50cee16841c78d2485ab116c1c98d1917ee349407983f3093e145c689427b8d361a6467385a10cee116c23d839319b509ae0ec8fe11bf206241358bef19ce0fec3c48cda84d707647f08df920e2425c6068d7d07f607761c78d2882d700bc0bf81d920e205ac1c88c8682d705fc0c485b50f8e1e6417382ed02fa0a6c00f84bd05ce07745d8401f82fe0dbc34e869b096a130c0a585670ab6320c2c08163193e007c60980991cc100be017817d005e00040c5817f030e06240ec80090b6a1f1c3cc8fe105aa00b4288826b04f6078469285a10ace33cc1f9816b0f5602045e3427b84f60b7c173835706930d2c57d426b85e20b9c0ff85a10ace33cc2b1915d1a3210c41f090f1183609ac69342d582fe06240c5818703b20024838814b05aa321c0138beb04f60b7c173835706962a2c487806d22f10b56643827b05be0b9c1ab834b069100be0c5817f030e06240ec80090b6a1f2c81b9071005e0b52288c7bb005a2fda16ac27b05da0b9c14d82df06ae0d2c16a8c870693276c0768c132072116c83942d5805a34a414182b501e6346213dccdb005a31fa0b5cc8b005a344a017c2e702fe0624060818b030e076400482df097a12d41c6827b0a6601741fd83f10a2205ac1928c7f174a32840178c91193a322c13f87fd03b60b541a483570a4a1a645b18b5f16c21a4c35785150c6a19242e786a28a230b9c17881ff07e201741c680c105be1a642888c8b194200bc6488c9d0ffa2c2c584869521ca1b6c34986af15f62c1c3248515207d14461f8851119ba338458486950db6145c5834511850635046ab82df05ce1a641fd8b0b161218d434a90e50db61a4c2e786c915f62c1c324851120ea3ff41c2453384f6062c0bf81870312076400485b50f921cec7f085330a6a1eec606828317dd14d68818c7e8a6705ac299427b86de0bb4173817f03120a6c0c5818703b200247f0869d05e21a6c0a5827b03fa2bc429987bb03c2302c2d185670ab62fcc2be83ef2012301c1e28bfa8a670dbc34e869b02962fac0f18c9d0b46159c2ad8c830afa0fbc8048c99078a322a13dc18b02fe062417682e705360dbc34e869b02961a4c2c0855b03bb0e5c87040099fc20b9c1768c7d1956163c6ff8c2d0b6a1f1c3cc81dd0536333c141909707f200946598bed197e00246578583090a0fec0fd904316a647840b34009800207e400490f1182a10c41358cca83bb3f846558dff185a41c41c7817d196507660c3818b0f8a07642da8cc283b31f143b4818902fe062c2da8ce3192a15b468e81d9224e352a0ecc18b02fe1f142da87690ada34740ec8535192907660c58d690ada34740bf8c951752062467181870d3a1a6c16f82e70d32052c0eb81e103be07740ec8d651806168430a83f30a6634d413d90e51a96159c68085d50ab615f42c08d6106f6359a2eac699121e24dc1a68349205d159e34e869b02960db42c1855a86f7159c21983c506f515b60c5817f192a06240c3869d05e2131c17984bd05ce12d4261814b06de1654680856d1ad2190c2c08d4b089e359c21990f100362f4c04081fd1806077c582456d831605fc0c381890b2a34041b2836f192a338c34e869b05ce0bb40a5865f0b2e0a0c14d856d0ab615742be85811ac2359c31e84a71aca1754322c1df07f6300a2eacc950506165c0b887230a7a198c2cdc45b0f61129e0f085c3094d15b664a828305e20b9c2d1856c8b2b0dbc64a8ce30d3a0bc4263869b05e612f417384b505da052c2c186430ab635a414d85a3050615b60ff8d6503c22bc229dc58d0b1e321a29ccd211812344a29bcd4f181234c2264cc91197e1eec5ff44798b3232247f1888685bb00b416e4475836641b2225c44b073e0e946d4444b9b4e0eac6d64447804a077c16e43db8366363a1ecc77904290e16367916087070c44087435d886615b432842dd8b1e132215bc30f04660d72148c1271515081e19b838482430ecc8164047804619ec33f80470242062c0c781851d963b9c7708e651d722e4c010825b1b1a05f438b8e37206e03ac15b41218cfe19ec3418023008e04841038291031e04847b88f05010e378c0ef80f31f0e062c742825b05ba3d940be8e4b07de41842c98f8485bb31b479c8722852319fc33d8023008e1a0c0908207073a0a440be8da51f46062c0c7856d086633b473d802104b6363438887171fc21f8c32885391912021c6f4429185ba062c14842dd8cfe19ec01185c1008e1a0c0908207073a05a47d18fb51cbe0fc4140818f0e9a37f479583ef0cea077c1008af8852319fc33d8023008e1a0c0908207073a10cc1488ced1c9a096c1c142918cfe19ec01180470d06048410384330ada0a44010825b1b1a0e0c38887171ca63f843f183f1031e19446e38e410a723222148c67f0cf6008c02386830242081c0b48e2f000a0a0407583f1031e) (ReplayFast.packedGroup 6 0x132a28fc37106e6147c29084ca8c873f8c6c645d5805a078489c8df88b2b0dbc1b68f5d07563e2c6d28685008e3e3c7c8825b06bb18f41ae45838da6093a2c0c36f06e2142c03a83fe8adb04d42b3c13112ed05c614181e102e10d762b78021211e0d7229ac17f030e3b1c77e85351b5202040468ddf1ae63d9a29ac1871dfa05fc763858d0a6a0e8c7b38087117a377a29ac17f1d8e061c77e87a91bbe14be03a8a8a844f0c4411344ad86223002159c0f1056504260d880190e721cdc25687131fc21f04297817302e2001c014827900863924084901d1c250df61e3837c8a6717148ef85e48a2b00848ae45118b4e18fa24fce93185d107629286e087f3325c692437b86f61e643e390f687c343c48029062872b18940f8c69d0d3207c42d2439197a22a2a0e0c1c10f750b56012840684d70fbc6bd41d98d3a1a6c1b7922682831a6c34c85a9052e19da028c3ef1a1100be2d18d1c803f1a7434d836f23a1002634e84c705e612f425a814b02fe061c0c48009003e014401781d906de169c32185670afa05ac1f783f104d62fbc6558c7f19c23364012814082d705ac67e83a91a6109ae1358c91197e30dc6a88d4f0b1e37fc0f0875684d70eac1d68c31190632bc6828d0919ee00a42e183f11c1a2fca0ecc2ed05ce0a64178869b097a1a64261853b08fe05bc33b858303f616840ff82b503b232cc6438c331a4a346414081e1075a2be457a8d13083a123457b41d9874a0e8c648853703b209aa15acce1074a336a135c02d0dfe30b46fc8c3c805f014400f8009031205fc0c5802f0a7605bc1358d191f3e336c6438c331a5211848a687df183500be0bf818900a2007c0048187097a130c24087b104d214fc017416b87560eb467b402f85da0b9c14c82df097a0d5c093802f07e2206c15a83ab192232fc6708d57186e2ffc1a5828315a500be16f82e706ae0bc417381ff05da0a640b583ad192232fc6708d57005e35420b5cc351972322c0b58cdc856b30c46418cd9195e05ae6ff828101ce44f2066c8650ece0334099812d14850336541813914310146028800902d605f41b7801f0312061c0bf818b0d3a1a6c0a586930b02156c2c385a3056a0b541d580cc85ab0bc417381ff05da0a6c6868c8319b232bc684828303c22be215ac2f105ce07fc176829b05be439406683ab1a1a320c66c8caf1a1200be14181e1005d03366488cbf19c2355c6a88cfd050607842b181c102e101460bf818902d605f400f81870ace161c2d180cd192232fc6708d571aa20a0c0f081710e423f843ec87c500a10336178818702fe05ac2b385a30012160c0fd8485031205f400f818b05be0eb416a8c09019a074415a42d585e20b9c0ff82ed0536350465c8c8b19ba34f414181e115f23a6415ad04302cd05ae0c3817f0312002400f816b02de159c25e84c304f719c423e416b82d609ea142c28507460ea467942859a260e7c67b427b85da0b9c14d853b05e20b7c0b7858304d6336c6598c871a52346414183ad1a26302406683571a4207445e3834b036a2af2135c3a5074632446708d570a6e00b484b81d98abe07020b5c16f0ace05ac65983a5197d05be0b7839f074a33f20b7cd19075633ca0b5c2f105be12d4261853f0b4205ac68c83ab075a19cc6798d13207207620b5c2f105ce07fc16f839f074a0e8c6488ce11a62354467e81e11812033429b835703a22f3c1a581b5154d00ae6048d70803f00240c4818702fe062c6718c951986007c68e802d0b3200ac0b58279050635a40b7853f0b4235946fc87250d8a0e5481c82f105be12d42618d4b073a0e846808d3503b33e7c60480cd08a6074432d83f682d705ac671416f8ace34041ce8d4a82d7325468e83f90e4640dc661834b056a03cc6a5402b831605fc64a801f1a3a061c0c48ce318721bfc1408723206e330c671834b01ce0ad200fc1870316330c0bf8c95031200ac00f8c9519c630e414082ed05ce0a64178816f07f607fc0b5416f992a338c61c828105da0b9c14c82f103b100ae0c5817f192a0624671818705e20b9c176817d1ad20a6c141802b02de07660fe816b9986338c16f82e702d505be015818b02fe32540c48ce302fa35a414182ed05ce0a6c0c38cc305e20b7c1fd81ff02d70d5c017c34b15dd00ae0c3818b198605fc64a801f83c2007a004c18b001200bc0158d1c805f00240c581d902fe1e2464a402b8012062c0ec8fe10312338c0bf8c95030e330c0158c390d361a640178c0303be0094644816f212e161c13c82d51ad100be0c5817f030e06240048cc30b2a0dbc0ec8fe119c6325434e82f1098e0bcc25e82e7096a052c1fd81ff1aca0fc42c981e102e200bc14186431ad100be6808d4b096a130c2be85811ace113c2198635162100ae01486ff050237e468e816f003f19146b2400983b241c47f08189030e05fc0c582e705da00242da87c70f32007c14c802b0b1e1eec01780290f3a37e45f78ce719c23a4c1fd8cda805f1a6c25e8699098630bc5f28c37005e31040b58c3308fe00b433b8df90b4230f20b5c69d098e0bcc25e84b502960dbc2d386430ace15f42c08c31187630fc1bd83f1186900be61b8283224e05c461981e107f630f2015c17f003e07648388c2b005e14ec643802b072100be00f817f1856062463f82ed05ce0a640ec85b50f96408c3f384bd0986))) (q (q (ReplayFast.packedGroup 6 0x17041b8836d00ca1abc0c281871d8e00b40c8806703161d3c0c7875106de083c10a8da5124e0a5433d8f7b212e4174115429586da3de4926825b11ed08ae493801506da0a0c207890904a209641988e111a9a02da10ac36d0d0a19fc7bc8f7b04b6084e84b828320ba0ac2107c36d06e20194357819100ce063c1a58750830f0db41b880650d5e0644033818b0e9e063c3a8818506de0e6c0108ed5005a061c7d3820f04260d346d280470d0a3eb410a8faa8427061476a8599005a154c2a689270426221c6ed88cd0e223ea41158fe110c61852109c5530a8a069c2f3420f86e201941b685c10d5d061e1b8806506da1abc0c2839b1daa00b40c8806703161d3c0c7875103660f643888fe1212e3eb41a585c10b9e19fc23240679e620e6c7a1406586e20db40338065031606140c88213030e3cc475f8f4d1cf20f64107802d0e2237647f08df90895061e109818700ca06440c5818f00ce0dc41bc82951d463aac1a684790c3e44ec752447986be249a14ac37106f200b4109818700ce0db414a8f7d1f820f6410787111bee3f846fc8ec0852b084c0c380650322062c0c78067069a0a540d985c108cb249c86288cc852b084c1b88379005a0a54032806706da3dd433d8045212e1c7c3898fe5011a36ea1bcc213030e01940c28ee1069a06440c7835f06c717044934295830e01940c28067052a48f476e42958426061c0328191030a063c0338371005a16641b1871f19120a541bc43638322062c1b687130d3e0d8c232856f03660f640ac825b1e6111967ba92511e990a561b88599042632240168df900ca06442e08047052a3764225c3f31e9d0a56109818700ca06441a6829486c73de41ec8fbc852b490c4934213830e01940c88185031e019c1b88eef1d6e3c9478f802d04261c447f090971e4619ec920421380ca063c0c58e6f00ce3c7c0ad808d1b35061e0328191030a062c0c7837106da1a1433f81871dfa3bbc7378eb71e423c8c010802d0429061e032862d0cfe1a140c881850316063c033837106da061c2cc8213005a0a541bc871f0e260d8c7408f311ef215ac92d436380ca063c0c281910c5a19fc1b8806703161a140c38599042600b41bc871f0e260db414a83630ad20f646e58e791d4e3aa431e828307e6129c75243d98366221a1bccdf902e60de484b920f07e637621bccfc307e637d214acf751d4601147a68fbd00420856321909684270dc40338065031e062c0c281910c5a1a140c3859906da322438f87130426494c7ba421386e2019c032818f031606140c8862d0d0a061c2cc8c890e3e1c4c1b682130ad606cc0ac820f249e3cc2109c37100ce01940c7818b030a064431686850cfe061c2cc8c890e4614f402e80151cf23a9c754828308ca18f4331845b0eb5083e0d98478830f3afc7318edd1dbe06cc12d88cd175e23da032c06706e20db40438065030e3dcc6f88fb70ad2083c31086311f723c742c885c303c6311c10982950fae3b6c1bc871302fe11d4750420f80ce061c7db80871be20db47b983711f76085476d808d0eae36e40da859919121c8439d81df08f2083c750834d03123d2a10ac36d1ee6060c0c0817f1e963c74750834d0e2e0f64443418780ca021c033837106da16341cf8ddf1eea061c2258ec7030606047988efd0a6a1cec3ec8c471eee18847be834d042914d61b68371073e16340338f750abe1f242d7444b86da112c77e81df22823222225c36d0c4a08bc1118f7703d222c20c3c371073e0db40438ddf00ce3dd40c38e8103661d5a0c3c55f0b1a061c0bf8efd03823b1a032c08700ce0dc41b6808d012210543ab841908963dcc6f88fb71b72009c00d81b5079600cc3e68843127e1bcc09a806488970dc41b7836d073e112c7ba8535036a025c46642959f6e170c10985f71db61f5c0bf87d10e2e448a109c5910ba9019e046841506e20dbc1b68087052a18a430d862b0eae084c1cf844b0a6a3ddc6ef8e81004e00cc0f18f270df6019a109cdb91f723eec6f88351004e00cc0f1806704261b0c39e437186de0db47af83711d9e06147ca83a91f1205fc74481811e12060c79e808d1b5a0d2c313c1b107b23c9a1b8c36f06da3d7c3b48e8906e23cf40c681911e123e541d4858f1f12021c0468de51b5a172e3ba8c8886e30a94351836f06da3d7c3b48e890ae200840b4854d06e208ec78481930b963e6c1a686270e721c4c23a8fe51f2e36b431487668c4f085410981b103be36b40408de48b9718743138f991f2e07840d985cb08e91a8e1b7836d1ebe1da43ce8f8907523e540c7819106de3cf4784834b10b203b44938e1520921a1435182e11fad1e76043836f0ed23a246f2879d1e7a06340c88f091f2a1eec38f87131e4e02346d6479d86de1e740488f088f3b0dbc6f287691d12077c47282a506de02346d6834b0362249c1c588cc8ef31de4106477f850635d23bacfe31e4d1da61b7836d1ebe062c0c38f951e120ea42c78f89010e02346f288bd1b591d9e040861723951d5e35780911e3a0e7c77e47519e2a0e6c77e474f86de0db43bf80048e830c3c88e47179d4206cc7db4701836236ea357c6af1ece0e7c7d246af87460e6c7b946a3802a0db41b986a30175155e2a9854d0a8a155c4ac849910b11a8e22784e7016d1a0e1b783731d3d0a562a982948c8b0cfc7ed452189fa) (ReplayFast.packedGroup 6 0x156c0c286970af215fc6b58d79039a343c0d98143157e0a9c56242999aba34b40b8827902821caa13cc4bd05ce0a420b8c015029a1a7434d83a5073a35ac687859f0aee156a016cd5d19de17dc0168c4502e234b437f87030e3e1c4c1594171802a3114677828105ce0bb40b482990d3a1a6c0b885a704f2011c2df88fd0ab509e60b48009032505c60b48009097a130c240874d032500b60b48d5d19de17dc66a82df05ce0d6417681710e4614f4016817d1b0e0a6c2cb82830d2a005434e869b0e9a167422d86630c7a36142ba855b069623e2016ccef0bee33546ae81710e4a1b1439190370e3e1c4c0b482df05ce0d641788d2d04f200b46bf81ff03c20d24159c00918f20e841d2839d1a8a35ac6878e5d18122f8c0ad8d7884f305a46ae8cef001231e425e82e705da130c6c3829b08fa0a0c81c8c2704b20aca016c02d0b3233541f98279069645121f9c5a10d361a6433b845b07260e940238d6a82e305c46968599005a32246fc8c0f1afe0fcc6a283a10f0905c60be8d870b2e05c46448d7f07f6303a2fbc09119de17dc0c78d6b0d2a186c0c08ca68c37002463c85650b1e16cc3e387c50e263f848328dff184e311404c817d1d2a34b22fbcd45031e35ac1d68d5c8bab0b5c08943d787ae11ec20045cb884e113a2cac3e911ba41a22c8c2e905b609b2262c1b10989013600a804d002d160600a87a08ac700542abc017009202da2a9cb6f0aa50f2e2ab83cb1b6a0f146d443cb87920f2c7b345579f4e36ec1e38f748aa72dc45bb848b13c515362a68a0b027625ea2a6c131026a25922a2c65f178914d619f901a8a4f141c1c242b7866a0ada28fc0530395129e3659176843f087c1b7447980ee0802232c5c10c71112e0db81b11e31105e0048c6318ae10cc638440f801200140d98cb886e30bc41b8403389ae1094055916a802b00cc2c08015151500ce20d803287b3193c713438b8ac600844ce438580e619121bcd1f923090dce36a852886e300240e6422b89d208aa1b7c31106ad0db6039876a86c71434127c24f2109080e1a08202869b0d0c10242b180a6024a14ac3771e0908ae02a83e4841f08f48ab42038c0e080a106c23721b9059e274918882130bfc88f40bd860a3fd421c4065866a45b2031c4f10709010e829851c806724cc00ac36d00ca00cc0218063073a0e9410780150122021c0468c51017a08ac6808eff1bc236ac0b3818903063a0c76481b103be0424106422b80860054048820f03221e4200ac065002a08ac4298491129d08ae2468499109500561b78373002a48a2109c3351f05005610786830cea00548fd80d8841f00cc032820f1242126441d420f8086105c019892680c7083c03180430322019420c92430c5a155a107c06300660d8a033cf0d1cd606dc6cb4063808600cc0318066830f1b744ac41678a3e0d7a033c36f06da02346d3808701223be47b080670c4e39f2033c36d06de377477c8f6102fe1ee47614063808600cc032854506de0eac0488087011a3c2c6f38daf00c63b440ef80671d16062479f80f3107620ac1c5909502cd019e0d887791fc9018e1b78daf1e16060c0bf8f3f1d1603cc0d8883b104e0c3c1ab82e30395010e032836f0086019c1ce83ab074e3e2a021c03300ca010c1ce83a703161d3c0c7819106da0dbc92f80f310760d7c364859480870dbc021836d03223cb47ae803300ca145c0798853217220ea021c06506de0db402183a10322497c1b7836d1b4a0194295851901e6214a021c36d00ca0e841b7868b24be00cc342818b030a19fc7b6874f1d8a3dbc12d802d042500ce107806500c60e84021803300ce0db41b7868b24be063c1a58efa8067019403183a50086083c1b68091011a00cc0c38685069603cc33f8f011b2a3c0c0c581851cd23acc00c877e830f0d2c77f40338122023405e808700ca018c1d28043041e0db40c381910306340477f8de11b563b2428f80330b321c9c099813710a5061e046808701220dbc1b681871b3e3754774818b030a1a147398ebb1e6e16646448fe31c49018e1b6804306de018c7b0822b052a3cb40c6818903063be473e8ec30b1e021c0468ddd0b96369a14ac04304560dbc1b6809106963be2031c04306de0db40c7819100c63be2115c36d00860dbc107806500ce063c77c868b00c70d2c7964043808601941d383ab073a0dbc0c780911f15010e1078065073a0eac1d3836f0086018c046834b01e63c2c6cb801b0d0a062c0c2867f1e1e39ac75a877f1e21018e1a58f06808701941d383ab073a083c1b780431f161a2c79d4043811a02f4021806507560e741b78eeb03223c2a021c08d010e01941d5839d041e0dbc11581911b5e379c00d80330312060c7458ed103623f9401281df0e221c5437c86f700c604bc021422b87560e741b78f3f19b618b428f8556841f01941b7820f031a06441158295073a0eac1a88f0a852b0dbc1b68295074a0d4477c429586a23bfa115c36d0529083e032836f06da083c115834b1cf6063c14ac295073a0e947c0429586de0db47b283ab1f3908ae1b7836d24c1085628084e30a4d083e032836f069e061c0c7820f06a23baa107c187031e0db41ce83511dd1061e1b68187073a0e94799418786de0db479f83ab1e59019e1b7836d00ce3d841d68f5c80cf0e941d08f6880cb0db41b880650d5e)) (q (ReplayFast.packedGroup 6 0x1c4c0ad808d17750706004818d189d06663438028805f06642e891ed0ea9000e0e080230546000c0c1802f098e12f4297840283830a8c00181c1031a330a0e0c003031a084465c402f805e330c65c81c104230eb465f41c1805e330c0048c4f0aca31f42c784bd05ce1a1c34085b31996333c3e387c50e263f843e790e9182a30b404c82c11d2a036465983fb1fb500be25e84b50d320d54311841c805300242b2856118e1001e7df85b30b163282001c2a300461a74104802f034e000c2bd90ad0f4e179c1de86190566060c26384bd096a130c0038bd317960eb4403400780120704003800505ba319a003c019036200a464a81e1080e08440038d6d0e7100a6014837a838300246b28c6f193a1594016cf270b1e3fea001c003097a0b9c5e440039516008c151802f00060b2400a84b5097a149416f82e709861a04160847d005a40e409380cd11b6045402481fb0542151c80c402d896a12f429284c705be0b9c016811307d203340408fda805b12d426185b6800700b410481a705e20b9c0c181c11ac232540d9800307f618d46b281ff04f1000e6b0856b0366325460181df004a084439c87370e261be4001906c8383060c0e0837b99160eb464841c1805a15940c18209034e0dec0e08bfb075a2ffa0e0c58f03810dee10482f105ce0fec31a81ff0102131c25a83e9050a2b6c55581e11ade34f41e48bda805b08240d38009000a319c01682dd875a318a016c4c3098e002425e84b518ce0dec3f48c6b0abe082417882e7030631242238be707f60b7431a802d03fe0784584437b801200141d18c6b0abe16c43e281830f12312216ec00918d6001426384b501020fa45d983c915a10a662078d38850b0024142829918d50a160d981b117ad069e00482f105be072c8568370805f0a8c0d38d351a0200bc178820905be00240e584bd05ce02040d7c1af176100be15181a71a0234d401781af874e352a017c2a3034e34040048c671a6a00bc34e8285035e17b41de840d190106be1518d4b0012319c2b88021175212d434c84c30af217748dc8d6721e210cc3b88c8f17062e2c37481a9035e45dc0ae87f704ae1d5419482c116990a166a5869d096a130c2f391bb2372359c2198b88834f00bc104802300121a74142800519ee008416e8d3d0b12069c0b5838b077a17b42bc8d3f07c234c20d3c009000a33dc01081a70dfa1c4c3e3816b22150b7630c82dd00120bc426382df096a0f9468f42dd85e20b9c16e808106f50b7634c82dd23d50d660408bb085ab02049154285804600bc14283a905670b9c1c842858012315c14281b11786060c641800918ae15940b5844701022fca142c2f104120b7c00482b303960a1468481831906020416a8bf2850b0bc410482df0012072c30c82dd03060a1216ec69900ae14ca142cc830012315c2b2820905e20b9c0eb81fd07f633cc14282dc8567082434e82f105ce1a64159828506b2168c30c83fb0c2a0dee0c181fc86b3060c684800918ae320c0f082d5098a2fcc0408bc28567082417882e715ae18640c18d09190607fc0f08aa8805f0a8c0118009005e0acc3438584856734040b580151a02002462b8d05036615ac67b84b5098e0f8c178820905be073434e869b15a22b5c1e48635178642340408c83088e2fca017c4b5098e0f8c10482a300460024159856906b216141f9802f06f60014207802123810dee017800907520d24638837b18c500be00a800905e2082416f81cd0d3a1a6c6338d3503660f145688adb11820e6c31a802f0ab50fce00a84b5098e0f8c00482f104120b7c0e6869d0d36161c2ad83f318ce34d40d983c511810fce0a6858f02d6322c1e2892c86b31a1c01143498ad200840d9903a856734e46b083a90d0e00546b080090d3a1a6c2c28d710566161c2c7855b029a3262159c00918d600841f08d4e85471a2c0114299836a2eca016c00918de06cc6b74023804635ac0c8802c8047008c696800918f215946ae83a50532487c6c34299804634b46ae802d074a16340048c790aca19f42d98d850f8e1f1438990710f9e3a4c6138c4501323a540c18ca684f30784555402380463572014c1e10989008e0118d87097a0b9c17684c30052343c13c8c45090211843a98ca705460a245a783ab0e9a35aa13cc0290046361c0168279032235aa13cc00918f2343c2c583ab03f2418c61387c702e7026445f4029805214fc2ce8d6b02e6008c014859d001231e46b5856504f2361a0b9c3ad10363512014c0231b0e00a46b5800918f215940b98279989a1f147f087c70e2600b40048c790306329c0c68cd50f763c9c607808117c505ce0118d87005235ac2c5802d075a35141f78c0907e235fc6bc8c0f0ee6060c3e28ca71fc207a401281728053005434e869b0aee156c0fd8c85005209e424c85c112a909e62e08854805317044984023805a0a9401480231ad500a60be8c45005a35740c18ca70b1e00a40b883ad0756351468783ef18120fc46bf8d79181e170c0f4870482e305f413c402d805a329c159869502e2053414c81d8856700b465382b3008e00b465382b302e205346ae869d1ad60eac68785110d2d0ace17384bd052205340b881d902fa1a5414cc5750d2105c600a814d1aba002463c8cef0bee335416f82e706b21a74178869b097a130c696817104f20a6423e85a9052e) (ReplayFast.packedGroup 6 0x16b40b5816f0ea616ac01184bd05ce094402884350af2005434e84bd098619e43298481216606666108c15184a162c1a4416f80120bc416f82e71a1632bc2bc835d0366073456b90e5050a2b120b5c4bd05ce1924028c69302fa0a42015c007029a00a42d680030046002417882df05ce0bb4015864904de09ac0cc816b02de07641f885850c56069c1d58c5700a22fcc0c0825b195e40840f18aec834f05bc0b583ef04d600ac2b0800918c633f46a880210b123fec6c641998046000c014800704d600ac324800905da0b7c1378561029a0b9c0cc8c6304ba07040ec857b1a9e060465f81a703662ae4872834b155d070668c858d1ff634641d1800918c605640ee82b2833300ac324800905da0b7c1378561074a0eb40e08c5b0332344c6048d2104f234942c487730f8e1c4c0ac81b3030232ca13cc00918b60e543108cb3034e06cc55c41c1875a00ac324800905da0b7c137814d0b5a07643a9857b04f20b740c08299000a34f40e081a70d262ae433a8609202509e61d685f1029a07642bd802b0c92002417682df04de16b40c082dd034e0a64002863503822ae2135c2df05ce1a6467083ad030209e466e402b829a00ac67082b519d20eac0ec857f19b100ae0a682a3074a0eb41d5826b06aa00ac1ae81d90a7205ba1aec57f0af23412015cd3f0056342a135c3ab075a0e940a6835d03b201442bf826b1a7d0146028816a86bb005434e869b02de349c692857f21190d5615183a5001216241aa816f1a4e316c2268c1b0ee640a4832435585460eb40a681d905ba34fc2bf816a85bb0b7c0c082e70d3209e620d8278854705340048c631aa61594151816b02de33f40ec83ef00420fc42bc8d5117fe353c2c485c305ba1f5c389847505650b7674782b3830232fa151c0150012318c2b2814d0d3a1a6c2bf844d0ab630742c39024800f00a42d680030012001c0c9429d86ae419c370427986ae106437041c184ba0eb40e0419984ba0e9410840298052063c0cc425d99c2096c6a942119a4e096c66d41c199ba096c69f41998052000c011800905be0bb40cc868504dd066601180030052066434282df096a130c0e0857718ba44bc22988db0bdd070633f86850422130c25a844f04ba09e4142829d03820d2c670429d869633a2142c34b19b107062198b3311de0e740e0834b19b509e60048c4f197e332c667835d195d097626184b5089e0b9c16f8357164e0b9c16f8357164623ac34c8b2f097a0bb426181c108fa2ca42448d570cc22c640c291e6838316fc00f41998046000c10882e705be0d5c25e84b50d320bb4261867f03820a7424086e10a4a097459e84c30d0a12d4227800905e20b7c34c841104f20734142808d03310a165568ab115762ad48578ab284f31a7443a425d9cba069c6048199157108461288685035e0b7c25a84c30cfe084404c85ef0176236c62e844e84231a1425e84c309021d340e08185098612f424082ed05ce0a7410882df06ae002413c825d18c630a462487f106961f6c5a34279898612f424082ed05ce0a746708c2f18fe33ac144846116ad097626184bd0902096c6a98c3f193e36041a5828108c22d1a108c0091956313c12d8cca8383130c25e84810e9a131c30e862d07f906be00481af18a631c412e8c10835f41fc12d825f182d06660048285189e2eec0db8cc6823700246398259184900a60018007023600a460f800905da0b7c1368cc319c60b9c1ab834b01da26f2014c11b1986338c1a582e705be0d5c0048c6705e212f425a8029033202340438bd3039604547ed81b1143e26640968a5e833334046618ce306960b9c16f83570012319c17884c7096a34d40cc808117a6072c1f281b1078e2b1a0cccd351a0212f417381ae8053330c671834b05ce0b7c1ab800918ce0bb40d3844d04de2abc0cc81b30051046e671882105be0b9c1ab8cc3069600246338259183e094425e82e7033202046018fdb0ac6026461c80e70236260a0ccccc30696002463382f105be12d45e981cb022a06c42f7899901ce30e20a4c017005b00d45d84007804612f425a8699012208ec11b841c80070a8c0018007031a021c661800918ce0bc416f84bd05ce12d40468bd3039604547ed81b1083200b2014d0ad1ac1001e0c181990006008c003802907e20702016c54d1cda2882014c0090d0e1a04014808d02922f7c650802d18e505261f7802904120bc417381ff0012162c2d787c702921c4c1088c488293162c178820905be00240e5802907de1f1c3e287131fc21eec159828504f20524793906d17b600046fc4149829200246378c7103c2170c31e88af0f7d0ace0048c0905661f041f88be68567131c25e84b50986201c1d58bc284f300246358f27011a2f5a003c1990306000c01180070d0e00a429d800904f2316c2d787c70e260aca13cc53b0412002426384bd096a130c1d28c630b5e1f1c3e287131fc23c9c2648081100d07760048c63036614dc0b740078332060c00180230d0e1a0401480070f8a41c413c81dd194109e600480070f8e1f14389827918b60ace793808d178d09e683882790f12324213cc00908ba39d4624808d04233c9c5db41c1897a0b9c5d841998006008c0c68199030631f20ccc1990382163c10885b30f8a41c425e82e717620e3c1f88cb28423163c65f83ab195e302466387730f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x15542a785470ab2061c82442c3858620821f4c3ef11950d5e16483e906ad0fbe2e9894087d30c441af85550a9e151c2ac837d10fa1b7c4ac813b10a907f603981fc87cb053c0a8830f243a486417a43e3a04e2ee443c43e187c204fc09d887087c321e409c891c87b343e41b9d17d06e6443443e81391245093e36a824e86e720dc1b99105105a151c0098559016e205c097881d0a02093c82c885b0cba211436680ad07b1093e0098501049d0f7e2aa85471fa60c5c2f2921c872b05340a887a28727232c8bb894087230c7418f88d0871f0c8419188a887171b344af437d8b8220821bdc47d08fe197c06090a086e71b6c42a437186e20aa4153883686e320b415588ea84db004c0a8814b04de09b432d80b886bb08fc86d435989ae11221aac50117d10d268be82b596b20ad45a5813f13ad0bc603a87dc85db13fc1b942dd841641e216ac6d720910ad64eb91fb14f243e409a8b58843f0ccc10f401580da0052159c50b055f05ac7ed421f8592087a151c42f01a6120214ec00f04910a662f78452852f183c30580228527363431e87110fce198a0e2c4b50bca179c0e290688387070c7fc4291806a0052142cfdb04fb0b5c08a42798b8a168c011426b884a13bc2344015802a3f7212ec0150959096e00a8d368493005490b4247802a0a4a10bc0151ffd084600a824683f3005420941f1802a36fa0eec0150ca5076600a9178839b00548f941c1802a42fa03ec01500f906be00a8610834f00541244199802a43ea0c0c015195905ce00a90c082e300543f5416f802a33020b5c0151801057600a88c282b700545f84149802a0f7a0a1c01522c9050600a85fc8237005465b4079802a46da028c0150bad00b600a90188057005489f4029802a270a013c0152131008e00a855a802f005400b40218452080200ec269090a226c0fd401b8576410200cc0830229002e212800789ae45aa001c01b000e053401485ad0006002c0ec857f0d26002c01581708017005400c801b0056001c0a680290b5a000c004869d098e1a6c25e84b5098600743f4858d0042002c12880230b52156c31f855d035e43243e290711d260e4c614802722b20a5c04c8be700f24072011c4c3098e002425e84b50fd20084629869b0d2615fc226865d182210c40788e2b0939002e0038019003a130c2638009097a12d43f48021000600a400d802b0b5a0b7c176800b0cbe11f459a92330d25002e00a80070032007426184c7001212f425a87e9004200a4015814d0d3a1a6c63985a90ab6157400540218012116c22e845f18e60504614401d802a000c0148007003600ac0a680090d3a1a6c16f84bd0d320bb42618565004215fc226855b04da161c2d485b308fa1f1c389802316762cd40ae8179003a2c6c3308c248047005401485650006001c015869b0d3a053400d80210afe156c22685a90032008c90f8cdb04b2306a011c11b19d5008600a80290006001c00d814d0b5a1a7434d80210af6156c2d486928043000c0148565000e006401585ad004233946908d710b1a432412d87c70f8a1c4c838869302ba3a4c0008c3b0726116c0a04021802a002417682df000609bc0148565000e0064015814d097a0b9c0108211035e163486487c70f8a1c4c838815b1d26008c5df8c2f01320522011c015029a096c5ee8c3f0132155a010c01500120bb416f800304de00a42b28007005605342d6869d0d361a4c2d4855b00420564558871306e208bc3e381f121920fe2010c02b0032006c01185d316622ce41c086db16662cdc24a89be8033006c01580070052000c00484c7097a12d42618c6319c215940108d1921921f1c3899065183a11346a9825d1b1a056400c8807030242b465f81b31a9d0086014800918c6000c6708ba7003600ac003814d0b5a0b7c34c82ed03b21d4c2bd857f1a9e09bc6a9825d16761a8434986750cbe05f48098b1b186e04ac10b832904fa29ac55891d917f9006e0158007029a00a4001801b19fa01440ec85310012318c01085650f321c4c640888702ba00b412e40518012318c2b2869b1a32050c864825104ba1f1c3cc87130a2a320444384310cba00b62bc85d31a9d006e00a802b000e05340148003004612f4173801b00a215940b58cd919e6163486487c70f8a1c4c83890651d26306461880990302005c6578f27005a2f0a0b5c16b19b616342b290c903f21f1c3e28c1702e641c424f416b9f9615940b78d2702d61f1c62686791a5105ae21a816b183505be21a8fcb0aca1a6c0a190c904a21f1c3cc8515086205ac61186790cba06042bc819882d712f417381730521014600480510302313a028c00918a60b7c173820906ae03cc1a589da803700ac003802900a206040048c4f18ae05340ec84bd05ce16d43e387c50f321f540b5801b06b22eca0b5c00918ae15748ae84170af231ac716800507de0fc46378be70b123012028c0070302001c01580290006008c0288cd902d632ac66c816f0382339c0d38ead177d07066558cd900120bc426382df096a188430c8cdd19ca07341f181b3078a2b420d3cce705aa1624315834919c905be34e86990b4a2c2467381e31d5a2fbc0408bbe82d732ac17882df05ce12d434c902119ba0df45df82d50c120a72028c029000e05340ec855d005616b4001816b02de008415780290056000c003814d03b2) (q (ReplayFast.packedGroup 6 0x3fc143418d845a08dc11d83e905920b5c5e8828705ae0214048854f062a11fc284818d08021b1c3368268831b0634048814d02a21aec14d831b031e3d1a23fc3d90dc1063e5e88547029a054435d818d031e0a6c0fd8a8b06363cd41d48f528593022c04280910aaa153c23f8115012a07cc164447f846e021411d85550a9e000c7fc81f3050e1dac0b686e088eb22dc43880411221117e46988b71222065c18485d3219a45da214c30922ee174c86843978a1644921bfc6d1124507de0fb895a859312d425b8ff884db09b41ec427b8026160a111c4d121c610e20fbc6d10d9624a206cc1dd01b1068e2138503072e09ea03ec6090b82088c03e81a30d02106c31c41a3844617040d1841b06fd068e304822300ee1704410807d0cce106c21380952372066206cc4e7005a3f6203ec2230b82405c30484270a0643bc03e869d0c1a17641dc81a30b9e12fc26584e701b21a5434990430dba18ac8ce8319080605dc0fb864105e9036627384df0592033203ed0170a0643bc21482230c12004c03e80d88853109c281847d072e43bc2e0901703ba1a4c34682c905821b6c80e8fd909ce0332125c6390b8a18ea051c24b01450486214812088bb16fc32b421d843a3fda13ec125024612bc13e42ef820600ac177444b8896366203ec33900f909ae243826a80cb0c34032445385524772208c23508210b9626f84fa847308e417242a38a0e0a8a227c4df0b95113627c922483730d2451c41b7860206e20d5c1b7035507960f481e483cf0c940f3444782021aca03ed03100f906662818198886b13d484d42478302091a219c57323dd05be15d816e883b315415041658ae6059220bc23921c905c63698170820b226c0828103002d104e28191c2880f0cdc36b8204802b43fc00a876a87df219c469813d01fa237a1f2c3ef029e052c104840707f6104c49180fd07c9104e10483ef029644340a783fb080e036a208c0572065103616b8bd0880f101c10482e4880f0c3c10483f887f70c5c28f43ef8412061c1f7438b8716248a1fcc5550a8e053c0a581cb112a48721f9c2c707b10fbe02388b687cb255409e887c87c308fc6af428787c20a1c42f8133102d0f862f4887081b7036c1f08836872b0f940c3437386460c7c47341ad91f20c9446941458d962fd207ec14502720d1c1b980fd04da0b5c0d6814481fb0d1c07e4355846a024a143c139025e2072139c2b9198906b60978bd1103900be0a6814f041200ba0b6c07502b310643c04145868e21f488680da821314048a740fd858e0dca023c011030e011c1b980da81f71a14343882081b70f8440b813d109d011e00882c71042170408485550a8e09b42f382f705ae09440a680130296011c342867f04e6410405c80fb086205147798ef106a632a47338eb11dea15bc3b0863d0ca21f943748159120e06b4143404784da0b5c0c3814d00263bdc0a290b1208219d402380db107a03f41aa83e0828b241c1558854821309b416b8187029a053c017d15f058500460c38013002200bc16383151042092446d85c10d0a19ec07e82c3072a07f406c887706963d5c7a88e4307de03a441140fd90ee3c9477b8f2901e60fbc41140fb863a0c7c1fc81fd11a100be203818706e60fcc017882d027e23c2017c02f10421704206402f829a05140a582a50582042409f8133118e205448188a1063a08fc0fe83fb11be0d4c0cb87610ec61d543fc80fb01fa332463d8c4b005e1934325816c821305340a2814b1062208c409884f063a08fc09b84d1103a07f4414820b032e41e408487610ec6193432587550ff203ec07e8c7b189600bc0b6c15502d9103e11f91e2880f101c41085c1030e0dcc2064407830e0dcc15282c10d0e1a24203808d00aa21dc31d840d92aa04fc42a44078a8e156432e84e70c92045421b82d7014a101c427813317a22282203c13f105a20c4268911686af04041ab43fb918e082c46f43f986420c7444641fd829a053c19f81fc87e70be417d88b286e313c435b43578d320d0c7fc431b86e223a447c82ad10610b0e47181db9196082c491418782a2052c1ab82d7030e0b1413787590585061e1ab8331030e0b94483418783b6061c1ab8333066e0c6c172895f11c60f6407c88cb11ea08fc18285550a9e151c2ac81970eba200c0f0895885cb0b241be41e189a21b2c91841db86ae0cd416488210b8222920c3c18706ae0cdc1f981db026a216a0edc3f3030e0d5c0ed8333026a20a20edc1870d960fcc27982e509a20d5c19883350636004c1fc86b5230a0fec06c81db026a20c20edc305029a08fc0ed8eb9051239020edc0f9029a052c0f081db1cca38dc3ae80c31006208c0d986a887f70fcc1fd818687f30fcc0c383f907f704d441643f990121fe41ab833107f222d425388ff10621b9409d886c87f3202407c8357063608fc222813510450fce172818709a20d5c1998331066e0cd418d814d0296220c44588a9111a222418484f10d9608fc0cb88a507e21fdc25386a9112e173c1f986b71012111463a81b319a10fce2f890b687e320143aa86b719a2078465142e586ae0cd436e88a50dba232c36e88f50dba0d5c19b864f12be0b944a44393832e41ea172c6dd06ae0cc448380f906ae1b74364833311c608fc184831b05ce0b940cb84450eaa20243fb8bf50726226c4a8418787b2) (ReplayFast.packedGroup 6 0xb3c1ae806510d5096e1a3825b04d907de27780f909a207da070c1e103fa21ec4a380e112ba47fc45180f9026613dc062891f062207f446d827912790ace016843681c313d427381fd01c2228c07c8133018a07dc48f900d00aa0a1e26c893c83d313d41948661018e07a4154823f0dc503860fe8c5511e6139c0708287123e1b3422989050676059c058824f02463f6c0ad84bb03890a1e1888335038103860fe893d09b207f462a88f3060a13d41b2836b06ce0da490388c90ba60a6c48f83230d9a0ab48bb87f70ffa1ffc4018793050e1af435f86ef08d20b4c1e9835301c206c4130429b89ce403462c80490059061e1888335030d07860fe81e105360bbc43d88a3056607f41ab893d09ae1074479876f048e174c36486cd11922f5448f435783fa1b9446d891f062a1b3401988f285670a6c1ab84f506ca0dac26b82b286af0d9467c42ef85360d941778cf905360bbc218845b06ce345491184848637142c03a8c5e85df133427a836506d60ace14381f70f160aca176c6dd00c90b0e266836506d60e0c05286cb087a458c28e429b83c207f416188a3115604fc14d42c980ca06fa161c1fd058647fc4ae42c3827e47fc8fd892a8567038421e42af86220cd420b429b914e437c4494297847a4042148c8ab21be229a144d0df12a50a1e1b5836909ea11c213dc4d7087907661b5836703b109e626c81f684db13d40fb425fa3f6226212ec36506d213641e6917683fb43e40fe910d1249096e07b80f904af21cc8fd886083ef0dac1b381f6849f01b40168166848f0d941b584390c9e10ea0fed17d221a07f20ecc1d91ea907f60fe887e847313e4238421d8e1e10f20fec13910ad0636271818c83ef07643ca846883e71ffc35f83d283e31404271852883c313dc07c836b06d2122c1ac81e083d30dac1b3866108dd07863ca836b06ce031423441dd8a1240f20edc1a309ce03fc001848307720eec00841d986d20dac22441d38672463a0e6c31700a608720e2c1811c5200f20cfcdb708950596280815b024d02de2dc815f1faa05945d6819f0caa008a027c017016e02ec02791bc81b30c5c08a4011802203620e0c011056506be00882ee820b00440824015802200520d6c0110521069e00882788333004414b418780220aba0c0c0110b010136008804c82e7004412e41718022096a00fc011003d05be008824682d700440f8415d802207720adc01103b1054600881cc829f00440e0414d802206ba0a5c011034d050e0088198828300440c0411b8022111a084c01102e503f6008817081f700440b740f5802205aa06dc01102b90236008815a811700440a1407980220502028c0110235011e0088078805f0044028402d802200b2015c011005500a600880288047004401140178022005a012c9cd132e082c4d5401181b6022c008802f01fa00940a7814b07f607f4161850f021203fc2a7854706fa0a9416382c1035a03d40fb80470006234c41b8929121623ac47c84f1093208fc22991e31232245428384e7084e0234265837b01f60074260408d89e2065c18484d1004a05340a583f10fee07843548649036648fa017c025029e036c0a583fb0022022c07e802f23fe023207ac27b22010236287802503ee011c012883712161264792402f804a07f40a7814b07f6143c07e814d0d9203ec02388b711a620dc184819723fe074c370837d12160a9416382c10d02126447588f9197639bc75b8f211e46095c12f82890eaa1c1c07a4013865a3f7a008c08b01b6004427180fd004a05440a583d907e60c54137837d06ae03ec017909c802303f4009891d00221b241b181f6802300940a7814b07f60042045c08b0832036c046808b09c60bb2045c0db01fa022a084c8b7118e1b441f240918c0a18e2046c0db011a024407e90d30115024604680db01fa1b6c045408d804a042406d402f811a00ba045c091011500be2a38555004a0f7c2f3838b083e401c1f482d7005e3ca2084c3df01fa0e2c023892281fb00940c3823907bd036e06d8287004a061c187823907f1036e01280db038a0cd41ca84bd0102446206dc02503fa03f446980db049e0f6408483f304da0df4189838b03b611d422f40fd868e03f406d41ad872206b20e9c02503a60e3c0fe837283a70094494832f065a22440fe88d2838b00940a7814b226e061a048c0911142022c9098133109d021618a88da804b08ec01281c5046e1b242958084838b009420c8237010b15542a785470ab20dfc4ac4025810a009411b823b0aaa151c11685e70386321406d418f80aa13a4285818d80ea0a12012c23b010a08dc0c68025220a063c49140258aaa153c2a3814d029e052c08c8075202e47fc5e8861505ae179401283e900a6074a012cee51bf63f34012859303d21eb20c6c237010a08ec2aa854f0a8e05340c6807523fe2f4419f8615045a179c1f483ef1dca37ec0f48fcc831b08dc0c641c3882a01547f6418f8aaa153c2a38559114a04dc4ac418d845a063407e83e2831b082423a822108bd0246909922e81172244909891c810b08ec2aa8547031a179411b818f031a08dc0458085012208ec2aa854f0a8e0b2414d81c520d202542f381f303850b26867850909fa1b8214dc54f0a8e000c00e418d81160214048854f0a8e063484983e7096a12dc00e90c2831b08dc0c6818f8202))) (q (q (ReplayFast.packedGroup 6 0x5c60f4890481c7020c0fe885101c625340b881be83b3255c8cb895c82e307f4041887b0162139c0b8411b83fa1b24366834d12b9038e0fe808310f602d447988510162139c071811b12b906fe09988a282371a640fe813311460d0c08d40e383fa020c0f48133120a480c45140838106095a070d1b10c05020e024808301c2038c0df8495091e252c2038944837f21744238407090e2122071c0e101c6217441c8847090e21240ec866d03c1038e24a82ee81c314640708c5501c6217420386d7109206fc2468a8a81c71264247813501c6227c20388aa81c709b449a40e18a2e038c24c80e081c7217441c8137103e481c12d882501c6210200ac343002905ce1b2836b0c9e10e483e8440810701240418173091a123c41f417382e60b2449d41738d96145c07188c5240e251424a884881070124041849502e607cc09a889c83e7125409f91fb122d05ce36581da81c304fc48640398a0e109c27380ff024a3f6c142804705ce00e2041c6cb0092020c420851701c22094071c5d304b903860249207108e124c41f40838dca20e40c781d88093020c13e828902e60b4c071804901c243d441240e18092059c42086cb09e20f54205883e80931b2c27880a5009207cc42380e104f603e4417881f03ef0a1c2838109024a3f6c02382e3030246020f9c4e7016220e409b881f02e3141c0848125057e0a12024c0a509a213c41b583690dca012407c847104f61fdc42084a7108e481c41240e385a6038c09a80498dca13441b2836903ee00fc029804902e2226444285d303e6129a0fbc6e504be403427384f123f62274161818788162a2a071c6cb026a0b4c35680e301c204fc44988ed0a0e0c5414388db1226061c08a84b303ed061e268803f00a6061c45c40e381c60bbe09f891681c71344365813505a613c435681fd06ca0dac1b38369027e315444988ed236a149c903830511f6235445c8329055208fc0cb80e31ab233e468a8cdf0dc20fdc80986810d163184646823b0546351c65d81090302412c0d88baa85a70b4c44f813510910b4e8fd891b027e2122164c8490dca04fc48d4173851209f404181fd129a05cc428427983fa00fc02982c904f105ce0fe82d3123e0bbc464817323f6228a0b9c1fd06ca0dac1b480f909f21b9449e82470ba611c43bd83d3007e40341c184e7014a05ca177c1fd05a6247c7e982ef114603e427c920700a61d0c0b942ef8a0e084c19a812701a60422169c1fd0d9a04cc16988a30a0e0e14470821d11920c5c903805318ca251c08784b301c223cc05781f7821207dc7ed804705c600f210ec2ff0d9a0c8c0fe820b06a61d8c3fc9177031e24f20b9c1fd06ca0dac1b4894702e60872169c1fd055604cc48291b511450b3e1988311082d0b2e0fe82ad10a109ee1b5836909ae1c3c1b2836b04f50b262e988c8835b06b409342bf8092011a146c3370db20a5a144c083051a0afc164828912350b26203919712490afe0fe82c9057e2532164c137059647fc16442cb913e34cc4a942c9a32e229a15fd19712ad0a3613e828d128607f44ae84d106ca0dac1b482bf125647ec45580f909e611dc24d86bf0f1e0b24806838309ce029421e894a859307f44ae84d106ca0da401f805307a6174c46742bf83fa257409f885c856308d41584291a2ee082c7f5428d83fa257413e86e5125604dc0c788aa850f10bc06980af0ff509f60fe887b04af09f412b8861026a206212bc11904ad09f60fe887b027e206213cc36506d207cc8fa424783fa134414342078ba611c43bd83d282e707f40b9894709aa24f20fbc10904f9061e1b283690ba60f4c35f87ff22ee129c368892a82e71334267893881c3135c123408383fa020c428881909a207f442884ef08b60dac1b3836902e6197c905879501c2217422480f9103e061c36486d1059220e20c3c36906d61e5422480f9103e143416982cb059e1e6c37887f90cbe081c06081f7108e31540c3882f10721bd4901883283ef1a9c32480c10cbe091c417866f1066346c14682a5049103860fe885102e6197c36580e082e707f4428836706d605cc905879509de0da46aa844882e7116c0b9885d04f220cc0fb80df03c30d0c0f041f783fa2144277836b06ce081c23480cb03ed09e60b9885d067a0782103c36b06d21e5422480f903ef440440f41e183ba215a0b9c66102e620ca0ecc137103d05ce0fe885102e620e409b9203103d071619d84e702463f6c06884bb03020714159417386220afc36e885681c313bc1b583672416076437582cf2315020e0fb80c501062184063886f067641ba041c0e103ee078406280c7010604fc0608893063623ea041c0c50622031c041888f057e1b74453408381820c44063833513d2049c2578173201a2404041915283ef038413c82ef040e07dc148833506ae1b2c188841712c10d5e36482c885231b2c14842ef84f203840fb813f11261b2c8ff892a84f30784070820703ee0d9c1b584ef08d21bac3db87950ff2191c09f836506d209e444e889309ce13443729207201a2264442803f0ba60f4a13cc4ef23f6245c62a84d1240e23b428e88b9060a10248bb86a91226173c46d8055049e0b5c8058fda84db14340c3425b849e1daa103c1f7040e04fc439420790c2134412d88810a1a0d9c1b584ef08d21e6c37886d72242081c437865f03b2) (ReplayFast.packedGroup 6 0x47dc0c08209012502de16380b686bf0ef41af41a78a96069a090c69b024100ce245803286ff09f482a411f861a047a139c33904e50d7e14381ef0812102c28d813d027e27b4545896f135e46d40fb807505e2273c4df80d3054e0d54148899a867b0c7c1918b0e850f0a1c1af833d13b90d7e143818703dd0a1e1bf89dd00ea035c5b58b4503ba0a1c09d8a3d03ee00e41af437f83de102c5b089db03ba01d45b180d70d962d0c1be81f700722c8c0ec8b5c86fb276c09d8a3a86af143c1ab437b8d962dd21b4d17715790d9e11d809283bb0d0c03a81dc86c7106c04a41dd8c0a106c1eb81dc857b082c4d241f381522c9a0f7c1f3027e04dc1b18865130e1b441b3899109e2263c0f7897b07aa076c15e41ef88360c5c0299207046a043c4c4809303de01c40b5897e86cf465c4c7436386c601d45e882f105c6034c0c09181008d0d8e8da81f3027e04f44b8896700ea47fc178897901a61b3c4bb841b05de0d544b28291032e082c152842902a608ec8b34127808e049a16ec2fb05b90a4617f829083e70d9c4328369026a29f41b181f3235a2a1c0ed8a850836219453f837303de297c534831700a608d41b5c10f012601c40b5436386ce0da409a836304250da61b3886513ba0dac1b489e703b62794432836b130613cc4ef81ef137a0dcc0a4899886e748ec1ea436b8d96279c1b4d19713c90d9e5e882f105c6034c1b5836706d20bc406980750276143c1ab8a3d148a13c420d8355143e0f5424c8a3a86d30bc40698bd105c60da41b5c181225a011a1b4c13b0a1e1b2c1ab4367a3fe279c27880750d960d9c0fb8039137a277c91d822286cf27744d691b5139a47fc4f386cb05e2034c03a84f1064a133c281896d13ca106c1aa899922ee01042e987f70ffe201435f86b707a217c41b2c3af08050d56015835486c704d40f9435f964a07645b243598c9e0aa411f80ab0955074601581d086af291c8ff80cc867b04d453e421d9fb60b8c10e828486371a1c8ce42efa026407c3008400834f42ec0d342e78d3a469a169c5bd004503564fb81351529028e06a80a28597272409a8a708593040c38d42c38b8e180a15ec98509262622144d01d00d1072e0e8857d03950a1e3658b6c85031b2c597427d8da21b2c5c0427b8a0a46420b7c2c702dd08ce3528671046509e676a82811e8509c60af915484db035400b425f82be08bc7ea4069896201a212ec5e30bb6008a12bc6790d0209c2123c323065a48e201ec047004e00f211cc23913b20a9c4e5423985560ab45904233884e05740418381248d0876259803c84271b2c54342078816415a0fec6071a7507ce8cb8a8483df13c41118493151507a63658a0883b30aa420741578cbe1ac4100415583b21f1205dc195238d012680b8afc801b05540ab800d0091027604e80ba83c31a6c8234049809212820ecc0490f790036024800c8383192466b40b5861e02d20dfc4d70c9e47c20dbc6550cb2050201ac315006906b63fc91f520ee12940db4173864a0d720b8c6d116f105be2e0904282cb0cb48e940e38da6038a0a7c6cb0da22dea08fc3370dae45b201ad0070676059401a878682370c4486c411186620af41b7409f813e0372071c3990c0a19941c3808b02de16ec31940bd8daa405205ac23300cb1b748ea40498092019409d813d107247ec0248065027604c440f40838ce2199c011407b8a1601d420a912480cb01240fe8065123e04e4428406583fa21440fe804923f604b4451404983fa020c02480b5128e06b404181fd10a201ec03288a3026606fc48f407b83fa020c428808303fa019445180b5128e01ec4798133123e0b141af823d12ad01ee26b81fd06ca0dac055864f08821e2c0ec80f906d60da411c406583fa020c05a894710f6019426b807b123e0bfc07181110fe6043c257893d05ae0c5c18a8fdb119223cc02e85d30c9e0b2c35587f70e660e14470831f041608740cb80bd03de25743648cfa81c707f4041807b123e21ec03280b5128e0124052811b05ae0b8c1a1811512ba12cc07188f3015e21440a7848b023e253401e8046823702940fe8083016a251c43d806509ae046c0b988f3062a02bc08a84af02123f6a08dc1fd010601ec48f86c90d9a2574145895680f7020c0fe887b00ca02d44a38335070640342578fdb00f61b248f4407b814a135c0fe808310f605cc479807b02d501960fe8083016a251c02480650236247c0b881ad929a122c4284171866a141c0d68212823707f40418851010607f405a89470092122c4a6887b09ae046c02a82791279038e26b86cd02e501960fe808310f601940b3893c80cb020c0fe887b007e02d44a3806500a62322032c4d703fa0d941b485d307a61e0c35f87310ffe45dc63486c90c9e23cc032891f23261b34470895d179a255a05ac1fd010621ec1b2836909ce02d407188a318b2247c903811102ce232401f893d048e174c13c83d30d9a1e0c4ae873106da464c47040e3816a020c0fe887b09ce038c0998170822f0c5c029811682e307f4041885081c7316448f40b583fa020c43d80e3021a02d4479885101620784451810903821dac01c833b12ba05c44a641e181c600fc0fe808310f62144273836506d60da407c8133123e0b54632805512ba232449e824709f2081a0dfc6dd12ad038e0fe808310f6139c071900d123d)) (q (ReplayFast.packedGroup 6 0x6bc28d848f0836393a00cc28b05ae0e6420d86050a1210047e890a701b616ec00c8638843b04d454041cb82b6437c43241af818e031453941738cde0aec254415b801205cc0d781cb02b609240db82c70439092603a841b05e2025468d816b1935087618a829d049206040848115095e0872109c0c70cc23fba0e5c1cb02e606bc15780490012084c0a782810d96174c159876f16e90ace206821b89ce427c0e2c1810229056e90181ae81c301cc07040f5838a01b407a82b3005a0b640c0815b221d05ce024817323f6086a112c07506c5086e09d83f082e705cc0244203849610cc2f641cb80921b240d782b70a32144c09d84cf00120fc40a78053240e009c1bd8281084a0a843658b630ede03641bb878f19f236a41e1849a81b3193c21f4027862e014c013810f01b231920d7c04902f6066e1ca804882e71b2c1124049827e0122014c31700a600a2071c41b01c5046e0638172809301248ff8009026a046c0cd8049150a1814540848f0da63a7406f8a73018e39620cdc0090092066c09a90df14c6061c247920c833704d40e5828d1539046e08d81af0092066c189813500a6043c00a8a85009205240cd41af823604d4024819b0092002490391ff14d22a040198a7e833704ec35683568237012408d874107b100a6880876b0052043a037c21b0d320d040cd8313040601bc0d7821082370cdc118811a84f708c41b74049827e012206cc4af015e042413d402780a60c5c06c810f096a02bc0138cbc848f014c11682b902be3fcc2c8819d02d50786330846a809301240f08b8123f60f920f0c1e100920024278824705960d245bc8bf50cc2114c063880b165a1bac62a8fef16e50b2e123804924060b220abc22102ee055c5e042c9826a2a12123c1e1009204d412391fb00120d2454e8bf50cc2114c063880b05961bac62a8bc51531091e0f08111846e04420f0c1e1009247ec09d8a4483c301241eb41cb827604d450b4049801204d429691b30396012424781e1048e01d420d82b1159e0f542058b62848f078400481350a5a072c024848f236601d420d9203202e2f4417882b1048e0b5c06081cd012a430c2f8838d0d6e202440587f90dd60da4330846c84f740e409240e186763f6c09184af01c1078600481350a5a072c02491b303c1089e300863883c304d424781e1030e0f9a0f0c41b062e014c90382b1021e29fc038803302d629a2024d1b316f62a04024832d240601d420d8bd105e20b5c1588ac922ee1fdc40286b70be202540e6d0390225072e004852d236604ec523813b1482123c43284cf240628cc5fa880f0dce14740a8c40b06f903860e280d103021c72032c23d0eed002600480e102a2277403281370a4e261a0a8c13f00ca002407081350a4e29f2070c0e1043e0192070c00900ca149c14d407d8d920d341bf400980ca405c004404f84520782004c065009e01f4113898300121b3c4c881fd131d00260e5804f00fa089c032898f132213c44c18323001225ec8bb87f7100a1adc2f880630cbe21948d0807708360f7c0708095238900264c788650012014c18b81cd18ca043c0a88288844f01f402782c9131d01f603e8137009e2794032807d009e087c2b3407d826e013c032807d0d9209ec3648373044e1b2c4f343738d960f3203ec3f3026e13cc027806507ee266403e840b235101f603e837287ef0fcc03286dd01f50fce03281ef10ca0fbe8d18c6487d31b444f342c980ca1b740f780fa84331b441f842138d961b4456741cba32a0192027c065009e1b248cd81ca83c3182423241cb809e08640bdc135042503ee11485030c12106c89986390c6e0ee42dd85ec809f04fc09a8219150a03ec10c8135099e01940fe91ad009e05ec28e40fb843204d41f78065150a08a43da87f9099e45dc52f831700a63fdc2e786a9060a0524534404f881629ea004c33901fe0c5c0cd8053043603ec1fd810f00120b24027417b892a0fa203cc229067203fc18b819b00a63fdc0e581e1011601e40bd42138da2084a1f8c6cb148d0fbe10c886487d301f453f43e787aa297a1efc077239d0866032821f04310e463fc84a686671b2c1f2421984320f5a112c13b026a287210cc6dd00ca0864112833300ee182420d81a10717016c04941ef8666066c8cc406583de101c032429b8536261c0988970853704ec09a8a1480cb01941c581ef13ee04ec09a8a53152a0abc5cc406583de47ec032838b072227d2032c6cb071604d454981ef047a0e2c09d8135142a0c4414d8a8d22ae019453681d914e90e2e0f791fb07220e2c50486cb030e0e441c584f107be143c1f389a507aa076c92443e787220e2c27881ef07be143c90389fb07ce2724924822287cf014c1c18231058a02bc1b782e3225a005a1c5c1ef23f60e441c583e5826a2a921c5c6cb09e204d41ef839107ca0e2c40086e703b62a64103c20715150f961c8813503de0f7c188823100a6481c8a98a990692076453882c521d60dba1efc1ef07220f7a1f1c05d08990f7e1ec91fb12ee04c44c743d9a3f60f5e09a83d38276286a1e8c969026225fa1e6c979026226421cac6c920910c3e187823122a50e4629681ee871f42cc087438ba2ee298a1afd17713490a1e196897c83df07bc1af828708121b4409f8137027a26c44c38971240601d40fb82f113a200e44e080d313de) (ReplayFast.packedGroup 6 0x2be01080af0a0241ac4fa89e5134a26dc2e991ff043a0d7c3ff872d232600fc0c6924a815f27d401080af13ca26944c78069136e138c87684e3131e174c17f84d922ee1fdc07c84fd083202f403b85eb21aa28244fd8a0109f20de421285f106ca11c2057c0af01760cb410b89e5134a263c034835f05fe174c0cb8429052203e43fb87ff0eaa094c39689c922f6464a05dc98f1412454403440af857a2792034c9e5025e25da010c0210a5a2812010c9f313c628140108069015e0d441a591ff140e480c4ea823509b2038c40487f923ea40fc2e78649175e0d22057c069140a00844f984d913c602bc4ea91ff140e1b3405d89c701c620243fc91f5038240fa071cbf513fe038620d82f100ea0cd205dc6cd063a0bfc153823f06a61d844028bf513fe149c4da81e70cbe106c03a82a306a902be9018069940a00844f984d913c6033418b8053240e043c4fc80a500d20d441a580bb015e281c4f1806906960d4401080cd00a60c5c08780a5240e27e44c68a0505fe27cc26c884d00f226d412384a30542271c1bb864f087244443fb87fd0b820b0412188050d7a3ccc8c282670bea17cc2b281550ef902be4f1806906960d4401080cd00a60c5c08780a518ca12bc90389f9140a27cc26c80af017727540a49175138d01a605d8a0713c61b3401080cd240e27e44c68a05046a27cc03484a305420a52034c9e30d9a27cc26c8021019a263490389f900a60c5c08780a518ca281411a8149138e128c15090b30c9e10e41bb87f70ffa38e478088050f1e19e45fe844100d2118c4ff40bb8042038c50240af8da633d2010c9e305fe27cc26c8a051346174c01080af06a2082c35489b50fee149c1c2836d00e620142768a0702ae07e2057c5d313c60bfc26c80af136a08a4293838506da13b450383230d9a1aa43fb87ff100a1cb40fc86b701c217c44ba8535008202ea057c5d313c60bfc26c91ff140e1b3435487ff0e5a464c01f841b00ea0d9a010c9e3140a00843668a071a0626d44f98a05134626344f1832100421b241a886cd140e46941a780cd0ba60bfc11d85c1015e271c62a82c713f23bc42a491551dc60d3477440af832e46944ea80f90ba608fc3aa87290fee00fc634864f13f2139c8eb81148043278c4c689f31346174c17f84d9140a1aa43fb870b100a17340d480af04120d2c10589b5039e27540108a0717ea03ec4ff402193aa2634303918d11ae27fc5aa865f20560a3c02e81690041073e26c86a90fee2014385833902ee073c503837917fa17c432f91ab03fe0174174904f089902be0d489f31346174c26c89e305fe1aa440186ef131a0c8407c80cd140a0d4c0fe8a0706f217c405789b50452074c4ea82a7138e128c20e8c5506263c120e9c1d313c507f64f989a30ba613644f182ff0d52200c377898d06420d4c15281a9140a469411d85c11e52152413081fd16aa037c7204261936a45540cb8153085106a64f989a30ba613644f182ff0d521fdc402898d064203e40668a0506b6281c0e989d517ea27fc1b0834b041626d41ab87fd0d7a1fdc11f87550352098c13086490c9e02948fe89f886c3174c26c89e305fe1aa44ea83790be2200c377832101f20d4c05782a706ae26d20e9c98d0ba6136417f86a90fee20145fe865f06f217c41b08209041626d416081d286c326342e984d905fe1aa43fb880517fa197c1bc85f110061bbc19080f906a60a9405789b50452074a057c5d309b20bfc35488030dde0d4c3ff872d0fee065c8c984290eaa00fc129841b138e0c540878115015e0a5c04a435b8da628121abc9c7038b468c0e2434d86ee128a1a4c349138d049e2838126869308fc20d82f100ea03041aa91cd01a627fa19ac0d306a90cce68d838a86270ddc4fc42ed86c2036a169c96b0cc225ca167c5f905a618ea0e2c315193602bc0e242cb83ee009a15cc2a712d50ade03a8092815b25b44ef80ad13790abe7748eed078e364a14bc071002d0a368fd898684af47fc4c7421d9412085e36689e483f3085c5fa81f913a9085e4ff906b136507e683589aa83c31b445b5419b862a1a641a1802922021dac68d821703f205ac01d817504ae345a0adc15b23fe01920adc0650092056c09f813514fa0a345494109a2021dac068810882e71b4c0b940658092066c0328b98833713c402480090d9604fc09d813503362d9c53e8a3d24062d145fa8453018e19844058b250dd631547f78b64833747ec0328049026a2a4a06acbf5018e0782032c19b01aa1b2403280490da22db409a821d1529066e36580d5827e01240cd8b6d00ca1b7406a821d866a0a5a06ac04901a9066e0328049001213c40cd813518aa08741078a7d16ca480c8078b448537202c3758fee843b083c5b3419b8092002409a819b043a0a6c1578b248537114c14d82af16890a6e167803301ea2d9210ec009009204d40cd8a7d14da0c4411e845322a629d20cdcb67055e2a3a032c13f0092019409d819a80cb08740ad8049027628f4529806505da28d42298a2c843b0024024813b1499066e3658a5282b70a6c024c0490da201240ad81af0336143c8ff837e835f056c0d7821d05920cdc02486c905170c441ad42818622422210ec15b07ad06be0ad83330091056e02486c902b62ed40d741cb951610741bb8e46835f056c0e5828d0092002410e8d0701be)))) (q (q (q (ReplayFast.packedGroup 6 0x154c4ef842505c203e418a82e913ce05244cc8197061245dc1ea85d30fee1ff43ff80fb100a11c43c7872d037606f45fa83bf004a054c05282bb00d50ba64328c55026e277c22d850f0aa603744ee81cb82e6037c4e680cb03950b8609b89e48597143c06e82bd09a2219462a831509de260c4c389890da2121c212898f059608d44bd80af22ee0f5401f83c70ffa043c3c7916e8597143c06e84d11306261c4c78865059605244bd42cb85fe1b4410580af07aa32ec07d42bd826a0af4165820f04f10b2e15e811f0dca019215ec13f026a143c06e804914f90a8e34c850922910a5636889e4850f0a1c09a813112e50a1e4c5813b142d066e0cd820f050e004c54e813514010a3e0fc8402850f0a1c0cd820f00121b942b642878336004c29680090dca09e61e9898e8337004c0cd8279050e0a3c09b804913150a3e009819b04f20a1c09b8a8e850f2d9c0d7c1af13c109e60cd800884d71b4c21083b30c0a14241cc838707fa19943a6802f0c65099e3688a8484c7056c4f0425f849229fa127c5cf039d048e009812314ca04d44d4418d831a1f0a091c24f0026083c4db815b010a048a127c013049e26b409b897c849f056c0cdc0130a1e0372091c1350276283206ec0850199010e0218bf48027004c06e812323f62c02091cd3323f603740098ae9135a0194042813b144903768ff91fb0336004c4de825f00c902c607a824f01620374091425f937a063c09d8a2a84b3431c0c9419ba3fe066a0f2c2791c9d066e009825923f6066c4f386cb033625b404289dd03ee27844f382cb1332129c3fb9203100a09820cdc065010a0fc40328085148a019404281e5033609760908a3e83370214520848f148e13c421280d5033628ca0f2c0650842097c03a81e50c460bc404980d300990966009825d02761b2c12c425f80ea142c8d7860108360e2401781ce84bb004c12e800900ca09648fd89dd13c20c2c4f284d317a2480c17189cd17ea20243fc91770d5226642e7825e84c32fd44e6425d89a6004c09d825909e20cb48fd80750a1610540f2830b219e17c41c686b71012202c3fc86eb0d4e19244f2812113be0bc4060826b13c20b1c2e0847b0d2509668fd89e682431084080850b02420792124c003113507b62f8807a83cb01d41cb4145802a059a009d1ff002604f40f2800900ca272c4b489c1138a272403a9203083626ec1588145132a0e4440441e5827a004c0c7813f12d1042602b85e124361042009c01303ca002409e81ed0212056c4b341ed80ca259c4d889b313721b3c1658993094e1fdc402920317ea26aa0f2c085002604f409f8966833701d42858421219e0cec12282bb230e3fa2090c601076604840a0802f0702444a009d1ff00250426084819a804f082c5114013827a04fc00981e503da0024013897683db3f4c4bb41e580ea480c20d82ef05a1004e368813d027e004c4d389790416065c0fb808513ee0a4421482a502a6480c5e88a09049206dc1704013827a04fc009896503ee31544d0899f24060bc412c89968027004c0f28c55001204f409f920305e203040f685f1049228044fa80e3037107b6004819704160bec18f83711012202c40688110ff21bac39a86ef22ee07b483c89d113e209744f741e5801204f409f897122ee1fdc402806324060b4a009c19704160bec278813d027e0c7c0c780750a161054892920305e2433c2f8896b06e22f64009880d0ec21cd483c81ed12ee0794141823b02fa33320b1c2c70476058c8aa425d85062f1212cc0c104ab19845fa879717890936334824c84a72754503866113fd091e364908706fd084e26e83010082084c8bb87f710021d543768254844f08fc192844507d9087621080550125013e20d804e842f1b4c3378e9d0d1e17e42ff815c8427174c02090cb22ed01a611b806884034814090825c80d308ec0348b7c83f30ecc2729045216a41a2034c1f9047601a40c78a59027228120fcc23b03f107fe20a837520d107f60b4911a83f307fc50241f189d206320cec24f007101a611b823b167e08840fe823b06fe1b840108209045a07c48df8d77033a0ab45658b6915fe2dfc0fc830122ee065c1968068833b46fc1bf820115b22da417f8b0d067a06740cb81ad835a1d8a100d1bf06fe0c1426c86a910061bbc0ce8b7c83f32b2c0fc8b6883fb47fc0fe86d7209207f60fe802103ff2df40998aa083fb07f431781f10b760bb41cc41fd883607c430286d30c6507e657f8197085107c6116823b0a81079e0e987970d71053603b814d0401074e27a821283a308a43048478839f08ec88340d1884203420e0c41b044d034619d812301a2024a0b2c165101106a619780cb0cc2428c35c40d181a201320cec35320f20c8c58b418d8a06015407f83b3082a16520abd20301990556191876482530674896403d865e0a1a010c03d21f2008208ac6db03e100f601e910d004103ee82683c108b1025603a80950f62430a057c5d3015e45da071c8d922ed02f62148259000d02be67887fe80d3460c3fb403d93ea00840578069221225dc26d803c81771e1c09487ef05c6034c0e8403da21225dc07b850123fe0bc403a8419240600f450480c10bd6275c10e8a0113f613d43308bf5084a202440584490dd60ebc845846e807b106403a82f121aa034c259802b007901a68848069131d) (ReplayFast.packedGroup 6 0x1ddc50840738a5a00f409d813f00660974003403d800e00f403986e5013e09cc1e840b3804a06640988968813f00f48fd8073800e143c03980dd12fe04dc4de4073800e1084009822900e6087404981ab00ae061a01ec52d000e09ac003803d11b60b6c0b380a50086002c031806f931204dc4ef406380aa44b40164043831e001a01ec251000e108422d886502020c1401e833f045201cc1c2812b0126034425e80c1013e015c18c82f5032a010c07b813d13ce2734059823f06524292021c96d12f20cd44b5403d860a2194021803d03de480c03180f7027a279c4e681650165018e4b6897905a625aa01ec865000e108411a8057056d001e01e82d5007a00240ad80070a5a2802003c03d0192087c037815b004a2724037815b13ea0324037815b00c6282400380f902b60cbc18280cb01f6275c4d281af06bd03ee4c980e31355032e088803c80c70324037803d000e056c187920700a60e0c0528063001627f2031c15b00c50326037856d000d01be296803c80c7275c06589fa807b001c0ad813713ca056c003813713ba098c08c850f019a018c06480fb00de00f44de40c9800e04dc131815b0232143c066806301f200944d689bd065600f44cc8301032e48243fb8755047e41444e64063800e056c09b89e500c6056c003813713ba279c13181190a1e033406480fb93320cf48d440c984c6001c0ad8079240e273406589de80c7056c003813713ce046428780cd02b600944de89ad000e0cbc4ee84cf04c620d427980f9060a00f44cc9209032e174c3fb87ff06f21c2c40287550e5a17d42f98bfd04860904031811d08c2032423183d508e203ec1d8800d0379018e0cb805f00c2078c0068428807b014c18b9207021e277c052800a800f001c11b8007044200f40ad825702b6066401e8063131e041c0e64063840200f611d8007800e056c8fd852d131d001e0ad803d0a1e018c0668007131e002405ec07703a2182420d922c800f056c4c380091316260c4c4820f12fa0664212800712f6065c10580bc800f014c18b8007021d018e80b806323fe041c0ad819902260736178920301820732089c009016b106c1788bd124060b5c81c80950225018e8ff815b016a018a0e6c00902b628044f28a09066a06e201ec03d02b6263c01e91fb00120734100c15b0ebd07be4cc813d12c9072e4f0813d12e500f601e820102b647ec004898b130e07bc0e542018012056c2878201019a261c4c592070397072c4bd4201a02e00f20d5c969027a26f201ec03d21be00f40d5815b0012481c8ff898712f6262c0e5c33d151506ae8ff88648087259c09e89ac807b06ac021815b001200f418891fb1316454c0e5403d8356010c0ad819923f6258c4c3897b12fa264401e82ee8357010c0ad81990402145c130828d1306261c4bd897d132200f41058197015e0a442148cbb03550a3600481cc84c31024004886500ea480c19982f08403010c0ad81990012018c20d81cd1306261c4bd897d132200f41058197015e0a442148cb50355073627380f505e22f4416b81cc82530c241694043a40e056c02180b5025205468fd8a8a8253102c14640b5816a04f40a889dc816b25c4205896e8087481c094800902b6018c05a86dd17aa0a1c1308991153e010c5084199804a004c4bf4063825200240ad886500c604f41be826323660bb428e87b3100a480c059406390ca04a4004815b12f225cc4b7896d09e2123428e87b3100a480c03140db8a12015c20a84e5240a09543f685db052e036c892860f0332080417583dc8697178490281088677135c19d433d89de0cf213cc56d04f1098e004826280331b4c00c40d589ea035219cc4d722e90426210810881b3135c06c425589ca09520a9c321067104a60ad81528247048c575402584a20092024c3bd0091012e025812886930c141ac419f833e0012147c5090766139420a8255052e0a3a1a0c341242206d41ed43419d461c0478f433d881612341ea433b8c9e10e483e844286730cbc1958b0284d7465c1354335847e0a9c8e6432580fe004a177c19701ee084a003c0a5000d02f605e829085a7082c15381548017121c00541af847e0e4a013c0271451061e13981af0a1e0bbc0ad8009062625ec4c58987019a13bc62a820f030e0f52031c13d05a6018c4bc431384a2405c01242ef84a20094139850f202e0372169c13d027e0b4c4bc42ed893212344f041cb82b6072a174d017002506be1288135026e06bc174802506823ecc4f242e9823e06ba103c297224906be09b81350232094413982e9010a315401289dd13ce277c0049209035e1fdc0658793139a0aec10342e984e60b8608c886484e7094418682c522fe009212ac10308560a8a065c0cb04a9081e1228273040e2fe2165c6d113c10af636889828397072c4c888d9130109864c5848d1309083e4c484871315081e06085448397261c8bb897a83371b2c1f4415389a6133c4b840b384c2279a035c0b3002d00960cd812300260094107802500d604c415e8977004a0af408f81e918aa054c0e589fb09de081a0e5c11f03d21ecc3da88050ff2072c5fa835f061e275a0e5c11f1411054e37289f480d70af4107898e804b0af422d850f10ca037462a82cb026e27742a989df05c2009436581cb13cd009627782bd10ca143c06e84d1059604dc4ee845b18aa)) (q (ReplayFast.packedGroup 6 0x43cc36f86db1599066e0cd910d14450a6e27a829b22c10af6052833883770c1c39781ba85730aa411f864f20010a4e8bb81f8850715dc2bd863a84a70bfc3a540b383321b340c64001850618f414986630002451a01ec0b3139200f4538813923f62cb2059c0b3146100f60598a31025e2cb487c803c800f001c1294069800e01a2010c00700410a8e0038b548533001c9004295800e46fa147c00723b50a36003898c8517001c4d14287800e299a140c007136909f60038b9a84f3001c57b4273800e28da135c0071639099e0038b5084c7001c5a44261800e2d6a12fc007170d09760038a9684af001c4fc4255800e2dc2124c007173d08f60038ade8473001c5c64235800e2a6a119c00714ad08a60038b768447001c5d04221800e2a2210cc0071431083e0038a90840f001c53b4205800e29ba100c007150507fe00389e283f3001c5b441f3800e2d7a0f8c007156d07be00389c683db001c59541e9800e2d020f0c00713fd074600389d4839b001c50341cb800e28120dec00712e906be00389ea8357001c56041a5800e29820d1c007159506760038ae28337001c5104199800e290a0c6c00714b5061e0038a4882f7001c5274171800e28ba0b0c00714a9056e0038a26829f001c589413f800e2bfa09ec007172904ee0038a58826f001c5bf4135800e2a8a098c007172d04ae0038b16824f001c5724107800e2e3a082c007172103ee0038b8481bb001c59b40db800e2c1a068c00715a902ce003917d167d02c652281331435027e2ef816080471a6c34e802280ef138c64d407386ee2d82037c0071fe101b63668bf480c7001c5d1404391b21a9a01ec007167d00960038aa08033001c58a400b800e2e72004cb7d000f002400c813d026e04fc003800b064600f44b180250ec220140f68370804b006409e803d027e04dc4b1802512e6149c4b3831312d246d406d8009000e0d1c16e81ef00c625da01ec009000e063c004800711b60b7c0b38025003204fc09b806e801700940048007003204fc09b813d001625e44c88a03010a059c0ce91b5139602944fe89d904720ce2012c009003204fc09b803d00e6263a00cc04323f60064083802500da0024003803d00920a1a036c019020e09e2021c025003204ec08380090a1e033403985270395009601291fb004a0064083852d04f1009600c813b020e02cc0048007061603dc28780cd020201cc0e591b50086018c4cc80770fee0092031c42100ae08d4497809300da049a021c019020e056a012c439013d0066012801923f6010c09a852d1435010e29689768033009428780cd062628ac004800712da010c01e8a41236a28cc0ec8019147d010e5228025804a087c0129017004a002400388db05ae0b6c8cc82c90012001c46d82db05ae00948cc89e4804b03ec0048043004a002403180b11379018e004800701a200f40b380a509d2015407f80630a2e037404f813504be2a0206ec009000e07fc19d40638012001c00591ad01fe03740828a8b00c6126404f40638012001c46d82f709a2147403187b4820b002400388db05be059c00591ad0a1e10c411181f10aa50376004803d01a1036e15682b8813f278412489de813b067404f40638ff243f40e1401384920bcc082400b80c6002c16a80090a1e0374003400b801602741b68012813b002c04e8137027e25fa04ec00b05aa29a409a89bc80c70ba4005d1ff00160b54432400ba3fe002400388db05ae002c09f8137013a018c3698205131502760058137027e263a037c1f11315002e0048007001601bc336850501fe1a6421381a508fa0ed41db8011005a168c5098fe680df0024003826b001619b42828009000e094403784e900aa03fc0e1809d233e3f9c85a8a1280df002c004800709d21a640c6400ba3fe0024003805500de002a068c2c913c901be284841501b609ac068400b8012001c16a8167014a01bc09a8a81001629fa037c00900de002c4f0409d813a0a8a03bc9ad00ee273207dc0090dca001a065c5f11cfd01de0cb90828033040427282e70346109c119815d053100261ca807700121b24287837f003205c410282d700fa099c46d8131025501de00480ca809301dc20940098012012407d40098092066c0bd814f031e00220a7c019029e01268cb804882cb236c066404980320b2c368804904d62d9a00cc3950031056e3af813b027e2912032c2d92429006603280190256143c1bf813123fe099a095c6d114890466017811880cb0e540324119859e18da089c0ad00f607ca032c065003203ee10c813b033501ee05380ab147d0196032801905c1019613586c902b62ed415e40198a1e006403280550dca0dfc03d80db051d03460fc8255040d01ee00c80650dca0a54287837f00f60094068813504cd034688090b302cd019600c80d100ca07a2068c01901961b2419b828a8197078402482948033006406586e50336063c0bd40cb80320194296819a819319ac360401988b61b2400c838704d101ee36490150d920a04027827c80e7001c03d850b082a01d42cd90ce807b00f403180730163001c09a813f027602c4372808514d102c628780cd04e6283a039c007064a018e031826b000d018e01e8033000e04d409f80730dca059c46d82db0086018c53f409f91b60b5c058816680e700f409a850f00e648dc0668453047a) (ReplayFast.packedGroup 6 0x6bc06381390075031e0d78029055601cc08280c701a304cc11040c78a1a05141c280fb01b60a4410680d080e72a2c0018239151606bc09c803b00e6480c01440738d9a198406384530536037462a825e80c7108c08a403d896212e201dd131030d00a6133910d16a50096296800880330bfc18481a2802b00540f682fd02e1005617c83030331002e36e8009801241240058029033a0c0407082b5002a009419380f90012072c11f86c9025a04ec372813d22ee1fdc3aa8197043e0062014c1cb002a0094014812d027500a601486c901c20ad40e5800b055203d2014d049001100568fd80098016072c07082b5002a0064004802900c60dfc2298527044500a600a801906da0026012802900110056005800901c20ad40e58029004a005401d40298266072a00ac009002a000c0e5802902490056004800b04a2072c0998025002a00f409c813b2202059c12d90b2807b002407082b50016072c09980250077018c1bf84530006088a00ac19d027a00541bf800901c20ad400581cb05520a4200ac009039606741058133004a002c12881cb052a150400a400b8396038415a803d00e600241558139026604ec01280ff062a02140fb813d00161a641b691010ed60d0c01480191a360674108829100761b240ba400b807a072c0398009027204ec099802503ee088c62a800b0916038415a806306fe0352039c03d039601cc06b40f581c20ad40299207062e043c15e800a81c3072c080803d01c2002409c8133027600948da80f50446002c123803281c3040403481cb05820cc41b7813b025a0382080c1cb0202002409980e08203072c0708073825a01cc372813a81c3480c01240d7a3f60092069c45304c5029e001822880ff13841d9852080f7044c03d8a2a80fb137c24140018b2e0002026c2ab055a09aa01cc1ed04aa0764131402b805604fc196813680570c8c18f812a80070134034802b0006063c03f841b0279000e01591fb000601d406b804d0072034c364807d0d9a2ed40988261031a073407080a681a7034c01081bd03a2072c09082a7047e45cc12b40d3827204ec139817b03b204840b0403982e204e40f7402ba3f6000c03a804d00d20ef40108039083601fc015813902e100ae026806900ea47ec00183bd004200e420d807f03ba00ac09c80b280570ef401091fb000601d4026803902720ab4034841b00fe405c178809302b6034c0158291059101fe03a82f1057e024a01cc0d7007a0ad403e81d90272002c01c813a809b47fc10a804d00fe0a040108049039501fe02691fb000607dc085812500fe0402085d1fb000607dc0858125827204ea085c41b00ea08ec049823b009a47ec00181f700ea040419f86090342016a080c13902b5013603a80d723f6000c0fb82f101a6040409c8273033604ec155841b0476024c02680b3052205ea080c2f101a600840e5804d0476079a053c1210491011e0ca8197206a04fa001c50700ea002406b841b00061b240278047042a049406980a7012601342e081cf058e080a053c23b0011011e0238199047a000c004807501ae1b24027813f026e098c194841b03fe01a40f6823f014e0c2c26e80f70a0e049404980d3007e00ac085870903450386053830b09ba106c12782b8808f01d4004823d000607cc06b86c9009e04fc09b8263065207fc10a818f03ee00e40d181f903da09540cb84d9092e0d22001c07501ae098c0ff800303ee00e41184003801208ec03a85070012106c02383bb07fe003c06b9017027e03840d181970006066407b823d026e098c1948101024a024c23d8473009a132c0fc84eb042605bc0f640e181c20022118c23103d908f669980088463076412a41ad863e065c0d682dc802b01a411880151c1108c603480ef1e3d08560258047808e0bc2106c01521e9079e03a873e835715e43464153949604e45b040b1816204e40968a84823f3cd47a383c71b450476131813703ce0952052c153023901de27091c9229d01ce099807300ee08340044077883204b4039813300ee0834522800916f2138c27d407380ee04cc096813d0d920294522800916f2315418a900716e600fc0998009025a29148848acd09c6174c8bb87ff0d7e047c2048073079d047e86a8008814b01dc09686df0d92088c09d82c5014a09ec118805321d50296203806309f20cbc18682c522fe006409e84d9027603e414a819d0a820c248bb819706f21fdc401875d0e16201435a81110372030c13f844d03c608dc7784077826604b409e81ab0d9201dc052813b18aa002c245811f00c6035408882b4814b1b7c03bc6c9148a002462a807722122dcc0528acd084a122c26a91770ffa1e3c039843c835704cc096820d148a4414004413d8356008410a917d0279085609c8a50835704f487c8b6a810f021c3b5412783e2049c145823d08a606aa0e9c1a302720a2a06ac42501a900d657082d514c6074c0ce89a523f62b3410a8035059d08560ce89a5007a0b6410a86c9006603d456e42d9859226920e9c19d21e62b0c570819d0dbe2b340e9819b027226920e9c6c9033a1b545738bf510161bac3a486df159a0c8c4d28661018e0d740e9803d18aa2b7216ac2d503360b640978acc85b343e40ce42d5a2fa0672169c01508a90b3e09c819a85930b240cd42cb82722b32164c1390592067429681a28593))) (q (q (ReplayFast.packedGroup 6 0x34410281d9240e054a00ac2c704e1001e15d86690caa1a42001c03b0012106c9019017006a14b42e0800300560054023802500da17c402b81ff050207440b381e10042095c00386b909ea0424212811b10160a2c375820b08ce3c7408a8f1480af011c012806d0be200ac00a8003001214b401d9203027204741144047800602d4004402b800600243d8807517a20bc411287a500da17540124015813a000c004852d0076480c06a82a5058e0624159802500da17c402b85cf002a074c20880210272098c11481ed026e08fc8f24015804a01b42f880f7001214b400a80030076480c01a802b00fa047c0338139045204dc023843480cf00ec05681fe8057137401d9017001214b4015815d03fe0a04105825280af00940c482c70012106c01a81cf0d92015c04b806702ad027600485c10836480c80b8035203e3a5c31a806d004a0274903854880db00242e08035083618d42e786390d92000c296803b24061c643fb8805014e04e40e8816700da078206ac0030012170420d9203006a0354072810d05a201d406c8092821b00d400485c10326106c16682b681cb00d462a920704b1035601a80090b82064c20d81cf0d9201d4049812100ae0094273821d0562086c0c080e50636043406a405780060024296803b2406405c0ae81ff050207440b381e103de0084094805703a5048600480032406315416880d985e2048406c415d80060024296803b240604e406340a7a406098c09b8bf5014d056e2e0841b0356073a0abc2c9051505460ab8321063e0c740a88bcd22e2081a0abc29924060a3a0aac161055a480c1024151850e480c13c41458c9e06fc3fe86bd04ca02ac010412380a6027c0fd411f83d21b340f640c9819203840148f1681933bec0808efe816700bc0bc8258815b1b340b340a982720a32051c0dd024a09f2019c13306a2054c11a80330409025636985c1012300d420d80908113048c10581f080fb098c3668260808b06440318089008a0fd4051809500fa18743b68008812b018c295809481473d1c0708f3480fb03cc010404580c602241fa818b0e9a116c1f58d4f1d4606440c28f4d1dba0114855917d00fa008405180e720b6395a022cf4d008a02560e78008808b19fc022868500023ef2044c08902a203840898f6281133e9c7ba81051f2d018e20c815c8083375c6e78ded000237ba01ac23b008208dc0318035026629140968062806b022401a8041143502260318139006a08dc542406381920512020d17d028900d60a2910d01fa051420c8035028a14042f58089027200d4031813d0082136c80b823704122c045b980ad032e02a2044c035046e08b41654063a156051201ac145045a02540cd8063045a02540cd8089028a138c86a8034812b05148559017047647fc08f8a2914ba08dc522813d012a46d40dc86cd05220aac4bb4095828a140405980950a49047e0a280890809036668d805a80e7047c06c8072816710640a240ad846e08b456685d3027902960968133147d028e71180ed1e99028672380e71e61021e71f8e3b020238f202fc25500d207e2021c315048a0aec02f826f053a05fc021405f8012106c1c48659036e050c038805f02d6028a02fc3890012106c32c81b7052e050a021c6750f3e0284136818122590096052827300be066c012819905fe03348ff8bd105e20024001818d01660b5c17180c1192608cc04390391a92057c021864904e90296012815680c302940fe81ea80bf0094066805f240609ca02fc05f004a033202fc0250332017c15581bc80bf00940cc901702b6082c17d8061052205ec056805e80c300948ff80b280bf06340aa800304650036030805f03c60034214404d809a05840ff409b8aa2026c7e440fd801203268558020815b0d0c0a2800901fa032421085430159059e50481670db607320b3c021190a07320b0c04d04c60aa40f640378aa200dc691415d88360022047c0210266083a044c14509c6140404780890509054e12e910d153105467c681071ed5051e10781a505220a1a065c8090f2a1adc0658468828b08ec00440a9815206ea09dc13300dd019e0cf83410226019a014c3ab005104c61d48028824b1244014411b891200a208cc3a5005104561d1802882270e84014410b873e00a2083c39d005104161cd802882030eb401440ad8da6046203bc41f00ed01ee03d80ac81f70ea473b401d8046007207ac6171d0d027e117809e81931b4c064400d828e003205dc22d017503861d3802881a30a3409c8218809b01340684039807207fa06ec4970051036e31a800881b30f2443440d7878a04f206ac42b08ad034e2ee802f004610b2033c06701a6362c0d98db081a706c40da8e8c81a3074415381ee818f07b411480d3026d021e0b88199031a09cc19a823280e7047c6cf83c51b4101a61bb8028807734cc0044029805205448a181f280171b7c005402980520d1c545803b13da054c271909d083200a201dd10d005301cc08280090052465c11c402980e6041400480291a06036a014c1af00e6041401d86c90012031c01480d104420d0c5de817501fa032432f85f901aa0374034811b0e8e1e3406c825f02ba021c14182d281ab01cc082803b0d92002407e85bf068603240eb80c702c5034609981ae818f06bc84380d0807706bc068803b00e604140fa81068077) (ReplayFast.packedGroup 6 0x3cc40988f4a80cb03840808f7f079236aa030cf4500523d0a02fc1071f150166029811900523d7202ac68b0029003602a80590226003202ccf2f020e3cea02bc0c91e39015679e8f43020a3cc2029c0531ece3d7c08a8f7280a7014c7c4810b1f49014e08281311f29000e2288002807b00f40014051a152000a027c07f0005013603b8002809745f4001404982b2000a023d14f0005010e05d8002807f05b4001403b85ca000a01cc44f000500de85c800280674424001402f8e8a000a016c277000500ae86b8002804b17ac001402389fa000a00ec4df0005006e36d800280331b5400140158a56000a009c4e3000500462708002801b03847964009a156000a003d10d0007002400683df000e0d1c00682c1003a17040018035002219cc0bc80130a92096400d82d702c9004e00682c1002219cc0bc829f006a17040c98007003a000c2f082d10392071c010813300260342008c01d0022022c006824d003a17642ef80510bc2008400383470582106c0018035019a04cc015814900a6319418b81d502aa043c25884af055e42cc24080328023001c1a3809505fe008c366800d0582054400e85cf000600d4008828d00420a0414584f9011a00bc0cb820b049a095c26b86a90fee03343858733043a01740304011800e025420d8011068e008c3668003006a033409981a5050e055418a8085005602bc01f836a8023001c1a3809500461b3400e85cf0006033409981a5050e051c1058085035a0812006c007068e0032003c52d000e00362e080110da60242003c003000e14b406640078222003412282c11ac6095426b8149003205cc09b83150006080400e85cf0b82106c01a801506f21b2431c8007028206dc89540158222003412282c11ac6095426b8003040205cc09b84f9065e052400c81ff003a173c2e0841b006a17c431c80430d9208a42a986a9018a10943fb87f901961c2c1f1400d822207fc0018201058200742e785c103da009411480c50ede095412684e7042e04dc01b86c9002a00e409f800d009600b408b400d8be617d40018201065e07b418280f9058200742e08035034602cc0cb81f922ee1fdc3858755089a090c120800c807300d40bb807904b100de088801d0b9e07b40ff802504521dbc12a841b0b8200d431c82c1049a11740a04025822207b40ff82c10b8219d401286c90d29009620d81db04aa02ac06e833b06ea017c1d9822a803b170420d8003006a073c06d86c90dba1b4c2f88025006e080409b918510121fe400e803903da10e40ed82548073106c0e786dd0da600440128043003900de0018037051a009420d81cf0dba1b4c00882c10d92170401a80db0c1200e40ed804303860554107814700a60a8403940398dba007201bc41b039e1b4c36e80230022009433a82c10b8200d406d85f10d924614407870d006e03040328038804b106c0e786dd0da6170401a80db0be21b2400a81510046011c01d85f1000608d427a86b710121fe48fa871909b200940e1820e808f106c0e786d30dba1b242e0803501b617c400a802302a2000c01d823509ea1adc40487f9019a070c01584d90ba640fc0d28149240e081432781528077000c06681330386008201cc003026605940104037800600d4226805d019a04cc10e8020802b000c100813703fe08a48c280c5002a0332015c003011d008e0e68003026604d200ac41b0006080401a8809101e1fe4386844d00ba0ac410e82930345004e903838e80230044370801d00260fbc00886e1003a004c011805900420524029809f062e012c07f85c10836000c1a28015002e427c087802b0136020a011c0590245005618b80530006005c84f8c65021e0a240154013803a03fc00886e10b82106c00180350026008400a82c7062a07141a280230c6a18042fd81b702c645540a581411dc600dc1c4802b80060a8c06f80a31c9e39546c480fb1c8d008e01a841b0c32152421980230bda0ee42e491cb00e2084200ac0130042007400886c9000600e409981a5026a081c107820501c6076411a81db02a5004e00e80110dc2170420d86c9038613a402a9069010a013400a8013007207fa00ac0490179004e00180352252004c15180df024e021c105808904f204ac0a783e1050d004600880150696002200ac011082a000c01a8019002a098c09b81ff0402068c07c8009009e04fc0cb85c1039e18e40e085cf0be212fc00e84e900aa00ac1148435023a34440f6402b8766140c069401d8006033200ac02b0012004420a8003006a005415180df0b82073c0e085cf0bba12fc01d8e531cb604540988e4d003a392a01dc003008d005600a80030076011e03786cd0266073201dc003002600ec146828b0502095c097820b23ee009404281ee8077004c00181330152054c01281d9010a081200ac003040e04cc0e840118006008400a80110266081a008c01500220084001813b00420aac0018133028e00ae0278008802b002400881a30006080407c802104c6030c01a841b009e17040e7813f0c720704658814102c601340f682270cbe056a008c021000600d4025802b04c604dc10080090836013c2e081cf0c72092c0e085cf0be2005402681ed060a08fc09681450352009412a8011045100e600182010072031c09681db004900ae01080350012013c2e081c1002a04cc001820700de)) (q (ReplayFast.packedGroup 5 0x1642df80bf2442416c1c4804f0f3e07940a68af2802f00840318003006a3c540ef800701fa05a402e8fa500da163c390873b00961ebc067800900620e2c0998dc8801b018c07e80150d1603b47a14003807a003400b8003000e03f403180351c0e03c402a8eec800700f400680170052001c07e80dd01de001c07e802100c638742cb8003009600dc05287ae8053018c02f4017801a00f400380fd00c603bc028400d807a008402e8063006a003402980c900ce05f404c8017006201a40148fb10b2e033a034c0630132005c01880211ed2163c067406780c600f400380fd00ce03a4722406780c6017401e800d000e03f401480e91ca1003600380fd01ba007c00380fd00c6003201ec00701fa037402e8063007a019c00f800d832203cc006401f800e018c01a874d0036012c2df80b9017e488400f81030712013c0a18069016e148c0224067807a0404070800701fa00b40748013003a416c724403d8202038400380fd007a03bc709403d800e03f407980668007115400186850079019e070800701fa01540778e0a80ab018c02a4021800e018c010805701fa019c070810102263b24761874d0036012c03580ef1c0101ae0c8905b1d7603ac7184067800e018c07e8ec50052041c76b8ecd0e9a006c02580671c06064482d8ebd01d638ca033c0ef01f9015e02b810101c2001c07e8067030a384c07881831e65019e00380fd00c6060c0c28f3300a6340467f80eb0ea6008c724804b00cd015e003806301fa061402987530046012c02b80510306018407587f500a601ac0148d3500ce3942035ccf71c8a019e239905b0bde0074035405781e2060c03040519c1e00a470d402180c6014402b8ed5030a1d4c0c18063000e03f4025806100ce393c015905b0041019e00380e701f9015e028800700c6015c09880fd00ce3b6c3a9804b03063d2c015803901ce416c72a40678322001c07e8067030a3afc0738e3480cf01440258063000e1d3400d80fd030a3afc82d80ed1c09015e0288ec700961d4c0c28183000e03f4031802b0072416c050405180c6014c02881851d8d0146028806300a604140c28ece80a3018c02981851da900fe6ef8de5020a37aa01dc063006a015c0988efc806702fc03d80328073019c07680339c4204c4708401b807200ea00cc01b003100860768e188033018c005801900a2150401980210162405c0d3803e80a31e9c02980f500a101ae2658003077601aa036cfa51e2a37ac3dd8ed480d3179430982c280b301a406e8f6680a7016402940398d0a00e202fc67f0029016602f810100b1017e02f811301c23d8202fc05f1ed101860308f2e80cf) (ReplayFast.packedGroup 4 0x4600040318025008e0a82000c001010201340038063000a003400a400180c600540028009000600fc3a6818b0d0a116c6e581850cfe1a2c6f98dd11bea00046ec4005800e018c00a80fd024a003c00480030d0a19fc345818b000a002c02b8040801f001c07e80dd0226038400480030016377400f80ef1b89002e0318015000e03f40258075001602c2004c003000e018c004800f01c204046f08081002a013400c80650279003e004800700c603f40168013003a03cc077806100a20b1c05f400980c6000c0038009001e37aa004c0630006001c004800f81020054026800c801337c40988dde8007018c00a806300ba00d400480030125003600c80288007005c0c4800d000e03f4001802d0072004c00e8011017202fc007815f00b5002600b806300a6017400485a300910026031802102d2005c01a805304d2012c004802b032600640068003002e00ec00380fd00ba002c16380b10066405c0218139004d005e003800d00ba005c024800901ea035c022401780c6005c3a6845b0316000c0108e8100360052014c3cb0279006e342867f0d163de47bd80011e61005e02e8063005d0036031805d005e005c003800300c600840068e19006a3c540ef8d2f1a6203f40b4805d0e9a007c0c8801b0096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28256 : (runProg 6 (evenMask 217) (s28256,get4 s28256 0) p28256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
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
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h62 h68 h72 h80 h84 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u100 := (R u84 (R u72 (R u68 Z186 68) 72) 84)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s28256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1197,(R (R Z5043 u56 56) u76 76),Z1197,Z1197⟩,⟨(R u103 Z2026 103),Z6146,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2819 103),Z7217,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z4187,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1368,Z5262,Z1368,Z1368⟩,⟨(R Z2238 u108 108),Z6410,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3085 124),(R Z7524 u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4487,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5538 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),Z6548,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3422,Z7649,Z3422,Z3422⟩⟩,⟨⟨(R u84 (R u68 Z1021 68) 84),(R Z4925 u76 76),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨Z1755,(R Z5749 u56 56),Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z6704,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3677,Z7758,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4056 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5097,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u72 Z2072 72),Z6216,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2874,(R Z7272 u108 108),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z447 65),Z4234,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,(R Z5303 u56 56),Z1411,Z1411⟩,⟨(R Z2268 u60 60),Z6444,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u62 Z3176 62),(R Z7546 u108 108),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z768,Z4536,Z768,Z768⟩,⟨(R u29 Z1556 29),Z5597,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2475,Z6584,Z2475,Z2475⟩,⟨Z3501,(R Z7670 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4960 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1823,(R Z5853 u56 56),Z1823,Z1823⟩,⟨(R u113 Z2612 113),Z6984,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3729,Z7790,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z267,(R Z4087 u76 76),Z267,Z267⟩,⟨(R u29 Z1260 29),Z5142,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2161,Z6288,Z2161,Z2161⟩,⟨(R u113 Z2928 113),Z7342,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,Z4334,Z512,Z512⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5449,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2322 109),Z6470,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3259,Z7587,Z3259,Z3259⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4606 u56 56),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u93 Z1594 93),Z5646,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6624,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z7704,Z3566,Z3566⟩⟩,⟨⟨Z1135,(R Z4982 u76 76),Z1135,Z1135⟩,⟨Z1928,Z6062,Z1928,Z1928⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7030,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,⟨Z3773,(R Z7826 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z317,Z4123,Z317,Z317⟩,⟨Z1328,Z5217,Z1328,Z1328⟩,⟨Z2199,(R Z6373 u108 108),Z2199,Z2199⟩,⟨Z3018,Z7493,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z566 16),Z4403,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1489 93),(R Z5495 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),(R Z6508 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3314 u126 126),(R Z7617 u108 108),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4719 u56 56),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1658 u80 80),(R (R Z5713 u56 56) u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2524 49),Z6656,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,Z7735,Z3614,Z3614⟩⟩,⟨⟨Z1155,(R Z5006 u76 76),Z1155,Z1155⟩,⟨Z1969,Z6098,Z1969,Z1969⟩,⟨Z2776,Z7131,Z2776,Z2776⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1201,(R (R Z5053 u56 56) u76 76),Z1201,Z1201⟩,⟨Z2030,Z6154,Z2030,Z2030⟩,⟨(R u103 Z2823 103),Z7233,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z389 72),Z4198,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1380,(R Z5272 u100 100),Z1380,Z1380⟩,⟨Z2244,Z6418,Z2244,Z2244⟩,⟨(R u124 Z3093 124),(R Z7532 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4500 u56 56),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5547 u56 56) u100 100),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6556,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3456,(R Z7653 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R Z4930 u76 76),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z5770 u56 56) u100 100),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u49 Z2576 49),(R Z6925 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3694,(R Z7769 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4066 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u72 Z1237 72),(R Z5111 u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2115 109),Z6240,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2878,Z7312,Z2878,Z2878⟩⟩,⟨⟨Z472,Z4250,Z472,Z472⟩,⟨Z1416,(R Z5421 u100 100),Z1416,Z1416⟩,⟨(R u45 Z2306 45),Z6449,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u62 (R Z3182 u61 61) 62),(R Z7550 u108 108),(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R Z774 u80 80),Z4550,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),Z5602,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2485 u80 80),Z6596,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3527,Z7681,Z3527,Z3527⟩⟩,⟨⟨Z1096,(R Z4966 u76 76),Z1096,Z1096⟩,⟨Z1830,Z5930,Z1830,Z1830⟩,⟨(R u113 Z2616 113),(R Z6994 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3735,(R Z7799 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z4099 u76 76),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1287 93),(R Z5152 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2179,Z6352,Z2179,Z2179⟩,⟨Z2946,Z7356,Z2946,Z2946⟩⟩,⟨⟨Z530,Z4351,Z530,Z530⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5458,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2326 109),Z6481,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3264,Z7591,Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4658 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1617,Z5658,Z1617,Z1617⟩,⟨(R u113 Z2511 113),(R Z6630 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3575,Z7711,Z3575,Z3575⟩⟩,⟨⟨Z1140,(R (R Z4987 u56 56) u76 76),Z1140,Z1140⟩,⟨Z1940,Z6070,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z7087,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3795,Z7835,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),Z4136,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1349,Z5236,Z1349,Z1349⟩,⟨Z2211,Z6382,Z2211,Z2211⟩,⟨(R u124 Z3029 124),Z7502,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4422,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1493 93),Z5510,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6524,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3328,Z7633,Z3328,Z3328⟩⟩,⟨⟨Z936,(R Z4908 u76 76),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5720,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6668,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,Z7742,Z3632,Z3632⟩⟩,⟨⟨Z1167,(R (R Z5015 u76 76) u100 100),Z1167,Z1167⟩,⟨Z1974,Z6118,Z1974,Z1974⟩,⟨Z2783,Z7144,Z2783,Z2783⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5061,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u103 Z2058 103),Z6180,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2832 103),(R Z7250 u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u72 (R u68 Z398 68) 72),Z4210,(R u72 (R u68 Z398 68) 72),(R u72 (R u68 Z398 68) 72)⟩,⟨Z1385,Z5280,Z1385,Z1385⟩,⟨Z2251,(R Z6424 u108 108),Z2251,Z2251⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7538,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4518,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5568 u56 56),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2440,Z6570,Z2440,Z2440⟩,⟨Z3488,Z7658,Z3488,Z3488⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R Z4936 u76 76),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R Z1788 u39 39),(R Z5782 u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2587 49),Z6958,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3713,Z7774,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z194,(R Z4074 u76 76),Z194,Z194⟩,⟨(R u72 Z1241 72),(R Z5123 u56 56),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2136,Z6256,Z2136,Z2136⟩,⟨Z2886,Z7322,Z2886,Z2886⟩⟩,⟨⟨Z492,Z4316,Z492,Z492⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5433 u100 100),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),Z6458,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u61 61),Z7567,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4574 u56 56) u100 100),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1580 93),(R Z5608 u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),(R Z6604 u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3534,(R Z7690 u108 108),Z3534,Z3534⟩⟩,⟨⟨Z1107,(R Z4970 u76 76),Z1107,Z1107⟩,⟨(R u45 Z1880 45),Z6046,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7004,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3756,Z7806,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z282,(R Z4103 u76 76),Z282,Z282⟩,⟨Z1307,(R Z5161 u56 56),Z1307,Z1307⟩,⟨(R Z2184 u108 108),Z6358,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2970 u60 60),Z7371,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z550,Z4374,Z550,Z550⟩,⟨(R u29 Z1477 29),(R Z5464 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6489,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u62 Z3280 62),Z7599,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4678 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1626 16),(R Z5667 u100 100),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2515 113),(R Z6640 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3582,(R Z7717 u108 108),Z3582,Z3582⟩⟩,⟨⟨Z1145,(R Z4993 u76 76),Z1145,Z1145⟩,⟨Z1948,Z6078,Z1948,Z1948⟩,⟨(R u62 Z2743 62),(R Z7100 u108 108),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3811⟩⟩,⟨⟨⟨(R u103 (R u72 Z330 72) 103),Z4146,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1356,(R Z5243 u56 56),Z1356,Z1356⟩,⟨Z2229,Z6392,Z2229,Z2229⟩,⟨(R u124 Z3033 124),Z7511,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z581,Z4450,Z581,Z581⟩,⟨(R u93 Z1497 93),(R Z5522 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z6534,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3343,Z7638,Z3343,Z3343⟩⟩,⟨⟨(R Z958 u20 20),(R Z4912 u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6680,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,Z7747,Z3641,Z3641⟩⟩,⟨⟨Z1181,(R Z5023 u76 76),Z1181,Z1181⟩,⟨(R u103 Z2010 103),Z6130,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2787,(R Z7152 u108 108),Z2787,Z2787⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4051 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1229,Z5068,Z1229,Z1229⟩,⟨(R u103 (R u72 Z2065 72) 103),Z6196,(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,⟨Z2868,(R Z7265 u108 108),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),Z4219,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5294 u56 56),Z1407,Z1407⟩,⟨Z2260,Z6432,Z2260,Z2260⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7542,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z724,Z4530,Z724,Z724⟩,⟨(R Z1552 u126 126),Z5587,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u16 Z2454 16),(R Z6576 u108 108),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3495,Z7662,Z3495,Z3495⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4955 u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5813 u56 56),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u49 Z2591 49),Z6974,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3722,(R Z7778 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4079 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1245 84),(R Z5134 u56 56),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2156,Z6272,Z2156,Z2156⟩,⟨Z2891,Z7333,Z2891,Z2891⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4327,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u84 Z1441 84),(R Z5439 u56 56),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2318 109),Z6464,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3237 u61 61),Z7577,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u16 Z789 16),Z4595,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1590 93),(R (R Z5613 u56 56) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z6612,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3546,Z7696,Z3546,Z3546⟩⟩,⟨⟨Z1117,(R Z4978 u76 76),Z1117,Z1117⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6054,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z7016 u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,⟨Z3762,(R Z7819 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4108 u56 56) u76 76),Z293,Z293⟩,⟨Z1321,(R Z5183 u56 56),Z1321,Z1321⟩,⟨(R Z2188 u108 108),Z6366,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2987 124),(R Z7382 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),(R Z4384 u100 100),(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨(R u93 Z1485 93),Z5476,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6496,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3299,Z7611,Z3299,Z3299⟩⟩,⟨⟨(R Z905 u20 20),(R Z4696 u56 56),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1654,(R Z5698 u56 56),Z1654,Z1654⟩,⟨(R u113 Z2519 113),(R Z6649 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3593,Z7729,Z3593,Z3593⟩⟩,⟨⟨Z1149,(R Z5001 u76 76),Z1149,Z1149⟩,⟨Z1957,Z6086,Z1957,Z1957⟩,⟨Z2764,(R Z7121 u108 108),Z2764,Z2764⟩,Z3821⟩⟩,⟨⟨⟨Z340,Z4170,Z340,Z340⟩,⟨Z1360,(R Z5254 u56 56),Z1360,Z1360⟩,⟨Z2234,Z6400,Z2234,Z2234⟩,⟨(R u124 Z3079 124),(R Z7515 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4470,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5528 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),(R Z6541 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3382,Z7643,Z3382,Z3382⟩⟩,⟨⟨(R u84 Z971 84),(R Z4920 u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1725,(R Z5739 u56 56),Z1725,Z1725⟩,⟨(R u113 Z2553 113),Z6688,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3651,(R Z7751 u108 108),Z3651,Z3651⟩⟩,⟨⟨Z1192,(R Z5037 u76 76),Z1192,Z1192⟩,⟨(R u103 Z2021 103),Z6138,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2815,Z7165,Z2815,Z2815⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1198,(R Z5046 u76 76),Z1198,Z1198⟩,⟨(R u103 Z2027 103),Z6148,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2820,Z7219,Z2820,Z2820⟩⟩,⟨⟨(R u72 Z382 72),Z4194,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨(R Z2239 u108 108),Z6412,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3087 124),Z7525,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4494,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z5541,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6550,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3427,Z7650,Z3427,Z3427⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R Z4926 u76 76),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R Z1759 u100 100),(R Z5754 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2558 113),Z6706,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3679,Z7761,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4062 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1234 84),(R Z5098 u56 56),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u72 Z2076 72),Z6224,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2875,(R Z7273 u108 108),Z2875,Z2875⟩⟩,⟨⟨Z455,Z4235,Z455,Z455⟩,⟨Z1412,Z5306,Z1412,Z1412⟩,⟨(R u45 Z2299 45),Z6445,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u62 (R Z3179 u61 61) 62),(R Z7547 u108 108),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4538 u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5598 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2482 u108 108),Z6586,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3503,(R Z7671 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4961 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,(R Z5865 u56 56),Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z6987,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3730,Z7795,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4088 u76 76),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1261 29),Z5143,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2162,Z6290,Z2162,Z2162⟩,⟨(R u113 Z2933 113),Z7352,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z518,Z4336,Z518,Z518⟩,⟨(R u84 Z1450 84),(R Z5450 u56 56),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2323 109),Z6472,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3260,Z7588,Z3260,Z3260⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4619,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1595 93),(R Z5653 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z6626,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3569,(R Z7705 u108 108),Z3569,Z3569⟩⟩,⟨⟨Z1136,(R Z4984 u76 76),Z1136,Z1136⟩,⟨Z1934,Z6064,Z1934,Z1934⟩,⟨(R u49 Z2682 49),Z7035,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3774,(R Z7828 u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4130,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1329,(R Z5218 u56 56),Z1329,Z1329⟩,⟨Z2205,(R Z6376 u108 108),Z2205,Z2205⟩,⟨(R Z3023 u60 60),(R Z7494 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z568,(R Z4406 u56 56),Z568,Z568⟩,⟨(R u93 Z1490 93),(R Z5499 u56 56),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6512,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3318,Z7625,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z924 84),(R Z4904 u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1659,(R Z5716 u100 100),Z1659,Z1659⟩,⟨(R u49 Z2525 49),Z6658,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3615,Z7736,Z3615,Z3615⟩⟩,⟨⟨Z1158,(R Z5007 u76 76),Z1158,Z1158⟩,⟨Z1971,Z6100,Z1971,Z1971⟩,⟨Z2779,Z7136,Z2779,Z2779⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1203,Z5058,Z1203,Z1203⟩,⟨Z2041,Z6156,Z2041,Z2041⟩,⟨(R u103 Z2827 103),Z7238,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 (R u68 Z391 68) 72),Z4202,(R u72 (R u68 Z391 68) 72),(R u72 (R u68 Z391 68) 72)⟩,⟨Z1382,(R (R Z5273 u56 56) u100 100),Z1382,Z1382⟩,⟨Z2246,Z6420,Z2246,Z2246⟩,⟨(R u124 Z3096 124),Z7533,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z696,(R Z4514 u100 100),Z696,Z696⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5550 u100 100),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6560,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3460,Z7654,Z3460,Z3460⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R Z4931 u76 76),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨(R Z1763 u66 66),(R Z5773 u100 100),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u49 Z2577 49),Z6950,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3707,Z7770,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4068 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1238 84),Z5116,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2116 109),Z6244,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2880,(R Z7313 u108 108),Z2880,Z2880⟩⟩,⟨⟨Z475,Z4251,Z475,Z475⟩,⟨Z1419,(R Z5427 u56 56),Z1419,Z1419⟩,⟨(R u45 Z2308 45),Z6452,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7551 u108 108),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z776,Z4551,Z776,Z776⟩,⟨(R u29 Z1567 29),Z5603,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6598,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3528,Z7686,Z3528,Z3528⟩⟩,⟨⟨Z1101,(R Z4967 u76 76),Z1101,Z1101⟩,⟨Z1832,Z6029,Z1832,Z1832⟩,⟨(R u113 Z2617 113),Z6995,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3737,(R Z7800 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z4100 u76 76),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1292 93),(R (R Z5153 u56 56) u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,Z6353,Z2180,Z2180⟩,⟨(R u62 Z2953 62),Z7361,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z531,(R Z4354 u56 56),Z531,Z531⟩,⟨(R u29 Z1471 29),Z5459,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z6484,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u62 Z3267 62),Z7596,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4671,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1623 16),(R Z5659 u56 56),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2512 113),(R Z6632 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3578,(R Z7712 u108 108),Z3578,Z3578⟩⟩,⟨⟨Z1142,(R Z4990 u76 76),Z1142,Z1142⟩,⟨Z1943,Z6072,Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R Z7088 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3797,Z7844,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),Z4139,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1353,(R Z5237 u100 100),Z1353,Z1353⟩,⟨Z2212,Z6384,Z2212,Z2212⟩,⟨(R u124 Z3030 124),Z7503,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z575,Z4426,Z575,Z575⟩,⟨(R u93 Z1494 93),Z5516,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2381 u126 126),Z6528,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3333,Z7634,Z3333,Z3333⟩⟩,⟨⟨Z953,(R Z4909 u76 76),Z953,Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5721 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6672,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,Z7743,Z3633,Z3633⟩⟩,⟨⟨Z1169,(R (R Z5016 u76 76) u100 100),Z1169,Z1169⟩,⟨Z1975,Z6120,Z1975,Z1975⟩,⟨(R Z2784 u126 126),(R Z7145 u108 108),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3899 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5062,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u103 Z2059 103),Z6184,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2833 103),Z7251,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4211,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1394,(R Z5281 u56 56),Z1394,Z1394⟩,⟨Z2253,Z6426,Z2253,Z2253⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7539 u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4519,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z5572,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u16 Z2445 16),Z6572,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3489,Z7659,Z3489,Z3489⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4952 u76 76),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1789,(R Z5798 u56 56),Z1789,Z1789⟩,⟨(R u49 Z2588 49),Z6971,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3716,Z7775,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4075 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1242,Z5127,Z1242,Z1242⟩,⟨Z2150,Z6260,Z2150,Z2150⟩,⟨Z2887,Z7324,Z2887,Z2887⟩⟩,⟨⟨Z495,Z4318,Z495,Z495⟩,⟨(R (R Z1437 u20 20) u60 60),Z5434,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),Z6460,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3233 u61 61),Z7568,(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4576 u56 56) u100 100),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1581 93),(R Z5610 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z6606,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3536,Z7691,Z3536,Z3536⟩⟩,⟨⟨Z1108,(R Z4973 u76 76),Z1108,Z1108⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6048,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7008,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3758,Z7810,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4104 u76 76),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1309,Z5164,Z1309,Z1309⟩,⟨(R Z2185 u108 108),Z6360,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2975 124),Z7376,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z551,Z4378,Z551,Z551⟩,⟨(R u29 Z1478 29),(R Z5467 u100 100),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2333 45),Z6490,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3295 124),Z7604,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z883,(R Z4679 u56 56),Z883,Z883⟩,⟨Z1628,(R (R Z5668 u56 56) u100 100),Z1628,Z1628⟩,⟨(R u113 Z2516 113),(R Z6644 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3585,Z7718,Z3585,Z3585⟩⟩,⟨⟨Z1146,(R Z4996 u76 76),Z1146,Z1146⟩,⟨Z1949,Z6080,Z1949,Z1949⟩,⟨(R u62 Z2754 62),Z7117,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3813⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4147,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1357,Z5247,Z1357,Z1357⟩,⟨Z2230,Z6396,Z2230,Z2230⟩,⟨(R u124 Z3034 124),Z7512,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4451,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1498 93),Z5523,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z6536,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3372,Z7640,Z3372,Z3372⟩⟩,⟨⟨(R Z959 u20 20),(R Z4915 u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5734 u56 56),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6682,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3642,(R Z7748 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z1183,(R Z5024 u76 76),Z1183,Z1183⟩,⟨(R u103 Z2013 103),Z6132,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2802,(R Z7155 u108 108),Z2802,Z2802⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4052 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u72 Z1230 72),(R Z5069 u56 56),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u103 (R u72 Z2066 72) 103),Z6200,(R u103 (R u72 Z2066 72) 103),(R u103 (R u72 Z2066 72) 103)⟩,⟨Z2869,Z7266,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z440 65),Z4220,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z5298,Z1408,Z1408⟩,⟨(R Z2265 u60 60),Z6434,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7543,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z729 16),Z4531,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1553,(R Z5588 u100 100),Z1553,Z1553⟩,⟨(R u16 Z2455 16),Z6578,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3496,Z7666,Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4956 u76 76) u100 100),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z5838,Z1819,Z1819⟩,⟨(R u113 Z2603 113),(R Z6975 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3724,(R Z7781 u108 108),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4080 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 (R u72 Z1246 72) 84),(R Z5138 u100 100),(R u84 (R u72 Z1246 72) 84),(R u84 (R u72 Z1246 72) 84)⟩,⟨Z2157,Z6276,Z2157,Z2157⟩,⟨Z2892,Z7335,Z2892,Z2892⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4328,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R u124 Z1443 124),Z5442,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),(R Z6465 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3242,Z7578,Z3242,Z3242⟩⟩,⟨⟨(R u16 Z790 16),Z4599,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1591 93),(R Z5616 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2499 49),Z6614,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3547,Z7697,Z3547,Z3547⟩⟩,⟨⟨Z1119,(R Z4979 u76 76),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6056,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2665 124),(R Z7017 u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3763,(R Z7822 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4118 u76 76),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1322,Z5186,Z1322,Z1322⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,⟨(R u124 Z2988 124),Z7387,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z4386,(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨(R u93 Z1486 93),(R Z5477 u56 56),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),Z6500,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3307 124),(R Z7612 u108 108),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4706,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1655 u80 80),Z5701,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),(R Z6650 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3595,Z7731,Z3595,Z3595⟩⟩,⟨⟨Z1152,(R (R Z5002 u76 76) u100 100),Z1152,Z1152⟩,⟨Z1962,Z6088,Z1962,Z1962⟩,⟨Z2770,Z7127,Z2770,Z2770⟩,Z3823⟩⟩,⟨⟨⟨(R u103 Z341 103),Z4171,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1362,(R Z5258 u100 100),Z1362,Z1362⟩,⟨Z2235,Z6401,Z2235,Z2235⟩,⟨(R u124 Z3080 124),Z7521,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4471,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),(R Z5532 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R Z6542 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3384,Z7644,Z3384,Z3384⟩⟩,⟨⟨Z980,(R Z4922 u76 76),Z980,Z980⟩,⟨Z1733,Z5742,Z1733,Z1733⟩,⟨(R u113 Z2554 113),Z6692,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3671,(R Z7752 u108 108),Z3671,Z3671⟩⟩,⟨⟨Z1193,(R (R Z5038 u56 56) u76 76),Z1193,Z1193⟩,⟨(R u103 Z2022 103),Z6140,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2816 103),Z7166,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1199,(R (R Z5047 u56 56) u76 76),Z1199,Z1199⟩,⟨(R u103 Z2028 103),Z6150,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2821 103),(R Z7220 u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 (R u68 Z385 68) 72),Z4195,(R u72 (R u68 Z385 68) 72),(R u72 (R u68 Z385 68) 72)⟩,⟨Z1370,(R Z5264 u56 56),Z1370,Z1370⟩,⟨(R Z2240 u108 108),Z6414,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3089 124),Z7530,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4495,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5544 u100 100),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2420 109),Z6552,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3430,Z7651,Z3430,Z3430⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R (R Z4927 u76 76) u100 100),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5756 u100 100),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2574,Z6708,Z2574,Z2574⟩,⟨Z3689,Z7765,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4063 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u72 Z1235 72),Z5104,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u45 Z2084 45),Z6228,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2876,Z7285,Z2876,Z2876⟩⟩,⟨⟨Z459,(R Z4238 u56 56),Z459,Z459⟩,⟨Z1413,(R Z5309 u56 56),Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z6446,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R Z7548 u108 108),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4539 u56 56),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z5599,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6588,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3505,(R Z7672 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z1091,(R (R Z4962 u56 56) u76 76),Z1091,Z1091⟩,⟨Z1826,Z5902,Z1826,Z1826⟩,⟨(R u113 Z2614 113),Z6991,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3732,(R Z7797 u108 108),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z4094 u76 76),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1281 93),(R Z5144 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,Z6292,Z2170,Z2170⟩,⟨(R u113 Z2934 113),Z7354,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z519,Z4347,Z519,Z519⟩,⟨(R u124 Z1452 124),(R Z5454 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2324 109),Z6474,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3261,Z7589,Z3261,Z3261⟩⟩,⟨⟨Z830,Z4651,Z830,Z830⟩,⟨Z1604,Z5654,Z1604,Z1604⟩,⟨(R u113 Z2509 113),Z6628,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3572,Z7706,Z3572,Z3572⟩⟩,⟨⟨Z1137,(R Z4985 u76 76),Z1137,Z1137⟩,⟨Z1936,Z6066,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z7043,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3793,(R Z7829 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z4132,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1330,Z5222,Z1330,Z1330⟩,⟨Z2209,Z6378,Z2209,Z2209⟩,⟨(R u124 Z3026 124),Z7500,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z569,(R Z4408 u56 56),Z569,Z569⟩,⟨(R u93 Z1491 93),Z5502,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z6516,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3324,Z7626,Z3324,Z3324⟩⟩,⟨⟨Z927,(R Z4906 u76 76),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5718,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2526 49),Z6660,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,Z7740,Z3619,Z3619⟩⟩,⟨⟨Z1160,(R (R Z5008 u56 56) u76 76),Z1160,Z1160⟩,⟨Z1972,Z6108,Z1972,Z1972⟩,⟨(R Z2781 u126 126),(R Z7138 u108 108),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5059,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6164,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u103 Z2829 103),Z7247,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),Z4206,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1383,Z5278,Z1383,Z1383⟩,⟨Z2247,(R Z6421 u108 108),Z2247,Z2247⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7534,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z714,(R Z4515 u100 100),Z714,Z714⟩,⟨(R u93 Z1527 93),Z5554,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),Z6564,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3465,Z7655,Z3465,Z3465⟩⟩,⟨⟨(R u84 (R u68 Z1032 68) 84),(R Z4932 u76 76),(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨Z1765,(R Z5774 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6951,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3708,Z7771,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4070 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5118,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u109 Z2121 109),Z6248,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2883,Z7318,Z2883,Z2883⟩⟩,⟨⟨Z478,Z4314,Z478,Z478⟩,⟨Z1425,Z5431,Z1425,Z1425⟩,⟨(R (R u45 Z2312 45) u61 61),Z6454,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3211,Z7559,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z778 16),(R Z4554 u100 100),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1568 29),(R Z5604 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6600,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3531,Z7688,Z3531,Z3531⟩⟩,⟨⟨Z1102,(R Z4968 u76 76),Z1102,Z1102⟩,⟨Z1835,Z6030,Z1835,Z1835⟩,⟨Z2628,(R Z7002 u108 108),Z2628,Z2628⟩,⟨Z3738,(R Z7801 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z4101 u76 76),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1293 93),Z5159,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,Z6354,Z2182,Z2182⟩,⟨(R u62 Z2964 62),Z7369,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z536,(R Z4356 u56 56),Z536,Z536⟩,⟨(R u29 Z1473 29),(R Z5460 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z6485,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u62 Z3268 62),Z7597,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4675,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1624,(R Z5665 u100 100),Z1624,Z1624⟩,⟨(R u113 Z2513 113),(R Z6634 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3579,(R Z7713 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z1143,(R Z4991 u76 76),Z1143,Z1143⟩,⟨Z1945,(R Z6074 u108 108),Z1945,Z1945⟩,⟨Z2731,Z7094,Z2731,Z2731⟩,⟨Z3799,Z7845,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u72 Z328 72),Z4142,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1354,Z5238,Z1354,Z1354⟩,⟨Z2214,Z6386,Z2214,Z2214⟩,⟨(R u124 Z3031 124),Z7504,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4427,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1495 93),(R Z5517 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z6530,Z2382,Z2382⟩,⟨Z3337,Z7635,Z3337,Z3337⟩⟩,⟨⟨Z954,(R Z4910 u76 76),Z954,Z954⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5724,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z6674,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,Z7745,Z3635,Z3635⟩⟩,⟨⟨Z1170,(R (R (R Z5017 u56 56) u76 76) u100 100),Z1170,Z1170⟩,⟨Z1976,Z6124,Z1976,Z1976⟩,⟨(R Z2785 u126 126),Z7149,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5064,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6188,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨Z2835,(R Z7258 u108 108),Z2835,Z2835⟩⟩,⟨⟨Z406,Z4212,Z406,Z406⟩,⟨Z1396,Z5284,Z1396,Z1396⟩,⟨Z2255,Z6428,Z2255,Z2255⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7540,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4526,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5577 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2446,(R Z6573 u108 108),Z2446,Z2446⟩,⟨Z3491,(R Z7660 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z1042,(R Z4953 u76 76),Z1042,Z1042⟩,⟨(R Z1791 u39 39),(R Z5807 u56 56),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2589 49),Z6972,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3718,(R Z7776 u108 108),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4077 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u72 Z1243 72),Z5129,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2151,Z6264,Z2151,Z2151⟩,⟨Z2889,(R Z7325 u108 108),Z2889,Z2889⟩⟩,⟨⟨Z504,Z4322,Z504,Z504⟩,⟨(R (R Z1438 u20 20) u60 60),Z5436,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z6461,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3234 u61 61),Z7569,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4587 u100 100),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1582 93),(R Z5611 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),Z6608,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3540,Z7692,Z3540,Z3540⟩⟩,⟨⟨Z1111,(R Z4974 u76 76),Z1111,Z1111⟩,⟨(R u109 Z1905 109),Z6050,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z7009 u108 108),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3759,Z7816,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 Z288 72),(R (R Z4106 u56 56) u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1315,Z5173,Z1315,Z1315⟩,⟨(R Z2186 u108 108),Z6362,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2976 124),(R Z7377 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z554,Z4379,Z554,Z554⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5468 u100 100),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2334 45),Z6492,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3296 124),(R Z7605 u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z900,(R Z4694 u56 56),Z900,Z900⟩,⟨Z1650,Z5693,Z1650,Z1650⟩,⟨(R u113 Z2517 113),(R Z6645 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3589,Z7725,Z3589,Z3589⟩⟩,⟨⟨Z1147,(R Z4997 u76 76),Z1147,Z1147⟩,⟨Z1950,Z6082,Z1950,Z1950⟩,⟨(R Z2757 u56 56),Z7118,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3818⟩⟩,⟨⟨⟨(R u103 (R u72 Z335 72) 103),Z4148,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1358,Z5249,Z1358,Z1358⟩,⟨Z2232,Z6397,Z2232,Z2232⟩,⟨(R u124 Z3035 124),Z7513,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z589 u4 4),(R Z4454 u56 56),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u93 Z1499 93),Z5526,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),Z6538,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3373,Z7641,Z3373,Z3373⟩⟩,⟨⟨(R Z960 u20 20),(R Z4916 u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1712,Z5737,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6684,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3647,(R Z7749 u108 108),Z3647,Z3647⟩⟩,⟨⟨Z1190,(R (R Z5025 u56 56) u76 76),Z1190,Z1190⟩,⟨(R u103 Z2015 103),Z6134,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2805,(R Z7156 u108 108),Z2805,Z2805⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4054 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1231,Z5072,Z1231,Z1231⟩,⟨Z2070,(R Z6208 u108 108),Z2070,Z2070⟩,⟨Z2871,Z7270,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z4227,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R Z5299 u56 56),Z1409,Z1409⟩,⟨(R Z2266 u60 60),Z6436,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7544,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z750,Z4534,Z750,Z750⟩,⟨(R u29 Z1554 29),Z5593,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2456,Z6580,Z2456,Z2456⟩,⟨Z3498,(R Z7667 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4957 u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1820,(R Z5843 u56 56),Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z6981,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3725,Z7786,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4082 u76 76) u100 100),Z244,Z244⟩,⟨(R u72 Z1247 72),Z5139,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2158,Z6280,Z2158,Z2158⟩,⟨(R u49 Z2895 49),(R Z7336 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z510 u66 66),(R Z4330 u100 100),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u84 Z1444 84),Z5443,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2320 109),(R Z6466 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3246,Z7580,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z793 16),Z4603,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1592 93),(R Z5639 u56 56),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),Z6616,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3550,(R Z7698 u108 108),Z3550,Z3550⟩⟩,⟨⟨Z1120,(R Z4980 u76 76),Z1120,Z1120⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨(R u84 Z2667 84),(R Z7021 u108 108),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3765,(R Z7824 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z300,(R Z4119 u76 76),Z300,Z300⟩,⟨Z1323,(R Z5189 u56 56),Z1323,Z1323⟩,⟨Z2197,Z6370,Z2197,Z2197⟩,⟨(R Z2997 u126 126),Z7390,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z4388,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u93 Z1487 93),(R Z5490 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6504,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨(R u124 Z3308 124),(R Z7613 u108 108),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4707,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1656 u80 80),(R Z5710 u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2522,(R Z6652 u108 108),Z2522,Z2522⟩,⟨Z3596,Z7733,Z3596,Z3596⟩⟩,⟨⟨Z1153,(R Z5003 u76 76),Z1153,Z1153⟩,⟨Z1963,Z6092,Z1963,Z1963⟩,⟨Z2772,Z7128,Z2772,Z2772⟩,Z3825⟩⟩,⟨⟨⟨(R u103 Z342 103),(R Z4174 u56 56),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1363,Z5259,Z1363,Z1363⟩,⟨(R Z2236 u108 108),Z6404,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3082 124),Z7522,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4474 u100 100),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1503 29),Z5536,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6544 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3385,(R Z7645 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z988 u67 67),(R Z4923 u76 76),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1735,(R Z5743 u56 56),Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6696,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3672,(R Z7753 u108 108),Z3672,Z3672⟩⟩,⟨⟨Z1195,(R Z5041 u76 76),Z1195,Z1195⟩,⟨(R u103 Z2024 103),(R Z6142 u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2817,Z7171,Z2817,Z2817⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1200,(R Z5050 u76 76),Z1200,Z1200⟩,⟨(R u103 Z2029 103),Z6152,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2822,Z7230,Z2822,Z2822⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z4196,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1375,Z5267,Z1375,Z1375⟩,⟨Z2243,Z6416,Z2243,Z2243⟩,⟨(R u124 Z3091 124),Z7531,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z671,(R Z4498 u56 56),Z671,Z671⟩,⟨(R u29 Z1508 29),(R Z5546 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z6554,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3432,Z7652,Z3432,Z3432⟩⟩,⟨⟨(R u84 (R u68 Z1027 68) 84),(R Z4928 u76 76),(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5769 u100 100),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2575,Z6712,Z2575,Z2575⟩,⟨Z3691,Z7767,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4064 u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1236,Z5110,Z1236,Z1236⟩,⟨(R u109 Z2110 109),Z6232,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,Z7291,Z2877,Z2877⟩⟩,⟨⟨Z471,(R Z4239 u56 56),Z471,Z471⟩,⟨Z1414,Z5420,Z1414,Z1414⟩,⟨(R u45 Z2305 45),Z6448,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u62 (R Z3181 u61 61) 62),(R Z7549 u108 108),(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4540 u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z5601,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6592,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3506,Z7680,Z3506,Z3506⟩⟩,⟨⟨Z1095,(R Z4965 u76 76),Z1095,Z1095⟩,⟨Z1829,(R Z5926 u108 108),Z1829,Z1829⟩,⟨(R u113 Z2615 113),Z6992,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3733,(R Z7798 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4095 u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1286 93),Z5147,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,Z6350,Z2171,Z2171⟩,⟨Z2942,(R Z7355 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z522,Z4350,Z522,Z522⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5455,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2325 109),Z6476,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,(R Z7590 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4655,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R Z6629 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3574,Z7707,Z3574,Z3574⟩⟩,⟨⟨Z1139,(R Z4986 u76 76),Z1139,Z1139⟩,⟨Z1937,Z6068,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z7067,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3794,(R Z7831 u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z4134,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1333,Z5230,Z1333,Z1333⟩,⟨Z2210,Z6380,Z2210,Z2210⟩,⟨(R u124 Z3028 124),Z7501,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z571 16),Z4418,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1492 93),(R Z5505 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z6520,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3325,Z7631,Z3325,Z3325⟩⟩,⟨⟨(R Z934 u66 66),(R Z4907 u76 76),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5719,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z6664,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,(R Z7741 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z1161,(R Z5011 u76 76),Z1161,Z1161⟩,⟨Z1973,Z6116,Z1973,Z1973⟩,⟨(R Z2782 u126 126),Z7139,(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5060,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z6168,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u103 Z2830 103),Z7249,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u72 Z395 72),Z4207,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1384,Z5279,Z1384,Z1384⟩,⟨Z2249,(R Z6422 u108 108),Z2249,Z2249⟩,⟨(R u124 Z3100 124),Z7537,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4516 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),Z5558,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6568,Z2435,Z2435⟩,⟨Z3470,Z7657,Z3470,Z3470⟩⟩,⟨⟨(R u84 (R u68 Z1034 68) 84),(R (R Z4933 u56 56) u76 76),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R Z1786 u39 39),(R (R Z5779 u56 56) u100 100),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),(R Z6952 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3710,Z7773,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z4071 u76 76),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u84 Z1240 84),Z5122,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2122 109),Z6252,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2884,Z7319,Z2884,Z2884⟩⟩,⟨⟨Z491,Z4315,Z491,Z491⟩,⟨(R Z1434 u20 20),Z5432,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2313 109),Z6456,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3216,Z7560,Z3216,Z3216⟩⟩,⟨⟨(R u16 Z780 16),(R Z4556 u100 100),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1569 29),Z5607,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),(R Z6602 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3533,Z7689,Z3533,Z3533⟩⟩,⟨⟨Z1106,(R (R Z4969 u76 76) u100 100),Z1106,Z1106⟩,⟨Z1871,Z6034,Z1871,Z1871⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7003,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3739,(R Z7802 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z281,(R Z4102 u76 76),Z281,Z281⟩,⟨Z1304,Z5160,Z1304,Z1304⟩,⟨(R Z2183 u108 108),Z6356,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 Z2965 62),(R Z7370 u108 108),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z537,Z4367,Z537,Z537⟩,⟨(R u29 Z1475 29),Z5463,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),Z6488,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3274,(R Z7598 u108 108),Z3274,Z3274⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4676,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1625 16),(R Z5666 u100 100),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2514 113),(R Z6636 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3581,(R Z7714 u108 108),Z3581,Z3581⟩⟩,⟨⟨Z1144,(R (R Z4992 u76 76) u100 100),Z1144,Z1144⟩,⟨Z1947,(R Z6076 u108 108),Z1947,Z1947⟩,⟨Z2734,Z7099,Z2734,Z2734⟩,⟨Z3800,Z7847,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u72 Z329 72),Z4143,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1355,Z5242,Z1355,Z1355⟩,⟨Z2215,Z6388,Z2215,Z2215⟩,⟨(R u124 Z3032 124),(R Z7505 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4442,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1496 93),Z5521,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z6532,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,(R Z7636 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4911 u76 76) u100 100),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5732,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6676,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,Z7746,Z3639,Z3639⟩⟩,⟨⟨Z1172,(R Z5022 u76 76),Z1172,Z1172⟩,⟨(R u103 Z2009 103),Z6128,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2786 u126 126),Z7150,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4050 u76 76),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u84 Z1228 84),Z5067,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2064 103),Z6192,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2867,Z7264,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z408 1),Z4218,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,Z5293,Z1406,Z1406⟩,⟨Z2257,Z6430,Z2257,Z2257⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7541,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z722,Z4527,Z722,Z722⟩,⟨(R u93 Z1534 93),Z5580,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u16 Z2453 16),(R Z6574 u108 108),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3493,Z7661,Z3493,Z3493⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4954 u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1808 103),Z5810,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),Z6973,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3719,(R Z7777 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4078 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5133,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z2152,(R Z6268 u108 108),Z2152,Z2152⟩,⟨Z2890,Z7331,Z2890,Z2890⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z4326,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5438,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z6462,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3235 u61 61),(R Z7571 u108 108),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4588 u100 100),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1583 93),(R Z5612 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2494 49),Z6610,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3545,Z7694,Z3545,Z3545⟩⟩,⟨⟨Z1114,(R (R Z4975 u56 56) u76 76),Z1114,Z1114⟩,⟨(R u109 Z1906 109),Z6052,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7011,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3760,(R Z7818 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u72 Z289 72),(R (R Z4107 u56 56) u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1316,Z5178,Z1316,Z1316⟩,⟨Z2187,Z6364,Z2187,Z2187⟩,⟨(R u124 Z2986 124),(R Z7378 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z557,(R Z4382 u100 100),Z557,Z557⟩,⟨(R u93 Z1484 93),(R (R Z5469 u56 56) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6494,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u124 Z3297 124),Z7606,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z901,(R Z4695 u56 56),Z901,Z901⟩,⟨(R Z1653 u80 80),(R Z5694 u56 56),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2518 113),(R Z6648 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3591,Z7726,Z3591,Z3591⟩⟩,⟨⟨Z1148,(R (R Z4998 u56 56) u76 76),Z1148,Z1148⟩,⟨Z1956,Z6084,Z1956,Z1956⟩,⟨Z2763,Z7120,Z2763,Z2763⟩,Z3820⟩⟩,⟨⟨⟨(R u103 (R u72 Z336 72) 103),Z4156,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1359,Z5253,Z1359,Z1359⟩,⟨Z2233,Z6398,Z2233,Z2233⟩,⟨Z3051,Z7514,Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4456 u56 56),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5527,Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z6540,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,Z7642,Z3375,Z3375⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4917 u56 56) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1723,Z5738,Z1723,Z1723⟩,⟨(R u113 Z2551 113),Z6685,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3649,(R Z7750 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z1191,(R Z5028 u76 76),Z1191,Z1191⟩,⟨(R u103 Z2016 103),Z6136,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7157 u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4055 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1232 84),Z5091,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u72 Z2071 72),Z6212,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2872,Z7271,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),Z4231,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,Z5302,Z1410,Z1410⟩,⟨(R Z2267 u60 60),Z6440,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u62 Z3169 62),Z7545,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z767,Z4535,Z767,Z767⟩,⟨(R u29 Z1555 29),(R Z5594 u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2469,Z6582,Z2469,Z2469⟩,⟨Z3500,(R Z7668 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4959 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z5846,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z6982,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3726,Z7789,Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4083 u76 76) u100 100),Z247,Z247⟩,⟨(R u29 Z1255 29),Z5141,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z6284,Z2159,Z2159⟩,⟨(R u113 Z2921 113),Z7337,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R Z4332 u100 100),(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u124 Z1446 124),(R Z5444 u100 100),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2321 109),(R Z6468 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,(R Z7581 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z796 16),Z4604,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1593 93),(R Z5643 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6620,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3563,Z7699,Z3563,Z3563⟩⟩,⟨⟨Z1124,(R (R Z4981 u76 76) u100 100),Z1124,Z1124⟩,⟨Z1925,Z6060,Z1925,Z1925⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7029,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,⟨Z3767,(R Z7825 u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z314,Z4122,Z314,Z314⟩,⟨Z1327,Z5211,Z1327,Z1327⟩,⟨Z2198,Z6372,Z2198,Z2198⟩,⟨Z2999,Z7396,Z2999,Z2999⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z4402,(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u93 Z1488 93),Z5494,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R Z6505 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3309 124),(R Z7615 u108 108),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u84 Z920 84),(R Z4718 u56 56),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1657 u80 80),(R Z5712 u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2523 49),Z6654,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,(R Z7734 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z1154,(R Z5005 u76 76),Z1154,Z1154⟩,⟨Z1967,Z6096,Z1967,Z1967⟩,⟨Z2773,(R Z7130 u108 108),Z2773,Z2773⟩,Z3830⟩⟩,⟨⟨⟨(R u103 Z346 103),(R Z4175 u56 56),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1364,Z5261,Z1364,Z1364⟩,⟨(R Z2237 u108 108),Z6408,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3083 124),Z7523,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4478,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5537,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2411 109),Z6546,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3388,Z7646,Z3388,Z3388⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z4924 u76 76),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1736,Z5746,Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z6700,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3675,Z7754,Z3675,Z3675⟩⟩,⟨⟨Z1196,(R Z5042 u76 76),Z1196,Z1196⟩,⟨(R u103 Z2025 103),(R Z6144 u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2818,Z7207,Z2818,Z2818⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28256 ok28256)
