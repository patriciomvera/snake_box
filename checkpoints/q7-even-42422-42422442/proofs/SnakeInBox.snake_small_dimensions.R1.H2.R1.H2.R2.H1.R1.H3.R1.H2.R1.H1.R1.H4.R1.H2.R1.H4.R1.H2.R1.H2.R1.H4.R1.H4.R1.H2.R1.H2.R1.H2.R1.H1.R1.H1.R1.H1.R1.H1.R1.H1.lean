import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s39879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 127557845188696) (lf 57349)) (node (lf 1026919682631073957) (lf 8855247890182446678046) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4228243487) (lf 10403020812) (lf 4228243487) (lf 4228243487)) (node (lf 1594336947366314084) (lf 1044909887320358920) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 110512261177481) (lf 3375457) (lf 101159767834672) (lf 110512261177481)) (node (lf 15772016811) (lf 8265042157312772997160) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 85222218055702) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110461608) (lf 1152998479011119116) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 44533509398543) (lf 7084306408210998558736) (lf 130849266335814) (lf 44533509398543)) (node (lf 91882494649641645356941328) (lf 109962840309806) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 134704738771155) (lf 1071947981182058534) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129454063665) (lf 882786895388868628) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675913) (lf 7084306414808068325404) (lf 1543675913) (lf 1543675913)) (node (lf 9076653868811560468630) (lf 139650862661696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 1130531064315183192) (lf 1827037) (lf 1827037)) (node (lf 141304358953199) (lf 107763145932836) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 135256305746036) (lf 2483134469)) (node (lf 819750800968704134) (lf 109961766567966) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11806492703664705601592) (lf 137998105182220) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 9002893888271801679880) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3195245) (lf 129749620408368) (lf 13624270987)) (node (lf 846771849111306380) (lf 1376296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436432453) (lf 2056240) (lf 5436432453) (lf 5436432453)) (node (lf 132507057873069) (lf 9076473702282449567758) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731932296) (lf 6715398548333900709904) (lf 1099009158747635792) (lf 9731932296)) (node (lf 93091568025198314593337380) (lf 8265006135112823734324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 138004682096688) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 1153002877057892372) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 98966515908636) (lf 237595) (lf 237595)) (node (lf 105565532897460) (lf 123159664394326) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321749) (lf 630578717843881992) (lf 6510321749) (lf 6510321749)) (node (lf 141303419248833) (lf 127554489745446) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 7231952429390097743908) (lf 1006706695)) (node (lf 31339370061861) (lf 7822194198753371848744) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111478853765) (lf 1130511268139532302) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 78074720927756) (lf 7986815079) (lf 7986815079))) (node (node (lf 702640716170477700) (lf 3187075) (lf 8707746009480191049784) (lf 702640716170477700)) (node (lf 105015105872015) (lf 7896026213243641315372) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783528078) (lf 16846323828) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192090799) (lf 747675606690611214) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801187861) (lf 100065222246416) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 139650057355316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917878962176150) (lf 138001863196740) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 134706416484532) (lf 7231862349700968775702) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 846763051944411276) (lf 117658213859356) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564851) (lf 1130480481410842632) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 6789077433839769534472) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 12348604472) (lf 3514795) (lf 3514795)))) (node (node (node (lf 747680011046158471) (lf 3539277) (lf 828753596270444582) (lf 747680011046158471)) (node (lf 101716168319113) (lf 7822230227550390878248) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 882790749048438804) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 9395896332) (lf 1908841) (lf 1908841))) (node (node (lf 10671497359) (lf 8855139796094808195088) (lf 9445705844422462865464) (lf 10671497359)) (node (lf 35737416622097) (lf 139649520484396) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430134419) (lf 1062939682415673380) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 91269397528596) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691241495) (lf 131951059927056) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441764553) (lf 138004547862598) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805189939383) (lf 7969822184643240591382) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 92369580261406) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 137997836664840) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450695256) (lf 135249057988616) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3522833) (lf 135253084520516) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 135254426697816) (lf 1138821)) (node (lf 1368103) (lf 7084369466302363254814) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 1130493675819008012) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 1152996279987863560) (lf 1925351) (lf 1925351))) (node (node (lf 900812293645844612) (lf 3490145) (lf 1062950674377408560) (lf 900812293645844612)) (node (lf 59926672416805) (lf 9371846801737359360040) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 1044920335768289302) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 882782498147827724) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398537) (lf 92368640737296) (lf 1062977062656868422) (lf 44533509398537)) (node (lf 12148170899) (lf 117659421818926) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237829) (lf 101165472088112) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303419363565) (lf 1044916484390125588) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5972877321) (lf 9371702679952213475356) (lf 5972877321) (lf 5972877321)) (node (lf 35737953558569) (lf 9371909869724328706120) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 1130538760896692312) (lf 1810587) (lf 1810587)) (node (lf 9445881521099734106334) (lf 127554355527716) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 6789149506826970382372) (lf 9463472261)) (node (lf 1035927981531652230) (lf 117658348077086) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 141300197744825) (lf 1062934733606715404) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 1062924286098456584) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 3285391) (lf 130849266335792) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 7379481350381815316524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436383245) (lf 1269830) (lf 5436383245) (lf 5436383245)) (node (lf 1080994218402152620) (lf 107761669537806) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10134659219) (lf 8855220860888101011472) (lf 9445795942803289505896) (lf 10134659219)) (node (lf 134702591025331) (lf 7896107282434980642868) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426915254343) (lf 101165472202808) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 10066722838) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 100066027552796) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 1753174) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 6051171642093026263048) (lf 6241820701) (lf 6241820701)) (node (lf 1157564758318907584) (lf 12348489776) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 8707745998485074772004) (lf 1543626759)) (node (lf 57728185999397) (lf 94569274638376) (lf 57728185999397) (lf 57728185999397)) (node (lf 116561655931012) (lf 1044920335231418382) (lf 116561655931012) (lf 116561655931012)) (node (lf 7449927751) (lf 666609716033650700) (lf 7449927751) (lf 7449927751))) (node (node (lf 774704907479523460) (lf 3383707) (lf 1062950674377523256) (lf 774704907479523460)) (node (lf 1071961176664260774) (lf 7896071249239915102252) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7584096337) (lf 17181925504) (lf 7584096337) (lf 7584096337)) (node (lf 17114734831) (lf 8707691943194918322190) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516339626117) (lf 8855301925681393827856) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 1044942876092203076) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 7231871356900223533078) (lf 2023543) (lf 2023543))) (node (node (lf 8117414155484147122316) (lf 131951865233436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466523) (lf 1130485978969063432) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 90169080578056) (lf 1827031) (lf 1827031)) (node (lf 3227913) (lf 129754720993336) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1140924421) (lf 3293521) (lf 882796791798988838) (lf 1140924421)) (node (lf 828755251310133384) (lf 7084369471799921393704) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453641) (lf 85222083919892) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 130851279847436) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745222795) (lf 6198817656675055681552) (lf 1062957271447289924) (lf 11745222795)) (node (lf 26941055115281) (lf 98967723868206) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327403610195) (lf 91269867372582) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129856913457) (lf 9932685332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488019) (lf 139647641436176) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 8265096213702441074752) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687700) (lf 138005219033158) (lf 123159866687700) (lf 123159866687700)) (node (lf 1112522164304265398) (lf 82468741365782) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10773348923201055662084) (lf 7084324430306089467934) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953559197) (lf 1044920334828765192) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490649) (lf 8707601867903835865096) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375385) (lf 15570108486) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 134155988795496) (lf 1204363)) (node (lf 10847144912192706764806) (lf 100066161770526) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12819292319) (lf 137998104920076) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 7969822176946659196936) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3195235) (lf 107756837699632) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 117659019165736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127556839309448) (lf 11006148635) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906726059) (lf 972854491232206860) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605750792) (lf 6641602564839673528336) (lf 1153040260453302352) (lf 10035389090457605750792)) (node (lf 16308920467) (lf 1425454) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 10402447408) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837160) (lf 7969822183543728963604) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5973155861) (lf 9371720694350722990108) (lf 5973155861) (lf 5973155861)) (node (lf 4362543157) (lf 139651399532616) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 1130538761970434152) (lf 1826971) (lf 1826971)) (node (lf 2105473) (lf 135250937036836) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 8560036937906308562980) (lf 10000375941)) (node (lf 22542605918217) (lf 131951999451166) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151800) (lf 1098963530625744908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 1062924286098538504) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720907) (lf 3482023) (lf 1062977062656868400) (lf 86321394720907)) (node (lf 34637904994343) (lf 95669054717996) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124504285802479628) (lf 1007696) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1957999) (lf 129751902421006) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 7084360451406527102992) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 8855401024664405458996) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1130522266074546232) (lf 52232641372183) (lf 52232641372183)) (node (lf 64329148440629) (lf 10066984982) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 131956428636256) (lf 516139) (lf 516139)) (node (lf 14832803997) (lf 81372987424776) (lf 14832803997) (lf 14832803997)) (node (lf 3187075) (lf 14496235568) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764917767) (lf 3162439) (lf 8707908128071660404772) (lf 4764917767)) (node (lf 57727649128457) (lf 7379481348182792060968) (lf 57727649128457) (lf 57727649128457)) (node (lf 1468229559387750471) (lf 9933119508) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 6912794663) (lf 6124994649384040972300) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448981879765196806) (lf 3506559) (lf 972878680488017976) (lf 9961448981879765196806)) (node (lf 8781505959233624260750) (lf 7896107278036934131756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192721) (lf 1130504672546062372) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485231) (lf 1152999578523009038) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 810733704834072708) (lf 8855337954478412857360) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633159703) (lf 8855401025763917086774) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 1130537660042870852) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086116386258998) (lf 82468070096918) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10551960982613777399830) (lf 139648446742556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056347) (lf 1130493675550572552) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 107761266884616) (lf 1826975) (lf 1826975)) (node (lf 3490059) (lf 140749837434936) (lf 3490059) (lf 3490059)))) (node (node (node (lf 4899282953) (lf 3359063) (lf 1044926379995037734) (lf 4899282953)) (node (lf 1044936279962468488) (lf 100066832859176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852101) (lf 1130534358286712852) (lf 48933703852101) (lf 48933703852101)) (node (lf 132506789404873) (lf 6125057699778824273932) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745353871) (lf 7084261372214724771856) (lf 1062957271447371844) (lf 11745353871)) (node (lf 62125695672337) (lf 100067235512366) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972254741) (lf 91269867552806) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084186217) (lf 129752305074196) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118208171532423) (lf 6715326497336932417564) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015642742935) (lf 8265105220901695832128) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 127553751547984) (lf 778333) (lf 778333)) (node (lf 1040507) (lf 1071939182068891670) (lf 1040507) (lf 1040507))) (node (node (lf 95119098552453) (lf 94568603549726) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 1130534357481406472) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 7969741112153366380552) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375389) (lf 17180917830) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1409359877) (lf 3309863) (lf 135255768875116) (lf 1409359877)) (node (lf 127005338443943) (lf 105563719991326) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325151) (lf 1130511268005314572) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 882780299124572168) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3228009) (lf 1062957271447273520) (lf 9597722763)) (node (lf 103915460010125) (lf 9371954888128416448552) (lf 103915460010125) (lf 103915460010125)) (node (lf 876619) (lf 11141341222) (lf 876619) (lf 876619)) (node (lf 9224444023324234301610) (lf 1152998479011381260) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724123619464) (lf 8855211853688846254096) (lf 1153049056546455632) (lf 79724123619464)) (node (lf 31339638464533) (lf 100067638165556) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 138003205521456) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753663525096) (lf 81369229738004) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1261056277933637652) (lf 95667980976156) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 101717107974313) (lf 131955623329876) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 1130538762373087342) (lf 2056395) (lf 2056395)) (node (lf 70926084087873) (lf 107763280150566) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 90164651491364) (lf 13221666949)) (node (lf 57727649128487) (lf 139648580960286) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 10403037198) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1152996279988125704) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743109) (lf 3252619) (lf 1099008059235991600) (lf 95117487743109)) (node (lf 25841409253391) (lf 7379508371979579588652) (lf 25841409253391) (lf 25841409253391)) (node (lf 14899822734) (lf 16846225512) (lf 14899822734) (lf 14899822734)) (node (lf 13503584177088541573166) (lf 6789140487533087719438) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1946329107) (lf 98965710602256) (lf 1946329107) (lf 1946329107)) (node (lf 134702859460757) (lf 131953475846196) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748119) (lf 1130534360702631992) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706483601589) (lf 130851950936086) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020038606860) (lf 8855392004271011168284) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548467) (lf 139654083887216) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 666607517010395144) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 16375513136) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 1044926379994775590) (lf 11208302727)) (node (lf 128104447402149) (lf 9371729708147047514152) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468229559387742214) (lf 1130494775867523092) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577847527) (lf 9395634188) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365063) (lf 6346382602065745772560) (lf 1098979471933440056) (lf 87420906365063)) (node (lf 62125695688749) (lf 123156845821996) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150867) (lf 137999715713060) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 6789077440436839301140) (lf 16040911023) (lf 16040911023))) (node (node (lf 7822230220957683957892) (lf 116557896908816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407757334) (lf 123157516910646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 16844980294) (lf 6510288981) (lf 6510288981)) (node (lf 140204310421687) (lf 1071939182068629526) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 999886538786652302) (lf 7379454321087469649950) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 137997836484616) (lf 4362575917) (lf 4362575917)) (node (lf 53332555800657) (lf 127552476479496) (lf 53332555800657) (lf 53332555800657)) (node (lf 3408145) (lf 127556503011396) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110512261111943) (lf 3440987) (lf 8560262118987189125158) (lf 110512261111943)) (node (lf 11745468587) (lf 105564391079976) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 10067337238) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789388457) (lf 882782497342357516) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 26939175854093) (lf 6346436645261274316816) (lf 8560262135479863541828) (lf 26939175854093)) (node (lf 62126769446929) (lf 7896071250339426730030) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632852) (lf 1130522264866586662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084186161) (lf 738671705970737172) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 963857191810515078) (lf 86871887822876) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653869361651925158) (lf 9371909865326282195008) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007711) (lf 134150821412944) (lf 1007711) (lf 1007711)) (node (lf 2089087) (lf 8781713111068560949270) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 8855220868584682405918) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523358271) (lf 1130484879725854732) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 882780298319101960) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 15972810832) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 129756868477016) (lf 90117)) (node (lf 1026915284316102788) (lf 98966650126366) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8523341871) (lf 9396248588) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 1062924286098276360) (lf 1892581) (lf 1892581))) (node (node (lf 756683911430455428) (lf 3408225) (lf 101160438923312) (lf 756683911430455428)) (node (lf 1053937981860438154) (lf 8855337967672552390696) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57730333745161) (lf 137998776188950) (lf 57730333745161) (lf 57730333745161)) (node (lf 1049465172316979368) (lf 7231952416195958210572) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 26939175837705) (lf 7379454313390888255504) (lf 134148203872326) (lf 26939175837705)) (node (lf 3691421747) (lf 109962840309806) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 1130534359494672422) (lf 119311307530389) (lf 119311307530389)) (node (lf 70926083956785) (lf 81368558469140) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 3825393685) (lf 7822176177757792567324) (lf 3825393685) (lf 3825393685)) (node (lf 1515577) (lf 139650862661696) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1130533263338471512) (lf 1810643) (lf 1810643)) (node (lf 141304358953151) (lf 11006427172) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 2483200005) (lf 3211569) (lf 140753863966836) (lf 2483200005)) (node (lf 1035927981531660455) (lf 109961766567966) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11806492703664705601584) (lf 1130522263121756172) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7852564517) (lf 74772159971336) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3162479) (lf 118753162035248) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 139649252048936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436432397) (lf 16845832248) (lf 5436432397) (lf 5436432397)) (node (lf 132507057823917) (lf 90169483231246) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 7084333429808762830864) (lf 1153052355081388112) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 8855301945472603127860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 138005084799024) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 9445705824631253565460) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 9371756723147742019612) (lf 253979) (lf 253979)) (node (lf 101717040857256) (lf 131955757547606) (lf 101717040857256) (lf 101717040857256)) (node (lf 794717) (lf 630578719991365640) (lf 794717) (lf 794717)) (node (lf 141304291786976) (lf 129753513033766) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 828752496087728164) (lf 1543577607)) (node (lf 26940786647049) (lf 8264916056523206393896) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907571875973) (lf 85221681184782) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274567) (lf 81373255860236) (lf 7047274567) (lf 7047274567))) (node (node (lf 774698310208405636) (lf 3219847) (lf 9445615772429915291704) (lf 774698310208405636)) (node (lf 131404458746023) (lf 100067101294636) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223433) (lf 16510050422) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735783) (lf 828740400520232974) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516339626131) (lf 9371765723749927010320) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 139650057355316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 107762542051396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 738672806958759958) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990878240020267148) (lf 117658213859356) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564843) (lf 698136016694919176) (lf 1564843) (lf 1564843)) (node (lf 1843423) (lf 675614716265152520) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 12348686392) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3178833) (lf 8560118003799113007142) (lf 1122313)) (node (lf 128105521160357) (lf 8264952085320225423400) (lf 128105521160357) (lf 128105521160357)) (node (lf 40136939708425) (lf 1130511268542185492) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 118756651761676) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745239183) (lf 85771570872336) (lf 8707908139066776682552) (lf 11745239183)) (node (lf 62126769446959) (lf 7896017207143898185774) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309182611) (lf 1130533259848810532) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 9932505108) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838725143) (lf 131951059927056) (lf 5838725143) (lf 5838725143)) (node (lf 105015777091735) (lf 7896107289032050409536) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509769) (lf 130852286480454) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050111280365782) (lf 9076626829067826954262) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 29140078370853) (lf 9371702681051725103134) (lf 29140078370853) (lf 29140078370853)) (node (lf 11658630518499183001628) (lf 85221278613512) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 12987084341976450695248) (lf 140746616209416) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3358995) (lf 140750642741316) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 140751984918616) (lf 1204357)) (node (lf 30239724216359) (lf 7379517371482252951582) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575583) (lf 747682759690207244) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 7231952413996934955016) (lf 1990887) (lf 1990887))) (node (node (lf 900812294115631238) (lf 3514795) (lf 1071957873766367280) (lf 900812294115631238)) (node (lf 59926672416781) (lf 116559507521576) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906121) (lf 1130533258909286422) (lf 128107668906121) (lf 128107668906121)) (node (lf 7181262891) (lf 8707745985290935238668) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035244958226898321416) (lf 92368640737296) (lf 1099008059235991622) (lf 10035244958226898321416)) (node (lf 16308936883) (lf 9371909855430677545006) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 138001057775664) (lf 134705007239381) (lf 134705007239381)) (node (lf 141303419363561) (lf 1062930883168043028) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5973155863) (lf 6641602571436743295004) (lf 5973155863) (lf 5973155863)) (node (lf 4362543159) (lf 123158724870216) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 1130533264412213352) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 129753378816036) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 7231871364596804927524) (lf 10000343173)) (node (lf 1384489) (lf 117658348077086) (lf 1384489) (lf 1384489)) (node (lf 141300197728441) (lf 1130533258238197772) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 1098953083654291464) (lf 15638241477) (lf 15638241477))) (node (node (lf 1946296333) (lf 3309935) (lf 134148203872304) (lf 1946296333)) (node (lf 1062952877763625100) (lf 8264925065921484406828) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7315529741) (lf 2056262) (lf 7315529741) (lf 7315529741)) (node (lf 131957302050988) (lf 9530032142) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 12013707411) (lf 95667175669776) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 109963242962996) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 138001057890360) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 101165136543766) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302683) (lf 9371765730346996776988) (lf 1302683) (lf 1302683)) (node (lf 499763) (lf 139652339056726) (lf 499763) (lf 499763)) (node (lf 761885) (lf 6124958618387998687240) (lf 761885) (lf 761885)) (node (lf 1157564758318907584) (lf 13153894448) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 972867685371658276) (lf 2617368583)) (node (lf 57727112224777) (lf 9371720700947792756776) (lf 57727112224777) (lf 57727112224777)) (node (lf 125357748953220) (lf 1130534357884059662) (lf 125357748953220) (lf 125357748953220)) (node (lf 7449927719) (lf 8707529812508821061644) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3408255) (lf 1098979471933358136) (lf 1171471)) (node (lf 1071952929991475342) (lf 8855301941074556616748) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223377) (lf 747687708499165220) (lf 6510223377) (lf 6510223377)) (node (lf 140203907735727) (lf 882783597659455502) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108525670533) (lf 105562780467216) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 1130531062973005892) (lf 1777753) (lf 1777753)) (node (lf 69826975162423) (lf 747680006884605974) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1302559) (lf 9372026939125384740892) (lf 1302559) (lf 1302559)) (node (lf 2056371) (lf 10402988040) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 91268592222216) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 130854232637496) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2751602697) (lf 3375445) (lf 91264834388006) (lf 2751602697)) (node (lf 1044936279962468516) (lf 7379517376979811090472) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745223) (lf 137998642053140) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 134149814779916) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938911367) (lf 6346391609265000529936) (lf 1098986069003124804) (lf 96217938911367)) (node (lf 62125695672361) (lf 9371756733043346669614) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327135158341) (lf 137999849750566) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926084202577) (lf 9932767252) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 118208171532435) (lf 139647641436176) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 8855392024062220468288) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374647496) (lf 140754333728838) (lf 119311374647496) (lf 119311374647496)) (node (lf 1144050110474928310) (lf 972859988790345750) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10773348927599102173188) (lf 7379472335485979164702) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12685058221) (lf 1130531058946473992) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474265) (lf 747672308155727880) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408153) (lf 15838576710) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 80273610948740) (lf 3162407) (lf 135255500439656) (lf 80273610948740)) (node (lf 10847144912193109417990) (lf 9371765731446508404766) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 17114325175) (lf 828747552983023628) (lf 17114325175) (lf 17114325175)) (node (lf 7315726437) (lf 8560117987306438590472) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033287691) (lf 3309923) (lf 107757508788272) (lf 5033287691)) (node (lf 95119232770189) (lf 117659019165736) (lf 95119232770189) (lf 95119232770189)) (node (lf 127557845983368) (lf 11007123492) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040943819) (lf 1044912086343876620) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605734408) (lf 7084324422609508073488) (lf 1062977062656868432) (lf 10035389090457605734408)) (node (lf 1089971177462849682) (lf 139649654702126) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704738771093) (lf 16844898352) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507124990184) (lf 9445561709443177447444) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5973155849) (lf 7895990175650529263644) (lf 5973155849) (lf 5973155849)) (node (lf 3825639465) (lf 117661971955796) (lf 3825639465) (lf 3825639465)) (node (lf 1728715) (lf 1130534364192292972) (lf 1728715) (lf 1728715)) (node (lf 70927023743073) (lf 140748495257636) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 8707610890496253411364) (lf 11074117765)) (node (lf 57727112241189) (lf 9372026940224896368670) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441922748) (lf 1130537656284774412) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 1071931485487497224) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743115) (lf 3195253) (lf 1071984262045827120) (lf 95117487743115)) (node (lf 26941189316623) (lf 9371729710346070769708) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040681615) (lf 2056272) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574767) (lf 135249460641806) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161436819) (lf 7822230214356251344912) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025317) (lf 117659824472116) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 1044936279022436408) (lf 65426780905495) (lf 65426780905495)) (node (lf 64328208916533) (lf 118757322850326) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10478020865789331144716) (lf 9371810766343270563868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 417835) (lf 1835104) (lf 417835) (lf 417835)) (node (lf 123160135106716) (lf 666607514862911496) (lf 123160135106716) (lf 123160135106716)) (node (lf 3195139) (lf 15570108464) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 828753594659766310) (lf 4765048839)) (node (lf 57728185999369) (lf 8264925063722461151272) (lf 57728185999369) (lf 57728185999369)) (node (lf 1468220762355195910) (lf 16845537300) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040927463) (lf 675616915288408076) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 3539327) (lf 1044936275599687736) (lf 87420906365067)) (node (lf 26941189365801) (lf 109962706092076) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396716473473078722576) (lf 882795697320525860) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040943791) (lf 8707908115977032499214) (lf 16040943791) (lf 16040943791))) (node (node (lf 954848892909928580) (lf 109960827043856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93694038668630720082395158) (lf 117659958689846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288983) (lf 1130538759554515012) (lf 6510288983) (lf 6510288983)) (node (lf 13798700558169410289718) (lf 82468741185558) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551960982613777399822) (lf 6346436652957855711262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227824150015983770) (lf 747682759421771784) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 9127378952) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 13153910852) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 1062940778772955174) (lf 79791760605864921497911300)) (node (lf 1044936279962452104) (lf 100066832859176) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874309) (lf 1130537656821645332) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 738667307924226060) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 6420178585566483398790) (lf 86871082516496) (lf 1071964470836330564) (lf 6420178585566483398790)) (node (lf 35737416572945) (lf 100067235512366) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327672045637) (lf 137999849930790) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129722695761) (lf 134150351650836) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782210711) (lf 7084261378811794538524) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 8855401031261475225664) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 138004279394384) (lf 761939) (lf 761939)) (node (lf 2089211) (lf 1107967979624726550) (lf 2089211) (lf 2089211))) (node (node (lf 125905692598437) (lf 9371720695450234617886) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592311) (lf 1130537656016338952) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 8707610875103090622472) (lf 140752589668572) (lf 140752589668572)) (node (lf 3391773) (lf 14496235600) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 2483101701) (lf 3326247) (lf 140753327095916) (lf 2483101701)) (node (lf 100616656707719) (lf 105563719991326) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581121) (lf 85221546967052) (lf 1581121) (lf 1581121)) (node (lf 7852630117) (lf 7969876220142187741192) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3260777) (lf 1071964470836232240) (lf 11476770955)) (node (lf 130304812884133) (lf 131952670539816) (lf 130304812884133) (lf 130304812884133)) (node (lf 614411) (lf 16845684774) (lf 614411) (lf 614411)) (node (lf 1941613) (lf 666610813397794830) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 94567664025616) (lf 1071986461069115472) (lf 79724123619464)) (node (lf 64325255864357) (lf 100067638165556) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 127553751547952) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 972858889278717972) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832359645192) (lf 9371729701549977747484) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 106115288719529) (lf 1736788) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 1130538762775740532) (lf 1663131) (lf 1663131)) (node (lf 141304358904033) (lf 11140644902) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 972867685371478052) (lf 13221798021)) (node (lf 31338833174537) (lf 6420241649148895789096) (lf 31338833174537) (lf 31338833174537)) (node (lf 5704851525) (lf 16845488142) (lf 5704851525) (lf 5704851525)) (node (lf 9003074085041038983332) (lf 8560262102494514708488) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293082253) (lf 3277175) (lf 1153051255569743920) (lf 95118293082253)) (node (lf 96218744414351) (lf 98967589650476) (lf 96218744414351) (lf 96218744414351)) (node (lf 15973564558) (lf 15838961772) (lf 15973564558) (lf 15973564558)) (node (lf 13503584177088541540398) (lf 7231862345302922264590) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 3557007381) (lf 9371756716550672252944) (lf 3557007381) (lf 3557007381)) (node (lf 134702322458773) (lf 131953475846196) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 1130537659237564472) (lf 122610110881943) (lf 122610110881943)) (node (lf 134705544077493) (lf 135249997512726) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 85837127663780156267462668) (lf 116558702215196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548459) (lf 139654083887216) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 7969660047360073564168) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 16509747248) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 1062940778772693030) (lf 10134610055)) (node (lf 101716168335497) (lf 6715425583125804515368) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 85222083657748) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 101164465455116) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 6641530507245635469328) (lf 1107986671322398776) (lf 96216999387271)) (node (lf 35737416622121) (lf 131952938975276) (lf 35737416622121) (lf 35737416622121)) (node (lf 16309199059) (lf 1130522264732368932) (lf 16309199059) (lf 16309199059)) (node (lf 17114718383) (lf 675621313334919188) (lf 17114718383) (lf 17114718383))) (node (node (lf 954862087519248516) (lf 9371900831738748370960) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101717107957927) (lf 131953610063926) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 138003205521478) (lf 5973385289) (lf 5973385289)) (node (lf 140204310323415) (lf 1107967979624464406) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 999903581552459926) (lf 7822176178857304195102) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 1130504670667014152) (lf 4362575901) (lf 4362575901)) (node (lf 70925010280529) (lf 129751499767816) (lf 70925010280529) (lf 70925010280529)) (node (lf 3440913) (lf 129755526299716) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92918464454789) (lf 3473755) (lf 8707908129171172032550) (lf 92918464454789)) (node (lf 11611234443) (lf 105564391079976) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 16845553686) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 76971183046668) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361898509) (lf 6420223621556246741008) (lf 118753162035270) (lf 44531361898509)) (node (lf 91882494649641645491191848) (lf 8855301942174068244526) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 102762974708232082422267924) (lf 1044926383417786406) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722499121) (lf 7231871355800711905300) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 963870386419851410) (lf 9371657643955939688476) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651925142) (lf 123158187999296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778267) (lf 138005084799056) (lf 778267) (lf 778267)) (node (lf 115457138711704186634616894) (lf 91270471270436) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125906229502117) (lf 95668115193886) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 698140415009931276) (lf 4228309039) (lf 4228309039)) (node (lf 876647) (lf 74771488702472) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 16375513168) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3522847) (lf 130856380121176) (lf 1161938600137375748)) (node (lf 1026919682362613892) (lf 98966650126366) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8523341855) (lf 16845471756) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 1071931485487235080) (lf 1925349) (lf 1925349))) (node (node (lf 900799099506311300) (lf 3440993) (lf 972878680487821360) (lf 900799099506311300)) (node (lf 1417261) (lf 109962437656616) (lf 1417261) (lf 1417261)) (node (lf 128107668906181) (lf 85222218137622) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110232232) (lf 828739302619283468) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 44531361882121) (lf 7822176171160722800656) (lf 135247849717830) (lf 44531361882121)) (node (lf 7717969971) (lf 116559910174766) (lf 7717969971) (lf 7717969971)) (node (lf 134704470319301) (lf 1130537658029604902) (lf 134704470319301) (lf 134704470319301)) (node (lf 111225898279995991998988336) (lf 81369229557780) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5972877333) (lf 92369446043676) (lf 5972877333) (lf 5972877333)) (node (lf 35737953558581) (lf 116561655005256) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 1130534362850115672) (lf 1810635) (lf 1810635)) (node (lf 141304358887615) (lf 11006509092) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630683653) (lf 3244337) (lf 140753998184566) (lf 4630683653)) (node (lf 1035923583082487942) (lf 116558836432926) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11806492703664705568816) (lf 1044920335097200652) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 6778560549) (lf 972852292208869384) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3211631) (lf 127550328799280) (lf 1155085)) (node (lf 1062944631225090188) (lf 139649252048936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5033730061) (lf 13154607172) (lf 5033730061) (lf 5033730061)) (node (lf 131957302051044) (lf 9529851918) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1543675923) (lf 7379481334988652527632) (lf 8781713156148537688168) (lf 1543675923)) (node (lf 101716973740197) (lf 105565196386356) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 138005219033136) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662515) (lf 90170020102166) (lf 16443662515) (lf 16443662515))) (node (node (lf 221203) (lf 7896026204447548293148) (lf 221203) (lf 221203)) (node (lf 105565532897448) (lf 131955757547606) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321693) (lf 5460875831733246869512) (lf 6510321693) (lf 6510321693)) (node (lf 141304291786944) (lf 135251071254566) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 8560118002699601379364) (lf 2617319431)) (node (lf 57727649128485) (lf 8855211866882985787432) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377182341) (lf 137998239318030) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274535) (lf 666609713886167052) (lf 7047274535) (lf 7047274535))) (node (node (lf 774704907479523466) (lf 3416479) (lf 101160439038008) (lf 774704907479523466)) (node (lf 131403384938639) (lf 100067101294636) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 16846340214) (lf 7583965257) (lf 7583965257)) (node (lf 16175194343) (lf 1062927584633159694) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670547) (lf 7379562399781945344016) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 7896071254737473241142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068054) (lf 138001863278660) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1103514964915290292) (lf 8560027923010472411158) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 990895282651873428) (lf 9371909845535072895004) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056383) (lf 1130481580922486792) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 7969669054559328321544) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 118759604551736) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1140924423) (lf 3211601) (lf 8707691956389057855526) (lf 1140924423)) (node (lf 128104447385737) (lf 98967321215016) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933703852103) (lf 85222083837972) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282160193960349040712) (lf 127552744914956) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911371) (lf 85771570872336) (lf 9445777902016500924472) (lf 96217938911371)) (node (lf 62125695688721) (lf 8855247898978539700270) (lf 62125695688721) (lf 62125695688721)) (node (lf 1089988771796639890) (lf 1130534359360454692) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129856946225) (lf 101165002326036) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838921751) (lf 9372026932528314974224) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 109964048269376) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493385) (lf 138004682096710) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050111280365750) (lf 9445561710542689075222) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10773132750418941878276) (lf 6420241643651337650206) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12953559221) (lf 137997836746760) (lf 12953559221) (lf 12953559221)) (node (lf 12987084341976450662480) (lf 738665108900970504) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3391763) (lf 655430) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 129757942218856) (lf 1138823)) (node (lf 10847144912193109426215) (lf 8855256897381701435422) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 17114341567) (lf 1130494775330652172) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 828737102924939272) (lf 1990891) (lf 1990891))) (node (node (lf 900812294115631236) (lf 3539297) (lf 1107986671322202160) (lf 900812294115631236)) (node (lf 59926403915789) (lf 116559507521576) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557845983428) (lf 1130534358420930582) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040960235) (lf 76971183226892) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389073414974177288) (lf 9371702673355143708688) (lf 1044953867785797712) (lf 10035389073414974177288)) (node (lf 12282388627) (lf 131953073193006) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 107762541953072) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419347177) (lf 828743699994705940) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825377289) (lf 94568469331996) (lf 3825377289) (lf 3825377289)) (node (lf 3825655849) (lf 131954818023496) (lf 3825655849) (lf 3825655849)) (node (lf 1827019) (lf 1071984265065775208) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 130852890460196) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 747687702794911780) (lf 11074084997)) (node (lf 26940786663461) (lf 9371909846634584522782) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115624304824) (lf 1071941932861472780) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 972852292208951304) (lf 15638241445) (lf 15638241445))) (node (node (lf 3020038157) (lf 3342703) (lf 135247849717808) (lf 3020038157)) (node (lf 1433647) (lf 8855220876281263800364) (lf 1433647) (lf 1433647)) (node (lf 7315431437) (lf 655387) (lf 7315431437) (lf 7315431437)) (node (lf 130307833233580) (lf 9530114062) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14161191059) (lf 95667175669776) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 116560312827956) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 101165472284728) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 107762206408726) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 7896071240443822080028) (lf 1269907) (lf 1269907)) (node (lf 1007677) (lf 139652339056726) (lf 1007677) (lf 1007677)) (node (lf 15101305045) (lf 639585917098639368) (lf 15101305045) (lf 15101305045)) (node (lf 141303352131776) (lf 573488) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 1044925280483328036) (lf 4764852231)) (node (lf 31339370061833) (lf 6715398561528040243240) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026937276696404100) (lf 1130538755930636302) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7986798663) (lf 82472767504396) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603766799) (lf 3441023) (lf 1107986671322316856) (lf 25840603766799)) (node (lf 1071961176664260750) (lf 105564659515436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583965201) (lf 90170355744804) (lf 7583965201) (lf 7583965201)) (node (lf 16175194287) (lf 78070694854670) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136348821) (lf 105562780467216) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508519) (lf 7896107283534492270646) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 1130533261996294212) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975031351) (lf 9076545764274534137878) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551816850382935736334) (lf 1277980) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1400987) (lf 16845438984) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 9127198728) (lf 14967038111) (lf 14967038111)) (node (lf 3326217) (lf 134152767569976) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899086345) (lf 3391829) (lf 1071947978161831974) (lf 4899086345)) (node (lf 1044928033423917192) (lf 7896026211044618059816) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933166964745) (lf 1044920335634071572) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960348811304) (lf 135249326424076) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10671480967) (lf 6420178585559972954128) (lf 972885277557784644) (lf 10671480967)) (node (lf 35737416605713) (lf 7084369475098456277038) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327672078421) (lf 1130504672680280102) (lf 64327672078421) (lf 64327672078421)) (node (lf 70926084202545) (lf 118757188632596) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 118209782145171) (lf 6198817663272125448220) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418983) (lf 116561118134336) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687688) (lf 118757658394704) (lf 123159866687688) (lf 123159866687688)) (node (lf 9372058511608756486326) (lf 1044917583902015510) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10773348927599370608644) (lf 8855211861385427648542) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12685058205) (lf 1130533257969762312) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942040) (lf 7231871349203642138632) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424537) (lf 16375513158) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1089541) (lf 3211559) (lf 140753058660456) (lf 1089541)) (node (lf 100617059377319) (lf 7896071241543333707806) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819226783) (lf 1130504670935449612) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 8707691939896383438856) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033517067) (lf 3178857) (lf 972885277557686320) (lf 5033517067)) (node (lf 130303739125925) (lf 9371909852132142661672) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296242312) (lf 11006861348) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943787) (lf 1062926485121794060) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 7379472327789397770256) (lf 1071984262045827152) (lf 79724190736521)) (node (lf 1482805) (lf 139649654702126) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 10402529328) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753663541484) (lf 882786896194338836) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1261038683465875464) (lf 8855220867485170778140) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362543145) (lf 9371909876321398472788) (lf 4362543145) (lf 4362543145)) (node (lf 2056403) (lf 1130537662727225452) (lf 2056403) (lf 2056403)) (node (lf 70927023743041) (lf 11140464678) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 828752495148138532) (lf 13221601413)) (node (lf 31339370061863) (lf 1294366) (lf 31339370061863) (lf 31339370061863)) (node (lf 140750441922744) (lf 1107970729880502284) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 1098953083654373384) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049483) (lf 3277173) (lf 1099005860212703280) (lf 95118293049483)) (node (lf 61026184060967) (lf 6715425585324827770924) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040845455) (lf 16846094424) (lf 16040845455) (lf 16040845455)) (node (lf 13503584177088541573222) (lf 6125057700878335901710) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7748434236364146507923) (lf 8855247882485865283600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 9371909858729212428340) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1130531062167699512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1675403390463279156) (lf 127553416003606) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 10478164980977407000588) (lf 7822320292945868685340) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124558540946620442) (lf 139653010145376) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 6789068426640514777096) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 15838576688) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 882796790993518630) (lf 9597689991)) (node (lf 101716168335525) (lf 95668786282536) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468229558448218118) (lf 738675560972320788) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16577798375) (lf 90169349013516) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387275) (lf 5829873768000938803216) (lf 1062950674377605176) (lf 96216999387275)) (node (lf 35737416622125) (lf 9371846803936382615596) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 1130511269615927332) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 9003074035555431710734) (lf 17114718439) (lf 17114718439))) (node (node (lf 954862087519248530) (lf 109960827043856) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401673) (lf 1153059506470518852) (lf 5973401673) (lf 5973401673)) (node (lf 13798732086115580952630) (lf 1044917583901753366) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 105014031999119) (lf 6420223629252828135454) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 1130494775062216712) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 9127460872) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 13153992772) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92918464454791) (lf 3359067) (lf 1107976775717748774) (lf 92918464454791)) (node (lf 1400875) (lf 7379562412976084877352) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1130538756333289492) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608430249) (lf 8707601870102859120652) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1187857) (lf 86871082516496) (lf 1098986069003206724) (lf 1187857)) (node (lf 62126769446953) (lf 9371765740242601426990) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 91269867634726) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 135249863294996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 118209782145159) (lf 8855148809891132719132) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968320663) (lf 117660629778496) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 138004547862608) (lf 761931) (lf 761931)) (node (lf 2056435) (lf 9445705825730765193238) (lf 2056435) (lf 2056435))) (node (node (lf 99517145063557) (lf 6715398556030482104350) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 1130538755527983112) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668568) (lf 9445480638052814864392) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440925) (lf 15570108496) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 4630585349) (lf 3391789) (lf 134156391448686) (lf 4630585349)) (node (lf 100617059360903) (lf 9371810767442782191646) (lf 100617059360903) (lf 100617059360903)) (node (lf 70922862534705) (lf 137998105100300) (lf 70922862534705) (lf 70922862534705)) (node (lf 7315693637) (lf 8560172030501967134728) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3309929) (lf 5369282608) (lf 13624254603)) (node (lf 130303739076749) (lf 131952670539816) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 1269808) (lf 1925323) (lf 1925323)) (node (lf 7584194605) (lf 666610815545278478) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731948684) (lf 94567664025616) (lf 1099008059235991632) (lf 9731948684)) (node (lf 64325255864341) (lf 9371765743541136310324) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 138004279394352) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913395) (lf 1044916484390387732) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261056277933637640) (lf 7379508363183486566428) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115288703145) (lf 139652204838996) (lf 106115288703145) (lf 106115288703145)) (node (lf 9224371956932425629850) (lf 76974940848136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358904001) (lf 11140726822) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 1044925280483147812) (lf 7231862348606289805445)) (node (lf 57728185999399) (lf 7084324435803647606824) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940565910847266820) (lf 137998239137806) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892455) (lf 9445705818034183798792) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3309943) (lf 882806687403638840) (lf 95118293049477)) (node (lf 131403384971431) (lf 98967589650476) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783528078) (lf 16846258284) (lf 130856783528078) (lf 130856783528078)) (node (lf 140203907735787) (lf 738668408912248846) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5704491029) (lf 7084369458605781860368) (lf 5704491029) (lf 5704491029)) (node (lf 6936804533563976614036) (lf 9372026952319524274228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1130538758749208632) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706416615636) (lf 140747555733526) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 103914386137229) (lf 116558702215196) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548443) (lf 2080894) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 9445399573259522048008) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 17180917808) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 1153012772662280230) (lf 11208351879)) (node (lf 128105521160359) (lf 7084360464600666636328) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 137998641790996) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 107761535320076) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 7379400270195359711248) (lf 1153022668267192376) (lf 9731956871)) (node (lf 26941189333009) (lf 1409068) (lf 26941189333009) (lf 26941189333009)) (node (lf 14295916691) (lf 1044925283906158628) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 7969669061156398088212) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1237015) (lf 117657408552976) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 1490998) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288969) (lf 127553751547974) (lf 6510288969) (lf 6510288969)) (node (lf 140204310323383) (lf 828744799506333718) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 999903581552459918) (lf 8264898036627138740254) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 882790748243132424) (lf 4094074925) (lf 4094074925)) (node (lf 106390194929471084095537232) (lf 130851011411976) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3457297) (lf 130855037943876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110510650499205) (lf 3539291) (lf 9445777892120896274470) (lf 110510650499205)) (node (lf 15772000427) (lf 7822320299542938452008) (lf 15772000427) (lf 15772000427)) (node (lf 57730333810761) (lf 85222217875478) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789159081) (lf 1062926485121531916) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854089) (lf 6641584550441164013584) (lf 127550328799302) (lf 26939175854089)) (node (lf 91882494582086001678942224) (lf 105564793733166) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 102762974726248130400518164) (lf 1130531060959739942) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926084153425) (lf 8707610881700160389140) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 963870385950048390) (lf 6420223628153316507676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 131954281152576) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 138005219033168) (lf 680011) (lf 680011)) (node (lf 115457138711704186097745982) (lf 11006246948) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 125906229436549) (lf 95668115193886) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228309023) (lf 1130485979237498892) (lf 4228309023) (lf 4228309023)) (node (lf 942183) (lf 74772159791112) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 16509747280) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1106053) (lf 3178789) (lf 134154915053656) (lf 1106053)) (node (lf 1026919682631049348) (lf 9371756724247253647390) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575607) (lf 738675560435449868) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1107960283043069960) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 3473761) (lf 1044936275599491120) (lf 7379454313395251101828)) (node (lf 26941055082509) (lf 109962437656616) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 137998776270870) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992018976014504) (lf 8707691942095406694412) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 44533509398541) (lf 8855193839290336739344) (lf 1044953867785797702) (lf 44533509398541)) (node (lf 12282405043) (lf 117659421818926) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1153059504457252902) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 972858889278455828) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825393673) (lf 92369446043676) (lf 3825393673) (lf 3825393673)) (node (lf 3825655861) (lf 117661166649416) (lf 3825655861) (lf 3825655861)) (node (lf 2056413) (lf 1130537661385048152) (lf 2056413) (lf 2056413)) (node (lf 140204310388959) (lf 118758262374436) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 747687701318516772) (lf 4630814725)) (node (lf 1035927981128999046) (lf 8855401012569777553438) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 11806492703664571351088) (lf 1130531059214909452) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15906709733) (lf 1044909887320539144) (lf 15906709733) (lf 15906709733))) (node (node (lf 1946263563) (lf 3244399) (lf 129749620490288) (lf 1946263563)) (node (lf 1062952877763674252) (lf 7084333445201925619756) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7315529797) (lf 16845930564) (lf 7315529797) (lf 7315529797)) (node (lf 1080994218402152620) (lf 101164599672846) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 82814444134824463330082835) (lf 7895990169053459496976) (lf 9003074085033454960744) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 7822320306140008218676) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1130511270958104632) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 91269531746326) (lf 16577880275) (lf 16577880275))) (node (node (lf 221195) (lf 100066027552796) (lf 221195) (lf 221195)) (node (lf 105565532881064) (lf 9372026971011221946454) (lf 105565532881064) (lf 105565532881064)) (node (lf 761941) (lf 78074452492296) (lf 761941) (lf 761941)) (node (lf 141304291655872) (lf 140748629475366) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8707691955289546227748) (lf 4764803079)) (node (lf 31338833158153) (lf 94569274638376) (lf 31338833158153) (lf 31338833158153)) (node (lf 125358554284229) (lf 85221681266702) (lf 125358554284229) (lf 125358554284229)) (node (lf 7986864231) (lf 666609715362562060) (lf 7986864231) (lf 7986864231))) (node (node (lf 774704907278172292) (lf 3359103) (lf 972878680487936056) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 9371765739143089799212) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436416017) (lf 17181139072) (lf 5436416017) (lf 5436416017)) (node (lf 132507192058031) (lf 828740402130911246) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 7822284257551779889168) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 8855301946572114755638) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568621101206) (lf 1130522266879852612) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 134705476960436) (lf 747680004737122326) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 990895282651873420) (lf 131951865233436) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466539) (lf 1130484879457419272) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 9445408580458776805384) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 127555697705016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4899020807) (lf 3244369) (lf 9445561719338782097446) (lf 4899020807)) (node (lf 128105521160329) (lf 9371756729744811786280) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874311) (lf 137998641971220) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040680) (lf 129751768203276) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671480971) (lf 9371648630159615164432) (lf 107757508804676) (lf 10671480971)) (node (lf 35737416605737) (lf 98967723868206) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1130537657895387172) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 107762072190996) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47832447049751) (lf 1179664) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 7896161332227578953792) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905638600) (lf 138005084799046) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1144050111280234678) (lf 882787995705966614) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10773348927599370633253) (lf 6715389548831227346974) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12953559213) (lf 1130522262853320712) (lf 12953559213) (lf 12953559213)) (node (lf 12987084341976316444752) (lf 7969732104954111623176) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3424531) (lf 14496235590) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 130857453863016) (lf 1204359)) (node (lf 10847144907794660253702) (lf 100066161770526) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12819292335) (lf 85221546786828) (lf 12819292335) (lf 12819292335)) (node (lf 133056612319460) (lf 828737103596027912) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 1138699) (lf 3162467) (lf 1153022668266995760) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 8855401018067335692328) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118760746287240) (lf 1130538756467507222) (lf 118760746287240) (lf 118760746287240)) (node (lf 15906726091) (lf 1062926485121712140) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605750796) (lf 6420241635954756255760) (lf 1108004263508508752) (lf 10035389090457605750796)) (node (lf 16308953267) (lf 131953073193006) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 138001863180336) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153054011731837160) (lf 828743700665794580) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5972860937) (lf 94568469331996) (lf 5972860937) (lf 5972860937)) (node (lf 35737953542185) (lf 1638472) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 1130534363923857512) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 134151425392676) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 7969741127546529169444) (lf 13221568645)) (node (lf 31338833174565) (lf 131951999451166) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231151800) (lf 1130534357749841932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 1044909887320621064) (lf 16443613413) (lf 16443613413))) (node (node (lf 3020136461) (lf 3457393) (lf 140746078945328) (lf 3020136461)) (node (lf 26941189349415) (lf 95669054717996) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249052440094292082700) (lf 1269840) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 131957302001836) (lf 127552879132686) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 12013723795) (lf 9371729694952907980816) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 116560312827956) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 138001057972280) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 10066903062) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 105563585773596) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 131956428636256) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 5534689829625983565832) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 655408) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 8560262117887677497380) (lf 2617434119)) (node (lf 57728186064937) (lf 7084333443002902364200) (lf 57728186064937) (lf 57728186064937)) (node (lf 125358554259588) (lf 10403086356) (lf 125358554259588) (lf 125358554259588)) (node (lf 7986798631) (lf 6051207673089068548108) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448974183116652550) (lf 3473791) (lf 1153022668267110456) (lf 9961448974183116652550)) (node (lf 1071961176664227982) (lf 105564659515436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750363153) (lf 137999715532836) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 1044913185855504398) (lf 17114718443) (lf 17114718443))) (node (node (lf 117110136283269) (lf 9371810759746200797200) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508503) (lf 109963377180726) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401685) (lf 1098986071620747332) (lf 5973401685) (lf 5973401685)) (node (lf 13798732086116386390070) (lf 828744798566744086) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10551960965571011592206) (lf 139648446742556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056363) (lf 738675560167014408) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 101164197019656) (lf 2089183) (lf 2089183)) (node (lf 3358987) (lf 135252279214136) (lf 3358987) (lf 3358987)))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 972868784883367974) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 8264961092519480180776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259986953) (lf 1130533258775068692) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960214593576) (lf 140746884644876) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11745222791) (lf 6715326490739862650896) (lf 1044942872669454404) (lf 11745222791)) (node (lf 62126769446957) (lf 7896026214343152943150) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327403610181) (lf 1130511269750145062) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856716849) (lf 127553281785876) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985488007) (lf 6346391615862070296604) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 116561118134336) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866671304) (lf 138003205521488) (lf 123159866671304) (lf 123159866671304)) (node (lf 2056315) (lf 1062931982679932950) (lf 2056315) (lf 2056315))) (node (node (lf 99517413531813) (lf 94568603549726) (lf 99517413531813) (lf 99517413531813)) (node (lf 12684992669) (lf 1071941932593037320) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 747672310303211528) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490073) (lf 16509747270) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 872488965) (lf 3227943) (lf 130857722298476) (lf 872488965)) (node (lf 96218610196615) (lf 8855301933377975222302) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114325167) (lf 882790748511567884) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 9445561702846107680776) (lf 7047258181) (lf 7047258181))) (node (node (lf 80396297311661228071944203) (lf 3211625) (lf 1044942872669356080) (lf 80396297311661228071944203)) (node (lf 130303739125901) (lf 123156577386536) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 16845668388) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 1098955282677628940) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724123619464) (lf 7822194185559232315408) (lf 1099005860212703312) (lf 79724123619464)) (node (lf 64324987412517) (lf 7084369478396991160372) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 16844980272) (lf 121510330671253) (lf 121510330671253)) (node (lf 140753663541480) (lf 8707745989688981749780) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1261056275651919880) (lf 95667980976156) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115288719541) (lf 131955623329876) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 1130537662861443182) (lf 1728667) (lf 1728667)) (node (lf 70927023611969) (lf 101166210285606) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 882795691481890852) (lf 11074183301)) (node (lf 26940786663433) (lf 139648580960286) (lf 26940786663433) (lf 26940786663433)) (node (lf 140750441906360) (lf 1130538755796418572) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547813) (lf 1107960283043332104) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720901) (lf 3162487) (lf 1153049056546455600) (lf 86321394720901)) (node (lf 61026184060943) (lf 7084360466799689891884) (lf 61026184060943) (lf 61026184060943)) (node (lf 15973728458) (lf 15570526312) (lf 15973728458) (lf 15973728458)) (node (lf 13503521126143666995246) (lf 738668407435853838) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1220629) (lf 98965710602256) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215052822) (lf 1130533261190987832) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724904574675183108148) (lf 129752439291926) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478164998020038606868) (lf 109961632350236) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564861) (lf 1966192) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 7231790284410349322248) (lf 8523620447) (lf 8523620447)) (node (lf 3227907) (lf 15972810800) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 91264834207782) (lf 10134560903)) (node (lf 92919941079177) (lf 95668786282536) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736550504451858438) (lf 1130493676355878932) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257831) (lf 91268860657676) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956875) (lf 6198808649475800924176) (lf 1071957873766563896) (lf 9731956875)) (node (lf 26941189365777) (lf 117659287601196) (lf 26941189365777) (lf 26941189365777)) (node (lf 5839167571) (lf 90170355925028) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 82473304375316) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087049461892) (lf 116557896908816) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104703966975552176150) (lf 9371909859828724056118) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332425) (lf 10402529350) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310421719) (lf 1062931982679670806) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 855771350710796430) (lf 7084306415907579953182) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 85221278351368) (lf 4362575925) (lf 4362575925)) (node (lf 53332690018385) (lf 118756383326216) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375377) (lf 118760409858116) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110510650499207) (lf 3391835) (lf 1153012772662542374) (lf 110510650499207)) (node (lf 3154485291) (lf 8265006128515753967656) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 10403102742) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388489) (lf 747674509326467084) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9346855575561) (lf 9371657637358869921808) (lf 1107993268392165444) (lf 9346855575561)) (node (lf 62125695639569) (lf 7379562416274619760686) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762089264516544363790356) (lf 137999850012710) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926084186193) (lf 140747421515796) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 819742003734659206) (lf 86871887822876) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 117660629778496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 138004682096720) (lf 778315) (lf 778315)) (node (lf 2056427) (lf 8781695096670051434518) (lf 2056427) (lf 2056427))) (node (node (lf 125906229469349) (lf 7084333437505344225310) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 698139315498287116) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652184) (lf 828737101985349640) (lf 140752589652184) (lf 140752589652184)) (node (lf 3473693) (lf 15838576720) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1409392645) (lf 3457325) (lf 135255903092846) (lf 1409392645)) (node (lf 127005875364007) (lf 7896107270340352737310) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779568176) (lf 85221547048972) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693605) (lf 8707745983091911983112) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3342697) (lf 127550328717360) (lf 11476787339)) (node (lf 130304812884109) (lf 9372026945722454507560) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663115) (lf 1007664) (lf 1663115) (lf 1663115)) (node (lf 13429734148749317144620) (lf 675618014800035854) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9731948680) (lf 9371720687753653223440) (lf 1153051255569743952) (lf 9731948680)) (node (lf 64324987297813) (lf 7896071253637961613364) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 138004547862576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986896979) (lf 1062930883168305172) (lf 7986896979) (lf 7986896979))) (node (node (lf 1261056277933621256) (lf 98966515908636) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 864792845495992488) (lf 139652204838996) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810525) (lf 6051162634893771505672) (lf 1810525) (lf 1810525)) (node (lf 141304358772929) (lf 118758396592166) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1062939679261065252) (lf 1105927)) (node (lf 57727112241161) (lf 7379472340983537303592) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 1130504671069667342) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 9445777875628221857800) (lf 7449944167) (lf 7449944167))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 8560172056890246201400) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 9371756731943835041836) (lf 131403384971407) (lf 131403384971407)) (node (lf 15973728398) (lf 16846274670) (lf 15973728398) (lf 15973728398)) (node (lf 16175194347) (lf 8560027918612425900046) (lf 16175194347) (lf 16175194347))) (node (node (lf 5704687637) (lf 100065222246416) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424759972) (lf 1474612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568621101266) (lf 107762541969476) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 134706416615604) (lf 738672805482364950) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 121506572181645) (lf 8855401011470265925660) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056381) (lf 698134917183275016) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 82472499068936) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 107764488110136) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 7231952430489609371686) (lf 11208417415)) (node (lf 128104447402121) (lf 7379508369780556333096) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 1130504671472320532) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108016365787996326) (lf 9395814412) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 96217938927759) (lf 7822122127965194256400) (lf 9076770962947600744504) (lf 96217938927759)) (node (lf 62125695688745) (lf 139649520484396) (lf 62125695688745) (lf 62125695688745)) (node (lf 16309215443) (lf 1130531060825522212) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 90169885884436) (lf 1974385) (lf 1974385))) (node (node (lf 3691175955) (lf 123154966773776) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669491) (lf 139650191573046) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509781) (lf 138004279394374) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310192311) (lf 828744800177422358) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191210140077751713934) (lf 92369580261406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 1130511267736879112) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 134149546344456) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490065) (lf 134153572876356) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110512261111941) (lf 3318163) (lf 882806686598234160) (lf 110512261111941)) (node (lf 11745452171) (lf 7896107275837910876200) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852041) (lf 1130511268676403222) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461640) (lf 1098955282677366796) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898505) (lf 6715371526736136437776) (lf 129749620490310) (lf 44531361898505)) (node (lf 91882494649641645491159056) (lf 9371810776238875213870) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307530437) (lf 1130533259983028262) (lf 119311307530437) (lf 119311307530437)) (node (lf 70926084153393) (lf 828743699055116308) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 963870386419851398) (lf 6641584557038233780252) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651826838) (lf 1572928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 140754333728848) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 101166076067876) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 810742502202318980) (lf 9371729702649489375262) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8523341879) (lf 9395462156) (lf 8523341879) (lf 8523341879)) (node (lf 942187) (lf 972852292208689160) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 17180917840) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p39879 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1884277843c8a8f20ec42d84548a8b15142c58546a5771c8431a860ea57313c421e52b78c6a143c8fd52b586a24a82959c64d0a66115a3e5c87f0f950dfe02b808886fb0df41e0837ea56300a408a925aa55f18a434152ad8e7a0c2c35752ab82fa05ec00580e101094aa61a6823d0422482c33652a7902e1f4e45c87d2a54b002c0038176a547001c0bc52a18c8a013c10843478916022a1a1c34707720d0a94fc1a30ee216dc202877b227e074294ec5c90a7d4a6e2d685c10bdd4a662e185f2a52f173c3648788a2f7105c8bd529587ae0f6455e52938b0e1604209878aa52300a4041800d018505fe0bf8ee5031e3f120bfc18d03263bb20bdc17f001e05ea947d28f25223e241238fc6a523092c1298f7ea51f37646e782491b914a3601981fea5170fdc2dc91d0a5130e545925287a50e3bb47e281831e654a1e9438ee503163b5a943c191030a3caa3a3c12902a11d062d685650bdd1abe3a386070e811aae35786050d55207e458881ea50b070c0949154a50712fc25b80a101e54a06321866aa4ff18e410345078a0e167293ec099017d49ee390873ea4f31c8431a873e83bb0ef41db85c703b949de0738012a4eb05a40978345074149ce2088415045149c62078376a4df04a40bc526d8c0649ae30286dc913f20ec44f52698c8a014c33592678f622252932c12902ad498e0a68340a4c31a34356525f813203ca92ec5c90b39496e04c80c28ed71dcc3d347678ece182c3b550a9a14e42a437090a4a2c306ac8b0859ca4b3051492352578cba08a292ac4092301494e2c0924ea4a3170c2f7924f8b0a12da2fbc5ad089d076e2e881da8beb17dc2c085f4a49b0d54466882f917e20ba925c6590f021d92924c635089e16c428c81c4a48f16c40e2524585460aac13d80c0a2fb10548be52438eca1d8c1ba8540a4830da42a041c78352071a91fc4090db948f62e385eea47702640605239835e06a4060523789b61cb2459c8c3116548d61938150a46709ec00952318f021b72902c047240948be1a68210a45b1024216522b81ba047a914c7c50f631ec44288454a44f194422a522580a6115a911c80d116b22a445a52218cb6183a90fd14d0f8948762e184b8a437096c90cc65b242f0164112521580aa477a909c07310132024908c8c30f8d483e44c882591722092906c669041e482e8a6889490d321fc434482191822082904c1071cd5481e8f78862a40b1154901c07310a223043e252018902119c5f051ff84f20b1a8fecd3b063231ca437c8bf10dd47ee243802f089947e62ea87aca3ef121433f51f58ca61a028f9c3db084147c640391ef918221428f6d1ed23de3e841168f88a3df091411c8f7aa3db3df47d982331f2947ae02b8084a3d3015425c51e786520f4a8f2c5c30bdd478e18c8619004607aa8f0c61708ee19aa8efc279013e03ca8eed1dd020e03e475651dd9c82040473051db8252054a064c5d308321e32062c0c5001203228ecc4cb021d47468e885e0a3af1dcc2e5875f0f1547560d183fd02c207428e9c5e323a3108c8e7c8891116210a29ac1ab03b510de206878c82b714d43de87fe82ab0554005815a886b00b431b833304c20812046c437076e10d2045c08d000e022a3dac03908911ece00287b50f6547362f1877d2397231c44047ed917e1fb28e4c4170f1d471e3158446a38b0d9412e8226a3871ba431f866c8a2b18640f445058a0a14542ce51c1813e0aec07951bf8c521a028cbc001232d46f618783d2a3770c1c1bc51b98072055a8dbc01102f146d64608894a367109c056898ca36304a40be478f8ee61e3a8d7c0471fc946b601d8012a35718c422351a98c62113a8d3d1a50cd5228e46088a2a34b468444b51a38c7200ec22551a1918620228cfc7210ed1467618a83a0a33704ac1e951998252204601b833b02ad1eee3dd8810814706bc05151978c2e19ac8cad16f0879461e0f880128f8720142f187c311191fee8c387faa3271ac416651918ee608a432d865d0f1d463e32e8226a31b04bc0bb518b825205da899c5af2265462607882cca30f2324440518582960514009518381e2460613c82cca2ff1d6c307517d8ba206ac07881dca2f71dcc2e786db0f1945e61f48432a2e706a48b951778e421cf28bac8c3109521c6464887090e71f7c441481d918a20723dec7bd10e545ce1f481c6909b213443f880ea2e30f9c8b34829905222fc3fa516f9096230c44b516d84f20b228b5c6550cfd1a1e30187648d0b1a143018686915f19643b247bf8f7e22ba8b4c3e70859459e13c82a6a2cb1efc3ee810e8fe720fc3efc8c50fe51f06421810f0f821f7a8b1c1ef07d60a828b0c13103b5209e4628826a2bf135c29a515d864a45628adc30722b309e41f583d2a2af04dc0cc5155838e070c1f68156a2a7082c7ca51518c6a11328a7c807229b23044095135a26a1092422c7c31089223e3d8888f0c01452e20b84090f4945260948012a28f06ac0ee514589b2147a8a1c83d228323243fd513f91a2200e4458802918f2324463513d873a44ee1f2842ca2730fac1515137884644d646388c9107944ce1f781c6a263068405481b9021e44be3f988c50fb1109e05780ab123507160d481c4884b109c1d484248bcf06842d283db036d17960d185b907ee07422b8c5e70ae21792896c38b07e61092895c49d096d) (q (ReplayFast.packedGroup 6 0x1bec828539b9f0e44c409481911dbd211e02b8847273304a4898484780ae4e5c4239394a487162c2c984b8908f12ec3299243226204c442353979f0a3e242338f82a72b3e147c384651f054e4e9b28684a71302c4009536da44e194415992d6a6cb1e84046533388224c9e2e39146a09716bc0e148c5918a412c233904ea5fb1c2c34252aba55640f411a9030a55708f41279026a55347942e19380a50b196c112503b88aa215441c84d30baa15b281bd03b1df23adc81e804d0de6190c22a903f10a64dc48ba90370c2e0094996843ca4eb40e4380904c908f19fc2b5856d108e18a42d68522a4871c2c2b5856d246b16b494c51f7839646d61a4817aa2ab174420c9146a26305e40be8411119317448a348c588fa119482648c1a3ca170c8da48bf825249d245dc65d248522e602f93888fab012c3ea48b180b64aaa454c645255122860d49284912706a48aa488b87c244c2444c64526d921fe30988a090fb19149b2487b808a4cca43cc05325f921de029932690eb04ac91a48478c5647da0dbc1a1036d07360d181cc83a7068c0e941b9834206e20ddc1a1037506ce0d081b2836b06840da41d1834607420e7c1a3039d1dfe3b8877e8ef71dc43bd477d8ee21df2402c84710091fe642387f88fc3211c3f047b791161eda41dc88b11111fbe44587ee8f9b20ec3e647b990fe1ee242cc87f10b1217e458885e8fbb22c43ee47d1917e1f423f2c8c50fc91f8e46287e28f9f23143e7485d918a21723f3c8c90fcd049e4648126812f232404b482b919220aa1f1c8a907c5219e45488ba907322e443347af91821eba300c8930c0115fe43e857e906f21e42bf483590f615fa3f3c8750afd1f9643b857e87c720e41f143b5906e0ed23f1c8350769049e3f181268fa31f9c09347cf8fca049a04bc7cf012d1ede3e88096800b1edc00247af8f5e00123dcc7b900094b0631792c0a63306a498c52f9809a4be29c8c5af24794a6e2af929aa5bf014c96f52f588da4bd291bc775246d4a5e3b99296a44f014c91351e38492478a9c7c40922d110de3b98436a38301748e05133835244ca09ac1ad02691cb63ba872c8f131dcc3c4478b8ee61e2a3c6c7730f1907060d481c0838706a40e141c98352072234cc7770d3107660d581d883bf06ac0ef41d78356075a8c7c05f231d229e2e788a6a38b017c8e251d78826475a064c77301914e3602680531d694e2e1e383c306f14e260bd80df04414e1e30b8643258e11429c2c4d90a7d4e0e0698012a6c719149b18210855718bc35242a5854a0eec15553818b0a12f29bfc6cd0e254df614f83d2a6db08e49b6537b81c604729bcc581236b161425c48138c86204c8da9280a6e318c498248bd917a21628adc40f22b50af612d80592436196c15e82c326e14dde18a8156a6eb016412d92ec903720ec40d53738f021d9a450c24f114121462c1853e9027204c428821108ae0d24293817ca6e3089c9b7c35b07a54d5632c9354a6db0ad4374920ca6d700bc243837ea6d31a3489545478c86151a9b3c64324cd4d9611e922f26c7482c335518f86ea463a9b0d2c50cd14d7e2c98548a6bb0d9c9adc65d044521b6462886ca6b31fcc20f4517825a1672283c5170a0d4d5e30a866aa453190c91453558f021d8a9a9c05f06ea495a9a8c62f22ed4d3e3218454a69b03a4009534b8a56115a9a4c09d0b394d1e08180728e871c8431a8742a5db197497651cd8d1a1a9244fc7cd113e19a2461c89f0f99229e36d91c891431bd433445038a06167240bc5b723991f5615986511142229c45688b91076215440b87d508b2084c0b380d091431a2437286b6897f230c45044bb8976163425f53459172229a9a1c82105f94d060158088a67f206c41d88aca5bb18ac96e533d8f364cee2e285f2a673038c04552dd8a224b72419c8c910660ed299bc40d0f3a10ca99ac3eb06894cce11b92d8a663170c2f6532f8e421d8a996c4e70ad54cae313868d0e0e1aa2994c7cd1076216c229532786964b7a992c02b01094c8e206913ca5ab014c96a92dea643144c2b745258056020a290c5210b061492980c05326014b5696a881aa63f18a438591f4a33f19548cf531d88aa4c6e06787d310a94c662d881c2a62f18a498ac6550d014c4e2c9858d0a7d4c461e382c6a61f083c17f88219042204a986c65100a6151a985c65704be4c2624492f0a60f164c29f5305806a112a981c53d06d205ea980d2d3259648ba3a7c71d0e9d4bfe293876683b7076c92f52fd86a24acc96f92cba596216297dc6490d6d4be63248454a5ef08543b352f5808e4b4a1b9c5cf0f1d0db61b6837307a54bce2fc92049123230c4488600917b21fc45e48b7918222da978c62b0d051d0e28c83350e854bbe00880c6a45f193c91752ed86ce089a975c01d08794ba63289204a5cf4afc35252e581c6047a908c7df0ff9212e14083d28eab48444254159837a05623a8c7550bfa1d42971c6e50d694b86327835104214b7601c92dca5bf194410851c58cae471296ec48508994b6e28891daa5b30acc10752d790b24b2c10752d59076216c91352d38c9a14a422b52d18832174c29a52cf8a661c743a952cda2ea214a2a3c54710354b2e43f8818a59319643c0924b0a77183436e45398a7614e42ce52c78cd64b168f78894a5870ad410752c18d4e4afe306873ca57b) (ReplayFast.packedGroup 6 0x9c23093ef03d54fee01393cba796225a9fcc307081e0dea907c2fd241e17e29fbc3eb22cd4fd6132802d00b24f6a9f9c62d04054fc68d088970cd14fbe8d0889725014ae644e85f8a4bb136492e484f8b1617ba3ddc0270c4a4ae418c884f0f7607aa9f6c26701114fae029865125854fa679f8806a7cf3d0433453e5848a11dc9ee53e3853207fa9f0c52b08ca115a955c65325554f7e01682a4a7bb18940f4884d08794f6e32b862d27b3089c112820522b6080a9ebc63904094f561f3842d27a70f0c15353d18c72080a9e7c05701054f3601681fea34f478c30c91a6a79746840f553c98ba214d29e2c02f0912021a9e1c38306fa0d2c53653bb804e18643348897234207a49ccc28525614dde013843d03d6139c9bb4eb98c8a3ae29b0c645047e083a416c82d06a94d2e3288053056a4b5a97dc95d12be15344ab4f458c86119c22a91ef112a3d12969c2c51f1b196c1144f8382524e0c9374f25858a4a12751c01302d203ca64ac41106f5143627187290269140e2868502992301449a5409381263a8a433c29710af1a448da4839880e10ba3eac04d25f20adc98d4753849e17e23a8c30706791c7e32e82248cdf154c4ae45db861e48da2ebc2810c1d084e2c585930979024e7c1804d1f0a084c33780930bae4dd422d8f871f22122c243864d1f123e0422a861723de22549e186648bb316442cd84b88baf024c7c1804d0cde116c7bf8f870916121c7c48f81275e2d32068c519089d024e7c1804d1f0a084c02c866f08b6152c9b093c5279210e42468657044a089c15683490bae03449ba8c9519223e44969809310aa20e42698f8d1ef9175e9dd8f8481a3084c02c8f7f0a96062c3ea93991e49024e2ed85d70bb2013432692d30a52215442b87d3268a219c06880cf0ea61d4404985ff0e3e10143f284c911964bec3be53c9a6c219bc7c084891f114f1612f8f88a6c3152c7c1804d1f0a084c02c866f08b61984321848d08aa00bc42a91ef107222549e293c926c203d4041536184264dd47c2866f08b6190c9b093cb09a6176c7c58f911f2614a45d1870909754f2e9e18f84a7930134321845523de22547be87010bf2093c7bf53c78c121a929e2cf851f060134337845b0c8611548f78895045617e49e1c7011ef94f0634a91b581360a0a7c7cf4127510d46205843284273a8c7bd8f8527763e0c337845b2782122c2448f7d1f023e1c026922710b6206c32882b304260d2442a87d3236a033c001885322ea4af41a88f249f1b1bec3778f8d233e3e2a1a8c3511f1d4f06337845b1f063df49d182391f1146d68da80d0a77f154c5d148c9881623228dac1cb236a084a8cfc6530c4e1c1c3404f8f9f22467c7c753bd8c4e1a029d3c41307a54e7e9bc9330a72f0eec0e353958c2a19929b0c6130de619921aec35d02f94c263939354a58f16b428e4eb9a3ee1c0475c502b88aa1b9c9b04f41912a3cfe8f79226969b190c22a8617258d211e2e991468fab3b7c7bf81911f0d19be7518b4d00b240ac5a680591e823e1442387d5169a19bc12d8f3e9e87051c09a4f3f9f0a4eec9cf8f7f03163e1a337c0591e7e022401780290cdd3cfe7a1804d04563cfa5a6cea31ef63e0c42387d51e4a489c42d881b0ca2013481b8a1f06922d3293ac62108792d3610982b31ef9287e5058a1f02c22d32505c16502c6282a7a2cf450cd1465653f816313b13aee12f80888fab1f547c293a720823aea3eac7d5272e0164815c25f1e830224014811d0115001600280ce8fab4e549cb88471f0a3e0c22e8f410faa465481547d5811604747c280f524ea3df498493710ca63e2c3ea8f8c9e8341047a053b98d9a12ea9cacf85108e4e5c9dc9394a77704047be53b99e4a099c93a92dd1efe060c76f53b78b1a17ca826c6450ca241329dac02f08954ece32a8682a7630fa40e24f458c22112a79fcf451e7e190c3808455258a17e29d7c24f1ef94eb620881d6a7570d2c96a538d813a03029b6c30902694aae385867ea54f097c02c8086a08b19549975035861a04d2814d2ab208a40a411c9034a4eb3e0c22e8f809e833d0c22e8f40800b1f4c0024e4f8b1a17ba337ce4f09523d02336c61710f917e633785f90cd9482e2e381d8a2a314648a851958976194c9845041805e40c281dc5d303bd40e666b8cd90b3940de2e881d89d7b015c8984ebb9d7a117475d484780ae211c00591309d73482c9d448c5a752185c0129194908f015c04488c5108e3e14115825f04ce40a475c90352086012c9b6845d208240c6315844a9d7f127c25e48c5908e015c7c288c506fe021489880f502524e5c08e8ebf04b63ae482290352076410a75fc22b0a963e142b685d5206e40c475f8ebd1d6a1c049cd9226a06340e42698863229a47bc93a904d244e40c293ad1f7205a4e349a751f780960acc322820ea07349d438090310ca24a9c8fb92d4a06f409c81c9227206e4e6a9d4c6170cd14e9e75f84671d7923164238057118a02229d2c6430e0211549cdd20709a523167c288c504563dfc12d93a4a54f012c159820f254e0342965d2cb25bd211e02b80890456211c9cd825f27490ce619c851aa74b3a8c7c18f7b1efa4e8e026936ca5af4b5c913539b908e015c7c2939b010a03d49cf53a18c62112a9cfcea31f123e0c7be903b809a190c380903aa737015c9cd539d8e02))) (q (ReplayFast.packedGroup 6 0x13498e556b848a50e2ab0c04708ad557634692209a1b185c30c8d0d00763332aabc6410cd555460fc82a09af308ac129824b1a12507c6664d6d8c121ab244fc62b090a5052053c0a719391ebe128954c814f32ecaa380a717961ebc01784ad19491ebeaab8bbe814f029c6004139808e1bd4309825108de190c44f40a7aac2029caa38047020612acaa88d7100761bd412894351f09029e1459547002a0ef41e682a703520f24aae81e10c3e090ca0288071ada5584023945d08c611a46a18d7900720d14634831f1316029c09c87aeaac312ac6ab4d6d8486187c00a84ab2aa200e46b6845b28ba011c6ab4d6d8956471c2878c69031e35b23aac75500e55576ab0955caad3166c25b4823a342208aab3c1090206307aab2c8591155558e1b292a4aac306bc0d691ad2aa1557e2dc9524aabb12ac7c2555b918601caaacc59b0b2212daaabc02f2aa1555615b80f905f9551632b8224841f0ad4325804505fa20841074ce18902350a614cce12a8a30a2670c287051633823d8c45b0f61554e1fb8420aaa3554425584a7182d554660f84ad1a85332e665822d04862f4a665cccb046e2f3aaa7c08104d955363219204aa9709149f88514aa93468444b8666aa8f06b40d78012aa8b0a24603554382c6073aaa0c0af037154fe2ab8952aa7b18c4317851a8d271ddc349859caa771694a51553982d605c400955378a8a152426c856eaa6b13642b0851caa6709fc166553185d201ac089552f882217340b98534aa5b16d42db8b78aa5710440b781d6aa531694a8d88730bc5549e2b8810f0fc31f84446552583a6548e3fd85e0aa43231c8a0840529f2074c358951f819613029afc5c926be1302a8ec4d90b92158494fd29d0a821d240ae929eaa370f8405481b8943b16dc2dc8a1caa3343bc717846321f9383622e84751c19545e06e84baaa2b180c30495138d5a1c4aa88c0a501960472a87c075023d13e626b854f09f1542e209857d8b9e1e2a250c3d905aa542a167c57d094213da165c2cf07860b2aa86c0e30d9a0b32a85c277052154263cd95058d9654125a7cb2b070a2d3a9c5d38b0591541e3168206aa0b105c3c655038f4217d2a80c5c10be153fe2708134a9fb017411054fb8d6653e620285bf0ef910de2e58436a9ef127c05154f58c66080a29dc60b0a7553ce2d791e4a9e3085c10e83a2a67716bc99d54ef86ca017c8c554598e525162a76c3e529294cee3cf933aa327032c8c943ab87560d4a100c6330401491e2d79298837716b40dd43b387d2491a190c2eb03c60a3c1d98320a9d709dc16c8290a9d31b3407184bca9cf17042f954d3893e534aa72c21d24e1538e3ac875d29c31a8c350860ea9bf0fe43bd54dd81c60b1aa6dc39b085902ce05c80b2a9b309e407186db082e0b32a6bc1ef06795356359877c816702cc00954d381ae028aa68c1ef04d1533e1838340a99b17d42f785c50f49532e318844ca993086c1bb54c784461b5425d54c58cb6088aa61c5af0389530636584170592017416654bf9122214aa5cc3ef297152f6463877ca97708c482c54b98b5e520aa5bc633040952d60f7833ea9670f9ca4a54b189b21502a57c60728f552a62d794a8a95b0984a4254ab81c64952a54c7a12531523620a948ca94f10143bd94a5a27e074a5d1c74d1745528e09d81b6a9430d14a4fc3c705455276216949b87860a8aa4cc40d0f3e10caa4bc14d038952562048432a927102416645018a021672a48c5af2761523e3a6877aa913162c28d41bb8b8252220a0c3dd0b4e02bc0a081baa91b037c993548b8b5a17c2a44c55f0be1521e32b8222a90b00b404454838176071a3f5c7df0fd55206150947f84fa1a92a3ec039274151ee30686a4a8f3101c1cb913aa8ef144c3575475806e07faa39c15d0e920deaa38c215058d51be3168200a8db16bc8b9546b8b5e071a8ecc0ad019a0b5c0e991d928d31f7440054678c4a5012a32c62d28c700b4101484d804e1aec42692bca293016c8a45461825246b2a2fc651041d5176a0281032425516e0948542a8b304ac189545780ba4b4aa2ac01b0206484ca1c54538b9a14d2a28c6450c321c04334544f913a19a2a26c033024149d627a92749e4b0174792544b8c8a19aa8f0c64523c150ae31c942aa893206422d87cb00e5508601b9420a6ef18949bb54478b9a451aa22c725062505660188158a88708948ad8226a883017c1b28226866f00dc19b81ff07de1d1aa1fc0370c6e0cec102543d8e0217e2a1dc035089150e630c9404a86f18e401d844ea57301cc3e592b8a86b190c237801b0c32227aa19c28307a51a5634a8282a8631b7c2fc542f8c3218fc37493f1280950b6094833102ad50ae01d844ca853005c31f81050dce227e44f8072a84f0a4c1e954258a221ed2815c63f2055454631281e9050a496a42fc03922a120d6258885f1069508e3119404a7b709649ed52c38c964b0aa10c2630c5a507e19882048d770c6ca0f46b98c5219fa2fdc6b90bf61aeaa0fc62303d550763248017020a4812a0dc30706f5506622d93dca82f18ac2428682a82b195c341541380be4f6aa08c36307494f8e19793e2a81f0164044540d8e02119c334540b87da0702a04c055280f0454042540580420a1c0f45403891600b4132837ea803149c22c483790de20da9ffc63704094ff618f8a64a7df) (q (ReplayFast.packedGroup 6 0x18c49b8844f0a22124a002c1a9035e1aa400280f50181001600287431aad00163548005021222243e3956c911304240028cbb0b3606a42c885890b2e06bc8d080c7050a0a7428a874320711aa665d868d0d5200cc0038005050a02e444491a10a2a324a444c88910a64d3c6544889835e06ac0238045008233c462182c501e51aa60198031006a00140d481ab018a03d435487c700e6011c022804318ca33c4640818d2ac634a2354c005197646844448c611a7e334c36f861903d61aa418f862f1a9d22268d09175000a185c21e874318ca335c43cc13f03d504960028cbb035206bc68880470c8621e409280730f8e1f2c8d0889d1112031c68686690dbe1aaa444c00519760a1414e8515199904960d481af024921e602381a9035e03d443c8015018121e607a81a9035e030407a8643000a06a40198ccd018a0a1428a91f108a91d0e002954c824b005400d8ccd053a031a048c005014e176402e812501221d0c6058cf11a02507467a4743800a029c2ec805d024a0244600805b184a2fbc00b8019181e306c5fd8879185a2fdc44481870c2a304c3a18c30984b1914053803f0632001403987c5229a4d8461282b5240a3442612c0050c8a0c649028d629803029c01f83191a36309467d8d8d002e487a092c0a70bb2017418c8091024a346c6ae8c2519f621ee00b92e8824b0014092809119761a3418c887b0c8648145f786310d4921ee00280a7007e0c646888d570e02312243ccc2517f6302c61a846f10f104960928017180104960028319014e00fc2ec805d0dbe312443d8d1b024a4ba467d4c499aba306c6ab801709024ae243dc64308de0c6400292048793194443d4091812211bc092c4691ae102466ae84811aad001665d822b19d255e4abb956f014e290402e95790b361644260868d19d208ac1e485971482196c684944118b609441218d5d1892322466e804701fa18ccab780a7184a001c00b809124420814198833318da1cb4092935d055a001262dcce9045631f468d824b199a18ccab780a7000e35e40c08c5a9a1334cc12982511a1134ce6998d1aaadf00ccab74ce98456467caac4c078c4e301a665cccb19d233341188bd6aaf7182c39e411980620462abcd55b179555de649824b196d55be319829d0405559e08a80a6aab7556c0038029014d556eaa3859b0b2247a2aaad563279d50a68a781e8a74b0f341de81a9035e0304062803305454d0e01880c6a5e718940139213a42607a26a4c5bf03a534b6309823f0cd132be8a18420994b120430c824b2851311e40f88409873109c4714c1f88ce4e9260bcc9d196e08e464c4a41948233a41288cfa948308dc11f8d1a904755ac17ec82305f9262e234941c922b0ad49a192c28f5f12943f34319814e327460080f9020630e402a8bca814f1ebc05389152ab2305c18c8d7104be467a18cc7af035a06bcaaa8c17183e327448a955906323c9462380f90cb6089415687af1f1e350c053868d0b120f341de81a90b2e0a846528f85048a55acaa3880b005655bc4128a3f25e610ec3548a410c5e148a18cc7af122a305c60f8c9d079a06b41de81af04b6095c1508ca500263e1469683bd03520f24015807b18d20cf418c898b0156244260bc7af122a3e3c64e83cd035a0ef40d483c9035e30040838caf04be096c12b82a1002600ac03d807f067a23746a48473182e318446c813b12214fc6ab5861927e132be64e955b014e24543d78f8f2ab2196c8cf82251802041c1e681ad077a06bc009802d0542559c254802d0352305c657956f147d559e38084730d9a305c6578a44aab7029c3d78f8f2ab2467c6008d4989523522657cd49048a334a652cc1f050e3e1260bd567182d301e3868680922b32a41de83cd2ab60a8465787af193a029c6038f8f0952329246ec8dd015e2452ab7c07f00fa235c05788f89f1f06b40d7956e980f302c603822d1f1d55d67a094509f1f06b40d78f8f182e55be01780129f1f194422e934b185a4cac61287011f1d559e1438cd2aab706bc0d687af2aab00b400952f38dbe0bf41438f85005a551a974c23725d11ebe0538c9d0f5e4bcca2ac6272ab250e634687070d494bce6128be91ae23574ab3804708d2005c0d681af095235248d68cdd04864bcca2e52f581c6240a90fc073243e4b0a699c24d1a652fbe00b801d182d252632b8bee925324a4901891305b22522901c2d505c62462494c90f12520bbc4914ce18c9248125f7c25d0d012f7631386a9179f182433f4bbf808e480c97a47af814e2efc34687af079a06b41de81af178618c48d682a10d592efe3d781ad035e2efc8d68bc3978611ec6704bc397c611cc5ee4bbf8f5e32740d781ab28aa2efc5f78bcf17c61ba414382452872041c40588252aaa0bf45e182ad024203caa2ac48108de355a969d2032ac11ebe64e8bcb04a2559c3d78c1f0e0255ba3d7cc9d17961ebcaad8701195d1ebe64e8bcb2ace1ebc12886610b3616442c4859720725154a1780450082010c6b18cf11886320479292d32ae70d941394d3f9a7e50d4669555b802e559c12881ad035e46b4aad954d1a7d556e00b84a91aae190c023955aaae31834356556f835a06bc60d956f0c86011c8d68c17003a556eaad93a88f5f005c3d7556f980e306ca1ac047286955b603980471951222602988888fab024407c87d4a63b) (ReplayFast.packedGroup 6 0x58b61e38344ac571d7c3c756298822174c29a83692c4f1b243c756258ed633228c4c6cd2311109e2138e58ac470f041849621a4ee451a9acd3590365587e3d58fd0ac3b1d24358877eaab30facaac833cac3707bc15256198502571ab0bd5bf0a81311e24e86cf0d31128662384a0abcf579c666561583ea0cf2b09c749252d58063649600ac230f6c666560f8b9e1b2425b5581806a1472469d58111a5583690f960ba27e0742a39d21f28e60742b04c83f0845581e10f916ca32753e48c98d48ac0b12b485e51838db6460ab01c77704fa0f4aad1c5bf2b4545968b28800a4ef03b493b56018b9e1e32affc40103a54d36077934cabfb06b41849158aba703acae9450d87da0c240a181350682143426e873c9d873b0ca7e9052abf709ac02c8272aafb0334200957ca98f53f4a6355f99d4e53f47cb55f78942207e40f87f691334d1444c8664abeb07e491d55f3a4be001c92d55f1a25612ec0738282abc75384af1860e85530fac35181fb055157be02f8224abdb1cf41a055eb8286052400955e9a2860732af3c7f30845579639d9582abc719dc38955e18cee560a931c3ed24c5577e0028319274b1a6c9d255dda286074aaedd5390a69576634682a2908f464402e884686e7104c1b955d7878e0eec1e685d6abab0f1c1dd833eaba7039400955d18a6a45840be55cfab7a0f1c1dd95caab9b0c2c39655cb867e0d0401b8202ab931fbc4215183882e460aae3c49d0d3157161848012ab874564185860eab071d74ac155c1842e03ac16555bf8b2612daadec2c92b6a0b32168c27f05a156ee01a8494ab670714ad981c68baf175c1e955b980664fcaadbc05d25d956d602e8226ab6700c406155b1838e0714018925aab5f1b242e7841329c61e3aad6c1ef04d947768ee8e591f5e03ec75255ab80ba09b2ad4d1df24be458aad3c1051cb1569618583d2ab4703340e955a18c0e180c3b4559faab20d12acec3d304fa183aacdc1fb0549566644a91ef25f1565e8a1841eab2b00d42275593802205f2ac8c5cf0f11563e02c8220a2bb09e41f5800522ba0a82ac6c4db0a45562e04f8282ab130c941e955878ba610643c75585829a072236bc6d70c1d560e3ac860ea58316c49605581908a1082abfc3690a6955f62de81d2aaf3032c8a3557788220f4aab6c3ed27c5559e0b385bd03a1558e0fb8272aac309e489c555b872a1092aacc3c70551555635f86c50c1d32561838c94aa9b0fb40e25543819655062e484bcaa630fac0fd94d584f20a8a363c0ad2a611b0636086c70c1d476620091d8a8bb090ca2e4d2d88ba4d9a40bc771102d0d662308358981f119c6074c1f8202307a2bac6451a590b3e2ba82ce977f11b45df5451848a51429f2c02727c940ae233902aa7df18949f7540d8c865032a09c25928253ae62398eb8969b11845a654b58c6a111aa53c40329a9528e30a95569827188c609520385c2480aa4bc25b2aa9523e06d950ea90716f4aa154718b7e529aa32c3df2945478611e91e0a8bf0faca5a542f848a50ba9f0c05127c150d61259434a7bb009c9ee435d825e0d7296cc04b25b11f460d287d0824f069409347cf834a1f3a3dbc1a70f6d025e0d38096a8ab0f84973521f8b7e487a8e5c3ff23955116029945ea4eb009493a543980ae49baa0ec3ef29054f8e2d89496a7a300cc9f151f7847247da959c05125653b0620593268d6f1b9432482b70d121ada640c5d11d81081e3198206865b0cb464040d18c6a03429d6c03b27a14dde1329464a0831224820527f807649fa9b1c4052282231c2df921f03a21d240ae8542a6c3105c36b821922d94bbe2d184c90bc54b9e2d59540a5af468c9b882a0a58307140e38099230949ce10d805504d9052e0a581c8a43f10143bd51f1842a49c28e5c5bb291d40ee2e284130f1540e61ec82ed083d0d3e2df9141118e07441a7877a999b16ac6664ec1882a03c40ef4eb78f2e16dc2f04dad9b56183c3ba830b22b136ae10c86c722d936a63d6917a9b1b05842f24d798f5a03226b8c5b50b4a17826b1c1732759056e0ad81d09abb0f0c1db82a29aaf0e24212411183a651a40884d4f8b7a058c0e84d3f8aa615c2699c5b90ee21e4c2f1881711021ac48a092550196074a694c5c70f4217ca68dc5d11a2303848a34d0d8bc234268e5877a9a03103ca384cfb8ba610643c54cf18d920322674c3c7077207bc1514cdd87d6527c19f4cd7899a043a669c05d24ad333605581b8995307bc1394c93883240ea103c033053a081a1acc6430c2e4a0400e8897112a45d48f7843d0a9e55821abc359075e0d5a644d2730a69056601881bd25de0562640c12b288931f6022936098db18cc14d820298cb45d48d0937681a300e40684c5b804e189421e4c5580ae46c2624cdab045a36a2621ceb71d8208c46d64c3582c630c60b28a0e985b29541708a78984b06b40d786a8983718bc9734c13863e07aa607c0532055302e1a593629803016c0794bfb80aa559a5fbc16118ed0016aad800491b7014c46d4005800a2f2a5f7c0270c4a07a25e1c2592add001665d94550009236e32892d69113189ca1c47438e1a4b02048c13f027a236a002c06319760244002845b26e22f0c65b46a98066004a002c005196d049607e8072800b02440318cbb2ab204940028015003a006c00c81a9035e031c14e8cd318aa)))) (q (q (ReplayFast.packedGroup 6 0x1f7ca3247258e4a1cfa414c82928c95e162e7860f2b061b543c757838e5613841895781861e0de2bbfc215081e44fabbec2152ef7103c8b657798ece1c9c2a048d387f2234abbbc4e30e592e8672d8fc3020e3ea25accba116b13a668578e99020638e2bbac77506220f4abb9c01100160302bb8c01101815dbe0f8826caedb45044639192aed7136c28f576987be3332bb3c27901e2340266bc2e519ad536e20394daae0f16ecb8355e787b6579abb2c3912c9e5192bb1c02901815d8630186dca49b0594926575f88165d761f38432aeb71d7c453575982c606623e0c7c108495d5e33e8718836704ec0d956e78812536ab15c7210ec95876209962aa9d7101c1cd842e903f53ac40f92e6a71710142df8409042a0e6cb73938b10061e44468842f07720eec1bc961d05915d4e2099752a717103c10a839b2dce200c468921f29f21d24358938aadcf0e6c20285bf1a920744065815d2dce3402baac3fd105645041a981cd0412032c16357538f225802b73c3c723e11a56b7387f4857f0afc34a575187360232926c3ff0e9a49348e5574f85425d163199744ae9b0874163574b85465d2601997478c5a0812ba2c02d04095d0e8a088c728e60f1c8c957418c521a04305873eae7f18b4152573d87e610828c9c40523255cee13c973aaacf0ff4ab3573bad3a1b6c8b653d780764f5ab9cc409085d5cde005800f01055cd6019803106795cce29c8fb097431d345d05731a422515236bc0ff1b991b4636886d6acab5c94b2a80c2ae5f19f4139572d8d1e1302b95c00702a55ca61a08037067d5c9e0158268ae4b003400380c2ae4716fc20281d0869f10141a74d49880a3522b90c67109215c7e9528084ae3b4a948f5571ba3160712b8cc3e524590b4632c82d100255c5e1f9841eae2b18b43148342ac731724b1c56ab81e25aaab89c14329fd539635880cb0595183630686090ed105be0b794e4ae2319743b448d391a61df2b7ed34d2df95c3e2708176ae1b127492e570b8b961e3aa52d4f9080a16fca525709867a5b9410157078e9a1dfa425c77710951b4e36986d90c1d5c1635894f8ae0705bc0b48012ae035a4cb7fc05f058d5bf61659533043a004aad2c7752b495bee018803306855a4eb4982ccadf3173cb7bc4b72deb161424f95b28d2b027c34a56f3a792015cb4444a189425baab78c67d0e2d5bbe39086870e795bb626c85230a3e15849b8561587da0524b0a56218ba25882b75c3d908455ba63ff96e78fda066227cc72f026e13e2a39c5bf080a45044639472adcb0cf431b8340adc71d242a456238ba2588ab70c49f0185532620894c8aaef0c1cabb56dfa282520a0adc5bd0a9e056ab6ec33f0c66572ab6dc7ff0fda0652b6cc26b04e6016411456d7a8d2042ab6ac02b02a55b4e02d8176ada3051c93b56cf828e0d02b5ec40d2d795b3692f800724f95b2e2059146ad931cec39c9554a277102c89d56c7881a5802b62c65d0ec95b0e1249058ad831664050849d2865599eb338fc72bf208fc6e756bf8b2a161c28e56bd8f3a5802b5cd6671b9e3e5c11f8fc6abf702d4afd8012acf7194cb3d551f90ba1f74258810f092e547ab27c7f3084144be89781128fd71fac0cf54bb8b525ae281ed25f000e48ea813d6890052593a6f2cde5207a52ec7004de59bca08fc1259026ad7716a41ed96b9827a06dab49c6d9044e0b1a6f5c3eb064a5a4a6f2cde5046637aab5bc44f286e00d415056b587d607e4b22565b87d607e4b2d56b38cb61b72b58c5cf0f1a1e2c3679582ac1b1d240ae960caccb1954b328764ad5f02ac0da56ad816a028ab55c6cd05955aa61268251046e418a6f6c2351bd95a5eb4b87fead4f49dc81b56a5a9c25a8eae3860ead431e8c046415b89ae056ab05c4050b7e582ca7c569f8b0e5532b4ec6db114e1974ade569b80d60e34707513f880a44fa71fcdf51c1208e471f5699860e0ddab4bc7ed03395a568a0963ead270a541e956918a6a016c8a3568f87d6052405e81c0ad1b020cb44802b03815a2e46391caad1300a40415687a4ee075ab42d68317b6093c5f553818b024e02b36c3eb2cd95a0e5ec8d0b04a63472b40c05702ed59fe6858ceb04762f62b3ed1f50d0259ee32a878eacf3477c92f82a6acef172425b5675867a59ce1e382a0ace300a4042566f8e7a0d12b0bc5c92c2d59b60fd8629067d59ae32e805d044959a602a80831ef7002407941678b7a10148e581672c1537266e4824704763dea6e4cdcb045e3722b33d667047a08ec6ec56679f42094c6e546e1a00640143709000accb181c340566387d607e40a4833c9eeb43847ba81871c795986b17965f80ae05f2b2ec6590a761d92b2dc029054159663a4877ea27f09e4163916d01961ac489f8d48acaf07ec66e5655801605f2b29c2cd058e196cb28c059044d593e00680c0ac9b09cc135964b80b2495a7c6c0591f1959260158342a27f44fca7c54c982de5322b23d62522b52f3e3138bcf0d49462613c9188a2b310548ac55318d4654c28c4c4152311591605e82a0a2bf153c8af564382c20d52b20c6c90e2d56162d89584ac4f1724209875f2c4d58d6a629634ac7f16fc8ea563da6ba531411094fd2c77017c9af5639a4861502b1bd35b0442017c2a25635a9fa12eab19c3f307161082911d2230e6d58c62e98419108d58be18481290679) (q (ReplayFast.packedGroup 6 0x3fcc8028f9f020e0ad42618924a7c717542b495e112271c4c24686310d5905361f693e30299243e4878912b02b6054bfdd7fb303d6056c0e97fb8b466082bf9d1a306661482b89d14123a954fe1f681a925f757141e952adaa7e255a51ec5d525f527de4f489f705ae23c2419d8211065244e95689132ff628f2956caa7149e0ba449151d1ae6a5bec956862f2e25243ebf9890e83fb182c301873c829b1b2425d814d0f3a60048e898152d1e168c06581fd0f3a1dcc3c898272abe60841f89828829b60b48e8968f0ee660ac2a591d1302a07f40a686c90b9e5f0425b85930a822e4ac16d1d1302a168c0658791117e609ac0ac3ed0176037406b9814ac1f1614b075827a3a25a3c3b998273057105cc14d5fd2699609e8e8814d0f3a1b242e785d5304e607c7d784cb11e5609e11581ef304e3fcc8028fb12b52015402e8dd71fce3e7c234934ab04f15bc941867d00aa56aa6abcd5716b92c0e2618b02b04b1564512582383de586c8b1870d078646441365821b042557a1c4c38913c11536514854d1449608645f840107fa2bb2c0fd821303e0b8417989d4b04323b447882db11d1607e4fb82dd13ad6076479981b8996549a75fcebf3033275c4fb82d313d1605e1f69815abd60702c09c55d15a560462ae8b02affb557cbfe88333022132c47557fdaabe15c441989e5111a2114bfe581191ea5bacc07c843301b20ec927c4cb0ae120ce5a5883313ed279692789e505c223aa927c2d505da23b28e8c6c90b9e474406e80d72bd6493caa6580b8b720fdcc04c5e30ff6074ac03c9d713d20ba4478580584725112c01c017020604e28e8c3ed23a15be62548fd6a3a31b24b7c455796da155c5b243898712283a2bdc3f507b209dcb75857b23a160062ac8b6c955315745544caf8b720fdc65781d2afff1004aaf57f78b725fda419c3fb2abe286a2bdc83d0af215ec41957fdadd627c2bfdc2d305ae2402bfcc5b90b6a28a2bfbc3fd2a4907f61f693e303fa5fd636484baafcf0d14b89c6290e2507f60d483ed08260c1c36485cf0f1e1d743ac962703fa580cb8957e581760482b89c5d50ad2183c35187130c5659be5c996299fae400c2538ff29e0f015400941fd83fa1b242e784130f1e1d641f6877303520c1c1e98f0702865bf436485cf082606a41f68773060e0f4c04fc09f22560a0a783c30707da14341b483991e0e1814ac596fd026a160caa64f07840659ba0fec14903fa3c1c2c2954c9e0f1b242e784bc83fb1b242e784130f1e1d743ac81fd29c207e405e82a483fb0fb40a481fd256207020fec3ed0d92173c209878f060e05243ac875d03521dcc0a68f070bae07f41a293510c524dfa8cacf331fae40048f68fe708c24652783c007001203cc05b81209d7f22fc47fc8ff13aa0b544e948ff85b60b9c4f248bf8b720fdca92414d829a4552393c395071623fa34cceff1bfe0634783450d86821c84af6414dafce5fd40a6869908321b24ac387730a1a49dc1f681a90612050cb1783d305260702286d7132b42143234cc3ed27c6173c20c9183108e1b243ce83a5097607bc1f684190d92561c3ce85cf1d7e09b4b3d870d0d3233a4393927702861c8445f81349d7f0fb4364958704ce1c4c93b935106125f920a6d7f52fce0fb43b981a908321b24ac383070eb21d7475f83d32c0603b40a696292bda5b960a19232abdb5b94af6414d87da0534ac28293068a1cec30757f5ad1e5f9a5c9c5530ab22e4a75fc6c90b9e3afabf2c1430689243ebf2890f05ce23eabf9c2ed05c20bcc51d508587162d7277fd0851bee063c77f450d8a1a49dab89d27706125c4a34cc3ed24ee050c34c57f187b22472bf7c2f318591a6636486790e1a183c39e849d2c5a1a62bf6c67d238d5fae17082ed155d3afe6498ebf2e055fa62a98b74ab270034ac957e78d925f648aa80e707da494cad957e585aa0b6c47c491385ba0b4c48957e387da05f4b2a81430381464e463914104f2103c8c957e18b625072befc5830e59073620081a303995f76a2a87f32dd55f6e2088d1aafb303848aa481f815e1a7440f57d7854e00dca5b57d587460232be9c05f0a815f462038432a4d747d4329926a86a7058cb748d4e857317442058d10839b45044158833039a0ae41a957cf842a5372bcdc3032f355f36946947503815f2e0b19696af9311849ee579d87fa5e72be3c6370e7d5f162d881c6af870e6c1ce83129ef701547bd8084af835edcb6957bf8c4e09aab22c1f12c895ef637990aeaf6b0e847e84e9186d20e821b7c36f2f6939266d18e91031e3922bddd7372cbd5ee60168082af6f004400780f2af6b04bcbd9c7290625576e2e695daaeab0584baa57b1847e41720a5c5b107de02f40a557af815644bc66657ad80be46329e4c40b27915c1e1ff9706ab47100cad15743881e5d0ab6dc3ff0b7e0584b6d81d0af57078c7be57a99cb64a347bf57a78b924d8abd2c03524b55e8e2d8925caf435c94b38579f898e044abcec7ff105e590abcdc27707ba1f8ab21c303070e590abccc6030c665b62bcbc0cb09750c8e1c38322ac1b103c10a84050b7e47c4b068378862f0fa4a75428f903a1f8c18b828e97630fa41a84ad995b21a745d85161a2c25882bcac6db2ef95e4e098859caf230b841fa95e6af1f0a84346978d8c661a92bc5c40d2eb95e261c38354af0f) (ReplayFast.packedGroup 6 0x32c2d185cf0d921e743bc87910dbe175422d86710cee089425b912b0b26166cc1f928b306a610c1f582a307861e3c30787570ad1610e2a585d51d7e589c2b458358b9e12dc2c9912b30864104c1a860eb0870484aca848ea5173ed47db8fad1f2a1a24325928b244d61067d890051f3e3e1c7f3822d269560fe07180dd044a116c06b80e1019603d43c894370c1e0c2cc1a854b0916048401993f300260fac1499775205e1e0cc109777066660ec1c48f971b9e3f047df8fcf0c9e60f600e823724090e261c48a18b0773ed4c1ccfaf306f129c7d55835891e60d408a982e9d7f608475f58358eae4a72c0cc8ff30315e0620987592f01609eaaf8ebeaffb09b41cc9190afef0bb41798a46ae770facb0d81ef29aa40f2ab2c3db07b2263a945d5650d69390694588ed11aa23ac1fa97dc81ef3904b9d8e6101ee3752b9dc0fb01fe3672b8fc7fb03a139067568e41020a369a154c6c9055212ea36bcea50dae3ebaaf1c3eb0e1a19dc92282a5054600c41e383c30c1e0d14390878eab1316e4a9181d0a74f400c73184ad1fad413e4f780ad015e2352197c32f2b1140be3b98307274d37c626195189bcf413c6f38233049637c26f3cde7047e40ba827d04f1c7608c483c55a78aba2a12acfc53d0a6955a61f580350072567a4fbc419060e55fc3ae92bb067d27964f289f6a97f52fc73081031ba952fe08381091b394f8e1e383bb068936b6487884698033ebcad38dcc908f3ebc286cfab09523962154c5cf0d9205342868847096e44ac2c9849f055222648e48c010a912266364875b0eae5384307983103f640f415242a98d92173c0a685d50a1a0aa425b849f0f3a032c3c885671b5a472481e80f300ba60742ab8899147936b636485cf029a4f8c2868847055212dc2cd912b0f0656846d685d50ace40f466998268e37132c2f142a9908e14342e786c9029a12dc895849f05521c6c3ad87572bc50aa61f591c90f1e40f407983c305520154b5b82a70e1a124238dc6c90b9e12dc2cd912b108e14349f187832b421c6c6d6cdad2e751c6ead086c90b9e12dc24f845b0b46032c3ce879119a603cc0038055089e1244b90848f0e1a19f43b4854b0e361c84c10981f297d22662d18898908f1e740a6850d0baa4f8c2d986c90b9e1e4442391c92ad212dc941859300b601742a49834aad31b242e791c9096e4a0c2c9805b0a925c7c30386032ad15c7e2e786c923924a0c02a800722561e3c1f885a301961ab42278713091e19f42a5890f2ff9211e0a680c50f3a14342ea93e30196173c3648791108e44acbfb875b0eae183cb8f95b50cf21c4c318856f0b465f9c2ab8a353016608e2658966ae3f1b242e7850d0f061e443ce814d01964f8c42385d522565fdc3ad87570c1e12dc2c998390e264d44319983700b6608cb8f826cb0731b242e7850d0f061e443ce814d01964f8c42385d522565fdc3ad87570c1e12dc2c986790c5a18a4c1198378ade1502c11c05b25060b241d295d4afef03142ea85a32b42159c22396f90aae28f444cca350996602a423c783029a03143ce850d27c6168c06585cf0d921de43c886df08b6211c3ad87572cee44ac24f860f0cee1c4c48993510c6618c42a5849100aa03cc156889930665fdc2d19822afef132c47897f7127960ce7fc8ff51cc250bc7c25823917e27bc17688f2ab9f3e547d78fb71f5a303c7d9484788b61834ad086ad0e2619f433895b50ed21c6c39094bf121e0e94ae7450d829a173c3649587108e0fac286875b0eae538489587130c1e58b631686291163491415282a3006258b2286c84730664f8c0a683eb01da039c07886c92b0e10643ce85cf0a6a22c40be800b061204a4060850d30460e92423d8330b9e10649f180f1108e1b240a680c50baa15bcc0e8b858ab215745c258358baa159c0629826b0671b24ac393e30b9e1754c1998350eb61d5c89595e2b06b10641f586c92b0e173c3ce95a101da15a429a817d00160c24094844f0a1a12342478267074960ce07886c92b0e10649f1879d0b9e60cc89585350a7a244c33e890f074a3ec47d49085300160ce2e793e301e21b24ac3860d2b421ab438986710ed21c8438d879d0cfa243c22d8419108e52fe7da8f951f723edca5f8facb05360a473d581b8996606c8539829895a424aa5fc649244e1a2430d94bea7c717540a685b30b9e1b24b1384130f1e1d643ae93e3305260c481e956929c21c4c152961b0c5a4ecac18c2792a625a92c14c14d0baa1b242e784130f1e589c06298290ace44acac198310e1a18c45c997e7afce3fcc7eb8473200160c62ea85670e26471cc17cb932df3398cb7c8ff2b05b016c02e9698b05305349f186c90b9e104c3c7875d0eb2589c2ea85b32ad2578438680c50baa15a4c14582b85da274a44ccfb91f6e3ecc2fd86150c7e2262c14c45b17265f9e7d88e631fe64014800942f1f0e50dcb7c55e18d92104c2e7878f0e265864af055698d92173c3b997b72ad213942ce849d2506183c02a86770e2618c424853e38d92173c209878f0eba1d64183814d03564f8c062923b07d6580c01881f929c25f9cac153e383561b242e784130f1e1d743ac830727c60facb0194e12b065cfc38953e381e206ac36485cf08261e3c3ac96270baa05342d987730a6a4d4c0b4856909ca167424e93e3304f2e4cc0ecfb11cc6))) (q (ReplayFast.packedGroup 6 0x59ec077916d05924ddc1e383bb15ee1a0c9a097f98e760d12bf6c51d0676146ab68c1470025154615489f70aa203bcb6888a7082e173c36487132fda470432e95bd096e44ac2c985852a7a560abf6c6c90552154407796d10e26105c2e7916d05921a4425b85930b0a54f435657bb892a5bce21f86acada3229c20b85cf0d921e74386967b2c325b441139583298e12dab68c6c9082e173cb3d84b7298e2bdc34154c78b0a164c39d862b0a352bde364841705920eec1e3916d2c32173cb3d86772bc2183c1d287392b9515464fb85cf0d92578c36485cf0aa21e3c20994c713ee053481e8af70f3a032c1d29667092659aead3981c8aa359ac3648af70e261e0c4fb814d207a1e74b688ca5121e1a8444c84930aa132967d78f7d1f663e547db8e59194a3732b68c6c90e261a6c002957f01961dcc3198c6d040656bc6f582952cce124c96b95a72df12bde4fb86c90b9e2bdcaf1c05525052bde4fb814d207a1c34abf879d0d92173c57b878f076e0f0c15393f31b5955fe004800701e52bde38689f7055205343ce87832cd6195481e8dad0c5a1a0c22d97b70d92173c3bc86df15ee55fcbe0928b296252fc3378ff31f8a398c7cf90051bae3f9c11a898aaaff589cc1681792d312bde57b83a49b5b0a94bf64af78b9e18b4285d12b2b051406285850093ef10642e791471b5a022c2ea86c90f3a0aa46d695e301da03c458180cb2b0e10642e7912b0a6a55fc8d1962307d627dc57b83a52cce569c8008dd71fe640147f38f87008e1864815557f8a6a12dc2ea8a7515ef14f42b64a758b0a164cabf851c8aa35b442a88945928a29d22a8c551160e25741708b74928b251417982dd15ed25164a282db12495b466f38a75098632bab11d5130c621c4a53ac90314a20b8453a4ca5808a3292af1c5cf083259ec341873b0c5612dc2c985850a4655fe0a796d09b5b1b2407680f10b9e561c20c82a90f3a578c9298083029e1104a9a85352f72020cb7997bb029e0c1cabf833d07d636b2af1c4190b9e0aa429a80ed01ce1b24ac3879d2bc61244249850f087e11042b085112ff20e940be83430612588abfcd57f02d246b41a1562386820fac10155e38b9e1b2407680f1160644ac36f85cf0d921e740a6845b0e1a19c433b97f908320aa43bc83a52516243c1f595e303f2183cb1196212d9f1ce4b6757f9ab0e10640d587730ef20c1c3ac959d121e4a2aacec3eb2b395fb6487966f9f6a3ebc2558e58ac0b1ce428f4dc99b92373c7bf82431f514c1e2d285a113790aa636482a90975155eb0290d48a9b2b34a2a89ae85534c1c2ea856f0d92173c2ab878f08264c1c154854d01c212dc2c9853f2cde1c348d58b9302f63f9c7eb90011e66118450f566f8e265fb4b3757e782f604d22abd3070baa15bc3c193070552153406b80dd01c6038406585cf0d921e743b987912ff21a6c38691ab26a2001425b912b0b2623fcbfe81150aae592cb13982e8aaf5f9c1358557172660941c183990a8216e41fb81d3231646348a08345107a0f5421057fdaffa09cabfcc6c90e2619e433997ed0b9e44acb3796fb8eae183aa50d12b0c1d4c1e154854d0d92020433e9834a32b1f7ca2a4d578cfa124a657d0fb221a11bc7164b038b9e531c38f84130f1d23fe31998450d59215e1f594a08acf4c1c25b454d8baa60f42b782a90ace045436485cf0f221e74657983d22561c4c8d580dd01c6038406585a30a9a0edc1f5878f0d5a1c7c31996f923da211c2ab8a4711fe0b54581980a8a9b0aa42b381150d92173c657983d096e1c4c8d5869b000a038c2a68857298e5be48f695a690af0c1c20995af2d81153615481150d92173c25b8593225646ac06b80dd01c6038406585a30f3a1dcc3c886330d5a56bcc2283f10f065be429f85572ff228d42a6980b15422c0c16d8d568acf60f415486c9195e1c4c07180e10196168c3ce87910baa0484ab788570a96159cb1394c7304247b44ef485785521b246578713024255bc2e7879d029a60f48d580d701ba038c0708857076e0fac3c780c70e3e4d44b7d83a523da589c1b495a72329215e15486c9195e1c4c090879d029a1a6c00280d701c6613c063885723a240bc1d2584f85521b246578713024255bc07195af298e61368f68aa0b0970e94ad38fc530420e22c24c7570eb65382c22c3eb052a07e497d583d85521b24657871301c6038406585a30f3a1e44c1e811500fa46a42ea848d0a9615a4b1383a530420e24c21cfc31cb612a47df583d855232bc36498358e26048424896298c625652657c2a901ba038c07080cb0b9e1b240a6879d0ef21e4436f870d306a471c25b8593307a58a408a82a5195e182c301967b0e7a4d04c1fc3c1076e0d12657c5d5044a1a0c9a09715070632bc2b796f8995f155cc2288ff2aca32bab14c5cf0d9203848e384b70b2660f407180cb0b461de436f98490c16180cb3d86570e7a0edc1e1983f2c520a8cc2158498d92173c8e384b70b2660f42ea86830c5215bcb14583f9f5e4a2c7d584751b9958a606b8121307e58a45c99627074960f631686830c7a59ec32a8657076e0f0cc1e8115054e4ddac1ec0f50baa15bc29f8b933079611e1ed89cc8a9b20f48a081d30a9961167d78fad08ca4a2ac1ecff31f623e7c7f38fd71bae11d4c1e583fadf6337406358358e1a0aa406e80e301c2) (q (ReplayFast.packedGroup 6 0x1a84351826d00ba56a420b8dab2b853d0e2e78e41a2565bcc24849d393ca559472c8faf1b9a041472048ff8d92083c33e87130d3600140a682810b9e116c3b984192b0e03c407380ed0a6a4d4c4e9848722565d8c42388ff304660ca4e9c69b000a1dccbfe827113a623fa75fd1a3068527a648d945511a925be055896e839f16e43e181ce8503083c140814d055227a436480990182053c01a85210e723afc81e84171b5660c275fc5cf14ea12da4f4c20f050207bc1f582a104f227a2489d12b0d59237626584458986254a140c14d018a1b24154820f1226173c22288dd00aa02147bd814f005e105c290873b0e720a04164825b042a4a949434281882e1dcc14095d70d5a59ec38948dd8d920aa4489814d041e0314222822b13d2229c75f91c104323d0c3ab928b267e2374a5f89558aba255201ec14f03ea00f246ec0c51f6639647d78dcd0902041446e533f818a3ec46eb8ff31cc64004a5f848111b94a2e38686792d453d0e5c38fe71bae3fcc802898b1cc53afe20b82ad04561dcc3bc86df05923afc5c387570eb6575c33c81f704d93afe7d88dd7200a3e7c02285fb267e4b0a4f4c6c90552244c22285cf13d23a8e02e928293d31b241548913088a173cc0e8b872c4e5f04a5844458b9e1064ac380f101ce03b429a9353096e44acc0e8a75170e05ac3ab875b0c1e11140094913829a0aa410786c90cfa1c4c4f489131d7e01fc90a8ea29d7f07bc24a826d08824704751d23b22c5244e364820f0cfa173c895891293d3116c2e7822b0832561c07880e701da14d49a989e903de09b403f97632a7261043378ea33066041c7348e572696397a751cfb31efa1864ae749e9a6a610644f4807f2a723a8c30695a10d5927a634d80050ee65eecbfe827113a71a441974899ae6a031a107c6c9041e12ea3c1c7390c1d1546b6f8880875f27a4a2a8972841f1544364820f075e1e0c2a580e301c2032c3ce87910baa168c44c89d293af1cec29149d3874a60841c48fc71f9657e47d482b5047227524c3c30708260dda107c3af0f06152c2a880e301ba0384065814d0f3a1e442ea870d0b46083c44c811520824d041d28987011200b4aac420f8a961b2407180d701c2032c07a86df0baa168c090889913a60a141074927a346249a107c3a530420e246e78fcb2bf23ea411b820e93a7168c2a580c7006a261e75f983a875f1e0c2a880d701ba03842e786c9055215841d7807d090e122c25b912b0e26164c2c2857b2b5e05ec009830986123d0a2bdc6ad00261cec0a38522875f05342a880e10f3a1e0c2a586c901c62c0c065879102424a2c389956f23da0ebc250c5a5130d0ebe34d80a5075e56bcc1089e0875f12841d7857b117e1004527457bb032274c4eb857b13a91286aaf982713a6275c25089d4a5171544070879d0f06116c2a586c901c62c0c06585cf0ef21e4436f870d0cee44ac94585a31be20e94c1083891b9e3f047e58f97046e4d2a6f8c4132b061e3a3c1c6c90aa2173c25b82a90f06164c2c2912b2b02038c58180e10e2654f435695af0b4637c4065879d0f225792b02cfb31f2a08f47d455e5a3da612aa31c63328c535b63018d6cab031e0c364855101ae03742e782a9029a1c3425b85930b0a531c6f886832cf60edc1e182a32bca0484063814f2b01579682093410a391e0e364855101c62c0c06b80dd01c2173c15484b72256164caf28493022a01f438989132b5e1e0c32f80130eb60c240a397e6abcb1b242a885cf096e16142c980d701ba0aa4af2807d20825b4428e55e58ce20aa436485510b9e12dca63870d0b0a164c89580d701ba053424784410242031c1f595e505460f0c919878f028e4aec28f55e58b0a164c8d682932d4a051cb0247838f3a0facad783a50f060a841e39233028e0cf23c1c9f70f05578e14b834507824bea3c1c69b000a1dccc2294e107821e0c91b55e1b06e3ed2a91c5b92a46073a493c3330a4524864909567124d37c68d197ec9b5b0cc4bf94ca59f623ecc6e68f95047e569a2a8c5512fe92bde36b80fd020237524fbc73929c12266b13856c8aa327dc154879d0d92173c3b9855100aa60d4af18417114e03a4c17869b2256001447f88992b6e197411395e5068522668b682c90d5a0f1c1dd97f88aa3173c3648551029a175415487731132105c45380ef15ee1c4c652865d044e589c89595830c6212442b648eb91d60b9cc034ca58d36001407480ef22da0b2434888ff018a32948f6983c95ef1b2420b80ef0b9e1e74386967b096e164c2c28af7044e589caf0856c95ef105c2e7967b0d920b2457b8683255e18ac31685232baa053c0a396fd074922662e786c90aa2032c3ce814d13ee175415487912afe2c0c6d68713225640f4b1193a1113232944a284c31be260566ea847b1fa9226636485cf0c66080c44c878f0cbe0f0430797fb8e7248da44cc8990ad9588e36485cf22561c4c2a584912c4656bc1d29667302a5fecc1ed4bf12155fee7d78fb71b9a262c7d64dad8d922c0c2a889f7029a1e743c8870d1b592c0e02e8b029b5b55fc2e786c90a96032c3bc86df225640f46d6862d27e60fac15383c30f1e4eccac1845b2ff64a2a523c2ed148d2e1e2a9855d170d60d60a78082b05f1b2420b80ef114e173c38996192cf660bcadb82272bc2560c9a09714b05f105c2e786c90e26) (ReplayFast.packedGroup 6 0x27a64f4955f1a920ea448f92e711cd56fe16b8a56ab5f1014aaf5571b052429aa8ad5bf0a91474614482871d29360626184cb1205355e8d184470f6a18d41a14c239a32356c6118be71b06600c6c047238e46166c01e8d570baa1e9c1f29479227a4744204957100ba08a43399514aae317542b78c01255a60726abc723007a1754ab887a707ca10b41e0840b081255fcbdb8d56aae31c8c2ea859b007a0fb43d3842d078255c438992bf2db955ee6fe823b20ad4afe31792bf0d5947468e8925aaae355c4341957b2b9555c6314862d067d1c8e2ea803d0e4655c2acfc5c900ba56dcb1e853f0a8a03c4b875079846e094483c5571aae21724493841b0baa166c2b786df2b3e12dc2c9853f018a56dc60092ad2b012aa616e82e9155156ae771818f1b99567eab885c9124e0f94b7b55819fe63ec46eb90051f3e042402282b5046e192c98755718b3655a65c3953caab306ac2e880f101da14d425b835d2d8154f62ea856f1fe63ec46eb8fe7021211a44a953cb8c5611328e0c74d16e92d9e2ac855316cd46a68008dd720063e7c7c386130aea006c9e5459b8b3619f42488927073a50dc139494f923e24bc16a894e8e470e743d3460b807655a22cdc60b0b3612448d487128b37249c2cd83eb0c1600f43c8870d0ce219dc39191c1078648ec15351c18baa4704a3c95b507d610b48b694a187d6032c2ea923b089e49141538c01091e0c9419983cd079e152c2b4959d09be57343a49307267e25a28e0c1ab0ba2039c2058535096e1664a89844f02d615a42474d0d8b6e343420183ff15e51c8e33b86710e1a249c2cd860b24a6116c065803d0f2217540d4844f0b46123c2a585690b9259dc89585930b32127caa694790286544c8e083f108521024be085490e924cfcaaf93510e4623da8e0d4792b6a168c1f580cb085a570c3078335066257343a4933f23825282a89c3eb01da102c91992faa94324bcbff88f6a6a32964bff89e2a67f16dc68694712517100c1ff89f49227100457a47239426132cb4d459b8c16166c24891a90e26166e305872324fa00f43c88677089e123c600891307ca152c06585d50ad225a4b3b859b093e4a2c07880ed08165714b60528b8b6e4c1c99f472387da182c929925b038d182e2ea80070e460fac0fc928b0922124c01a844300720a841e391df068a0cf42e884b70b2615a438993510e7a1524305944118024d868f68908a5171c8c0fc83eb000e116c06587910e1a19c415282a3006a0f341e7848f2886152c4b391c1b036132c7fc8f851f3a37547f282b50462236a391c5d50e46124424984432a261274b3b85688e47175401e800708b61c34338867725165864307830b0f4e0f9420491c1090a00d401c803b014e0d14ad2872322ee0aec94e8b93308147062ea803d0e1a19c433b928b2c321e9c8e093070c1e03c40658791091e152ca3c92a50ad2172426f8549018a1d2460089690b6e3434a3883ff11dd4cfe2f08881110645043ef8d4913d14a2eabf81ab0ba212dc895860f06161e9c1f2840b2d81470692981492a9945fe01e87a69e0f16dc6864e41ad722422600d4bf1801355e0a9970894475ddc30749d78c0e55c2493c03d122717543d348ff87da5714af583408af716e4aaf85e1080a0ff444096df16ad00f6364803d09750aa69a9853e841f0cc4493414d8802562201ec5cf0d9200f406b80dd041e0aa42ea88ff1226053408a807b0ada136425b912b0b0a275c38993a10af60fac0f782a10786355a4ebc20f00f6035c15486730cf241043c18523028e3c1a0a6c5d50f3a0534154820f007a23fc489854b0b46173c36480d701ba038c07080f501961e4436f856d2c4e0484c1084b7225616144eb80c703de39043868a231e8737547fa8fe5286a3e12511c4c3144539060f783eb09b20a8c6ae8d57a4661e3c29e830893af13640a78035254a148c2a4873b0e7245fa489c5cf0d92035c06e8773010219f438981210d3600142488e410a1e144422083eb03de578a47fc5cf0d9200f406b80dd041e23fc489811500f6275c1f581ef2c360a849d083c32df21e3cc248b8693af00f4070820f01ba035c489807b022a0aa447f85cf0d9212dc89585930b0a275c38993a10af5275e36485cf096e16142c990412df214745c381472c4e05dca5849138552083c47f85cf0d92244c09080b9096e164c2c289d70e264e8428e81470165275e0f783eb0e1a19e4151844b2466051c28e4913829a0aa410786c90b9e0484063814f006a148439d87391226173c36487130ce652824e9c1b907c2604a47fc0811aad0a0632e9353191100f647f828105521b242e785d5007a3d0c02a93250b9e15b40428f7b09b200bc45387570eb612dc895860f0b0a275a01ec8ff0502175401e856c906709e4150403d8baa1b240a6820f050223fc8e0803d018a40f4b9d86a304f24d8445387572d4900f6b1385d50d921e740a682a9041e0a0447f91c10a96032c3c8803d106607bcb0d95a90e1a56aa01ec4d90b9e1b24453853d0eae274c3ad912b06121c4c307934d0c6200f24e9c70d0ce619e4b0c860e9067168cc1089d3106547062e78f438832561cacf856c91ff0a0410782a90d92173c3b9867d0e2623fc7a1805500fe121c25b912b2506164c2c2849f082e4d34afe857a9e871b2433e87130d3600143b98f4303de))))) (q (q (q (ReplayFast.packedGroup 6 0xfec4774445a3da4d442db85e1110211144414e41862a175419a92492dde553424885830ade14fc69acb931a6937964ed88b10b660f0c1e781f922c13296b4781a90b36215c0a1962093b70fac15195f5054d22c61f588b08f075ae46c045218e761e0a193c32700de1b34385892707ca51e42169457081609c4b5c95f318022422222d52110da13dc4ed432780de0afc366870b0e121e44193956d018a300449383e508520e5c1ce94570a4255fc22286072b4a080c60b8c9d185223e2290c927073a10a41f2806f064e0afcab6870b0f2206acad28445818a30043668ca512aa11142904ca5892210fcaaa4327864e01bc3668ca4984715bc6114ca5abe6570a193c0ed01ce06ac03782bf096a1c2c384803d124e0f942148397073a14d4ad29457115e0c9a611d1a92bad0c9e2ea8327018a30049b09437065e12442b792ad18450c9ead997e30b06161c29f83d30ade0c9c24897a503812c066f2832f1a3a2f6411f8cea8e470fe440b420f8e465a0a050d33f26a101be03785d5041e00f43d3938f041e1754050803d0f4e44ec0378b010e1a32a4ab69479207a53f46008e409603083c050913b00de32924dbc9b716025ffc5104ca58baa00f43d3956d207a4f52337c58f0b3212da107c20f00de00f42ea97190f4d083e050956d227619bc107957f00de1b7c493841b07ca51e421683c1194a5c24b6e851321a13296138805d2b9d19be389820f807a0284386956d22765b3460080cb0f2232942ea803d01421e9ca3c841b2ada44ec06587910cde19f44aa820e936f16944db420f91ba15c4440888322821f7c107513b80de44ec49349e987da561246ac0c103f2527cb9a420f8b4627344f4951b13de557c6a483fd158d01be03780a10baa00f4ab68927073a0e5c21480cb0f22083c389869b23ce152c46a85a3275615b42e48a59013240f4060916d254a56dca9b4a59980211144798cb31baa3fd47d7955f22ba0944200840514b14eae2a580cb0ac215ec4798c01013240f4060829708825c84ade48d5814201bc01e892708360e5c1ce820f23ce152c389956d0f221b7c06585a31ada0314ada8c01123623540578e591b3a39a47328e5704a218fc15a8045261d479e2498dad2bf246a65c395a72b3e47b2868cd6d018a56d4600958109262552107c927073a0e5c21483e5083602842ea803d00de55b43c8870d21a246a49fb957f207a491415381fb06660cc413e925323ce15b426c820ea3cf19c4242958d0c1d46a6ab693f72afe40f492282a71b5a07ec192833306620f341e792530ce25dacace50d1819603143378c01194b152c06285a311aa246cad780af090a399c73084a71cb919be0628c010cde25542228ff28cdf1b7c33895b52b0219bc2e484d9296214fc929805b231658ac28f44dd89ba0c224fbc2a5248a0a8c01883cf0a02215a492cdcd1f6608fc7ca45219f5e329429095bf1491148617482dd155d01be07885d1014200f42ea89250f4e10a41cb839d0a6a53f4290806f0e1a27dc2b6853d0cbe5384554c30b2ff527de35183eb01da15843b391b106ba197c51189f680df14842ea803d014224943d3839701e20e74a7e85d1085214d4142956d01ce06ac273871321a2494c25b856d0b2616640b5820f2a260a9401a8aa9235201bc2228dd504863e128d4cd811baa3f947c28a759faa118c9ee406f85ba2c04265806f1ba914862e885d5007a028449287a7085214d41ce839707d655b407381ab14ea1c3424991a9018200c49b882972d7e479c29051a99b5a03c4a7e91ed2cd527de4fb834494eb0fac2e8871321a236b425b82a5248a00d453a50d187d606ac338867714460a9492282a300620f1c1e788570e725672511c3eb01ce06ac0fc8325066654e493b96030ece288a492c9250a96249c21483e5014255b43c895590ac203146008ca591c656bc48d4aa99f5e37347ca8f7d04623602492c927072e03c41ce94fd08520f9420d80ed01ce06ac05086df21a21c348d49581194a569c554855d12360b4c49251a9892a5eec22087770d224bea868c927072e03c41ce94fd08520f9420d80a12ada00f436f8713018a3004868866f2b0143462e884d921a212dc29f94c72765434633885d10356136494e95f12b4a1d926f3c1ab2aed34d66f391a88e475a1412682511a69166e1f58325066255340e08587284d02862cd93ab0142016c39190798a96585c5c34723a75602842cd805d124e1b7c3914a3d8baa15bc8684723883617542b7958081431c8c49394790b361754050938f081245b41ce856f2b3e55a2079d5eb0389028639191df124e51e41f5859b0baa59e4ad4925f01e61c34a7e8c01014e0a840508a3d12125ae42148deb0ade2f9c83c8d18a7571c8c49394790836166c2e880f101ce102c89e853529fa4eac5c992ad2bc6569ca9c8c0103f200c47c295ab048637529d5c5d50ade1b7cac050d191ba38b487690d11ed641bc87d8463214609349d555f99bae40047f98f87049636029fbc3eb01d209e49fb82a300660302af2c3db0371578e26592ac91d7601caf182f311d5578ec1588e8a3533fcc6eb9001090246a2aebc3151fe6375c8008cb51f3e1204197823f2351573e13887131ada08a2ae5c0471699570e6008966ab5f51543ef888311ba15c246ac8e72b5e235251ed67714794b9e4c48d4912d9) (q (ReplayFast.packedGroup 6 0xd12250c4910add0c2622084dd00250a0e1ed915c82cf17548bf833b00de0f9415c8397073a10a4090811f01ba059c250830905050c2e122822d20e10c2619d806f007a1c2c386857b0ce219dc18582a3078e0f341e7854b016656742718309253a3424b15918b10ad15ee2a58913170e15ec30386030c5217243b280b310ae1384a2d42838a9601bc08f80e329fa048419d8283293d293ea7089b7835a5dd2185c2930616571c304c7750c1d15ee337830a894301bc19d85a3072e047c07180cb057200f43c8857b14690c962db8a3686170c941498c2507a50a0e8f68c17124a0a4c1978bcd04a232e20b3c06f0676047c07180cb073a0ae401e879102ce1284141935082cf059c141c54b067601bc0908a4f0e16047c06b83970572031c01a92a5091e41e20b3c06f06760e741cb811f01c653f40908a4f2b72332c386870b01ae037406580a508520ae41f2841b007a1e4436f958102ce0a0ca0b86090cee0c2cb3b4609936e39042d1857b13de0b4c4fd457baabe10041fe840515e90a0e304905f050619bc95292fa82cf37b40b388830af61f7c4f7933f12ed293e19d839d072e01bc08f80e329fa035c0658121057200f43c88a4f23da1284a5e4a4f8066031a19dc33b124d12d6070811e867712d4037833b0e161b14366803d24560ae465482252d72528465482252d72168c3c8811f01964d4219dc03d0baa1e9c03784b52352038c06e8a4f067619cca68947904510cee527806f235212d438689d301ba498c1f5842d07820f0c19d83eb122619c468683eb01665b3c4fb4d0d8a965adc24749138a961a0c5c386550b92585c05981310a7d0cee25a8a4f0e1a0fac03791a924c610b41e182a30782168ca3c80dd01c6274c06582b9007a1e448f980b30ce20cec4fb430982f60c245c9433b89c60cecae687491a1a28dca91955f02c2244a19dc4e3067604d40ae9523146947ce4e98683146a548c2bd815d20bd293e03791a901c6032c15c84b507d600f43c887131952168c931829d28f210b426a94fd07825ae419e80d126a2152c24a95a693a718a4b2b44b5a6e61c2c25a8271235200f42ea87a728f2515a25ad3730d9a1c2c358806f007a1e44a638121023e029406580e1096612d479296b913a655b42d192ad0a96124c9ea49d3a3e648dc2508aa50bc2293c2a5877d0926232c46887df1006274c9734a4f87f2100c527459b8b6e166c2f054c7a6e61b34385806f007a1e4415c811f28f2032c79296670b4652f69a894a18a96527e24995a68acf17242b353aba756031a9fbc3f907ea0fcc57a53d58aba156453e5373a6e6249a70dce1b08e638ea0b3c5a5135227444e1816712f14eae0088152a6a347cc9a889df080a54929b9c3e500de46a406b80dd24a6498c21683c12e6a03cc0635361893e031a99fc3e103714ab68f993510bc22204a9089e0a4c7048403752379102231c4f094f9154947ce2db85b913c5479e1f08acea353047c0375161801a001c063515dac9e06e2185c30b2d8143466fe823120ad417e2e486552a2939066e68faf08ea3eaa6f6c0ed0b46178251eca3d20be08dc7054a3d849a37b24a9cdf920aa08ec83f40ed8b6e16e42da8a2c80df28f436686b112a6152c076806f007a175436b8e410f4d3afe31a844e9c831e44a3c85a31bca23cc2f088812282231c86891d5128537962db85b911ed36b61fb8d4e9b4f0fdc8f94921a8aa238a476c92111d9360606695fe9a6b163c2cc84bc9a1317242a04cdd81a25752652c70b097502fe0068007017d2e46b8f85e295ef16e43f887df2282220c0e981010bc5254e0378af712a61b5c4aa495395ee28f4385806f1fe61b5c6eb90010902254a57bca3d0e16124a52cc55d17210c2e1e3830b2d4528f603784ba9447463c29f46d78dae2bdc6d381091d59182e305844893ef183c13e96a491bb16dc8e948d59d7e148a458c5930b0a147a31dcd090bc5166ea5e88808a435bd425c4509893e12e226ac3c1076e0cfa193c045115103b62e8806f007a175407641bf8ae2473c21240eda28e102c3d340a18022002c061406f807a032c03787090e161b3425986c50d7e12d419383eb037e03b4b3c852100b6017426a8ca919ba5ae40fd860f061648dc93184a10e921e442ea87a728f25de42a580a089ab1c2c384956d0baa1e9c1ce839708520facb3c805b0a4255fc065879113b640f42d19245078e0f341e781fb0c1e136c91b859d2ef24dcc284854b0ac2237452c8fd5087312b473040ed864e0fac493840b085a01bc25a8927081614d41cb803d064e1c241f581bf2ada03b40d586c509661c2c4ed83cf09aa10e44fb81fb144510e6b64843889ab124c24885610a12574221ccdad116106fe19383eb00de1afc36286cd0e161c2401e86df124e06fc21c93d501322352222c12d02a510e60df84b509661e44214839728ae10e4abf83eb207a491460081fb29422554a9e4439873a0e5c29a80ed035617544ed85b31bca0f3cae883330a72124c8f68d812b4e3fca0dfc3eb037e32a47929479085a0f0c20582a32f8250dcb5c84912b4e28f20dfc5a303520fac25a84b301961e4418a85d508520e5c1ce859b2d1e515c15182a5079e39046528857026e06fc2ce84d508721ed42b7863b0c1e137c69a4439892612442a58439088944ee11682431bdd4346a7c877d11da) (ReplayFast.packedGroup 6 0x1dbc00e92eb24ea13cc27592bd26e6069408482e505c20b5c04b8891060a1c74398869f024e126c3d9815f0f9e20b2093c7b709620ed443083e30ff206d204bc22b034e34ac2ba8ca1189622743e5801d112e45d495e80452a4a4bac2759275268e22cc63e82af23ee191410883830bfe12643db88310e6a0c0c1aa92b503321fa404b81270f650d566958c7d0456069c1c18645008a08441fd83032c860d540ae8165078a28d4a298ba88f6f1fbc3db819902be1eca625d5250456512a622c7751b1115d665080451a5619140d3826304564b0c6228d770e0204242ba83330662365c63886150032230e33488c326e515d602292c323ee312c322821106921dcc6338d991aca320c9a38c2f040e364c2ba889523de48940b28c8d00b63132641c7c523de4bfc9124c67a8621d2432f4c4d808a081c04c8d93235a15d4094889d18e21f2c00c8072988b34ac8fb9431045619140228211034e1dd432c8c4524524d1c6268c671b36528c6419367040e5f1c61953678eea5f1c6ca4c838c721ddc19981ef0d5a3652633cd2b0456069c0229367188931360229347069231346be8c370e020424039801918ea0cc410390190aea22548f792250a4e0594647805b23613116a18865923ee1dd46228d691ab24ad40848c8318ce1f2c44e94a31b12359a633c05b008a4d1c0398c1d00320264a308c669b371bd42ba4d8986665f1a48ac6e5122934ae0d38263197134169a58d8e869b1dd43b987630eca149c1a495ae834f069c65c8d2b194619acac686730caa19d4329834d171d2d3e5a78b64869b0f2c1e283792b0250ac1a6959f1ad10d361e583c506f20efc23684692aee10bc6bf8d8925ba143c1a08d9b069a33ac62c95851a09366e6928c751b36561620e831d164936266c4834d19f156061e583c506f256041a69584ab5f4b2c9124d2b834e328c3358beb0c5a18245ea8bd9079e0f141e586550ca60de45fa82c91a562fc20d3c66b0cc209c20d2c1a5034e1ee2ad5c46f008e4d9aad4c7750e79499e9339356ab4f005c00c8bf8ab3f0f3c1e282c91a2633cc6958d64869b0d345ae558d8c5a18263bb8608ab0b2fd46b484631aa556065ea8cf308c633baabbc3bf078a1dcc21687a4996b32d423e8cb2aad31854333553d87162df2695c34d056a2bc2335c66b1a5654f4aacd55908ce11cc6a055599ab211846a2553d88b600b431c844aaa7718546bd51e18c6e1cf2695c265197119ae1328d2b1abe34ac132866b04ae3cfc67e4d2b84ae556412b866b23c254eca9e8d2b23de08ac8a692c304220d243ba87732ad21db432c92271ac955a62938457195534ae33582612ad23cfc6955569845619ac8a691ef245e489c6b4553d84ae326aa9dc2571956014c64d51e199d647bc9138d129a7b343c68b84a71a3d19ae130825704ca08ac42488951a7a34746758d0b0c8a4d5c69186370cd634948f08d19256e343c8bb861709ce10f4289802518b9478632293571a461ddc8f08d0f0bf24aec32c8d210dce345a335c64526ae348c33586171a1e4adc68c93011a2534f644a826104ae09941158d3d197150c63bb87750c72183a9d4d53d275134f6a9d8d3d2ab250c4156956919e633bc30b940d19ed55a646d8d4127521c046ac5431a86234ac6938617281a34baaacc6430c8a33caa18c7770ee6556432c94310db95566aac95691aa635a430b940d1af955a61a6944b0c2e4b546a0555999e6544c6774d3d8eee1dd431c860f0c7a196469e85f90e0233da69ecd3d2ab217e43808d7d26023562aacc5f92a7b1c046974d3daa7a014caac8d311a7a4adca518d3aaab34d5caac8d6f1b121c044545559a56e366c45487011af554f66ad9357256e359aa9dd1c3287a35daa92c6170c2a354296cc651045a4b648a78beeaa430a240f4520d809608e4159920ca28b18d48a24c8986ca3222a6fc79729bd545634e8962aa27185c2309280a98f0fa40e054bd8ca6196c136520d8c8a483208cc02b023107361fb83d70606107c0e6883c8d2b04f434a94baa9431acc40b549f87ee16e48e9545b8b8e102c29a53d582c247541c396e89e470e9c1bd4e3d8046188c0f64dbd80ae4d022fec5fd0e6d20864108e3d032236f2410c193031a3c8a17dc053056a4b0c41082faa7870d248a692dea78301540425347802e08dc9a35373808a08dc03952258ca248929a8c2652add4cfe8f78458a5cf0c6c87a52ad9f0a436418f8f0ea4c70fa4be249518996130c4a84247849a091c81f463b8b6e18ea926c00f2e5548de91b8a82a4930f0c217523780da241a524c69d149148ae20595daa3e705841fe9588a3cf16bc0e451458b5a157c8a251a9a8ca48446a7515d86064932177c2ef2dd5454602e9544a0f3100c783406f80de249a838c5ab2d5d307e0268c1e9d7308e475c505f87b6479a609c02318253e0e31489489c830f7ca9d4ded86225dda699c3cd000a1a6c1de82a69a1b006c7c2481380a6204a611c4051a652e1e01391509227172425c457b8b7e5482190c3dd06410cee0ae93c282cf016c7c1406f82ce0fb419d806f0dbe51e41ce84290242047cbf2956d016202dc07180dd29fa244c5c3870b278234346118491249215ea611cd0d2ada06a42ea8c229a1b06a4198969f065d2e1e09080b1023e037492980f387da03ca489d56f257e15ee1f695eb2b8a))) (q (ReplayFast.packedGroup 6 0x348411b8d0286130c240318025286213c4249876e8e7b011411b891489d717fc28f4309804a50c4337865b0ede121431e809727ae12643f786f30c261f3c334889523de0c240848d13244e33aa184c7ef0de60094a18809727ae1dbc242866f0cb61f3c24c87b7275a1a6c1e783bf054e13ac04c873d120e038406e9437061249bc3b247ef812e00943db94310cde196432d876f090a1cf424c87731abe347467e8d910df608dc54f8a8f0e9a4b523e7c063079e0f441e2820f04a22c023dbc0250cde18e43ba95548edf468c01247659972326c6298ca10c26006411f473d804a468c335c561286d08fe11f864502121c044614025804a32aa31bcd19049e34c22bac4ab1831009665987770eea19bc012862d0f9d00962ba8097094e12a40128d8b2ade309a012c66f0aea12a42cc858f0972009404b8f250c6e1cf467582510cd62f5239ec025012e08fc11c8bd90cd7015408a97b88c6f304411c8c0c8c431ddcbc645758cde15d46a5862d0eee1dd43e745759a8a009424c86430aea310427a8859113a343c24c824f04a21c046938bdf086a549433245758c8635140128499012e343c127825104721c046938bdf19de00b402a843525da54946a98665112a47bc22892b30a4e31fc9e7851b86ca22e227ac04d269d00960128ca689e3194c33743558e1619ba0efc831153500961aa84a709e218b41aa861d03be009409b8499012e13d4ad484e72d7e10f462288491a5e47bc0c68be5005a122c1bf93b3190e4acc6be44f5826e161c2ca852309e913c61aa81df026e025c2c3859509e218dc29184a709eb35ec27a8a8c89e30d542788355094e190c1aa81df09321dd468b86f50a3513c62538d7286ab077c24c80970eee1dd41aa8d750c661a9436f84f11ae6190c28dc8c509ce13d439e8d7a89e31ddc3ba883115090d561aa857503be04dc1aa96bf0932025c28d8661091a29f427884f51b0d146e0ef813706aa5afc24c80970952188427a8a7d091a1d94416435583be126404b851b0cd60d54254862109ea29f43b2882d1b151d9604b87770eea55bc3198c270c1e19c4352435583be146c33584990952544c1aa86208cd71dd48f0451b83be04dc24c85870b2a148c28d858f0b3212dc2c787750b321ddc04b84990c6e1d9462284b91e4a025c1e28773079619ac5488aa30e921d341bc8a708ecb15842af8a810c1e132454186c5096d1d56910866e8cd7126404b866b2ade1d542548c368eab1dd43b99045060a1d8c68e8cfd0cb23412335c7731b16411480c451b89ce009430b843d22ea225ca8941df996612a465980970ede50fc2ca85870cd6146c253809703be139c24c87552ade309c32191970fdd1d563b28d8a8c43025c6ca956f1865077e2738097287e129c0ef87b70eaa55bc3108d9483bf50843168499012e163c1e2877307961654245940315124d049d9854900aa0dec53f81df14d6282c3a68c8e8eab126404b87b72ade2fb468f8047003a4bac0848754906319c4307466b99661dbc3bb84a70cd618b441686a50e0e19ba416c62d09321ddc3ba8d1f0c1e195c3298cff0ff34d2c6c947cf8ca6183a3dbc62d09321ddc5e08c2b003a1a94608870702123384617466b8952129c33587b7105a309c5e080471a5a544a3dbc0971b7a1fe4418466b894e12a4335803709221f3c3db91db105a20c65fe80510fdd20b604b87f88f6f12a42538097006e1edc041803f0fde1fe6ab78cbc8fdf2d3461347b7812e50fc01b87b68f9f00dc04b858728ea05540ab941d2e6d19ae04b84990bfe0cc4319947518562a1c248866b017605523dbc3bf0b0e01dc47f80b1038d1dbe6358097094e12a4637956f17f11d96321919716991cde64d823d19451cd63ba87730cba0d9c3b2466b805a0cc4333d73702ad15d631b85748bff00dca0f419b8fda066a2bac0970eea50fcb5f873c8933116c24c91a31956151e5e68463194d049e900812717c9126624c84f380aa13ae2c785990971126622d809729090fee37a8d7486ab45bc93a4097995619ac5e68355012e096465c4355812e08ac3bb877508de0d5431c92212b5617e41da8d17238635da1dac7010dce34821aac46f0c86011c04b825504560d541da8d0b1a4e34ec1fd81f503de4ea400e889d0f9601cc07a810301fa305492d8c3e876b011c1158b4d07690fee3ba97c6876b0d546a88193031a061c6a38c6318fe144c8cc4355845611bc321804724cd0c163ba87730cba1d8a0d3c0372859025e64d8d2b0cd6025c0d3822b0c8a2f641828895229a47dc5e283b523de225c459835517ea4ad45e48be100a650045f0805b188a2fcc38e861506920efc2c3877323622f1c0e283fb244a1d344e7813b027a1cda1fdd20117c90f8e2309274876b4b7c5f0435586aa0d241b492a117910d563ba8773115e2f849f58bf0860b025c33581a717b234ac322822b02be199c30a8c4517e50abe5f2847d17cd057e3808be4812f34ac04b815f08de01142a341a590b24d3a0afc097229a22546958645034e08ac3ba8d8902be1854a9d8d23090250f20afcd59090219a43808d12812f34ac04b8481024f11bc6ac4097834e1dd46c48d2b0aea312c09380971981049e2ba88951e7e350204bc0450456069c69585751942312c44e87cb268e225c8ba84bf1136549463e82af23ee191410883fb0706) (q (ReplayFast.packedGroup 6 0x1dcc25b92ab0ca618ac36e8547055a236c64d522986aa1a12909d33f100d481601591eaa403180c3b14af787ee0f6c2d281b90fbe2bdcb0451ff8722319a8f0c13d0369461e15382a30132461a8e7c40f04f20c1c8ad95fd035e34ccb9a8013305a5d328e1c40d2e151e1e3c38762a3330f1c1dd833c904709141438822a32f1dcc3d25195816e4e225b4cf2b1b9e060477241198232004c0588150913729941c88a789123226c4484b6796ce2da26e5c6332ab9309661280a680074c74001920496e3002c95146d1af021b425b4cb690a9e2dc2492c9251b96376411b8fa09b97094411c8dcaa2df0bcc212514385da5baa0dfc4d105f206fa89dc0df082a46025e3c3d7227517968a088c70bca2f1ca6f513b87221082868c5cd1479418e1eb9552918b0f6c46250538b0e163c2f94e738f2639ca6c2c4071b0940a61cb91ba9dbb16dca534e738806528270ac40922d9366e05d82a09b3305845304d978b6e1c6a6c8d7972abd36263f085de87c30f84a5d4d85872e506a123c247207e411c1268de8848f091c70a82432111091e12382411c051f9e2028d4e845f40a41178241048a08b4831422f8fce08bcb614d53851a0a1c8534d519bfa09047074d4b804a3e141448d1699d70f3c6754d419f0a44ec8684d3b804a0a823f3d0530466421a167c4d7027a0b3c3f34ce987ce33a2695c7970e45349609e8eea9a330f9441c4d0f87ce3416a4d975c9a070ffc40b4bc99792390267fc2e903c639ca620c5b7188128f606f8a3c99f312a42538e6699df0fd42114ced87ce526221ccfd508723fda675c025054533a658082bd271d323e09e9070991b1e8ca4a481f87c2207a643c025079e0efc1514c8387d210b263fc18d1db931f606f915498d716946204c679b5a450caa9469587b61a52631c5a507b6527a606c3ef18192546264895098b352ec09e87ea98a7154c3fd8dac97eb105c5fa4c4da39e1082625c03d2c0118868ca888289e31884278488b8b4a222a622c13f27a931062ef88731c811fee3fd85de987f10048d44c37804a4f62606c0bb22cd2ff6132868297eb1b2c1664bf1873a023241cc39710712f9e7e08dcf08de3f1a5edc4631bb12f56674945e8fe71fcc0db4bc990e615c25e3c15d0e9215125e2c26504092ebe2e085409723102ca234b8b87ce5272580c40923fd2a7e30f9520951f0a245f74a8985124b62540c4d5227929f61f3933694c316e41fe8b90947b10548a34a0b822a4de24c1c5e90bd616724bfc30707d6535a4a9c2f9084924563fa886f09ed241e20c879d11ff0f9421948c587f21082461c4ab1fb522e651e8952916700a4add48a986c24dba348c68d0d220b3244dc13f0276260a448ca61027a25fa43dc0592681218602080ff090201ca424c0470036484a418c6190cd120b61f494948fdf0fa496047658eca40047f984671fcd1dbe3b789de8f9f1f3c797852d1fdd1f3e29585291e751886122862082bf187c0af47b7848a0924840476f8cc628ba3b2c7651fea11ac7f2476588fa11947f447558b5a17ba31bc6371f6609247d44637848a09047e3462189e2092484144f1a1a6090485244eb8c320914a0644998d1a5d843524309952e2ebc3318b8a83bf009c21e415f851209040f44025804a32ca04bc6f1176d0096012815f012e121c8d14097804a50c43f780970b1e165418481df0a7e2a420efc66f09d6077c01294310932196c27887551a310c2631b8025061218e43ba87cf0ede1edcaaa86208c6f025c0ef84eb0c6e2a82275c76502be009431c80970b0e165421a84ea8f9f1ac433747b79ac214a480c476f9aca36642948d848ecb50dc01247559a26342c67587b71a4913c611c824f19d9077e0af80250ede122465c415f99561ddc01287750c721d54012943103be13c45ec815f0dde2fac3298bf089e3077c1848499012e224427887010dde1f3c6c98d030eca55bc43d88488f9f0094a188499012e194c6c58cfd2ade21ec61344f183be1b7c18486211a3d0c9e2ea87a283bf0c240129431012e1f3c27881df1a3e3474ab78653182234844c5967f284231740c787f91a31077e24c802528621f3c2788891061218f404b81df0ca619646c58cfd2ade08dc193920483bf00940ef8cfd10620934676942118b2063c67c87f9890a468a0efc0250c72025c24c87770eea08dc9a58d8f03be468a278c4f117d51f3e24c882d0f9e2f645ea8bf104724d2a3e7c661004a50c432f8309012e4f5c24c8773008e1f3c4188861112201cc00b88492ade1fe468f48918612025c08481051a3e55bc60848618f8a4f0c641484998224d2c61748318612025c67f8d032ade262c606482d8cc20c240129431012e4f5c24c8659105a011c3e7883119fe33acab78109064e4ae2418c025008e50c432c8309109232840238499021220c49b948498cc2009431c8499012e0064193956f203231bc45485ff1a6d20c624c9228864f009431c8499012e005cad385ff064d20b601294310cb2025c9eb849917b22f545fa823900a622a45ed833317e63d04a514309804a50c431e84990b32163c184882d10622fac5ec86f30c262f8425b865b17aa08e49f34831812e00949d6869b079e0efc1538025012e00ec2cc858f0972015408a8082905b009427894308fdf196433747b7847a4c02193cc27181a30dc1938c148ecb) (ReplayFast.packedGroup 6 0xd5409387370cc200940ed826f1509076e09c8355024e1cdc3308025079e1dd41df83cb00aa09ac9a0833d14be212439f862f054628fc958880a824f187410780590c3a049c664813906aa077c1e283cb076a0d6411581db004a32ac64b8cbf196631ec30c80512055076e1e2858f00b2049c2cc83d109720d2c08a81da869700941e783bf19921dcc3bb81272d661c2415187752442187409c8355101619bc1a58c04876b00943bb83cf0b320efc2c78773076a5acc38482a309721d144058ad2869700941a58d2f1f0a35646ba956b0c86469443f434b804a0efc1e584a909560d2c69b8ce3067e365418d8ab88cdf347c68b84ab18210ed602c8025076a08ac33787450e6a30446858ccf1a26008430c9281112e46848f181eb18ba0c54a3b898a8e6b19bc39a86e90bf2225c5ef91a10e8a0efc2c3942f182a478c5fc802b184230640e392da8e8b00a4a044735804a35946728d390c324a0444b91a12ad6478c6178c7100523022337c66f197e1ba42fc8cab112a47bc97c8c3a8cdf00946678d211a2630f430c959925010ed6330837f00520ed4650461d8c3a0d52093c3550cde049c337820f86aa198409c802504e6083c542466f999204e41aa95770dbe00941df83c50796016430e842d0ed619bc992833d00b2022c0428215005e00a45a78d271a5e12a460a466f8baa0ab401280f5194232ac64b8cb31046307c602811518751876655846719650abe017844883bf077c09c80250eea0efc1e5866f02720aba1acc71f06f60882157ca6b004a0f2c1df833f16562b5464b41df94d60d5409c82af1a8e009466d8d31049218643ba8d5b27de4a0418a8b3b112e45d40ef84e70e8a18bc6c184a71add0abe53582af06aa04e45ef8ca7194618643ba858f0ee61654124884d0c3a1cd41ac8d671176009c30c877522ea46840ef81eb09ce0c543a2862f1ac2129c6ac47358c322f845f993ef25020c5444b91750e6a077a30ec61d195522ee44b9557117635a230ec2490f76213430c87750b0e165432193ef25020c5444b889522ea47bc0ef8c9109ce309c6398beb0e8a18bc30e4c2798f63086094802b18c930261e883c5013204548a481da819f0404067461d98de317463a86410c3929ae65a8354869718d43178d4c855f0d541a582af06aa198409c8025069609bc39b8a8486970d5465a83c5027200941aa866104d61cdc1e58c091b7a0ddc5358c7b19360d2c6514c09827200941df83cb067a297c6048848983b0e14b9e4c098eea161c2ca873f0d5e18d428e4beb8d5e49e428e4b3b9a620c6c6c34ad595aa328a55ecabd0d3a2cea1aac35519712f463bb8bc18c4e1a921aaccc902720f141df842d06aa465a56ac31b198127ae0158057025205f494d8156931700946858ccf0636348a424c02510923344673831d18ad21268fe831b063e317a405c0251856333c608828d1a3d1d9602c825f268119be42f8635067a1cfa2a3c659197d0c069098c12855f0abc24084831add04e66508cbd027200bc9d0830087f755ac8d29450876b2f7c65f8cb9285e3012180ccbd02720ed41fd830089e7096c04443fb805e163c1e28d1101090c0618083b5197a04e40178cd50b32163c3b984b709721ac4065940718562b54a5289ea876b13cc09c4301827216642c791e91992151c65e813917be00bc66a85990b1e0fec115825b0eca021442483b50cde362c30f83008cdf33242a38cbd19aa04e45ef83fb0456096c3b2802f010a21241da85990b1e1864180c4b901ea4adc0178025077e0f2c08a8c2b089611243018511068a19bc403880b229a20940718c2b0eee1dcc36e86df0602106c1d0834925be35846ac84ab183919bea0281e718660c7c5fc43b5879e0f143b9871305921e9420d898b1a6a0ed408a866e931735cc6c58d5f1b1e0a2437d82fa909333f4679846719ed0fee0178088876b0ed41fd466f98562ab415a8d931aee12ac6174139997a151c6648025131619bc4248f85273a337c6718bd119b204241288047027200547a248499092049c1228bc1112e22548d091ef0a2a000400d934f17c12f061228bc11aea356437a864310612f06122943c909335cc6c58beb1abe042430f82430d4f11a4424466f99aa1ddc31886a70e1219ba4c5ccd5004a1ddc6a5863126e21a9c36f870917823e1466f8bd119b23024672825113152f061438c2718422f0460e8d7b821250d26a5c0251a7a352c0848d7b19c6362c6b08701286935ee6a58c2b006a009414486fb19be336412880471e89352e0128bd105122fb26a2c481171d34f66a58d7498570094615926719c530ae14482871855335601283cf077e0a849b88cea997b151c65c9559171d2f7e0128c96951f00c48a4488f84b60b1a39ac4e70d5d187637a861d004e0a24aa5457588e62e3a2a3ccc9004a1ddc1e78775077e151c32b825d0c1e1a1460392af0c561c2c151922922a234f42ba8ca7197a009464b8289147e090c25384ad17ca4ac46104575804a1cd46a28cd51a9a0a2444792b10ae9223e0128cd51a8a16642c78bdf04860424a7488f88e6b1dd43bb860f0c221cd49508d751af635f438e8d77004a3e143448647111e201c2568a8f1842090c9588be4a54311d4253933917d9499e1458c08a45333242a3825d0d0a1c2c69a4547999248a41aa8267045632ac3bb85990b1e)))) (q (q (ReplayFast.packedGroup 6 0xbf612286191ffa50347f741a5848a55ac28a93991cd90006043901300023e4430c82451fde3ff427a92c52819007e3808ffc80072a7c14482fc8003021c8098ef50006000400f80191cda378435386390076330c12b80592ade30dc7f790190cb6407c35b91a31156116c0d240038c7200ec04390131986000c6f087f904ae016461b8fef0cb6013480f91a308b64d3c3ea88551cda4d14ab786b720311fe604390130d4f3e948fb881910b21a9a001c08720263bd407e8251031a06047e78f3b00063e948fb88190f9621847fe400386ca095402f8221044e3fbc156863d08de000a353cfef09ea3ff2043cfef1ffa3eec3158ef51f16194c81580870d4e3e9473d8bfd1f211a9e31587f8810f3bd47dd80871d6604047c586531bc2006423492e91f4a40a4353825d282d40a66f090291de940ae24484851bc240a60c790089f17021c25d47f984be5052043cef5010e016c02a8f3b03023782043c0871f223e2c3fc90089f1741046f0889f831e3bd2043cffd1e8a3e9404390092616378444f825d0d4f3e2c7e740879dea3d147d286a72052063c6f0825f005e021a814cef50912063c6f046a78d4e40240c78de104be038c8a846a781ea3eec242930b1bc20484121937120323fbc30f82890d4d3e2e0c9818d20124b7477a4f459f7639ee73d8fee9e830a2480c4ef988ea3ff273dce7b1df237842348ffc9df339ec77c8fe108ba3ff277cd0411df139ee7a08de11cf63ff27a0cffd00363c4608492e89df3404c77c901308ce3ff277cc619045a49a273dc22d1cf655d48094edd9e82503273dc22d27463acc02a8e7b1cda00a479f8115100e2e1c7f0848926e24f1480c82670c3e2a7c1448fcf0046079c77a831b10be408273dc22d2696407c2548fe109124fa40108653153e508c80c90210e0e1ae26c3c7011b0d3916121801b1d66026402e91852c523f8423a8e109c7b04242408e1199c23fba610cef51842225a6f5c4a9031a39b43208ef49b97063c0c48ef50c823cea6cdc4851b2b129c7f045fd83b2075c2c085fc86670ccc9ff4d938016001c0be4d8f805a503a1adc36506b604d26c3c24527e12a660d680b31a65299e533898915322a54720887315a9360e1fb8bc689e313c47c24a6b881e0ee4186830f016629aa6becf11030238426a9cd531cf5302e0278c0a8e7f009439f4d7787ae47fa6bac5a923c10d2e012834a9ae706ac8ac4d71808a4d1a6b7c38722b935a62dc91d89acf0094a094d658f263b72337c0450cdd357e01593ce87a3157c1e84d5b87ce5ce261dc4171875356620390288ecb122c3b2487b84b621ea27ac46709e9353618f8e3c9a9700949fa41db8c5a076a671c02519c50a3e1ee828e9a8f02f4afd42d18cba0b424a4c62d1291302e11e8c0a9a73564cb2a4d37882e5a7219dc2090675182e8d5860a93ef55544fb4d3588265e12698c6272f3134be0128dea9a4f0084a2e49d38c4e274a197c025065d348e20996b09a43172c595878a9a3f2a6c3c98aa29a2f0c3c3964d11899e13445414d0b89b215846844cfd87ee450a626cc4d0bc133de20b83d299e70fbc6cd4ceb881e5f3a673cd49056e53e263ac41718e93396206923e99bf3fe47ee84a7202d336e08a82a099b316ac1414c6385c644d4a7d40fb87b60fdc2dc8c63084603ecaee4cd589963982660c2e5198133460378bb291bb0fe43cb88dc999f158c8f24cc9899a3982660cab9019a45920dbc3db0b5606da619c399186532fe2e29508997b1d2494e4cb981c244c263dc5630be931c63aa85ad291131be6388e6718de31ec72a4cb58b724752655cd4929ca53e22a3c5590a8d329e24782670919326e77c8e45051a3c2a62ec74d18b921362de81631099325e1ef976498f70a2472c4c758db60b22639c18b1bad31c66378f8b050e3ed2637c28d05163df262fcf7f1f2e08b47d44c5d86065e2262bc75b1175297e2078279059a06a41f783d3061a0c3c52f8c3d816a02f40094c3b8d961e3a619c2152375264605680ab132130bea8a891c98570b34aae82c6984f574c166400d801a001c0604c198b5602ac1414c15882a4c9a608c1630aa65622604c6b1102d3016070903697f3105406f81d697e71ac425d487d882a21f25f5d63909760574358960a97c318a48bb4bdf8db649525e2c40922792d3e1f485af28d62b4c0e245d18ba22cee8a3969125812cae3ad96fa95ab154c6b84ad3a8b619047604ab98b723602547c797178d208e3cb882294bf09e452f4a6b84f2460452fc2c722ce372c1504a3f8b8a1e7c206878a9317067cae484209177172c3c4487f804a32846758c9717a2091465c487d8b8e4c9c8a48534909b0fdc424d6e903a1208e1fc8f0682b7058c0ad480b8daa1b3c307476ba38a12323a2c3652b1d084600d8231008a50a4108473f852a0a6c1e947378036042423492d28e6b490c94e466f846e4b0a320c099151d18768a385fd876e071a092c3a71f51010602081248b433ff475980ff1bc1151e2d085e087a317049c243cf8b725c7c2ef43b58ed240bc3b1435588ce4e6c27a434d8c2a17f49ab434b806e4f6a107c05f03aa0dc48c541df8c8255a20edc02d178904e63288053099a34b441841278a2246e2025c61d024e0d5409c81db0e6e00946598c9b192e328c61d8619009621f46628cab181e151c1a641db8272) (q (ReplayFast.packedGroup 6 0x37843b280592ca200ac8049545081e1f3c0948d5f28720dac0098167228e09fc2c585810b1a0f4c05181bd02320ce48ed408f9ffa00047f0808f1f22129c2549019178639b2047c34d1ffa023c79d804300023f8423a801d041e3acc7928fbb03c2407a107c0011fc211d400e80ff00e64bcc3e2828523de129c80c932b203e4be47f740cf80023f8400e862503d20a1425390192656407c0188eb3170e02647dd80f51c8a031a047cfef1986017c1a58f91238a3f3c28d812900023f847fe8475003a018c02384a91bd639b42d0803100e631943e3408780023f8404394211f22033c8a8954500b23fbc6f08463069a023a067cffd00023f8404394211f22189401391c51e76195c0678de10eca21ec804845b1fde0144229885322ea129c21e92bd2032139c8108c07066a0e9c4168154819f3ff40008fe1010e50847c88625238a3cec32b8cc3198a010c23a80cf1d6656d415d8fbb1152090c693810925e639b41428099006206f406340cf80023f847fe847500c6032c7dd8243011e3fba043c0011fc23f3c0438de1019e083c7fe85a108ea146c08f8902841f033c0438de11f9e45447dd851b1ffa00047f0847502124bd2067cfef010e37840238fcf1986146c067805d1e4a0d2c7dd901f1f22192439b8ffc819f3f3c0438de10a36116c047cde1008e00047f0801d0b424ca4039408780b200acaa282ad010e36f40948d5f08b6004c07a80d51fde023c759804d2636114a043c0592a8a0ab432b9651081e00ac0008fe11e764fe41bd830d0026023c043845b1ffa3fbc02880cf1d660264068c4a91cd9033e22988550fa6033c7dd40878056016432b9651061a004caa28cc31a963e443b2900900023f8495380d514d63fbc22f854514fe2ca40f18ad080030bf46f08087202600049858fa480033eec000808720264b7480482fd1bc212240688dbd0f9e151479d8e7b1f2250847e7823506750346043901305fa3784132863e810f3fbc7fe80d11f22021c42c889d09d63eea043c20f01a23e4417e8de1010e3ff4243900908b63fbc3218001192213d479d8eb31abe0454195420f81a23e4417e8de1010e3ff4243900908b63fbc3218001041e22548f78c9109ea3cec759864106573eec6c38e6c841f08ac0688f910c32021c22d92811fdd0346000820f01a24082107c08708b63fbc32182fd1bc2121c804820f1e76324442c889d1ffa4e543808fba841f18e417e8de1010e116c7f78643000200e46618cc50252015c8d6808f0a0e3e9412b80830406081419b80f524660cac1e98371041e563c75982ad2639141e17e8de1010e000409485072042185402b845b1fde204c115823d04a63f3a283c51910210bf600082fd20264b7480485071f2250840c98fce8a3709347dd45078496000417e901325ba40240c98fcf238a146a1a6c2431f750bf6043866100c600047fe849305fa1444a1b8f9085fb3fbc7dd87011af506961288fba810f000401c885f2042069417e80871bc2468c7c8801b0d76468444b834d2996406435385f90de63ff21a6d1a31f220bf4000885f204206940438de100361aec8d08897101a22d418d84e70a220d342419008810f141c000803900b2021c7c882570111021e3a9900905fa0694000885f2042185418d883109ce218440691a1116a225c043834c90c3000442f902106361aec0f380211cda4dc47a08fba90631ed40004753a84a0002283cfa50002141c288942b0c7f3d147c84507a012021c17e86610002217c7d29021034a18546058f3b0252141c6f0805710263fba283c383150a018c13842fd834a000442f90210c2a3f3c17e8f912856094c288826104aa40247dd8de11f4a120ca258895113a45343e591f71ae23acc6e58e6c85fb3f3c0008f451f4a509417e825b1bc200046618cc52012141c28dc1891e75141e01c812929de017c1b2817d002617343da849f0a0d0bf617e8de10d4e069454242fd800221ec125cf451f490696000822b034a3f3c1298f91049608cc6f0887b1f49094e31c85fe834b08ac1298249047a37847c88d8f1f4900060008fba810f11f47fe4001810e404c0d28f9105fa3fbc321851b0a4e0004804846b1ffa1c042288859113a4e5481084350ea63f3a000c51b0a4e3fbc0008eb305fa01540d28f910076021c8098487256e1adc81080890c2a095c7fe8fa508ce503496292248a373fbc04390131ffa1c042338087202606947c8803b05fa000475980550a36121c35b92b7204218547f786430c7e19a235bc22b011118fe0d28f9105fa146c24380011d66015401d889501120bf40d28f910c7e3fba28dc08720260bf47fe87011fde4024235864300023acc0d28f910c7200ec77a86b704c210d41019021050a1854332889523de4f8479d93cf01ea146c7d282390e02483c15687450ff3489c7d246b7a01206447e7463f84ae3cfc7d242fd9fde378417e8fa5010e404c77a801908de3c447fe42fd834a3e440008eb31dea0bf480f8f2504aa14560c68fce85fb021c8098ef51ffa094400c8e3c83c3042470841a580023acc04390131dea008c12281a51bc2078480c863105fa225c8d08515050a49847fe8e3d203d0bf617e901283c3378473d8fa52026091401181e10dea2a7c8d088970d4e20c40c0863f1e76407c792957328ad1a9e2408ffc834b404c0d291a1112e) (ReplayFast.packedGroup 6 0x1ee21b6c36d0e525c42613c3f9184d3b763ce95049a6f16e451447b98db634dc70a46018f72180221cc6cd0e2a10e438b417d82fa34e4094904a9d6b1dd48de4eb383de44e273dc3f907ee28b243ec5af10f9356e1f78d8e88731a6c002862707ce356c13c92551c2a1a8412e86572b6a183c3ba88a88497092c21c4e6d80da5e7a722d469021938f609b96da9c23104c3cd96009bd750ec3da904a9b970fb46c74c2787ea2c2a075c27907de10540d595312b4a5ad436082cd184e03ac0728dcb2bf9378624f96ac9b97161c0794b31abfa456c0be43b5ab4a0ed257bc5691fe526fe5988e41137d03ee57b80fb01f2041cc0543b3826e0eca6dec0cb17bd366e5c985691f610446066840100d60b740884d9582c22d4a6c7c5af28d60714018878988221e2404c93268d5353843544d87880e0e6c6414d81af3a47526bdc569201535c61fc82e3226e529a6a9c2e307ea474a6a5c79f22f5349e3d0882c8c4318849774cf988261d7c6054ce78d9e3482662c4d92f4d330e06c914685070fdc1414c918ebe30ea605c5cf1815234e2dd88d298cb1dec3be87490d62159a62dc5cd09b216c40d481d9228e1874a9c83c5269131263af8548984310343ce917898171e2c3c786c90f591eee270816b02864db22fec5fd01b303649c1458d97fa10442d881d7228e05a42c691950f762ca25fec0d92a552f0e3c88bb0970f0e0c6414b29a30a4c62593c3e908162cea568c79708412a16105835694ff4f4cbae4a6b8f3e17d243ec3ef226602d40e280bd10f9225e3bc8349112d26d63b38000906f20dc27b499d827e262a481c56311871e942fa48b58b5e0fbc89986410389227e2d4813d122a5aea44bc7670e9a000244acd092c2e58e426f84e10e161234aaa844324ed21ee2c18d0890c31e84bae485f8b8e16bc2f948318ffa1f7cb5d48258196074ca3888030e922344b8285668c6b16bc2f745738b5e533227ecb2b0a3e18d4a9a44fb89f615cc27e48199766204e5bf88118f2e2ef2406c293065d1aa613c83b9061a0a8c35491668ff316c48c285228fab45044638ce68fa702ac6c080cd05ca45923e7cfbf1f8e11847e047cd870e0e2c59247c989aa5a623ddd195272e028a17fd1d11aa5092e12582fe82a700c4bb881528f13171c3a9d7030a691d0e2f185b70b7228da39bc5a31b2d1c961ec88dc8d6f382411d905c86ff364c1bf46a7ab0e104cb858b708c7f14b42948f5c8c73004c0a88157016a5f1201bc0372e8d17e61f781c68b433d747b185291ec1162e2c5813b027e26d22c5c99d027a2c9a28dc68d2e59146618f8515a44607aa283c1152d1111ce12b8d8e869b09140f542038e7e080a027c04f25c10d2e01d833286771b8c37990b28673312411b82431d690cde33e954e86573b8c18f8fb8865300f467842ff99f2397217ec0af2bee515215ed1550f51092e21c8cf91185083e18187e283c30574b7141a583e653520afd4c526b61e22047c7170d1a1c62020c1f92b89007e1b8836b07a50006020901300023f8400f84731ff9007e00f8001011e010424840cf86521c9200fc0412026007c3218fee803f3eec0209013003e033c0008fe10082404c30b8669112a47bc7fe84a7095240647368fef09ea3acc9dd92b1053a3e42067c1a51bc2010480981e102be40640678fa5041e407c11580412026330c662956f0c6600b4a318fbb1cda08146368295049e3f3c7f78d2f11521f54ac782c11d65033e02080cf2025083e7dd822b0082404c6618cc504a208e4122824f1bc23e947c88fcf005a31b415e415f9ffa00046ca408f811e37840af81a580820694809415f9fde00047f0808f1bc20104ae59012811f023c0af8a84811f057c02090131fde190c0478fa500023f8412b825b1f223f3c1079513234e3082107cf3b00a201048098001169a3f820afc0412026057c0f0cf91048a3eea0afc08f1f4a016401686b681a30c34a7f408f8082404c04780cf84723eea047cfbb1fde3ff4020901300023f8430b8edc810f4b3427a404180823e9431f8ffd010e37840008fe1094e12a480c93511cd9021e0008fe11df2033c0438fcf011e3e44a10889e819f021c7e7900900823e94067808f1f2218b41318fbb0cde407c329919f0d0640646cd8ffc819f3fbc020930d1f49021e0208fa5010e034440c8859019d03467f7808f1f2201047d2823b008a00047f0801d10ee511496f8f3b055a0d24068885b0f9a06340398ef501ea00dc094815f24ee5f020afc0630b41034602087f8819f489c7f7408f8082092a043c0011df23f82020c0011fc2021c12f8de11df200047f0808704be378400e825d1f9e3eec12c8f91045601043e387c922ea46844128c5b02be2fbc35d84e720320a1481087432656409480f86ed083a021c7dd82591f2208ac0008fe128ce39b40f08ef504be37847fe808f019e0adc17f404183c23bd40008fe1010e097c6f0801d04ba3f3c7dd822b0082061c7598f3b0c8203447fe41e1810e097c6f0825d0a29023e7fe8de102123eea043c08f1bc2021c77a818d03023f3c8e28f3a811f023c7368ffd000212a47f0408f80523ff40478f3b00b2021c77a81852012122c044408f80023f846618d4b1f2201640438ef5238a3f3c7f7845d005200047f0808909163eec80482410f75021e32b8001198633140438527011e))) (q (ReplayFast.packedGroup 6 0x3ec8ae8d4d0b920fac364803d1896315cb0e91b911760f043ab89f703f61cec1d2833e81f744d404883eb10e6134436580fb02e513460b984d1226a17546d440fba166169407d8d979b2e28e28b2c3f907e6284a89ac87302e6169407d83db226a33bc4fd4873a2ca46248d68173226a54bc1ed93f708460b8458284cb199a21cc8d351ada2ca0ca404851a78ab215c28b2d17d22c913465db84d105f20f6c2d288dd177946961fa8b12a16742cc4415165aa5e05cc1ed91350712108c1f983f515e144d60b9883f21671f7cb08417382e62732805c56f1fe533be1708cee9923172c6484fbb8c5a19fa6a6c5d512671e9c8ac46b58a9660945ce85b907ee20945f5409192ce45644b385d50f4e0244b1383a1097e1ad244ac3db13a11a7e7f28ff508c211bc7ea802f1ba9162ea1b844f0d464dfc152903d126514262e488952a72039c28444cf82aa3bb47f984cf0b15024604891f90d3d2f6e01793a08d3f13642ea869f1f7625142b08ff108b60d2494e8d0906d20dd47e88fa725aa08d47de494592a23ffa3d4c7a9128a11845ed49459fd211ec6e947a99fa63f642378dd08e470edc9e9409182e617540aa89450e4602443d58ef68e4725142ea87a90e461eac0b9828508b6055477b8ff12016214c6a686af2045402e293845108a6193402891a69a9b45d48d092751a9a3f8ca1b8f928e4705cc2ea90b32a5e251498387ab20162e74c00982509961c8a3d4c5d50ade05cc4a281550baa1ea48058ef70aba162a859c9450baa3eee1d084bf2c3d37863d691d6928b17544a2471b8b921c6a499d38d0971024604888df027624ca6c8c493091e18ac2274cf78ee609e467b4c49ab120fdc491c40112452c667079061046e420a030c0612166088c301844e82e705cc4b349458f5a1a7a452c05b231521564a88ff28f9f0fbc0e247cd8b72602238dd2430a911c3e0ba86a08d6b132c7e146a18b9631220cfc063033d17966f0968682e706a42f287730b9605cc26c85b10b3a052c3bc83ef0baa149cab69259038a17e431c803f093a1a7c3d686df0d92589c36583a1097e3f2c7e0864908b221549a286b50d123f24351870d053a2cac7d48d470a7e158409387cf12891a7e8eb91ad097f2c643e68b4882e7168c6c881730bca0fbcc00870f097e609436585b92c4e2c647dd871a8c975f0425d44bf8e1e05ccc008d910bca12fcb138b18897f17946c886a108321c3c36f87790baa0a148c186c92c4e302cb1883a10eae1d6c4fb86110996435486b90610d12192c35a88a5097e1a7a759c55916091c3e6c885e50d92312c01e8eb31176315c1e083830eae53844fb966d0e1d36462f285d50f5a475c0b99801210a05ccc0085e50baa3644c1285b90b46132c2f18da9111a211489a4d9182e660042f285d50f5a460c1c484cb215d0e2617c91a482e745940b985e50b4645745bf962707122c663e68b188713589c364803d189646e41f88d91071146f60ba816d0025469e000853d1e7945960b985e507de45945bf91a70d96589c9278fbb911a211421282e11f7546e6364929718ae1d5ca7089f70cf21c427ddcfbb13f5469e8d385e4a35b475cbda51a7837e17546d484cb0ae222344228425234b0b8458751658bca4574759c03d0d92312cb1392971fa2315c1e18757074a5384759515d8baa1eb48acc4cb1ffd44de36f870b0e123fdc7f98ead0dae3ebc7fa86130ade486c22d920d1f3905ce2f285d508322dfc0b991370f9a302c3af8b1987222c6289bcb7f0bca460cc079135884a0b84588417396fe17940b990850bca2dfc20c81bf18962eda0b9c4190b960fbcb0e875f1ac63be40b98d219e4a44c2350c4190d421a8c5958d210e12561a4abc55912ad17962f28966a2630c1c1c04a8f87f22a3a2a0c56f2a6e15044578212a1670184a4384908c1752d43055063b02a5462812c0b52049417627085489ecb43847b281891c2d40ae1c583911639044e2b887e1022540a62c99676a04b02f4a9c50218b0a028a804c2792011404e9219012a03f137c39650139a1215242a58749104540261f79644983b0f5c60e47238b9216dc391980b0bc6220435880cb26c6164caa04b9d8ab22e727fec6cd2ef93fbe2f0888d108a3e2e5e38b408bcb2ef47c58ffd0b4610142f288bf1e0e166c7f795888bcb072c2a585e48e8717242028fcf0e863c1c0f095888e8717240e5854b26c61d0a7fecf8b0b4610142ea8ffd09b254742e490090a963c1cac4874902ba54da804c5c9253d3ff620298011e0e166cac4955f1fdf1d24358815d01964d7a7f0cb8f08762e6a2f2c5e50e87220426587428bcb16e42f24fcf87de160c27085f9038a02f40ab4fbb95e62ba41c290629f173e2c51a4fb980c601ba7c5cb7f1f723e2ca9783a10baa1e9c7e8838b16313ee65bf952f0baa0c541d087a707223f4262dc3ef24b2052c93b8c5a9f4b0f0cb489232987753149ad91c28d9709e42e584170d9630ecb0e87570eb656f4a7081a513ed3e4615082a50c4e51fa62dc14b18b53e2e3dd968f2d4e378693b81712a7248cc6f047c38b721f0c55c4b339c822cca7aec00f000e055a333c02b0ccd3d161c8813b26b13d068be8af89e7f04fc0cc4291815a1a741484f3b80d60e4c0ce4f1180be2cc277cc1ab073207bc183902f23325324b3196e49deb494c94c47b984f2) (q (ReplayFast.packedGroup 6 0x12ec92192c90a9114262478493006a19ec22740d182da0342267c5c9097612e4989849d099d140669891cc860309c47dd826882e709c4134862d255505ae01e850102e605ac2148791007a1b7c2b0804b050a0c04284957f1ef6300492f805d0132012c01e822b08360a1491c80c10b62497425982fb89963ebc7f28f9d05f63fe2284c39d23ba1b5c12d826100520214007937923c64ec409384cb0a110c062e486df0ac2139c1cd822b08360a1429381ab172214d462d853d03e200042658faf1fca3e1432683011ff20bec7ce825d04b61a7c3898c0127ba4dc47ea45018a0205cc0b5856109b200f41ce839b0456172432597c11ef65edc600925f00ba1524964925322e225449d88faf1fca3e746ea8ff9024e4d2c2318fd48c9717248ee86d7005247ac2a492c9097514060b9816b007a10a41cd85cd0a6a14f4000803d1722032cb4881ab0f22158402584d909ce152c11582850a4e316c4a881f10ae23f947c288870c9a1f74180912b24a61404052803514ea0432280cc01054a4c9401782ab0a450c0625994570a02140c7ce8ffb1dd6014c180458ba466461a268c26d297a08a2250cb5d23e628d20b5c03d0baa05cc2b7816b0cfa10a41f384d10c96316c250807904c2162a250c56f0cfa3004250925f00ba50dc136464b8ade01fc6008035094113462ea817302d6152c25d84cb226d05ae268803d0baa05cc2b7842907ce05ac03c807f04c2316c2c5d25f242a0a820b5c03d0baa05cc2b784d10b16300481e8c010baa15bc2e4842907ce06ac29a816b18b614f40f88035092219d433d864b05462f441e9947b2f85192e1ce83c704fa183c357901e8bcb3ebc7ce91ff1ff1162e1ce8fcf08520e6c2e4858b0a6a1794812807f1801162e2e497c1234e15249d887a30f02494a268c03d0baa05cc2b7839d07ce477436b807f09a2146e2e484b9093e5d8a268cfcf09a114267d78ead1f3a3e147f292d91fa913460d485c909764de434981c524ca1524267c6592461110e13084d1054905ce22184d9007a1424214839b099e192c90986d700f205cc68444cf888600f4284842923c6139c2658ff3099e316c91d91e8899f3ebc115828503e244e2221c03d0886142421485c9007a0e74267867d0c96124c246807f0b15110e22184d90a1200f4214839b07ce215432592130dae09842e4851b194d21562218509007a10a47d2917109ce08ac1428c5b03e2254442a8faf22733e1489c8267005e3fd49f28fd4a27330046ea80351faa11e49ee4fa58a12478a62dc5c90a6a05ac93b44438baa110c3d1464b87ce17345c8853502d6192c5c88c01013248ac01a848e888700f41ce8509099e10a41cd87730b96110c62d97c12426585c2a284df2495316e01e839d07360f9c36b807900fe316c2cb84e1246644e262dc6d700fe47742ea85b3018248e49a4444387ce2e4429a816b0886192e03f82611f4a54e404c82a088872e441f38c01013248ac24781f10885133e5c284ce8a1300f41cd83e72446142426c85b124b2316c0e38c3d242601e436b4509807a0e747e7864b0a12488a30acfaf1ff63fd47ce8ead0c2a4832284c67d073a0e6c684849300fe1424932921326f24ec2911c03d07ce0e7491185b10296496462d81c50c72136401e839b1a12016cb4086d6a447132c9115227a3a21f0c912d07914711d0e5ce8743304917962e4853502d61792911cb851fe5484ebe08d088c9700f41cd839d0852192c0d483e70baa1e8c3b985cb242613642d8814b24b2486c0e281c70c7201e49c297b32c060f4c59582930cf609b2909c03d073610a42ea87a3073a3f3c90d864b253a1e042658ff924263e7290dc5cb2fa64642909cfaf045647fe22d934b1fc9192e01e85d510aa2e143d185cb164e4e143c0864b29612c66ba582a6846b2c64abd824d04693c4e0178ebe9043208470b8f1321c145c64a891e31f5e3dec81e94be9dff017402a8270847b3fd47e1823d1f3905fe0bf8db11b9e06446eb46998d323bfc0c981911b65146e22192450c62146a221c035088647f288ac603278d42a688a90a8a237102413c83e722e2457434886a4a22b3a7c88986e922353a7e37286f52229394e74f8e5301f23d4a8cdc1ad233547f6a4082a4a3ef07bcaea9162a3d33dec60051e38dae4774489c00d2ce122ee2e489130976164cb5988bb0a91478657a8d8115d53c4e0c78f12a3b353f4a62822126b658ea8e8c571110245044fe91c38b72475457947fb8b721fec55c4235846a37ba8dccf1b1c5a06047b5451b8a361a928d6c6930db937d611a8df4a34f5edcabf8156a2bb0a9c31982a0a2b313647e751398b2a5e0c1e949278b3259da051c013187a028a45dd1eb04e100f64b3803d1176249c3c885d510324a5cb0087570eb60f0ca7089f703f644e289ac4bf07423a9a493c03d0f22175440c91d71176172ca828b7f0f222d7459f8b11070a0f5c4938cf114690c8e181813b064542ce24184771c3135362ae83ce924f0fdc170892698af03ec5bf479798ae1e643cb8bba917722ec5bf4c5797021e4c5be4927ab2e2ae245dc03d01f71e645db403d81f6252c01e915890e7249c8fc46cb8d62550a2d2c48d005e124a048c5cb2a0900f62ea87a70122175401e87ac81f703ec4b344d18052491219fc655092505ce9528177002203048ee40fb8122) (ReplayFast.packedGroup 6 0x3504550429781f21724358816b007a0f9ca75829700aa1d8403f978b08861b1433e871929c2137c52a97b702ee477c92f8d0b0a92458c3a48a35099622ea52ac40b18b5110e046849900aa0f9cb3c8bb108851d8607c8297007a0f9c0b583511ef519ae4e68b3f18822ef214bc03d02d6023407c803d07ce05aca7594570ec219ac32982630cf6044414b867d0db919ae24984910cd609b23b0c03d07ce05ac3b0826314aa1c1c6824a558ec2194c01e816b0cfe5e2c9364a518ca211623b0c0f9007a0f9c0b594eb28ae08ac13691a30ec21c6414e8c008ec3149c4a890631faa3f949c38ff48a3737e42538e0281f303e436b851b23b908ce82b823321490a5e13e95d88223103467340f981f204448ee82970dad144e1b39536852f022cb44848b00ae58e2088d1dd007a05ac08886c52bbe0f9c38c94e1052e185426585128c2b101c75a451382221b140b5871929c2137c35191dd052e00f45d880f90dbe0f9c8ec876108b62944b9b85130e421852528c49109261584b5b40f9822200f40b580f90e0e343c131808c878f1754a9b853f02ba152c1e740f982d6044407c83c7007a05ac5d881112d8e28d407c83e729d61b1435896d907060e7468794e10dae018c52a87490e42132c2dc80a514a222ec8f08af10b6238f4b764a5589be02f4289800f1bda021435785610e69144e2e496810a910f1e14e871881f300f40b581112bbe03e438380f7054a586c0ed40f997625b1c51a83e729d61b1438c94e10d4603dc07c829503de098421783c10a261d2426594f701ee08ac35888bb0b6207248c2803f00f2015c96b8e5302c22bc40668ecf1d9a2d3476540f981ee3e3435883e7054209ac1e3839d0a261d2426582a104f603dc11582851f0a22ec0a585b101f207242258079230922ee2dc85a30d261fec2ef888123c2231c202877e8d2715645cd45138eea407c35785b12f46072428993128223172452a81110ca61b7424e84b8854f2a0c51a4111854e00f40b58bb1022114ee1f397d0854f295429d803d02d62ec42e495df07ce53ac45782a7017a12646438a3514be2a0c26c85b12f461b5c349931304c2158445d4a83899616e42d18b9b0ab2177c3fd888115e25a545894a5f94aa126401e83e702d63412153c0f724da0f9c24c91fd054e09849244a5582d65e2c01e4a519572033472240f989ce294407c8ecd1d965f2476740f981f239dc7468e891d2611849d14a51a14a424cbe4909c82232a8451a84cb0b720444588430f843a0c3c61283d2949b172c3c08548924f2c0410e8a5e8d53016c8c6416b82d645f401e8a4d0baa577c3d186cd0d5203a492a46a98b92102413c83e70d9a59dc92a8e15124e164c07783d3061e463452887290a910c3e187821f0d5129468c696c50a91293601e816b081209e41f387732eb62f7c45386db0f721d5c70a938f178a0954a6a88330d3600141e997c328b2002c91d81c50b0a59da4eacf29046e3c9a46dc32f05412156bdc91ec8e871d7c6ac469fb04a1f0c75945e593aa32d4526458b8c4e5cfa2a0c5cb2c390aae249848f0c5647d20b5c54102d6215434f82ab0b16015428397b9054a1c2438691ed099617922c5c03d055605ac42a869f0a821e441f385d519a230043a1957f2f6e497c02d8d0b207a162c492870b24a6055c9d8458b8996162a155c85511b601540b5803d07ce141c04197b92afe00ac15282a10e860f1c13e82ab0689236e0b588550d3e150422d88db099627666ea8faf046e3e7246dc4cb1fca3ebc7ce88db05ca2a6a34fc5c929fa54bc34f48558a82172422d816b007a4de492188550dbe1e7465291dd0dae146c9d88d5f1a161524b44866700b251e4b7784cb0c2921560b586d70c96015cb4491dc8c971764350864a8edf50dc66e45418996175401e816b0ede022c2a087a319a21e441f38c011baa3ebc3a1858b24be08dc02e8f9c8e87102ca9783a308591a7e7928ea28a8305ac045816b0ede1f8401e879d0d0a15044928d108a8305ac3b787e1007a1e743428791180237547d78ff5124a02942d1869f0a821d0a34fc40d18b648dc34f82e514a11f867928b028d0f181c343477b8dd23fe23b7c16b0ec3022c36b47439506294466089d88b17168c52a87c313bd15063b787c314a90bee92c8c3c82d70bec01e83e702d610b420583c30f2217243f0867d0a825edc77f8fbb230d150601e85c907ce10b4203840b081a477436b93790972146c03c849f038a461461e80f32316168c82e87430ec10c9e32d935e85f700f41f3816b085a102c2e48541064e0bec02a8fbb2cf10bee01e83e702d610b42058541064e1b7c115841b050a300492f805d02e60bea193c03d07ce0c9a2a0c03d07ce05ac21686d70fc2162c2e48407081610343c885d510aa54dc3a485410a961dea2a0c5c91a122f4426f85408b17172401e83e702d610b420587e11f4a55fcbdb805b0b163eee38492829f4b00f41f3816b085a101c205971d0dad1f8601e83e702d60c9e216840d064d04362b887e10219215604281f100520a94386964d2a6d1dee42a85b71f4a487c945877a9f4b60344684855899615c4440914110aa168c653c9fb23e62bd25e8c057296129d6014800703e2464415297bf23f9215655c85a324491d862d187490996489a350c5c926f212ec92185490d421d848d6464b8b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ae61fa83f713f513f636496770976172489596272c1e164c27e80cb0b4628d4349955e956f02040374aad87ea0fe41fb89fe94bf1c944fcc4c9176d1cd61fa83f713f105c639284cb09862dfc39a817112ce2e3c2d18a5f17792a9e1fa83f9125d1cd62d187250992132c5bf8aa712c203846b184bb27ee1ac4b2e87350a96166c5dc4aa78e4a132426597d912c12a1e4638c648d6b0fe435a4a8382ba342a35ac94f2a3a1ad252fc3f90b92038425d84b920261ac424f95390b3601f42a5848f006a046a3ddc38b0f75074e20281d289fb1724685856100b6462c27e853e943b286c8f98b4a82e3175467c8aa702e233c20e9c5c92282231c0e981d10196057425d92430d6259642a4494faabe166c3abc0cb17e517660ae80cb0bb1192e3c895892abe0574065864a8e4b2c443ab87250baa2dfc40c8a350f22475c2e583f518ae2d742d18161079e15745c786778d924a5c8958b2b0cee59023abc75716211f5617a955a8eaf168c54187250baa1d5c2db85e311021e9c5438a348eaf1f541fa8a830e4a17543d38a370b721f0c2f18881111a450442291d503a222b446e8757178e253c1c1818b0306061c5af8f8b15be2a8c8888f211c720c1ca2f80812641253e86e8b61154a0e645a14757807a253c3ab47d58b46297c3928a83143a178c4408b810d431f547d745d98bb21a82543c7d5215d2a0e2d18a83150e16e42f188812282363455b8aad30152ade2ea87ad23ae2d72556c6c92f2d2a1e3928a349507175467c8a5f1247168c4914a5f8e4a2862491c5b90bc622048a091d5169122fe08f8ff91f1a3e72392c5d50e4a20643c88cf118ad1c965888a5f124600f43928a8312d6168cbf888bf12391c962ea8cf912461c944b3492394be03846b18a870b465f649fb8af3162a0e2c2db85e3111a2114462892301622662553c0e12fe92a1ebec85a314be03842ea87a71da242bc15b8d2b1779297e57e8a5f0b460384bec8b8108062fcc40b4a83aa5e1c9253ac38b1189297ea97872512952956a2a9465156d293e5588af313cb0f64b194923978e2ba246ec2db2ab522b61fa88ac917f0b5446e48ad85aa5baa3ddc3db2e7917f634e88ac8bf7047409080dd011102c62e687bb0bf602dc05880d92a7207622fdc5cd0f7622fc2fe953901b217ea45fc3ed02920702456c2d90e0922ae65285a48f0703147304725807a05c43c18725159a22ac2ea881915fa33c46b48a18915705c47ff48739106547c4434725807a21ccbf585a315ba1c945de48738f0605c401e8cf115ba2c446b48a348f0700f4439875b0f0521ce01e82bd0f0705c462b8fbc8eb71d6c57d82f1154d1d6e17282d715951d5ebf891d28c3b0fd4b758adc8bf7451c1e190210c390af617c920305da2ab20b8c87302e200f425f83a1057a3ea42fd95f31742259a2fdc90f04560e8425f8fc108b6149c89a804d08a6216444e85fb194a12ec7e18fc70e1250343098fc88bf724a40808fc2857b0e8425f81710baa00f415e80cb23f21e9c2e486c92c62561c8958b2b0c2219dc3898d310c66243c761822f210e42048418c0f2115040e0818dce857b175452782bc82e317548fc917f02e21e4401e84bf07423ea44f285fb01963decaf98dcf1cb6040c4aa85a32abe22fc49145fb82e20e842ea84bf007a1e447d48757121e08ac8fc91350f4e3cac02486df0b92149c3bc86c91f960adc2fd88ad1156206c42c92c31f2e54dc6528fc12c962f9c229475793ca0e8425f815d2f825c7489a8dcf01fa25542d18c4882e305c42ea92d10f4d05c68fc85d522fe0e8425f8a5503aa05c48fc85c9007a17543d38c0b0d9258c43ad87570f0644ac3078679121e3ea252ac5d523f2293ebfa87a68f070e8452a8a4f01161e0a52ac4bf0742420c4878a4f84d609c40168084861f09e418749d9800a4e9469949518b920aa4684494592d2547447948bb8e9218ea42ac85512491ade35b908f20ce08dc70b46b78d6e09346fa41cf819605740e7415f8b96475c0af4061ac6e53f4ac782210ade001c02f8060915f47642e4935d06ca1522119c2331f0920ce7fa8f9d04723eba38fd1d90b92587432d95ef14990c9e38f832704491d863bb970c807b00f44b3468d87ce536a2ffd1a325ae0a8a0b5c1f10f4658c453a8268807b00f40b594b301f1137e128823720f910de6d5827904aa085c41994d5149e30f21a8c6f5223d0a9e0668eac81f300f40b583e70866101c20580f9086e137cbe083511a160a9a26fc0f909750d46265803d02d60f9c219840b146a168c58887fb061715745c7429796822f244e741118d1a194c38386dc81f303e40b5803d07ce0a5c088805501060d44abf4233861608ca088c16b007a14ec046803d02d603e425995df052e0444bc585c907ce17543b086c508660f0c20597c11a16137c8cf8677054617fc2658dd51e6216ce0c08eea89bf124438c86a329c2113c3ba84df2afe16745d885b28ec303e4792816b24d60aac93684910ac250dc22780350996350468f8e98822305ac01e808d02d600f41f397d102d603e414b85d51e4a04443b088af09961c1c4928fe51baa3fd42378a86915f0e8c36285c90e321a0c95786070b1618b442b88af0c8254da3b0c0f9052e3c94088816b12a225144ec8d1e822305ac01e83e7081a475cb008111085e0e8c4a881fb0887) (q (ReplayFast.packedGroup 6 0x22048a08061007e470c2a585a302ea1d7c8eb84cf039e15120bac5a30b72178c4409141162635242ec9722807f04642d1803f056105362d182b0807f04642d18061007e05c40a685cb055205740ba816d2a46032c25c849f002601f408f42a9a3ae1d7c2a08d850a8a29343a185610b0613841f481c727623d748ca414d880e17543d191791a321d0a08cc1190b4616e42f18881228210043e680cb03a205740a641198b461004030864b1ffd018601f817100c20464257406182e200fc08c85a300c2152c27983c7081617345c880d30a6a3ffca9c879d00fa2e7409084d911660aa43858c48878f0f1c51b44f38a9616dc20185e308e72a1c440406182e200fc08c80611ffe1e7423940618ae222044638171007e1b7c07a85a30baa16dc201871f0efa1ac427985131fe631242b08061010219f40908f43040e1c4a289c5d51fe631242b08ab700c113ce2db85711102231c201877d0d62101c2798d871906312481488ae89e754bc08c8327a8f22f2208cc119064e2c4c1e3c79d1ffd0c9e2d185b90bc6074c440414d8a9658e208cc5a30b72178c4409141080207440ae87cd0196047c7d7807701020acc1938f9c807f00fc7ff40498d46566a01fc03f0b4605c43ce804914b216dc2f1888102320ae40a6411994b22e142a58cc4809301240b88119078e12be15c89fa878f05c401f804902321e741e38473857228da1e3c1190b46175483c84030b361d243588473078e5e5c7f995171d5a1fbc2b744738baa5e5c03795170b920f946248ead08e6476406b839d00f654dcb178012878f0ae45e441198b460464158d1f315e504662d184010f9a5e5c3588118842747cc5b0415fa3e626aa08cc0cb117e3eba024c171007e1e742d1952f0092152cc088a590b6e100c31d85e30e92220408c814d8aba288208cd1412e4605742a2404982e254bc203803f0f3a168c02481191906053451b85d520f2100c2cd87490d6217240af9536829b101c64185d5080205343e6815d0b920ac208cc171023251e4a978bc882bf0d946244119823201240b8803f0f3a168c0a6815d02be084c14b42b18a262fac7d742138ae21a84440415f880e0e5c183969906b20164037411982e254bc08c815f179104660b8839b0ae22204203803f0f3a057c08c842c82bf101c89e404982e254bc01f879d04262c4c2b8952f28f227ec2038c8302be220446391410dbe03d420d8d49243e53e4b9180cb0092191c7d7811d023e02dc05d928d09e63e147ce822d261d084e0b88213072e1d0a109cb1313f615c44408171080e51cc183874282bf361c4fd85710f3a0e6c44187df1102101c216899707720f9ca2a9473156504661dc9473052d00fe7ff803f0baa1e8c2e5854b170a05c4c0881190f024e1208cc4d90f4610342a0921b189100fe0b885d50f46012c2d18571110621740af81a907d20ae4109868505621e0400083c718763fcc7fa8f9d0ade16c4ab6925924ba4ec40e383a3092e12cc05281191fca3f0c257803f08c219b21e3c3e903521b547f9856f0b62496492e93b1038e12cc30c811885630fa420685cb0a821e3c7f9856f2ada0ac2109c17107d206a42ea87a30096084c7f9856f0b62496492e81c7232a12cca87421382e2361c206913d07d2172c02585d50f1e0ac41e3895119a6084a158c2b10add0f1e0b88d87227a0fa402585d5056215bc61991d0856306a42d897e124b21c3c3b097b3123d057e0b882b918860f1c342891909b215c42ea87a302e2057c61d85a310663e747d789e10bca0ac415987cc8bcb22048a085e482bf17543d187810d0a168c36a874302be20cc7ce8faf13c20ac4159955e8dab103436a4c538cb657ba621cc430baa1e8c1e381710a8230ec6244c438baa1e8c0b883c70a8230ec34285711102450441985e4878f05c415c8171123213642ea87a30b96168c621874318a61e041e38bc8917f0acc45f4c53881a172c2a09517232231267d78ff9056a3e72621c1710baa4c8c3d14bc9940a2f244bc4c418d3a27c2562c69d158930ce7d88f9f056a40123a1c99717922ba236ac743072e506c36a95ee923f127ca194783923e1e0a607c4c309922e32604c97b1792281a1e3c401078d2fce4d59455158d2fae1598f9c97cf49b495549198baa402a412c54b173a60945f5840510491c7e2018c090e3d15ee4f9945512f5078646391410b9215ecb91921f0b260782470c8e128aa24625efc6b110e527b608780cb2d9526464f6945512e9247e4c888e7015e247a38fd123215e0ad415b871720ee3b4433e915082bf1c7c0af40a3a466028a568c3eb1df10a4617882908f330fe456841bf8f3206fa5e8c7951ae11d6e3ca8c62840718cc10143398672310a15ec75b01ea0af25a6c6fb1d3d0bee1f782fa8e1f06a4bd1432387be0c8a21cc7a1087118662c9870e869b18641a648978a4e225a279c05909e51c961ff87248f0f19643c34b4b98ae2eca07cc0f501f10dae1b597ac96570fdc8b24b03807a2ea2283c0550a0d2bee13c8d008e8b096c3a24ab9881e30ca52fc39d0d5d236e9c78279081234cc1f388da839b0e140e6429d853a351a392c16518b91ad61f591ce8cef16f4629423f890208fa27ec46919c105c639284c3171e05c43c885c90baa315c33b881882e31c942618b8f14be05c42d18b7f157213f451a86b51779) (ReplayFast.packedGroup 6 0x2202177c40f03520fbc13c80bb181a3ad48ae8c2a81a3231c90f874929f21ac48a0972302ba35240658cab081e5d0c10e82152eda54cc1d383bb2bd603448ca81c90b0616042a441b582e200fc33681b50f2245ec3cb41b58cda05c401f81b5064a0d3c38782ee875f1eec507434f8e1e15bc0374325836a19b40b8803f069e5d6c177c325110622343ef88450af626441d783f905de27ba1a7c03f2eb600fc20781b502e2175433685a30f5601bc4408883111a450446387df108a0d3c18388830fbe2204355901b0aee0e0ca398ae128aa15622bbc5770dd315644c74577911a211444187df20be5154aa98ace869f1cbc2bb8215195506d60b8866d007e1cdc0da8a34864b0c941a741b5a9b216e42ea85a30f5601bc440914123aa1ba47e88b61110245046a4951103691ba637483a480df16e403792ef17711ba64409141118e47545b08fbd195653e412e90150dd22d6a39bc03f02e21754b12866d1bc21eac663915b0e5e09e4675434fa5de28ba0dac881110645041a787df2e46060c0da89a68adf16e4440856f228226bc6c689a68aef15dc4d98d8313451cbe1d38fd10e3f226c1c9928882e300fc0b8866d0baa10248bc87a30e1f1b6c32546d580c6047a201c40922f21e8c1f481a904f202ec2898cf719e6100c88d94c7025607c406d86388d4351e46c3869f84f2100a336c5c9007d10de13c851308061024641917907d2303421b87091c29192e07184ba8c770fa493192592329144e05d88da83a70fa4ab6926324b20e8ca47919482e328d40b8803f03a6144a30cc881228247545ad456f9102220c8a087df23aa515456145138f2210242288bbd0b96475c3c587490a261e44a7641d383a615ba2f2c881110645043ef91d517e515be2b78bbc8bb35194a2a8aba83a710142d181d282e305c451a43218b4628bc50784c91a061ac4a55417182e22732147c827103a271c4c6899f130a1a74175828f064105c60b8803f0bb217942dc8add0c422eda2f2c03f29b22ef22ecc5b90812168c037888111064504463976d0fbe4754b91921f04f25194a2a815d0e922aec6c28ac280df16e42d185e10bc601bc60745c981c64ee22bbd46528aa2afa2b8c881110645043ef91d528ca2c722b7c5cb1db915861cb971885af029446d4171807e03e420480e30d9a54cc08cc11d023e00a406340f9881209e4a86403f9622168c0b8803f023203e44b38791007a2b746b496bd146a0b5c5d8803d0d5602b426580c51d2a156634e89c885af35a451a82d7099610342e59579111503e607c8bbc8a8351545704521a422475208cc171023205c401f80f9177a172c3c8840d0f161d248eb851307ca16e43c88b5d23aa05843ff842f105e0e0c1ce835704162a82289c5b909f72cfc6c08b5c89e70f9499b44cf8b722d7c4e7973123a912be0408aa088e7130c6a640f981f200fc228c793176d100e1f480bb19e65f5ca6342a98aba362473640f9807e1e440b880f9176203e401f81710a4e1e4451a81a305522b748bc8407011a2d74b1f87fd08062cfc1ce8aa12c6a0b4c8a9440388061dc4bcd42a987d22c0c05d9179011a101c0e0812107062d7409b80632db503e615480f908a203d40628cd488a302b4055898c85530aa44b3409f857e027a154c03f02e20ae451a82b90806074e2db87790f222734228869317360aa409e81d30fd21fc4435945528ca35d456e8b3f014a12a468c84fb16ba1cbc0b0819907060e348fb8aa088a327342e485b70ef21e4426c84730552130c5c7856108a111ce26c85c90b6e1e442a5830b08a3342494e81d302ba1d243f8972328ca200c59f88d11a321dfc358951724a61c5cb3b912b231619c445892bb2a690aa633583cf1a3205845ae403f8552608c01f42a996220aa44fc803e855300fc0b884c30b460aa41e3d6bd17790aa615c82a9146a2e3c037c5b70ef201ba154c403129e28d2037d51d104900fe58885a302e200fc03789670f860aa401e83c705ae02b42288473146a173459396cb0196043c3ec87dd10ba221c2f1857709621a742ac8b9888e702b416b85a30f8615c4a9380cb1722221c3df80ad05ae28c451c8c410bfa172c5ef4451807e01bc1e38bb7103e27321e3c03d15b90aa601e85a30b6e39cc4b187c31462173456d85a30bc6221c3ee82d7015a27b2037c06f1621073e93281c082eb15c444187df124101be01f803d0b4605c42e496bd00de05d40e782a9078e2e745938782878f16dc20184730e6d0aa62e4895712d2136420188bb0a7d073e0378ff282eb01bc0b896bd007e168c0ba810d0d3e1f0c26c8a37253a100c45d417580de05c4b5e85a30ae2220446381750f8628e42db840318c904364aa894512ad01be0b885c90dbe00fc01e85270baa152c037840b021a0fa4b658b272b6215bc29a952f0b0a116c29e8fff2cee3f94000870b0e12515c32684511fea3fdc41988590c26513a086c03d12ce15c444187df0b462b74a8d89cc80df04340b883e90b9200fc01e85d5039e15bc7ff85212b6257cc92994c70e12469c125848700dd073e0d485c90b6215840e295b30096127c281410d8a9615c444187df02e25af401f803d0b4603140ba87c3179215ec20188170eae073c7378fb90219073e056896e82eb259c01fc03f02e2046615c8a3480c32b947208994807f04642d185b90bc6))) (q (ReplayFast.packedGroup 6 0x19aa048c54d02be02445c182b9007a0fa42ea8c8d051d0c862a99758851f168c2bb409182be15342d1803d0b6e02441ff83210ae213242f185530bba22044638d6523960a3a2f1cf41099216dc2d185d51aca1acc46788d10f7e20ec2fe85dd15925f845b3457196b62dcc8e5874d1ade05944668b230f7a55b48af8b6a864316dc2d18321099215c42a9872f0bba2824b4588808ae328546cc8b4487ff024401e97db0f250c8650b872f16e50b5e20580bb283a531c2c09691236214d2048c15f0a9a0ae4048427581be0722048c5b70b4600f4048827525de22048a088c705ae1cbc38742d7807a28a42db91d516a509d62d18b5b07fe09d42a9874d1e0d09d62d18a27277e47ca048c5d5080e0242109c2131471057e0af82750cd90a5eb7f8b3084eb09d40af854d0572154c2da85a30bc2220446391cb2fb62d1c6b2828fa2fa2bb213ac15f007a1b1c0af81ab0a9a168c01e85b704ea2dcc4d684c90c42178c7398ac911062be43ef841501be28f45fc827928ca163c1638f11163d09d615c815f8a9a00f413a828f170603b414b8a370b46154c2f088830fbe30442ac815f0bca15c41d48ca705ae06e214bc0ed0b46154c2f088830fbe0c842649479052d0c9e5a1856116290c864e5946528f22cf2147c0ed0b462e9c5bc89c5145a4bbc440888322821f7c8ea946516ae51e459a4275807a03b42a685a304ea1cbc50d85a30e5e154c2f08881118e472c1478761141a18842648e7313ce0c844fa428f8b46154c2f088830fbe1cbc14784c9064d0a3e4ba946528f2280213ac0ed0b4609d439b8b73142a188426492ef1ce62b244408af92282464c8ea8b4484eb03b413a828f1452168c20293bf09924bbc73987cd102e22044418b0701961ac48a087df24aa47543be89a48b97168c5aa816114c213245d2428f9452168c2f08881118e10148f9955f29f22d444d280cb0d621324739862115de4954560427581da172c51584070ee2168c0d184050f2e4e2ca3c93bf09924bbc611888111065db4ba187df04ea0e0c3be828e8f2f168ca3c93bf09924bbc739888313265e1c57145cb81da168c2f0888111061f7c51588c72282101c2ea9723243e05743a48d85137e13246b287432eda0eec64643278aa6168c2ee8881118e472c3978327142116360ec8c55022d075e8e08b48839310448a381d70b0207222bdc0df2e022fe20e4cbfd0b1a05a48ca8893022e00ac0e1414b829607240a2857b230a48cca69457b81ba01dc08d454d8af645f401e854d0af61e5c2e580df147a2fe42c093b122e604a48ca86d580ae047a2e5c40919060e0c2d180ed1752154c2f08881110a45043f685cb1472058ca41819d01961b523c1d7e10f4e35ea2e5c5a30e5e28d20cfd7e1033e15a40bd8c351e65043606e810c833f02eca638137080e320c1c1819f0241153601e854d135e0ae44e785a30b9515362bd803d0f061e742d1952d2fd2178444187df28ca037c20a81ab0a9a09e48c08b252a620facad286c08f3b0ae43c1c57b007a1e0c3cbcb830f27168c5ba872f14351e0e3bf8ad50f06220c3ef945501f22b823c1cad511061f7ca2a85a30e5e03e44f8477f807a2ea23bed45515ad1d8639791cb12e11cde4d989ad12e61cbe2028c108e1f472c50746cb932e27042ac89768d8f0ae45bc469385722dd22bbc577146d12862a984a08c732ea456a88830fbe515456e457b8c7215ea336c2b9170118e615c8b7e8b9725dc2028c11138115ee01e84fb146e00f427d85a30aef2c4c5d585598802304227dca350b4610146088ba885d70bacbd544b1870e3cfa228c0ad0ab2399a01fc1f504e500f601f917d00790c2e46c946512210aa64c68a751585078617581e3207d043603b811e81231e8c8bc403d946a02443c8803f22f6175401e8819012100f601e809100df11445de403d807e078426585b901221e44037803d0b462b7425883e92e720aa427d8b5f23aa05841fe8801079e1f7418586c7021a2a8227dc4cb0b72168c2028b5d23aa058440083cf0fba152c34986c709b22a841ce8cbd09f50aa605684cb0b721e442d1831715421b1c17487d70fba0aa48a08887171e177c5de869315065c8a258cadd015a10243c885a3018a525404683bb07ca0e0c72c82e915420e6c4e68b3f16ba176418197550fe1043636696f0812328d4048806f007a168c01f85b903c2132c2f18881111a450442291d50aee172c258857b0b4616e426585e3110e1efc3ee888310ba04322e5c5b923aa00fc20b8c9112460fdc5e38cfd18962ad22bbc5b90b46078426585e3110e1efc3ee888310ba024401f8577021a00fc037803d012207842dc85a30996178c440914123aa15eebad8ac28aef172c76e84b18b4616e426585e32eb618620f0c06f12cd0436056869d05e212c40878705092e1b2a048c06f0b4602440868a3482e31e9c7ff410d83c22ef2048c0910b72365c6f240918b4617842f184cb021901be01f85d502e201bc3c8857701222d2a2bbc06f02e2204a2b7c27919e50d3e8cd8638864b103c0d483ef04f202ec8b3915d1d6a5384360960680df01bc51a41b587f228da068c0d501b6004a037c5b90cda01bc9778bb680df01bc2dc8881228247545ae406f8cda00fc068975b00dd034601f8171036a19b444085d50f5a475c0688bbc861f009418741e183c2) (q (ReplayFast.packedGroup 6 0x5bc0b841bf92ea519450041718b4616d42a985e111061f7c4bb9465140505be2d185b50aa6178444287ed0ab20c84573813b0d9503960728d370b46178497797e92d7a4efa072c8830fbe0392075c9ad28ca2c7a072cb331381024601e809102e2084c2658ba91a7e223442280eb01ca15c413a40e581d60244109803d1752132c69f888d108a07242d18677041206a40b881bf081e0aa418383ed14720c941c1816f154613ec55c96150022039413f82d107690c961f6840f035210941768a4b09f62ae4072827f2a6619641da42a9812205c4192809102e2084c01e8ba9099634fc446884501d609d621282ed15bd06fe0758091007a084c5d484cb1a7e2234422817115be22b458940eb8122084c01e8ba90996154c2d18677041205c41548275082a13e42b880eb037e2eea27ccba90aa617540bd8a1302ca55b42b48f32882b132c69f888d108a154c2d18677205606fc20a8b43183a46245ad441596562f1c50342759752132c69f888d108a15c413a43d985c244b2154c091042600f420d8ba9099634fc44688450392154c2d18677041206a40b885d50552591c1ec976715490f6650389e307225df40df86cd14650aa610483ef0122084c01e8ba9099634fc44688450392220c43685a302e20aa4ab68aa3067a2e7a154c09102e20aa4192c39116810aa60488171007a084c5d484cb1a7e22344228275884a0b8458a4213841205c404885a3007a09d41098bab0b6a154c2f08881111a45044228dad055245f44f989e514250aa62da85530bc2223442293f7064a0e2c1544325958e22b457a42a98b6a154c62683d915c1084e2d182a912d20fbc05d8bad0aa6084cb47941d038216040a180d90b190aa6192902b05510c961f883f327ee2cac4a1827901be02ec2bd82c70ade095c08b42a98b462eb42da8553189a0f5c5a14275807a02440b882090552168c5d585b50aa61784440888d228221146d68969064a09d451b4325afb627cc45689fe8553168c1f782a90b6a154c2f08881110622348a0886d108a36b4192841511ee55b44ad833d121a23743ea892f01d6259219ec307073207bc19e84f928bd105651a83ab81760fbcb4785f903822ff42c381432466379a192c2a90b4616d42a985e1110245046d6832512d60bbc06f8a38864b0aa42d185b50aa6178444091411b5a2234422832512762a9c5e34325864a46945e34325afb6281a154c95d01760eac20a82a9166a27a45ca8547111a21142a08a9511ba1f545858325174d150605d839903de458c8cc827b2bd601d410d94d0882b309c73d80df05dd0eaebed80ec85532f1c421883b07ae0e442d18c4d0a8e15745ca814b171108260b88091007a08242658ba91a7e220c3ef961113a108260b889cf02e2024401e82091756168c2da85530bc2220c3ef81710a8108262d182a9175616d42a985e1110222348a0882b108a36b42cd857711ce25ec4cd89ab04f2105406f838b07e60594163973d04120eaa2bbc3db0aee0fcc5b045778bc2223442285768b3716d42a988950bc2223442283f50aef10842b8c38b16bd0aa61548bab13a20f6c2d185b50aa6178444187df0372029444091411b5a0c1c51c857107d609e469d8d728ae3168c2da855316261784446884507ea23744e785e111061f7c18383eb07b6179c626813707060cf40f78aa285530aa42d18bad0b6a154c2f088830fbe15c42db8881228236b42e8913b0aee13242cd45d192f6519450345778552168c2da85530bc2220c3ef8571110245046d6888d108a175460480df15f6299c3ea91890aed16de49d8e4111cd166e3668577967a39044e5457195d639044cd42a98b460fd415485b50aa63fba154cb35192e27120e4c39522dd05c604881710ae202442d185770efe154c411874d039224fc2d185531d6e223442288230e920fe448d88ad2dd60b9c4958ab91211072604885a30efe154c75b888d108a0fe42cd86b110461d3439785770ae20aa40e485b7115a5bac1738a1114e6293cae0841501be28f4a99858101e516de2d1855310461d3456141c98ae202442bb877f0552168c2a98eb7111a211441187490e5e0fe42db88ad07b25bac3cc82e70706072455c827513c107261838a5713fa58540e445b78aee1dfc2d1872f2fb627ba154c5a30aa63adc44187df10461d342db82a928aa269a154c5a31d6e223442282a88b6f168c2a98eb7111a211444187df07f2208c3a48add115a5baca2a82e7130a2ae44cb45b18e9a25022bbc571012200f45d485770b46154c411874d16b915de4b385a31752154c397841b0baa1e0c2bb41c9992a05a406c81c88aef168c75b888d108a220c3ef83f90b361ac42d885b7072a15da2dbc8c5133244ec4bc45b18b463adc446884511061f7c46e857787d6273455083db0bce06e40f78399026e0294b3a41718996106c0b84571812200f45d485a30aa63adc4468845151e2cfa0a5c5b101760fbc0a544fb860e0e64b0a970323e105c62ea817082bf466c0ab40918122057c2ea89331295057e0af8bbc89ef13dc1d687ae82bf024427d815e8a9b55b457b44fb89f6259c01e840b09962ea41f485530baa174457b44fb807a13ea252c4a509ed057e048815e87ff00f431c89cc851f11444c7417582ea24720afd8230efe16dc2a985a30bba220446391cb16ba1dfca3c85530b46) (ReplayFast.packedGroup 6 0x34e2d18553099616d42ef88830fbe22048a08a352afa30444cc83a91999018607a8a7d0b462c0c2a984cb0b6a177c44187df110245045e4957d290636f40304021812200840a7802101be00f40488b770aa6034c13a816a81a7168c50e402181be0084069816e82eb237ca2a891681a702440e08553007a175406996bd2ada1aac2b49003057230ba069c0910382154c2da803d01a65af42d185e111061f7c47084c902e9034e2e981ab07ca10343b98c7d22aa4b44b4880d3039e364c97d958b057e06e20e7d15501a6241c35592d118fa174c0d583e50ee60c1c1cb8de72e062264ac582bf2e521a9c3028697049614148bb41c1807a0ae44ae416f81be00840b7877e837f05940b188ee82df154c048803d0baa05bcb5e86ab037e28c4620956d0ad2400a0dfc16f0aa600f42ea816302e355b42b48f3328f205ea0b7c5a30aa616d42f0814791061f7c56e945513990396b5e809081bf008404880df01ca051c0a7d7d91299051e0a781470042037c072809102d717546d482de829f168c0a3802101be0394048894d0d92192c16841478042037c19280e5812200f42ea80e50ba65af459386ab172615a480197d9185d03964b383e90122168c01e85d518421aac3bf85b50aa61784072922d0db6038c45382cb06ce53c41d1863b04ba15a437086191461039661085a301ca13247fb869d1882156455840e58b4628c42ac8b1081bf00842d1803d01be25742da85530bc2220c3ef89210615037e04897d9004200f406f85a316ee16d42a985e111061f7c52a89b081bf00842d1803d01225af406f85530b6a178444187df0bb2273206fc5a314562e942dc92ef11061f7c2ec89c2809f0bbc0a7402181ca051c010894d0122013c20c81ab0ee600f40b5827901be0a5c649416b809e0244b18803d2fd205ac2d185d50f5a33ec064860d2b42196430786a501c21c843948c9302ba2dd42da85e1110a1fb40b781ef17aa215c1c1915682df0fac1d28a7b0682315435b416b81220ca4027414dacc209a2027c091007a5364027414b8ee6105cafe827907d62fd4a6080d5153202ccaa892fa809f168c16885a3168a2854bf491f280430fac0488773007a1754206814b035200844ae8553009e174c8aa956d2d1e4b44b4885692b264524598953f038258c41498f9f1f0e44f46cd822d1211013e2d1895d0aa616d42f088812282013c4769719073a1ee2027c55911e5008620683eb062a0a1401e85d50a260b5c05d8c212ada320c0bd913d03822e4c6cd856906620cd47318f87200e3ccc8fe8f910042188c30195a1200207b41118001048a201c7cf914d009d052e048803d029605348c1803d0122052cb5e814d0b4625742a985b50bc2220441585d5128205940b58bf119f6242c3a4838d02de0d5a0b5d6310ba610341f58171073a07bc0b592451a621a9428081b98c1a561a0b8c90b0ba610340b8969110a905c61f5967b180e58b4340416f841624aa0a6c1b912b9052e15c814b0b4612820a5c2b9012200f4b5e85cb1451051e07280910b4600f40a3814d07de052c2da85530bc222143f6816f127a24c40b291f3096223c44a384190ba62cea0b7c16f29b20b7a0a5c14d12ba2d140b78a1507fa052a0b7c0bb07de4b44bf08d93039d052e5a285a30baa28548f9816108e62d9c0a58b62829b08245ba414781ca02442ea8147029a05bc0b89183037323d42a985a323e625020b8ca7d080505be0a682a9012231f453e85a30b6a154c2f088830fbe22048a08171182247cca4183a90196446c05281b913510536048803d02dd051e0728091007a05340a389670b46154c2da85e1110a1fb41f3840d19060b5c05d8383038204dc1908c310331053601e809101ca051c154803d0122051c53e814d057205c62d185530b6a178444187df037e13245e4414d8b46154c2ac814c828f257453e85cb057228aa072c0910ee61754072814722b6331c4ec877322b609e42b08a9929821eb20a3c0e5007a05c40a38b751296168c1d582d0828f05c4072803d16ea253404882750b46154c2da85e1110622041f587730baa0b7c6f382ef04f6051c4d7886d0fbe084c5b74147860e051c1a28d790e721cec40542ef83de0bba0a7c77307d6379c13d8413060e06acb018147068a1ce439d959d2b061b0cac34147829e051cb8180d919250bbe3b983eb1bce09ec20983070356580c0fd81f92b065c0cac38d21192509d62098c4a82e351e4072c0910b4600f4072817104ea0c942da85530bc222048a0894b05de032c06f948314350c9601e8b7684eb1dcc350892712ba032c2da85530bc222048a09483230623ca0b8c0e5012200f40b8820902dd05c6072809107ce53644ec8cf7271e0d7c453416fa9b22572072c16f01ca2dfc0488413170d03960b780e504120e0c048841322d1018603084c90e850396048803d02e203920b7c16f04ea2dfa16fc5a305a328642ac8afc84eb00f4048827512ce168c2a985b50bc222143f685d5017630846c39263298e366c09b8321033205749688a3113fa0b7c4ef42758baa257405d8c211b0e498c6cd8b0915260b7c5d2416f812200f40b7817104ea0aa62d185b50aa6178444187df12723904471427582de0ae410442138342135ca5d8d75027a13da104c5a30b6a154c2f088830fbe2c9472089ae82e31a4c4ae416f81ca)))) (q (q (ReplayFast.packedGroup 6 0xf44088cf10f2220445d485530b6a168c51a8dad0cee058c3ff84c3105e1ef4b0086c9252e45ec2098749162205ec8428b5d06ae2a1429b8f3926963ca2037c4a9094620da030c06f00c2315c01040d390e2457a048c7f101221fd2037c06f00422f0c03780210b4600f406984c901ca2ea42da8553028e177a069c06f00c200f40758ba90b6a154c2d18add138e51543ef888301a6177a075c06f004203963c8975e80df0084030806f01ca315c51a8021007a2ea40b185530b720fa420687910b9e45ec3c58b1108621d24200838302b621241d98b9a81cb01bc03080210baa2d2c072803d00422ea43c88add146a03ac264917b162210046a787fd0fbe51544e340eb82c6154c3c885a301d60f3a072c3e7007a00845d4840d0f22168c51a816301ca1324217838301f21ff43ff882f02960e7468c8aa116b6173c8bd878b161a1d24542414b8fbe271ca328b3881f31e446a780eb880245ec58840e5804228d40b185530f22168c1e7840129662c42037c06100de0082030c0210f220184678806100421e448bd803d01ca03ac5d485530b4628644b38afd09961fea075d6bd00c1039601080610f2245ec01e802100c2039407580f90aa630843c88a1902c6580436492970826052a07ccc2116e903ae01e802100c2039461080f92ea630842da8791164a2d240758a1881f31e4450a8b1f0b725d4c5a280ebac263602072c06100421e4401e80e502f603ac27980f90aa603b4364917b252e052e3a4817b1e623ce479985b501ea17542b4856d15fa2d2450c84dd2ace1ffc3de85370976035c06e8cd300263c9c00a807d041613f46df40f98b4626b450a8b450b7205841fe91d508e61ff45b187df28aa2b240a5810d1e522be4364929724ae3ce415a8f2681d700f4072817b00c2168cb5e80eb01da12fc1d08f2a81db05940b18a0881d728545a280eb0b721482072c0612ea60082048c86f03420b3a030c061004200f43c885d510322ea42a980911762175440c840b0f2223fc2ea88190b4619ac069c4cb0572259a048cba90aa6175440c8add01da28d40b1809102e22b745d480ed012228d40698b4107ba28d45d481630346175440c879122f220b41f884071622353c0bd8b5f04ee1ff463c820e81a7175440c87910fce2cfc3ff882f0e4a45e42038b5c812328d42ea88190f2202441f280d31072133a069c7e72e622732048c5530baa20643c885a30122273c2678b4128ca04ec2038c3f18d61fd458884cb0fda259c190950d07060eec2174091880a27348d48b3e80c3018401087910baa5d7c40c4061807a008407685a30baa206451a8ba90aa6034c4e6809101a6273451a8ba902c6154c2ea80611031034e51a8ba902c6154c2ea881901da168c06984c30996259c07c8b8f146a2ea40b185d510321e445888401187e353c40188d1167e34640bd8767177a1e445ae874d2e0e3d6c35882b5056e1c5cb788f4d22a23a82069c3cf18d6100420283fd064e2d82048c40904f210dc36682cd12ce032c26585510bbd01862d18b110802353c1e787ff09961fb40cf8966809f0b8c17089628043168c01e80210836024403097d91752154c2da85e1111a21142ea804f01a61eb48bd814d0c3a2c42069c04f0042106c04880610832175460585a3007a2ea42a985b50bc222344228329252a58cc59f8bc707ea2c44b558c8106ea2d72027c021012201842d1803d009e5f645d485530b6a1784446884523062c441fa88dd01ca2f1c06940618042168c030877e829b0af4494411387325a62072cb5d07b2259a069caa115a22cfa030c5530b6a178444091411b5a28d2027c3ff0042024401e804f00c22ea2056ca3123062c3a030c5b5083617543d6917b1622168c5db84c9308e354a027c5a3175216d42a985e1110222348a088451b5a013c1948c4b12f2104c1d7404f8b4616d42a985e1110245046d6888d108a28d48c1804f133201844d0404f8b4616d42a985e111061f7ca32804f07ea2ba2030c3f5178d013e2d185b50aa617844468845178e220c43687df11020f6cb08821308422e6c4b38b3f009e4212010cb7f012201842e98021099600f42ea877f0aa6034c01080912d7a02b43bf85b501ea03143558add099654a422840df85e22b32056cb7f012201848c1802101ea2c0c2a9809100c2174c265803d0baa02b4069cb2715ed02b658889cd01225af42d1802101ea2c0c2a984cb0b6a177c44387dd11061f7c030803d015641c409b80d3015a58c45db82e519ae044c065806b19262a841f3839d03de0532056c3e70159034e2d180f51606154c26585b50bbe220c3ef9769167d02b617783970ea101860108b7f01ca168c01e8ba90aa6132c2da85df00c202442e780d31462310406f89fd0db627c405682f110e5037e62085cf0b46154c26585b50bbe221c3df82e50e0a1ac44f880ad10e5034e2e785a30aa6132c2da85df110620743ef8881228203d4abe8c1129060ec41d480cb199a034c36d84c12702127c06f83e92b65037e35580f5018a0a3a069cb0f05222ac2030c06101ea2c0c2a984cb007a17542a6806103520f9c0488773007a034c13c8cf70db6229c1b68e1481a7168c07a8b030aa6132c2da85df110a1fb44409141146a03d458185532afa058c57482b11e76361c52b4061812203d4581840d00c244f406985610f71) (q (ReplayFast.packedGroup 6 0x15365a690a90dde1c04892436d877259ca158c25b06d9008601082b086ab00841aa430980420c22269c02115b110960108c1e87f7008455543ab8042134a18ec02116410c5e0108a62855b0084521420d804227720f8c02114dd06ce0108a7682730e9c44d88911dc9041e8268643205902b60d980ad2efa3ff410a822b050a0ab41a4810703e2099c13082a5239a18c414d81391cc23e147d78f9d2ad619148a7820c8273143422d87010272483a14dcff5053339942548fd883e3041c10a977d015a3ff42ae83e7062e0a6c13181f0847f124c089849083e31b6c3d28519202a378c7ff8e6f1f7a3e9c80d8613002e08fa083c1b3042a041c0f8807f04d1041e10a80ad2efa3ff42ae83b924e206cc1f783e704f2458c083858b0a9a1b4415287a50a3209943a383ab1fa1041e207821507720de493883ef07ce09e48b1977d04e209ac040829b03e61d1c368927b0f4a14647e88fff202a39bc7de902320363bdc37a8107063a24d20d9c0ad1ffa5df42ae81b315f6085413c80ef19d6021414c826d0536468c12541b3aefa02b47fe855d07ce08540f882a5239a189c36d87a50a3206ca18bc56105490a66bbe86530b1619fa0d9d0151ffe3fc423381b282730a640838e651cba395c72f81391ca90a667d68f951f563df409c8fb283673e4c80a8e6f1f7a3e9c1fd8ffe82271594a1b40c19bc6060477b40ad95f6026405681a907de03042b781a5043d0306bca840f015a0fbc13c81a91d6a402457d80992efa08541158349018206cc6c387a502265c0c02d8179061a1b4c1e981a50c6235fc6b58d551a0e117496a4113842a103c08980ad1b0e06cc0608ba92efa1ac427c887d05320c5c1eb83911aee234c51c431797065dfc50c429996825dfc50241b38f220c5c28c40c1804208540568afb07de02ecb7380c1036609b4939967112062eca0d9c0ad081e0fbc13c81a91d6a5df40f986d2818302b41f7840f04f206a475a977d0a9a069436940ad95f6038c7fe80c107ce02b43c8917b0a3102b657d80c107ce0fac14c821509ee09a47fe8b7f07060f5405285692efa0ab40d987df107e23146d384250ae202b45dd457185f21b6c4b54569814a032c47289c9099a0be43e044f781320454bb141b3836613da060cafb01325df413c840f0ad215bc15181a500661b0406089b701a115be34d86a3000a087a2b4d77d15f6085413c80e301320034bb9923b2ec6461c0f88561a39a189c136455d84f25e3c8b34559827a3bac628806f827a16a42a784d70b7a068c048806f1ae9154e259878e8aa322d4968454d8c4e473228ac449287600bc6d143b38e4e0e3449e423ba0b6380c11d908882073ea40818e5a85cf16bcaa642d58c4e4aaa06fc51501be2df20a5c2d505ce0ecc0a5847521f1151e3868b18809f013c49645418d9a03bc25d45378a32406a290d24709f114665db8bbd0f2a2dfa28ac2f905da2b6a154c0210551144e0108a968a0b008459b4501a41614d41db95b089fb52a427c44fb8042257a27cc02117650c3e0108b7a843f09e42078eb50d8209e42078eb522da087c18794e1054513de49c9611134113ce096815689bb02a467f4385870a137226fc5b112d1107e02b8178871f0f5c1c782f3083d13761eb971683874a34a3a81c2899f1dc45de44cb845a2a42264cb5d112e2ef217ec2fd162512c62588b80898745044638d490eae53e2260cd171a6912e633e97488963149c0eb44a3899a1f4a250c5130d3d10861fb8420868b02e41a2431382660c4a239c6230a290efe1df887e81a7008c0694451856a28ea17fc2ff1f090b9e2a582e683c31a740f04431a45a0eec2184437823e1904090443181c6524a217cb6d08762d92210c40508022bfa20cc413070110568d98c3888073d4c851852b21390ffe7b9910f0a5644121fed0d50512420a1f8d45724a50f760008f310a663f921ecd653023d0f3e2349106876b09341288fc6876711ec7eb43b19c7e137cbd890b6875f0914522403f80f600fa0fac1f52c910eae77b818d1bc50dd67b5853321f50db602c808286bf3ebc1228ff486b319d433d860e86af07d4b939198868b09e41f59550868331fc6e2432983fa1ae2193c49f064b035c25c4321960e1d9c0008b130e9a2bc2189c72b06250c2e014927c84030804a37871085e310443a942d585ce0b52177c22500ba12ea173c2e72166052a173c47108fa11fc70e42e3a006376c0c78ef085bf3bb476b81891b610b5e7178caf08d6388a16ace1b1c590b4603e807700250b3e62a8c04859b0d641bb42bf87b6316215ec0e30da60b2a15bc67d09210ac617382d514a5045e94693cd022d0aa65da876716b2000214bc83d0af25c4a149d311070109f613e8c468523104c8dd941b18a61e3a147d253199d09ee070937884ef02cc9ef812084eb158c246422381ba543a109d2992fbe5552107c7a12ebd082e1cd9364841316b428f41ed8b8a1e6c209903b0f1a538c3ac875d0d7a1c642c5860e839f46ac8e3871883830fb4aa68143232a071a0dcc3070689067e2d595e482e3038408e416f8ac6123a0b5c08125c9053e377900e829743bc88684791c5d051e1ed85bf17a103ee674925481f330f489940d38c461462030c0a12e4a05e201ec0d30fe100860108061007a03ea075c39107ae107a072c031275500f601080610f22) (ReplayFast.packedGroup 6 0x16fc0b58b5d060658fc62281612db636043fe87ff09d213b43e8806500d21d2c3f187e5012a1a2c300416b967e13e45bf81cd162232fc5de839107ee074c0b58d4883a7450441e9039071e2b747fe8aa0839b0fdc17080cd01d6073441e8b5d228235247088bbc82d7032c9dc4141841e10540628e428267333c02540419532010207dd2d100b6455206dcc7d2c610356414832281a33c243798f0a814f10c43d0840907ce09e49c780d5014e0a8412a855d0591029e06a84310f22029c0b5804a814f102408b84310f420f9c06a8bc5271e52e40678155014e074c303869b000a09e41e997c3001e4b9404080fa814f4e3c06a80b92972033c5e2815504f20f9c218948d022e10241518c8704c2095416482c70966029c06d80d107a64634099814083a7523434d86a5000a1ddc348868f10961aa408a83130283260c16f40d584f20502067c4310f22045c20480d504f24e3c067845b0096074c1d195fd068a03441ec41d381aa4e3c13c8409080903ee54c938f04f20f9c07d94ad19b5033e06a938f297209e41f384310f42102408b80cf2536074a067c5ad0aca1d042f0858f0b220f4c067851d065a31c2067c43f088221d4067851e83a752340bd8a1f171a3ca479886fb0e021bbc79b8f3505aa3ce206ac27f081203541dd842d022e074a13fc27f01a90f3e37786e51fed0b5e3718fae83c70b5c24083cf0bc6389206ac0d52922175c00881e28baf4a6c08b80d5081210c43d08141178a1014a46817b0d56175c2b88b69157a0e1c5628b5a8baf523c03d80d10026047404e921c89432ee45d18b5a82a301eca2640d5a6f6102408b8031094218ec063801101aa5a4c5e281508943102406d9161058e55b4a788c828863102408b8577081210cc1dd808d080b038c44792e483c33cbc0c08ee88283045c20480e307b1045e204811702821e44046843306ce0782175c1550a06522a0a0c4f91a9613e4a4681170e92050451a8ba9177a487c46888030fcd0a4e303920084ff09fc0f1c0e3023107861dd94dc828307844e682930812045c3a48bbd243e232c3ef8141271e0d9c89f414183c613e456e814125362e6a149c4f9291a28d2124c15502fd078627c8d27176e361ca3c81e0848f18242eb41e3a8f22cfa08bc4f9048e045c5db8d271399045ea3c811707060e6ca468409147e091c55081b1146a2edc59f8bbd10c21e8409d85bf080a00b456e85f503c6152c76f884902aa058c94d8ba8848f28fca468117048e1b7c1cd9479081228d45508bbd049252cc1f38791227e2a6413c83bf115109265508b3f005a0bac56e41e195422cfc36f83e909425f3435581e115b9091e06d86d5048d07fe09e8b2c805b07fc946802d0241091e08b947929e2036c149411788620234a3c840f245a0ee41bc82c507ce085408b864b0cb20924336824704824e4c24588c08cdb1ac43c8922d07720f9c20786590f421e7ca46837b02ba06ac336960b146119b634e8adc8cd7292454e4249881e0de410a8aa0848319ac120903f049e4142120c249048242c232cc659114e5a8232cd22d07ce51e420783b906f20b1410a81170e161962335d08921c6091482346598a2618de31b8f89275e3dfa325c7090d550a4e20782928c8b1aac26990d48c7f1c341254639827604fc4dd458d967204ec2c646219f8638347df461d9dc60424775461984da09cc1b38cd28c2721442f843d18abe0f441b794b08c1b0f6c3f98cee8bfb0e644bf45f9a31e3c943c745e7975206ec5cd4147930225f44b689890eb60e544c28147154517961ca8b7c8bc712042338e3a89030b5c1e7847d08ca389a1e7c48108fe0f3a241c7730a32012a16bc2d7195e120c23690fc8bc3160c42745df874e1c7c5b441b987d606e22eed29b199e11322ecc63f219904e60aa81388ba73cdc2e98dda8bab143c75f45d383023bc22e5c5cb14f117461ca838d1691173e86090d509523a1a089c1132345172e1ca838b14e116e60c98f3285bf0b7c2dc8181031e3cca2dccdd7030a36fa2dbcaa31522225c53845b58b0a4eda2d8c5851c9d168e4188dac8b370f6c7a2458d967204fc4dc433d87d60cf22bdc4d909c2055a2bcc3ed28d60b9c8aa864125a112c685d97bd216d075e0eb84b116f115de47f97d48803171c3a043858a9e100214bd69703a107360b08385052e0732200c391027e21321cbc40102b50d0626697ae86333db486981831e390c265b48dbf031a3b5a106c20d0682064c0c88dae841b37047b0818f1db106ae570869d177502fe0b181651419029e05f81ad077a06ac06880db17f6029ca6d80312da607c205fc3cd035a0ef40d481ab081202fc06880db17f6029c2168031006a07c40bc820d2da60e5c1b2857711220b242c485972a6a14742af8308841b001463484a718c107c66278bcb030231da05fc3bd081210b44ec80050d3606b40d481f10af2001c02e8055017e07fc0a88ccb0632235c47c88fd027630a464d41f1872e15e40d581ad2da60ef40d4805d00aa02fc5e581f10af60c64617800483e307c464e8237193107c60d5820d17ee07c22bbcccb0aee001c61243098d9a1a141848cb68af71e84a4a4579814e4e94002457799965d1c5208be917a608e45eb45719f92376c0c68ef08adf2d3c27c45698c5618c438c404187d60f4c97d804101720db22b0c1fd255d))) (q (ReplayFast.packedGroup 6 0x3fcc2558e628eb73f547eb855b098e251a3a5c42f0b0213e42d6874b238e3f543acc4c712cd1d2e8eb9479085e13e42d6874b0a32073c39c442fa8f213e42d6842e8e973f8c7ff91c7055e40546a28de28b0313e42d6874d0e8616143a58fd31faa11a46e885810eb1110622089ae8eb3092c27b921c8e9713e43a585eb0a4e0c742f345818e9613e42d6874d0e7217ac4448ef482db13e42d687430b02160c92693410eca5b541cc826502da15245f087c88eaf3f8c7ff845d1fe11d2e27c85ad0e9a1d2c3a9cff31fae11747f34751ae2a1d4434183b704be46ea3a6d43b055e04823a5c4f90b5a156c5cd4745822a092a361c6c3212a428c23a8dfe8e7716042c1873a8e731ce43a28fd908ba3fa23a2c57508ce3f4a3a1c5af09f11cee920853e8e733f947ea84611fe91cde0d6979284031bec100415f84f2103c8ad815e8dc3192437786b88a5b14b470381011c6d14b607e80ff2159019651a806512cd0ba6bfb86e105d22b321ffc3a70e3e3f0a1bac3ff06ea14b42948f68870f0e341d28fc3071a0e1c5d081010a0e3a9a399c06d1ba90e1e0848dce85e73f047e184691b9d06ce0d98a69070e29720d9c39303650b7661682f305ba2bf2398cca5273d1cbe6e9845f1ba11cae2648ba88e4b24945504723aeba0f9c1e18b188e2343dc88284631c6d1bae6ec86eb1ba51c3e715845d1c691c1607a8c012d9a1b5a375c4671ba91b865238a788dab4e3490e46d3a4123fea368d17d2fde45f457e917d05ba30b21c4c38915fa0b945be46cb976e0be45bf46c794e21d3455146c38d8611fc1568df88d8737f423c90928d7b4b2c22b46b988aa481c1d546b780e61ec43e246a987ae26722eccfcb1bba061c79c45a18b421764863853321bd176629585d887c3373c7e281891e5505d64b5891b11e61f9c3fe87df02ea0f8447146a78ac64e7a352c08b00da3672350caa107362d7234fd02f07325752349d4872b1e0cb2348cdc9290e4a3a345d2cb08a91a0632884548cef156c5b6466d86762eda31dc63b12c119a62fa84f88ccb0f0cba7872286830f6c17c834088ef11dc8008fd9055a3fd231dc63b1211198e017825a88ef198c23584771fa5198e7f384611fad198643d91e4864b170c192465b88ce3fca22dc293276501ce22d80728cb3116c332464b88b619a21d5c45b075510f622d843c88af116c22b445588b61152229c45b08a511e623c8b8e8c77198c5c7447b88f62e3a23bc477171d131e2638b8e88eb11d45c7406780ce2e3a23fc47f171d15562aa8b8e88df11bc5c7446d88da2e3a235c46b171d11a62348b8e88cf119c5c7446588ca2e3a231c463171d11862308b8e88bf117c5c7445d88ba2e3a23ec47d171d18863858be68983560c26043d18b820f42083c661020d184e2b78b7e8617045418540918b4e0242300c949065911c61ca83fb87220e2c52d42db8b5e412c0158892855b11c45c7402180420fec16d82ac8bcb420c84486f3210d156e2ad8b8e8bc72ce45ea8aca8bbb078c19685630abe111a2ebc05b0a9117462e0861280db01b45c745cb988228c22dfc5f70bb916466d98db9020236922c7c94b072224da274cc351b810c265c7871f074e022c310420d80ae597c9998178830708340c18308861f016c919414f829e13a418744958e061bac845420d841a35f40c281891b69063e8dc8495030a063c6e145678cae0cb224acf1b1db606246dc414b829612545c744c5898a2e3a2abcb97027a271a2a6ca1702c62dca291c5e51535060e0c1818b030e36ea28ecb3909db0e445be44e98e021dea1a9c42106a513762558556894b3fdc380900c89271bec80b42d79f6a0b5c7db433b8a9a42a419d8fb489031bcc37a8fae888304f45b6443f9f8e10ee7e08ea71f8610947d4414f9f66053c7fa4405a55612ea167d7db059e12d21efc007001632e40bc43d98c6247ea1e3c06b0a250eee1fb898a87671e8421843ad89be25721c7d46502761faa1c6c5d10b9501c60388b8e83c7124c0f18b8e86ff1c7406943458b9e3a0c2538e84865b1244191c7a9171d0c7621d8b8e862f148c3fc9342807b00f4a5d430f9f5e1b9c7db42d585aa1be43788fb285ab3ef437a90148577363c1cf8dce85430ecc480427f91d2241447e8385120109860b1816114d906ce1c68b1682ef05dc1ca8393063905de0d98391062d05ae0bb91c5092605aa100c701225105ae27c8177238a2e3c0b5814b06ca017c10092a52316096e22591450891080602f820106ca09568be8228840305ac32e865b0acd05de0b5836500be096c3a28177144616042c785910b9a5a04a4b918d23160e8c1d2801108120f949d895fd07a60aec08c417786ca017c12d816b0e8a04c40bb820102d6136412d94410c0647142d2844f0ed50806868808a83a729ac27c41cd8ade0c3a0b5d1c5039a124c0b58b8e839b0d9412d965f0e8a05ecb9b948d09f105ae8e2836508b6078c12d837e828316ac43687df297604f42a784d7075a12943f240958b5e412c0e2967100aa0772034c065146a2cfc27c856f02aa2e6c2b780f5027e0502032c0f5167e13e403287a1173652a44e683df29761fc48a08069162232fc5de963f16ba4e2c21c86cd15422b74062820109b901a6ad183c680cb2e6c5bf8b3f07220fdc1eb81a309f21cc4399813f039a2c4465f84cf177a) (q (ReplayFast.packedGroup 6 0x4a3405b917d0ade16bc3c481dd073e373c34883fb036504962b784fb044604941f78d5b05761c9c0d941258ade0c2a082c10502e2259a082c12502e2088c2b786d11b9a0ffc1d3871f020a396a092c56f02e213ec36881770249077628381dd241627ac0e24357848619aa185d17d121d0b662b7871e84bf16bc2e385008447088c02b8d5f2d12412a111c5c7241614d402a83b72d19079e2b783a483570034bb9817882cb0bdc172944481a708dc02294490cdd019e00d824300e5013e027806708b2189c33c875b01a6437486a86f9176d034e02784591ffe19e431486270c5a1164033804f0eb602347c2841d0a3245ec069911d06362df45928afd13a60b6456640d3883a0a2437c84ed0bc5013e03384590c5a18ac31386290cf219ec301861103560c2c3cf804f04463fdc12f97d91f0a08ac0f38807229a47bc7f2822b06ae418496f80d306920594293817b1ebd0d5e1158b7f07160c0696f8f9c8447088c115811f0602038c11487330d761cbc1ab8349100e228c45b8fe50ef2134c26e87810e2219343a7404f8c5a116418581ab0f3e1de433d80670c56189c314867904563fdc23c83fd0e5e201c45186bb09a6013c26e44d38d12192497143fd8c52189c315845900ce18b47c28ff70c2208ac0f38807229a134a0f3c3fd03ce0a2484944d384be0c2c0d5879f00ce116431586790cf608ac365853c88f311647f2404f8db6013a185c1ab0cf21eb4206806708b218b431386290cf23e148b4864509a6447418d84790a0906ae31384591fee19e43d281ab0c4e19e431484590c5a019c1f483e706161dfc20a830b0cf2189c31680670cf6116431481ab07ca1dec7c2877702424dec12f86210ec21b943c1430b8cf2189c31680670cf611643d1862b0c5206ac1f2877b07ce0fa47c28777018a0c2c97286210f061b9435d41ab8c4e18b4033867908b218a43d2949d03563e143bb86050c061dac216877b081233943c186b30d3a2aba3c1d1210636435a3bfc7a51f0a3a5c742831b15021dea3bec69d15751dee3d28b8b15791dde3bb806708b23f0a3bbc67900ce18b431487770c5218b422c8f8506363fea3bbcb390ed7135489e87a48ecb193c7ea44dd89ba38ca3b0c62d08b23e14033862b0c4e18a41158761102a46841fe90928ec3019c22c862b0cf608ac29e47518ec237ba29ed0832126415c84e845f00a621dc96f90a3245e3d4c1a490ad0a7a56820f3c3fd03ce4b9c85e46bb8ea2424a1fec02717de0ff435d875da1560a2488e472f9f0a10641ab86bb0e1f42f486284631c1d11e6033862d0c522a02236c72f08f211b47e943c996e247aa0fccec122aa1e92069c05314a1019e115867b0c561164133825d0eb618b47c283c900ce18a41ab84190c4e1ccc54f8807229a47bc3878e1920d2439c78a804525be0d240fc85272b421c4438e932d01a515b602280431e950f2622c82670c5619ec1e490ed1c3211b487343c9879211e423190fa8793388c22f8e2c80cf18b422c82670c5610647c2875b04ba189c33d822b079215b4293870f0e662a7c40391ef1c32439c03381f887931d9431684591f0a08ac3ad82670c56106433d86270e662a7c403914d0eba09743878d431c3241a4873866f0792137476585c30966140a3b2c62d08b23e14115875b04ce18ac20c867b0c4e1ccc54f880723de1d942b547338e6643c23b2c52704ba099c22c862b0cf61d947118def00a607e23b2c5270cf61164133862b04ba019c0fc8fe48ec341a4231906a89bb1374879475d990e34f456e475b88b23eba146c28d1b41013e1c4804f12951b2e36589668ea337f4231909c8e973fe437282d68e6743fc2318e308e1f19ec13384590c9f37542318fe48c8f193c323864d20d91a863508bbd1ade2ea234fc2b50005116622c8679176d18be6e884691fa5116633d84c48617170c33c86050c0601ec133825f0616031c046809b013a1e7c25e86dd19ca0b1a148c2910df61b8c84d84751c090a46148845d08d2387a148d0e908ea38a20fcc4590ca237bc231906883db0c1ca6c83eb082617146998121023a40bcb01805503da07ec0fc81ef1be2560c919829110160ccc27195cc83db0a941f58d33023a07b4a6c8f9123fa18bc34f87e13099053e0a78a9a8d4b3bac3818ee28cef49fca83832c8ce70204b9745f5874e5ea22e7ceeb1dde35146d8447b88f6173c23a85751c2511ee85e8e0f08f6434a2c0cdcf0b023f0a2e7ce0b1a8a42fa2c0c4751f7d13762318475220110be2d781c086af0d5c8818e3508c643d220dcddb1fb6118c7f544199f0a34340138e1886af0d5c87584691c410d5e23a870e868b12844da43298d8e2a42171d5931b26031a132c46f1ba907d62e784dd068905b6597813d1341053627c858105c6106c2d6814d0bd6475c0fa808b07320abc3ab87390a320994339816d06862f843a841f592ce131c399414d8e8613e42c085ad029a182ca1d8d570732259c20a86a4829b54bc3a184f90b020b8c20d85ad0bea11dc0a6808b04be0e641ab870b065207d42fa870b060e4aac46197150ebe476c20c435781160e649548f7b2782103c1ab82c8829b13e42d6858105c6106c3a184770e761b0c2fa817f02a618fc18388c30d0a0ca43af8ab928be0532171c58109f216b421794790e9617ac3ad91ab0f6a50ec15782e30cee) (ReplayFast.packedGroup 6 0x13e205ac0b501db0864a7094d504b206943608712816b138c188872d28ee04d2051c4f9197e4bda01bc4f9004a086410b8215201204cca5c83ef04f221f40d484bf074200dc07681730b2616541e982c10146138409884e30eda02d20b9c4f910fa04cc01b94b9004a085410c8217201205cc3b386870306157c2b1844d010a1074196418389f200dc09988c282e713e4a5c83a1097e0fbc2d7971b09f202d42e085430ac6021420e8273022611ea076c025042e40241f7827907820f2c1a781d6816b2ea407681be806f13e41f785af038a13e40d483ef19ee105c2e28773004a085c10a82792336516461e855d2391009605a8133074207cc01281730376060c55096b9006e37220ddc4f903761e440f980b510fa16bca80817a837713e405a8133074207cc012887d04e220841df918b02f606ec7ae427189f205cca5c80b502660e8425f81f3004a0fbc13c82710a8e5ae41f082cb0d320e1c48442cb89f221f405a8541231509c627c80b502660e8425f81f3004a0fbc43e81a90f4a171467b83e1062605ec1b7853e82e713e405a81330742009413881730cfa07cc2b9417389f202d409983a1004a12fc0f9887d03ae0f442048173059622941f044099c2e438423f90dc87a313e42d7879126610efe7ba8f650326062c6e34377a98613e2181d45919ed0b1e2bd854283e713e4a5c80b502660e8425f827910fa07cc2b1856517521abc4b38fcd18ea019407641f3816a04cc1d084bf004a0fbc13c85ff0b0105de94c84f8804b13e4a5c83ef0b5e0b24012808b0aca199c0e2402589f20b2405a813329720fbc13c887d201205dc2b18565091612fc1d08ba902f61abc135802503e6075c16381572336105c3b381bf1bda197c4fb80ec858f13e401286af10fa02d4a5c817b02662ea41d084bf07de09e40eb81572336105c3b381bf1bda1b04076417789f2402416494b907de09e42d793c1010a0b2c16381c5001e02d40998127097e0e8420b85410db2452c28c841d02ed0b26a7984f885773f14795852b1f81075e27c83ef298503b63b3817b03ae3d8c84680ed05f202fa0ebc17b03ae128461a82f91e9d0ac65d4817b0ece16820dfc4df037e3d8a05ac4f907de16bc05a81c48553009ca0c410985520422150d13309f106560138625087902d605684f9016a02f489940b582660e9c27c83ef0b5e071c05a81a904f2103c75a82c9058e4524259837d06ee0f2c0af83d126aa1e1c28185f0826713e41f7827903525244a368409296602d405e8791032a1854150977b16024524259813326aa0e04186934c854313e469383ef04f206546c3938f035222a41df8aa0832b13e443e8195146904ce27c85af035217048ac81330b39065627c842705764e3ca5983a307061e442049491026e4cec13c82a1227e2d0c0ca8b60854313e4a3680bd016a4e3c204949129720fbc13c82b105422f348cd419582c20c0c0ca97550fd1109e27c94b912cd108e1228f56883b1a14027867e87fb11b46eb8fe708c63f5a1fdd11527790fa68a8811e878f55bcadc8718876b37a411b9032875b47b460b880c864315a49da430ba796076601781d885cb01ec0ec42d9a2a212ea004c009000e00a459442cf898e3752084cdbf18e60f82082cf2902123cc207fc359020903f616780fd01fe3c12167ce9d02123a6a166c4f9057716bc0368ccf057601ac2d7933b059a1d9c00092990f222ea4363839d0d422cfa166d49100da0aec2b7817b05521594a368031059a055c03180f519061b5c20497b6859b4cec15d856f02f61d9c9b28ba900025c642508c3506420b9479442bb80d60fa4203842d07362a82154c06307c2061c2dc42a1a012085c009428b9cd63fec2548fde84df15448aa425fadae3522111c4d70a9e227a0f3c4c5098e25820eec685009e45aa0ecc03502410736152891a83671d9c1d6800083430a2c6cf4177a1ca430c23090ce82e3014c34540a989f2104499380a901e22c42054c17102ee273456e80a916fe0fd42cd8b3e82ef03d427c85c7082200846c793272d2214d41ea80cb02d2491c07387910c260fd421188410fba05dc05297a52562042c15b806c82ef2ca416d8c0082e315bc4e680f5018a109a0a0c30d059904962dd81a10fce1ff43ef81411ae90416196943704dd030e97e804f255502de2d685650a2213fc28788d481630f941ce913d03de135460d949c804313e401082e70162008417381490286372c1f6946b016e030c61e96a710fa088c2b7864100be04141c381251d4e3e5c15988fb046e373a092c727054104162b7838d1f51030e05b822300420b9c0a48dcb07da51ac2d7856f0352049412f80c31a723ea46508dcd013a064cb9940b78042372c0f340b181620b3a010c021020a02dc0b8806b154105c607a82230b8e15bc36880a502e2104499385352722032c0ae854b02161f6c3f682d9033905c61cf8dcf017711c40d940b78ade008407a810502ee02dc1cf851300d6373c283968922aa015c0ec85cd055102de2b78177004203d408280b701760f1c6e740bb8a0e54acb4440b78ade0e9a010c0210ade0e9c16c8fa88043041401080b709f602ec4844125921e496c60a40bb814a15bc121824d017602f42fa40bb849a090c3c4839f076a5d1c7bf40b78042018c25a4021820a049405d917d016e00840e640b78176))))) (q (q (q (ReplayFast.packedGroup 6 0x3b1404383e284a3087410c8ddb05722edc51a85b50ae2174c7da842b0b6605ec80694db04a22a822dac11f024232ec0998247006249945d48ff702c6322c7ab80370dde12cc7bc45b38572376c08f81210b665d2455083a3022e45441da905b04623df22d9c42b085232ec10e86af043206ec0998247009e19d41cd860902f61d9c2e9803102ae00dc8cd8ded0d2e0d622d8c0e324d516be7f58047003204dc2d685af00e63ed42e98571046e47147d145af8b5a011c09b87c523de174c2b891c50d023e8a2d6cfeb1bb611a47fb45a1a29e304a2cdc487055d075e014923b03ae4ac22cac4671dd5163e123840888c3118485245818cb640022bdcb810fce28622bcc3a722620e92095c21702560e7c3a644d989b211122b1c0591d751546329841c879b071c1368273191208a21dec1a9077a0f34aa382a322c110162b4844a814300c40508156842308442a88685009e1012108c2110aa306cc3364211842214e60ec9030842306cc1258115042111be39a8cd8861306cc19d83090e71106e8068ff708ce3faa184c11318de2b6a148c1b3049509de00582768423106c5db82910d761b9426e41b38aa206cc9d0873881b3167429c813101b106ce0d9855d0aa21ce20d9c309036615cc0f3821117b6158a108cfe51baa193c2378fd51fea044c8d5850f17ba107432b8f85044e3fec142863d1f3a188c6c98349042115ce184870d000a089c8d5873881b33af406c841e8acb50e462a802b05e710440b48cc2800b1c3439c83090ad61a6c002870d038a06cc12381330f22012ca128113274218c49b88bdb0aba143c27f8d931802167434786ad0372163c2b2836505e51596492976f12111526849909708ce42420d9c1b30a921c3439c41b38d361524002820d0e1a0c2412381330f22012ca128113235618c49b88bdb0aba0b2c113850f09fe30042ce868f0d5a173c0d981b911c604ec49b45498612158c5ed855d03ce15247984461a13a11848494563a22a107439c455fa6d22f0419645498c9e37547ea94250b650c2609591a30c624dc45ed855f0a920c2421591fd0d550c265ed85492356085418445498e1a15222afd47d17b605fa2a4c14b0a9246aa1dbc3b70cc915760ec93a08aa31c345e74549842a05ca095c12b0ea514fe12c818308fa123415886870a7d13e6014824a891f37447cc82311f010ed61da8243045a37ca1fec48f07f909be13784f883f307e427c41ed83da13e20bec17d09f110be21784f884eb09d427c40b7816e13e22a3c66309f1150e33084f88a834b1c27c453d8daa13e2289c6a709f10c9619284f88a0b1cc427c45039ab613e21d9c3b309f10b6e16d84f88413082427c45018ba213e227dc5dd09f113ce92884f8814f029c27c425b84b613e2175c2eb09f113b690e84f8812b025427c40cf819e13e2270cef509f1137e2f384f88227044c27c44d5a9ce13e2269cdcb09f112fe31a84f8896316fc27c448398f613e223fc5b509f111f62f084f888f716c427c4401880213e223cc57909f10b9e17384f888e3384427c423f847e13e2147c28f09f1082e10584f882df05bc27c446d9bd613e2235d33b09f1084e10984f8841f083c27c4439887213e2232c86109f1117e3c484f888b3352c27c444d90be13e2213d50309f1105e45a84f8881f333c27c4409a46a13e21f0ccbf09f10f4e51f84f887a32b4c27c43cba0a613e21dfcced09f10e7e3aa84f8870f524427c437b9a5213e21b7d36509f10d4699e84f8869f51ac27c4313a8da13e2188d33109f10c26a6684f8860b526427c4303a97213e217dd2a909f10b2e82584f8858f230427c42c3a72213e2160d29b09f10ac62fb84f8855b48f427c42718e8213e212cc5c109f1091e2f484f8844f157c27c421d8aca13e210cc56309f1085e2e184f8842b16b427c420d8f3613e20f9c5c509f1071e2e384f8838b1e8427c41bb8f3e13e20d2c5f309f1060e2f784f8828b17b427c41338bd613e2095c12b1fca117c7ea412b88ca0ab47e941279fca11f47f4410988ca11ac7fa40f9896208041a8911881db3ed42408fb28177076419640b589f200c43208129041a4a6c66785af23b5028e7ed8fb51fee403419684f90c2e00a47f584251d620454283822b281a34b4028923b24b622d479b40378b3a140c279402589f2012c3c89052801f13e42d783ef038a13e4051800f07de09e4012840f233603e2012c4f9006e52e400783ef2d1a009413c822709f2180c1f785af038e0becb5b8566814713e401b8133074e21f4051800f24de00941e583c5060a0dec05d8ca2801f13e4a5c81d71eba04cc01b8025043a02ec1cf805f001e028c1f7887d035202d40938565061102d65d482b106061682051c4f907de16bc0e284f9004a028c003805f1eba15ec2af8bae814713e407c84f9006e009409994b907de06a4005800f2e6e13840958145025202d4113840f1e460d9c0518563021102d627c85c10cba1522051c279044e103c75a815f048e120c3518c86806f13e401283ef04f206a410a8037197e028cb6287750e520f4c16182c10975028e27c80a3004a085c10a900907de21f42d780b5038a13e42e0918b058d02d627c80a3006e009410b900907de157c07686af1bda30f40ab91e6814713e489984f9004a00dc051887d042a05ec10b83ef0b5e30f405a8173a3ca) (q (ReplayFast.packedGroup 6 0x1c7c38742c5898a148a15bd1a303b240c47e3846720861edc78693fd2195094627c8088847f0834b20421b855e1ce2102c47508ba374a0f0c11509d9070e38384e0837b1d0c0d2419b88ba18ba0a8c15108ba11d46fd41519bf211a484840d18de21be48524087a1621c0c07c4037a14e1bfc889402d8a96087410c802d003601f4040848b006e0cec358806315422cfc1c980870572034451a81510f222ef45d48b9b29f2058c09f819b1199054619d86df086203e490c926d0dee081411940d183760b52043caa1074e2dfc17a85e4806f006c245808104322edc38c87130f2208340e286b1167e1c7c5d48b7f177a0f5c469401b810e00b410c821d0242047c02180370036055401881670e862ea4181802103862edc0688f7d0cd6172c11881631e8e3d4c79286e31eb1034637d83571f09006e0438bb7008600b400d83ff074e1c7c37d8fa8803700dc0218121023e0264043802d04320ae41c3801b0df61bcc02282d716e23ecc2d883bf018d006e01b8043023e0484043802d0e963c94068832d27ae3fd47c28d410dea006a068cf252e9216c46a083bf0cd500de0218087005a087401b8bb701a20e1c08f812102a237f43a58db9037a3c9444897491a81054608f86fb0dee0b5c0a88e09037616c2068c3a70e3e375437d8df6806f047c0908087005a08740aa803103521d0c5db80d10df61bdc3718bd91c1200dc70240d19bfa2f9437c86e51c7200dc7194043805a021c0218bb701a237520dec6f50df638ba0a8cdb31bfa3804379858c81a31bec6e64043810e00b410e804302a2063406881bd04c60d5437d8bb6837b08fc021418d82aa0c0c33b40d18086021c771818d1f52098c0768bb6808708ac043802d00863df45db801b8c3e006c07a8fad008e01cc3e391a103c1011679481811dc500de12384b3006d010e068822b023e0484043802d043203d4022803102ce2edc37d8f8500ce010c0238f68808b021c016821d008a086c5db4045808a2ce409f8b98808b03d437d86f504a23e147fd8ff500ce3e0c02280471f350346115811f0242021c0168219043a03d40de80d1176e1bec7c291af00cd086e07a86fb1f0a019c0238f1881a3021c0168f7d01a22ce418f8ee281a3006c07a8fad008e01cc3e391a118263c1406884a7090a3c020dec22b01ea0554018816706062af45db81bd1efa006c10d880f0f9601cc02180471ea1086e30d81e18d3a07a20dec22b01ea1bec37a8f850636019c021856d1ebe09747b64087805a08642a586df010e06f408f82b7090a1c6438981c5072208ac11f8673066e52f41c183a104360d9416283cd03c204dc5d48b7f109a28d20f0c0f503c2011c0338f850d72190c7c4406780362a7c404806687233c941d396a915410ade0de8087005a087415b8391094e0ecc1b7871f1f7d0ece08f8121074e0e8c0e284070e2a1c64232843322f23c9425c81590766123c44843b39df608dc5504391823e04841ff81c50e2a1c6479284b908850d567758251831a3f0a0dec02d043a048408f81bd076607141b797570e320e8cba49151090a1c8c203843322f205645508d41094e36dc0b6c63902d90906253848e84031c7c6e741bd837a2dfc6e781f987222cfa0dec11f0196048410e854b07060e9c1d0867d2eae1c4c3c8820d0d6202ec22f8b7f146a52941fb8b430d522e7a043cdcd010e08740aa8521038a00b40de84850cfa0e9c38f907f094e04b20dec087043a055408f81210a42091c018874303521b7c07a8713096608fc01b8f7d1a2650d468e40878dbe00b407a80871b663c142538f01090a3c0c7849435047e3df2043c02d010e1c642429838825b0e9c38f9082810f37340e28181031a3ebc7948fa9094e0e9c1d083651f56044c19b402d805a3ed2026c0f50b5d00b610e808702aa1d0c0bb8087009a08747ae8155005a04848ca812d037a047c18187431976091c12887a50ee616740fc83a10826466c34b80e3236907e610e808702aa00b4090811f1976091c7ae9195025a1d0c02682510f4a1dcc2ce84b3043200c40b38ff71f921764377851c809b08740aa802d024200c408f80f50a4207140fc87130cfa0e9c02641f9848e1b7c10e81550e8632ec38584b3006e2fb46b08d8b286a338a043c02d0242021c10081f9005a32ec08f85710ba602641d08e9100b6004c1b18131048204cc3d28247232e154c2ce42418afa14da100c1f9005a086412882b9070e047c2e9809902f614ec06341f9805a07e40e283872eae1c6408f87230132031a0fcc02d0ae2174c1d383a106ca19f411f8336810f00b410c84b516e2174a026c71f1f9100b610e848b090e10ac1aa8077010201f410c802d22264424769804d010e1b7c38181f90401021e8898aa1197603d45db86b90e3218f43268651041a071480c907b074e0a4c61b8240805b1abc2118aa1049e0914049802d060605540438bb70e3207141d390d5219210947644355890e122c0408219043a03d485890a721423b141aa86df0dfa03e40fcc247026607e2215c081022a10ac84c90a7095239f2215d00d1542093c11c842b176e0cec3808f2520e510ae38987191e4a07141d3906483f307e43578423a23a42e48859127084a3b520fcc1f9085615940aa8ba90606070c5508a35012640340b1842288572edc043c4a5213242c485390a101a2) (ReplayFast.packedGroup 6 0x8ac36f844b23460c1430880931dd6552401181e918261d72106cff5000704ac1d884670666000c10683b30239083621d812b00b2095c049850f0a2208ac27387190e260834358811d260a0a4c00082f306fe3bba001c467087604ac1d885110a1e016403d822b01ea1b7c2768bdb23460c8424f826b0126071408e82b707420d241dc8fa11d5e106c77782b30046000a1dcd0b520b23c242d092de876310ec1d8842b0e710ec619984ba866f329439c43338876045420483330c7e1ce2199c43b08120094095858f17f6085427f859d060b15cc82084b30e250bce80e870b20210906aa983f72bd108c61ca8b7e840308ac100821380d6259a0e3c1c705e505be5cb89c70d2a2df2022c0451b9905665cd8c59139904d609a8f550dce3d6209ac6ef0e023dda06ec7e50fb1030e05f8f2a81672db44d78d750fe22dd48a0857a813355945bf405d8f4a14641d8404386c6030c1d24035811a00d41dc83c1086500d602e81770e8613dc10a809900860f941f38159018a031c01a803301663bdc6d88ee11dbe03743528231176e0cdc55040b382ee08543a1816c808701740bb874309ee085404c80b3018a031c0728035006610cc182804308ea494a06ecee708c236c2021c407254a19a406e839d0086081206ec5d302ee08541d1983f2dde07f406e87190ac205bc00083290482350206ec66b237e2492059c1770e8613dc10a8669296640f406e80b3017210cc1e18135076650dc15141358866101c1e183bf02ee1d0c2c48583042e0fc40bb85830cd2494c19688890b620a8ca10862d066604d4981821287e311fc1e5839d05d604d40bd8483040901760bb874309ee026402e83f12eba03140638431006a159c114975104490fc620383f0894b085c2af447591120cb2239c7030dfe3fd207ec0fd0b21118623a8eea88bf1e44204445d89fa031421c903c85ef0bdc22dc4cd015644bc838442d8d0a1ce21dbc1dd0e710aee1f383b7085909360628c00812b150c15d8ba8805702540159205278240da007c0f3001d08ee8cf8485091622e42538fc9049a08ea228c48b024212141d2804d08a208c47be94212b7201141b1880c88a34154253905a809b121424582371f32129c02683b528423bf221dc56b025510ae385840888471e44334441189b24a721ebc3d7072a33621ebca8d154a049454943cd81ba13b21c8c391076758a410e93708727031c8b091b6872300d408f809900b6190421780c70baa215a12ac113065907de1c88219005a565430181f72ac609b41cc805f04aa05ea1c8d43b06590a0e103802d05050d5e243871f30850d4610e8172863f35b44eb87628637083436484e0863330d46ca8a28836b0fdc0da4283a86e052a11ecc3911ca23d45bf85ab0505078611e8328824f071438b4109824e04242c04127824e3f9a0e1c1b3038505460a881e0840b08143b240918a9e024218bc4db0e4208220a8c15108d235147f442f587b21ce2132c4d7027a35d42d4891483c33f941328ff481f33d7499240bf817e2d440b08a2681a311fc0f0408781f200de01b86fd0dee021a01bc0d1006d0bce20882f30a690a467978f3508ce3cc2061c40b02f501c6038873926d61baa038c0710522030a16ac3551ba90af610b84b685231ce49b580592876048213bc0590ad504b648483951295016602c821d025a09da100c3a7040109de10e80590116375413b821d00b2022c1024277843a0164096821d00b2022c5e5805909fe14442048247043a1e4402582c504ee0874204805901160a4411380050b5a0af42558d9c858b08540d493190f9e167401a96e084ef00d413b42bd843a01640458dd48523087402c808b03ce3754342806d0c763fd213bc4ff042a4e342ce42118d9a55fa0a8cdd908ce374a096c071018701b4484409d82a21aea044c2f508c1016610e80590d0a022439c40598112087420481b30496022402c809d03c20cb204ec21d0812163c02c80c3096d016620481c50112016410e81b30422027416a9749074e1c7c09681150052158c7c290bd21aa41847638a8921890276113821d042a0d44108845b0812030c04e8593011201640d98aa90522001c13b802900660c5c2d686bb09ba3e1431492af0512195c15e87511a821142148d56d0812030c04e86df036603d406382911f0a558465282d9022a16b435d841909ba1d446a0869e85230274ab680c7050a102406181b301ea18b43418657194a04542d686bb09ba1d4439e8dd48423022410e87388113016410e8409036600942c78227042a139c28784ff0a22468c0ec8f852062112c2fd83bd0b3a027415b8089038a0d441d3871f0526436478784f1255a000438e802308e5022610e8409036607642fd850f0a22468c01282150b1e13fc22583bd0b3a027415b903100b2022408f84bb26d6033c1d3871f08760c62044c409043a084202cc21d081206cc012858f042a0a4418d850f09fe14448d181d9077a167404e82b701120164108c4b3042102260e28088856f55b442b80c681130e9c38f82b680b30874204831b023e4dac0ec808900b2112c303822709764d5481880cf058a1e943c28579087d033e30286030376033c36e431b85220874204831b022a1ce4652868486370874102c2050c5d0a4610e85fb03b20a4420442f58a9211742ba909e85af1a3c35642d5874e))) (q (ReplayFast.packedGroup 6 0xd241804067800603d403987c723423d4c7b38f4b00ce2fbc0698f6f050a4cac7b840cf80c600d408f409380ea0154031825d012610c41f44093806e015403a91c51ea632140318003090a09741d383a506c2024c7c282431541024e300880d078d023e031812080f73d4c11b8f4a80eb00dc031832d00c60484798801b80060874b14801b04aa0e4202ac0371e62018c08f81210c820d5201bc037030e3f0a01bc0371f5d012ea2492de806f018c01b82431f0a51340018055043a00dc1218f8500c606040254055806e090c7c2815d00c601d201bc15d00c600dc00a8d0d0032015403ac1e32842063a02ac06300060874025ceeb0662063201bc1891fe6018c09081811fca3bac0528003043a086402380f500e61f1c8d09175006200dc01681570d3658a41038ba9024632b46588fd51f0a14c42978625087a169c3d9849b106900de0018315066a0cc47c2834d03d618943119117090a43d2017ca8b027e04f4532842f1309008e8428158800700dc011841d222a154400184bb0e8a00ba01bc0030e7200bc02a804b006d0156044802e809704546524037805e02243868003049500be001820480471ce4001c12b020e000c01180db025650940ec825b08960a4c00040038006036c09594250a7207643a6855d04b6112c204833b0c06181406786dd22fa0152011d1a30a72008c139800301b604aca1281d90e9a096c20487a507361282011c00301b604aca12853901a200dc0178547055e01d43c881330896128427f8f8f0096071c2ce8023019e0e1c34693610611000e06d91a30256057ca12853901a2023c03d802f0a8e0abc3c88133089609dc00184e709fe012c149822b00ea00047c7859d060a024c774837f1fd9023e8d1853901a204ac0478791026615cc02581d90e9a048408f871309fe12cc1de859c811f04ac0af8539039e023c0d0805881b714e411f812b01b6041e02c874c81b71dcc2ae812b0a7203443a6810701b6085427f81a9176e167408f84b30675036e8d1812b02be509429c874d044e041c13980db10ae0efc15283a100aa02e40e3410782561d341138539006e06ecbec805481b704ac3a682272346509429c826d04e616b437485cf02762af41ce839901b60152068c12b04b2163c21d408980f6022404680d108120c2c23f83cd04a10346046840903d201ec1858089016e099c7e18fbf094e3f22044c03700f602340e1407b811a00dc204866905ea1c6201bc08d0cd200dc11580590d0a086a01bcbb703d219a404680d100f600dc083840907b20222083c47303d101ee03a807b016e4fb42a8849521061bb486b40d1811a07a43428a9b006e19a402c83d9085a0236068807d011a071c08e80cb0cd208642a581e9016e018c51a814d1751025e5cb89c7044605ba046c08d010219a41d281e9090e02dcc21408d811a08341188669090e0864040843128f223fc08e94fd081a102c3b3800102f60ca418c82391e9639442548f48811b07a43348487010202dc04683a73085023608e8669043a01f404b8081296e08c4106848b03d203d40468313074607d40aa84070e2e023c2328f250d5a1844083824584662a82083c6ff0756219443491a1113a095c12281071ce209ae11c864a848b091427588911c8d095e37f956b020e1962118c669090e211a0fac3a70746101c21983e70d55025e1068669090e08742458077010207a401b8719005a10bc04b957103ea39e42538e7c83eb12a42559098812f02dc0fa823104ae025c13583310aae3c5a135d049054a09141438a4484af12a4256825705fe0a941d78f8484af0cc42ab8f1e846308c412b80971d29095e18a84a71d1e095c73a83310aae392a12bc61709d609149fd4231812e3a2a111c2bf0a99083606886690916121c14d41e98cd23ffc06881e9090e39bc2548fe283d310241578756839b129c80d419baa7a2d6a060c0c11e79057e28794b480531d0c0d483ef02be1f3a005c00b00520b6a0a6d7cb290503b61118b7e816f1e44204814d016e10ec1c18791011a03b4040867d065a020433e81e3022619ca0a6c383016e1e440468519173607cc0de89cd17525f6451a85a316fd03b61188aa0816f0e0c3c8808d16fe1e442118219016e07e40a684d4816f1e441c1808d210a2dfa02ac56b08be008e02a80230e7209dc172856b0a224e8420d8085138e03b405b8b3902763bbc2ca8ee8816f0e6405b40ed82f602fc1484085890203b437d8ff480ab008c39c827705ca15ac181956d17524e8420d8b7f0b9635dc55e40238e722ea40a883c9005e4f040f3844b1ffe0f743039355097500165d480050336155401180850ad611dc28280552ce205cc9298707274d021610a80850ae605da042c023000a066c04289130495021601180050336148400493c1066d008e0029041033600bc9e097f508960a4c0008533010a015c1484005840a05448e3821502ee054431593052346066c0028c01004607320d0d1a304da09cc38b8569080a4884366800709a20d9c2ed419b8336000c0a8419b833606840f484631fa907a60018dd503370684001819a834310ec0958059009e0b9422540238b5a0bfc234802305120a32011c1a11ef9000e1d89041087604ac02c83b100f64e8421d82150256163c02c807507623e3c27f87190f22012c2ce820d0c86000c288850f00f6) (q (ReplayFast.packedGroup 6 0x6c2138d592e81006e01383a7008e078c001801d062219c4385801a806f00dc013c1e307fa18ac01381d90561009e08f8027081e000a013c05b03c60ff43158003067e18240238b7102f249bc1588d9102620c5c28f860f208a07cc24e8026808f0ff4001840103b2364201cc17b2da604c494e40178006078c33a867d0072005c00d83a08073085c0f183fd0c56000c33a860900b612cc01b802796e205e415887368037085c0f183fd0c56000c89582bd0c1e4c4c554801a803b000c15580170749006e5b88d90803300e40b38259097e104200bc373042e494c3d28144802b005c7f28003003605740288015091a078c0408019031614ac04a81851dd63ebc7fa845304a6214c7c291a12ad6398450581728033005c7f94015802e3fcc7f2801b00a2057400b80150006062c2958095030a3754775845300321224a1088531faa3e148ba801d0c4a009c21e8f9d09de3e0c7fd401b80aa3cc400b82c71fca005c00180151baa020403e801900ce05ac7ce8faf0036045402f8833045a12247c28043008e076c697824a80bf194400181710692017a033c47d0cd2000c207929d0e760e940dd96650a7d017e070817a80ab3cc47e180171fe6005c3348015032237547758019000601f402a84010586476a02ac129000601f403b968124de096425f8747082251e43af87a4808f4ddc9d683fc803b000c0238081002e00743a48545152208b47d7401d808e3f9402980030912020400b805f00ce4c5c02a8349003a08b484984ef2155019e00b8545099642b202fc0530006194422b885322ea122402f819521ed017e02980030ca2115c42991750912020498a861100aa0d2400e822d2126009c21e4055800602041d281d32cc9011e00184890102005c7f2854f0a5614a4023837508063d9c98a822d0c4e0aa41448f6e808f153c29380030102011c0bd82b90749011e001807d00ee02041b481c7215a49bc20f822d02621504545403788fa4a7200ec6510d790066001807d00ee020400b84271fca11f400c842f1fe600747e183a5038e28d401b8d091e62058c5d440379f863fcc23e8369253a00042948ba8803b000c03e8081071a06440c581c71dd63cc4a1c82c123b500660018081084e0ffa00bc0151baa0064001808d0102005c00e803700aa000c10c87670652436c7b983a504c24f244ef40378032005c00e8003011a121c245807d0102086402a87671f863cc41ee8833008e00dc0b08a2880ab06ec1d28fc2803b000c04684870916020410c8383071a06ec3b3801d2e321a4c0f08000803b000c0408383091600b4ba284f11541005e001848b0102005c7d78ff5049e2a8200bc003043a020402a8077003a005a02ac01900063f0c1a4848b008f3f940018f3106be3fd441980511f0a190c9ba843507ba00047fd8457117a4b3a00ec0470006122c040801d00aa00b41d3974509e101567e1800309160cc41af8f84808f000c046808128f2071408b802d2e8a0074001848b010208cc88a9216803b12bc0014019800600640238219011a091c2b280770102007410e801680970e34464817a808f10dc16a401d80320054001801d1f0a13c42458d50803b006400a801b003a3ebc7fa824f1f8500de8be81c70d25007611580030432122c11a805f1ace55148be8b708033000c10c801500363f9400c848b238a00dc021801d008e350200ec003043200dc021848b00360074023c12101b65d2200ec003091647146f780530ca2121470c8f850832007409040378006122c090800304c608ac24591c51bde000c245848508323e1402986511c32007608f86411b7200744298454803b18948ba91a110f210f200cc003043a007400180190432010c68d817b06ca091200cc003043a006400ec081065a04841d981f68033000c10c80150036010c00c812100ee01f4243835d0406092a00cc0030432010c10e81a727a20ddc00c401b800606bc0d682d117c50066001956f005a00cc406832f0136031a00bc02f1dd500567f2806300aa005400b81210032007400d832c803b018c08f805b0242471400e826300664fccba48c25101a10a4a08401d80c63e743288047000603d46868d410d6d006601b8f30802f00dc798805500c6078c1fe8fe50006005c00e8019042a00ee284812080330064001401d80aa05ac03181e307fa00547f28017003a3504686862b000603d41d281c503760aac98a81d909620ca47fc90ad01a641d200ec62b000600ec1588019855a103c0bd401782d6018c1a4836306d2012c00e8d0d002e006413194211c9231a406d93d680970d8c0b5862b045635049eb803b28420d2c9d6804b0b2e04c406d832f061e046a025c209089d005600a8668803b03d4025906f177e41d200ac055006e3f940238063000603d410c8075090a007422681210126005411582631f0a343403380730f8e3e748d0804b06920b8c142975f233a079200ac0630242047c79881d51f3a01ec1a481c7002a00cc6a0804a80f715dc1d2401d800601d42428055006e3f940478093019e03441d28349020e3d9c7a5807b003a012a083c3a506920e9c001848500c60d8c08381230096350411b8d1501b5012e023800301ea012a091cd0d003a350c06d4107874e33d422180db901a56e2068c003090a086402380f50456098c7c28d0d00e61f148a6806702f6) (ReplayFast.packedGroup 6 0x85c138844f0c5618c49bf9437021a011cc2640118006085c138810d006e005c3b9803900220224334917b02ee047c090858901ae006c69192930c060154016801d090a0764a1b80c70c32510c392401d8006085c1388037002e00440448121023e006c02a80151a46006401a86690a9645ec01c832d009e18b43f0805d2bc202dc550870318be013404b401b802202240908037002e000c10b827100364454a57962908ea1da4ac8401b8032000c10b8271006e00e400886690a96022408f8121006a007400a801b090a021a00ec19b004d006e008801b20361c0caf0401b8dee1bec7de4011806e005c01c8003042e09c400c81bb0022048400d801d07f600c4021803f071a0e940618b6901ca274c8fa85d9002a1b8c7e4403f806e005c01c8011003600741fd80310086047c07187e1042e104c898967d0f0218ac01f8a9b19be0f3cc1d403f8036085c01b8017003a104cb3e862b0c5a004408f80e30fc20fec6a095e1091e129c1da4031806e005c008811f01c600743f0801b024206ec01c8003042e043400c817b16e249bc0bc8393082604bcb3e86290c5a4cd455083a71b91007600d8011023e038c0908037002e00e43b98003042e09c40868019009e00c40bd8b7124de05e40988393082606b409785fd003a1abc13e84c08063000c00d8011024200dc00b821704e200c42848413009e00e410b8003090a1294021839928361e0428540318006006c33a80110242029408f80e3006e005c0dd87910072043400c8229007e00cc01880b904d2011435583830ba600545bf86e90df611ba01fc003021a004408f80d7002606b400d804f042e09c42278037002e00e409080c701c619d41148773002a3644252854b0266010c13e94d106b20e0c271859d096600dc00b81bb0072000c10b82710032578401386ef0925006e008811f01c6035c0908037002e00e43b98003042e09c408680410036012c01f82290c06159c05d844e807f047c06b81210072017c1cc8ca9007e031a02fc003042e09c401c8121023e035c00d80e30ee60554021828303e21aac14f8867115209ca025c11f01c60484001821704e2043400c817b16e249bc0bc813107260dac1b885fd06b606b400e802d04910106008811f01c6035c0908037002e06ec01c87730006085c138810d00321f84025817b16e249bc0bc8393082606b4097801d124a04e402f8041286e3afc9f1404b806e005c008811f01c61f840dd80390096104c03985790f0224940a74073823e038c3f08003042e09c4b5c89870271004601b80170376000c040801100ea01cc209804b874a012a039c075006e005c03980030102038c3f080d705a2045400881bb042e09c403b83a5074e15e40f687810d560cec1258a9b286e47b203bc037000604340a0804a80eb01cc0018081022a12241fd824a80e700440018081006e005c0dd84bb0db61e143c092190af20df4025848b058d012e00c838d01863ea47e187011f8d00460018081006e005c0dd80390ee6085c138810d003205ec937817908260c3400881ad0096047425d81190db61e0490c801d06f20e9c40693351e264c7c1d6805f95360214051404b806e000c086801902f206b400b817b082649bc03e8081037600e43b9821704e204542fc804b0266122c24380d9093a12cc6f88373049618cc98186ab183608bc0dc81388097000c0408037002e00640bd8413042e17e408a80e3021a05e40d6830d037613cc3c0837907060e9c0f686ab013e0cbc02584890495012e01b8017037600e404c801902f6104c10b85f9019605743c891ed13c2090453c403780060864241828f0a860b1c23e847b006e4a7419280e300fa46f496440178006085c1388019002e02240de811f0242035c01a85190096017c03980e5018e0f7c06040738006085c1388089037a048408f80d70036038c0bb8589079611fc334810d003201cc175802d01820a7c433801f02f501ce65481ef0732134415e401b800609b4019801b0505017e00c80170112047c09080350a3219a40018485002a129402ec1cd1fc5012e001810d002e02240bb847f023e038c00c8121006a012c28c80a5042e06f41388a9b13be051c21083d714f1012e115804700960172023d28524a5005e3d28003021a0064023817b02f204bc2038117035a005c35591150e7e1a3411293bd3099005e0018019008e05eca3c802d00be005a033d2190579017e00c817b022e51e4001802d08f6017c04082170306161c0868179035a101c09782711542019ca1b93cd04960f9ca1340678c6e05ac8f6405f80060204025d26b0579011e01c8003042e09c4025808100be011c0aa802d08fa11ec03383a3206a0c94168406782aa4a1a02fc0030096020400c86ab222a52bc1fd80a7242e1d8c24c84bb022a017ca3c83191e62000409a84a080bf0f9c00180810cca0aecba283a306da0e02025c0390006085c138812100960156b1484a48097010c023d4790e55010e001821704e2055401682de8073000c08682170e860c0c25f81c10d5600b2013c0bf02dd0076433937c803756b4063401984f6000c156840f096a3014bed80e11a3602042458043009610fa00bc11f004e0ff400c817f07fa078c3158047006e2dc4158805b02f204c401380190006364428f803900360e6c00b401b83c605ac01380470072)))) (q (q (ReplayFast.packedGroup 6 0x1a017c001040204e2003c007044a1c9400086c9022259e4017400780021b24003800d0092113c1968111049500c601680590a96007436480190026085c0d4874305421f3c29080bd026e1c2c3848c8700620e0c1d38143065a054422782190c0e2ea4272859d06a612cc36b80348063007429087090e1600643a187cf07de00b402c801300620cb4089876f054500c60008013234e00be36b8966805b007400986690e16078a00ec01d09e5009e00083a5071a1d9c0bd84e900d606fa00ecaa10026007400f82ef12490076000802704322ea42a5802d0636007c00c821705b212ec941957f00b600bc91d83ef0062242401a816313aa007201ac00111e500c60008019004e12ecabf802f24760fbc10b928300b6007c16c8219005a0c6c01889df1752152c0b18105003900c60008027063600b42a582191752007c00c802f097655fc91d83ef042e4a0c02d82d9002601ac0188dcc805f009c9298485005d00c6c0f8163003900be31f8176805b0714270402789e6009c00f801300b24bc400089670eb201b47f08e18804f00640098027064601c402c8127284a182c2ef40278026085c0a58027073e1122013c0012afe0bea00fc0130c061b14013801f03c613ec13b402780021b143018013097619c4b90957f089e01640f1401f8002085c32a84b709764a0c2c9957f0bae40c413b83fc8033000400980190d8a006c4878d6d0e2612ec338957f2062027200dc6c5038a35b438a40198002006400d801f12362424169892a803f000427e80c50026300200dc019038a006c09380170e29006e0098019084e016435f801b013a000421384fd018a5af410c8ba9180205d200dc1c50ad2111c35684850e3100660008013042e006400f801b03661c343848027029618c416b844f2afe12f2013c001121e004c099802d04322ea4013870512b223cc64f8faf00de238a013c00107da56c425d401b8002004c4878019003e1e4410b8027026659bcb9280c52be6089401680f3093e12dc38586d7124a006a016c3a70029009e000890f0026009c017802d0e0a37347d88193047900be00083a70e3e040c4b3402da81605246c887b50d85009e00082c90189007e10b8059073d006e00089088033000448780130a4203143828c391cb1005e10b89d70c4e4da4307401580021c7c6fb82131541004e000966901160054009801b1752005c25d92190d8a13b424f831b00c60064bb19291003e058cc0f802713be0004045848b2c09009e000808b063659a400b801b002a004c5d48063091612ec276849f0d8a486400c97632522007c0b183a705ce277c19891ec803f00041f7854b003a607c794401d975210842de801d175216f40e887ff0fda065c0ce81370e3e0e34a67932f06f900761c1829680330004b34808b002e121c25d9379003205da00dc0012cd2085c9bc81c503490066384824a802f0004b3482c6802b0004b9b808b00ae107c0418513043222aa009c2192c71004603f80790025000e5ae8b110d6a2cfa000c21700220c6c00b80010b0a53a400d879101120cb400a92530222000c6ed84a71ba1000e00d87910cd2000c10b801100021614a748089023e005c196831b24a604440168019024200d433e8aa1002a0434aa2858908a208ea00dc001002e004400d80891ffe0cb402e870724a5006e00d8217002200043a1801700060c6c138810d003207140998a35003a052c0408b7f139a0f6c0138395003e2a8a013cc671751007e1ca84c3005e1fc40db401d8022000438592528037005c008800309060a3c38582748003004410b8183000600042e4831b003209c420781a50f2207142458121014a0434386802d085e02cc00d8aad072a33644e08977308e319a00dc003021a085c0c1801100020694386802d085e122c09080a5023e032c33e81c5063600644ef8aa51a921ff43ef8b7f033e2612000c01b0006000403e801c8037085c19340018022085c0d28003003a02042e4800109761c2490c80110dbe000c07a80150756218c8f78017003640342538fd88037006c00f8ea509ea3eb200fc01f1d563ae47cd401f884a129c758401b9fa63eac2128ea88003004436f800301ea085c00d801d002a0eac431914d0b9202042078017063609c42598115003e009c0fe932f242e0004323829900623f4c7d58fdd1f320ad4c02403181ea004436f8017002a000c1d5829910d2227425486171cb209ac72b401f8022006c2598713003a045436f800301ea00541d58869113a17240408599021a004c0d6840f002e0c6c00f831f29ea35b4000921723da077c14c401f80221c4c36f800301ea00541d58869113a172400b810d00623f4c7d58fd91fba1b84275805300a23e047cc8f2d18da0a5400f82208063004436f800301ea00541d5886522ea043400c84a91cb239a47328e5f0dc20f8c0288e4324de3932013c0170515007600b84910005006e15e8217002253a4001810d002606940c1840f002e09c4384802d085e5714196808100ce006c063824a80371c240d681c5042e321c1f5859d088a04c427193092bda55540fd8d5d0af1005e0088003042e09c408681d9286e3afc227862b2a8e18c438980170306121c016811f024210bc06b84b30026031c643851710ad005e00881d90006085c138844f0ad204cc00b80810075005e001801103b2) (q (ReplayFast.packedGroup 6 0x375c012800d0409002e008840f0002000c236820500164f048f583b70e350046001803500422ea40118b9702ee13340088a2502c632cc798817b16e2005c00e8029082e0a9c582401180062e5c0e5856f0021008e01a8001175215ac03685550046009c5124021842e00842b58182804f00ac6eb4023806a000403681cb02c6375c1e48f32804305dc0118027005a004600180350f4a004450c82f9099a3eba008c2170002000c01a915525a203ec13784790042039c35580df02fa1abc0b482f10022300405080331f6a3df4195877c805b000c5db40278ade28d2011c003006a2ea40118163004e0b34235838706262ee42668f31016a3752013c03517522dfc1c28dad0ffa4504436883d19fa000c01a81c9167e2b745db8aa112a6169c19e908480471dc42de81a309ae058c3f3960b100a1ac415e84970b4e15fa00ec00100c1006e0018344802f1d0c450400b8012002a003c5190007001c0018b7e800f085c01a8017000e0dbc0e2820b07060e740d283cb0cd211fc2c4859f0e86152c17589a900362c6a002c9131ba9000e10b8003006a09c41cf8227000a085c13884c71fc9003610b800109fe144416240038006008c10b8035004e07e400e800d2a5e000c23881a50306103c3c8854b00da00b401783d507de00c416582cf0002003420797a08063152c09b83bb146900be00086af2a5e0ddc07c80651bbd00b64e889bd13420fe43544027842e0074006952f000611c401a800707320c1c01181a5081e1e4403689cd177a28d41f6960d069e2c4405282e1019a097a011c7431399003610b801d08e2008c0da8ba9000600d400389cd177a2e6c51a87430fce058c1c281a50306450459f87910ad620f41cc83ed05ce582c0069143069e050c56e86b1053a1c4a011c003003a00d44e6850309a62b7417680a88007007423880028027085c0d28669042a15aa001c217000200d41ed81b1099e000c3c881a50cd208542a58013199a1fc48a08023018a3984263848317522e6c1328dad0122129c51a85bb22fa0bf456f4023842e00041ed80350f22069466687df107e08540d8801d000e02b458883f505c203ac72c8b3f02a617f2001c035000e008c5de8003078a1dd46438ca129c20b846d58b10800716ac1fc8007003a00d400b8c97167e0e642fe8003026e1832011c035177a0fe456e82ed2fb9007e2638034803b005c5ae401b827618741c74017842e005c0e281a5000e0dbc10a8a5f079616243a1839d08fe0bac2cf803500d2006c4dd899f027e3bca00dcef301aa07fa00bc00112ce2dfc18d801d0582005c3a1840f071601b4236801a802f00741a4801f0432003400b401f80020074160852700da007c3c887590026137c18e85151fa9007e036984707160fcc1a4801f0ab6008a00fcc19137500761a48ba90636132200dc007098e37547e182670e71005e2d2853e802b0c540b68155176e1334775400f80d60bda006c67d000f001c36684bb0002001c00682790872007402c80e901de005400d800f002e1c344ed802e802f001c36684e0801f001c3a1800e802b000400380ef01d200344ec843923120074366871726fe04cc0d986a3043200540078059000e005c10f83eb005d005e5d4800707c2009c2db40158002001c13c80592e6e1494041965b03ae0b6c1d3802c801b000400e80590a96001c3668217002a049c00b80cb01e2007c062800d070600c4031808b2e6e086420f84b71752125c0a688f3209e28944758c0317fe397c726810b0b4e135c29880dc8063001c00e86cd002a049c00683a5002e03c400f8aa100622ea44928001018a0d94600891b11e6238c0b180af1c9900c610c8150801b000400386cd002a049c00f80c500622a8494793ad18020034c2140318002007400386cd002a049c00b801f018a00b407780592f7214941a192bf0e2500b60008059005e0d5c045401f8002001c00b80ef01d203c43668015024e007400f802d302e0b2c29294750a421c4c000871f00b206cc10c8103251e09fc5d4402d8002005c00a85072f4a0cb200fc743000e005c07780e90d9a005409380f3074d005e9dc8006802b001c36684bb003a001c36680e901de005c01a801f09c20004174801b0266300400a80f30189007e0008035002e001c07780e9003a006c36683a709c204cc079824c803700041a34017838a001c36687150036005a00ec0070d9a13ca003c001000e259a00cc9cd027a2e6a003c019154201ac16e8006802702ac4e640078002004c3c88669000e00847d78dcd0eb2121c813850c803300040098791000e0084107837b0816031410a88ff0d5e259c20a80690da639fa009c0070042004c107837b038a102c10a88ff00021abc06281c512ce105403486d31d01004e01a801316225e445bf4013800e00844e6400d800204b2003c019003a1b2400381c507ce00dc088800d14fe000427e845d006614f2006c001006e00b40098019003e001c27e81c5003a1b24088803904ee121402c82a508ba054c00681ab044a259c5d480fd0062224468c8767186a0ca42968ea0806301ac19c80311a8100e600082190d0618b42c5800d044a2a844b384c71a8100de0008019000e071438c86a3005a016400e8013065a0ecc227821101ee00d600089668063040428d40078032004c0168059006200bc1f5801d003e) (ReplayFast.packedGroup 4 0x56c1d4803c803300045d4845907a61d2400c802d146a00045d485bd00462c4200cc015132e26ec1cb8976802700b400287910002004c22c80fb07a600640088f9d1fca1944029845510b6206c0148fae800300143c880010e861352000c01d0432009401580152356007c6ea8fd500020c747308017137500ae00e8219000a1e440bb87430056092c00082048057007410c8025003e0054002859b0f6a471c2d68db91c5e1bc4015401d800a1e4424180050f22042400e8500802b117c00240038006005401a400f801e00d2017cc8f006900ae001855680030004489402982ca00d2013c03500060e22012c06d0069008e2518034804300040a9401d8006077200cc2170501005e05580348023133401a400b821e00d2004c003167100160008035005a00143a18009018a10546644009800600d40028009005a1d0c10a8015001602c459f400b806a273400c800f154100260018bb7000a2dfc00483f707ea28d48be8b10801300d417c87432bce2732002c001006a002400580ab000a05cc10e80111cc2054c00c8eea802300d400184cd176d001600180350002002c055800903ce01b40028e60801b00d422d83410881002e4e6800980160d4400880010006002c00493c1004a05cc00687390aa212ea008c03500160b045d4855500da))) (q (ReplayFast.packedGroup 2 0x153c4e680ed027a003400b802f063a004400780630fee1fd455087dd0fda002c0658c9302ba4d4c0cc838301fe2dfcbc090848007000400280150f22004c00f80030012273400880171cc20f4469280188013006c68c8008803f00644e68001175228d40928bbc803300545cd40138026006200ec1630b7a) (q (ReplayFast.packedGroup 1 0x543c88003139a001c5cd8009146a058c00e87492a16005c2ac817b00423932004c02d000a1e44001800719f60324367917b004e00045d480151736) (ReplayFast.packedGroup 0 0x50f22148400080051752)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39879 : (runProg 6 (evenMask 217) (s39879,get4 s39879 0) p39879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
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
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h76 h80 h88 h99 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z4721 u60 60) u62 62) u124 124) u126 126)
  have u81 := (R (R (R (R Z4722 u60 60) u62 62) u124 124) u126 126)
  have u33 := (R (R (R (R Z4723 u60 60) u62 62) u124 124) u126 126)
  have u97 := (R (R (R (R Z4724 u60 60) u62 62) u124 124) u126 126)
  have u12 := (R (R (R (R (R Z5054 u60 60) u62 62) u76 76) u124 124) u126 126)
  have u38 := (R (R (R (R (R Z5814 u60 60) u62 62) u102 102) u124 124) u126 126)
  have good : Claims4 f s39879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R (R Z7468 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z931 u81 81),Z5243,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1567 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6823 u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z186,Z3758,(R (R Z7634 u88 88) u99 99),Z186⟩,⟨(R u93 Z1083 93),Z5377,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R Z6258 u99 99),Z1837,Z1837⟩,⟨(R Z2676 u124 124),(R Z6981 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z363,Z4788,(R (R Z7772 u99 99) u104 104),Z363⟩,⟨Z1227,(R (R Z5548 u60 60) u124 124),Z1227,Z1227⟩,⟨Z2165,Z6434,Z2165,Z2165⟩,⟨Z2859,(R Z7228 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u12 Z567 12),Z5077,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1412,(R (R Z5751 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z6632,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3242,(R (R Z7401 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,(R (R Z7486 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z983 u81 81),(R (R Z5274 u60 60) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1629 u16 16),(R Z6072 u104 104),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2530 49),Z6845,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3811,(R (R Z7655 u88 88) u99 99),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),(R (R (R (R Z5415 u60 60) u62 62) u124 124) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u38 Z1925 38),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2764,Z7066,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4814,(R Z7812 u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1329,Z5603,Z1329,Z1329⟩,⟨Z2186,(R Z6480 u88 88),Z2186,Z2186⟩,⟨(R u113 Z2921 113),(R Z7271 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5125 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5854 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2330 45),(R Z6719 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3310,(R (R Z7417 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,Z7512,(R u1 Z89 1)⟩,⟨Z1000,Z5320,Z1000,Z1000⟩,⟨Z1753,Z6132,Z1753,Z1753⟩,⟨(R u49 Z2577 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3866,Z7692,(R Z295 u102 102)⟩,⟨Z1191,Z5448,Z1191,Z1191⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z6340 u16 16) u80 80),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2817,(R Z7095 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z478,(R (R Z4847 u62 62) u126 126),Z478,Z478⟩,⟨Z1356,(R (R Z5651 u60 60) u124 124),Z1356,Z1356⟩,⟨(R Z2237 u99 99),(R Z6536 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z2995 u124 124) u126 126),Z7310,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5180 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1489 93),Z5956,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6768,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,(R (R (R Z7435 u16 16) u80 80) u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3679,(R Z7580 u104 104),(R Z139 u99 99)⟩,⟨Z1029,Z5345,Z1029,Z1029⟩,⟨Z1821,Z6194,Z1821,Z1821⟩,⟨Z2628,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z335 103),Z4764,Z7717,(R u103 Z335 103)⟩,⟨Z1209,(R (R Z5508 u62 62) u126 126),Z1209,Z1209⟩,⟨(R u109 Z2122 109),Z6382,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R (R Z7189 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4898 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1391,(R (R Z5707 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2270,(R Z6584 u99 99),Z2270,Z2270⟩,⟨Z3045,Z7346,Z3045,Z3045⟩⟩,⟨⟨Z883,(R (R Z5206 u62 62) u126 126),Z883,Z883⟩,⟨(R u29 Z1508 29),(R Z5996 u99 99),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2458 u16 16),(R (R Z6791 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3399,(R (R Z7451 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7472 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z936,Z5247,Z936,Z936⟩,⟨(R u93 Z1581 93),Z6048,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R Z6828 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3762,(R Z7638 u88 88),(R Z191 u76 76)⟩,⟨Z1108,Z5381,Z1108,Z1108⟩,⟨Z1860,Z6270,Z1860,Z1860⟩,⟨(R u49 Z2682 49),(R Z6993 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z372,(R (R Z4796 u60 60) u124 124),(R Z7782 u99 99),Z372⟩,⟨(R u93 Z1286 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2173,(R Z6450 u88 88),Z2173,Z2173⟩,⟨Z2868,(R Z7232 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z574 12),Z5087,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1418,Z5778,Z1418,Z1418⟩,⟨(R u109 Z2317 109),Z6648,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3258,(R (R Z7405 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,Z7490,(R u65 Z62 65)⟩,⟨(R Z988 u81 81),(R (R Z5300 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1639,Z6082,Z1639,Z1639⟩,⟨(R u113 Z2550 113),(R Z6851 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z261,Z3823,(R (R Z7663 u88 88) u104 104),Z261⟩,⟨Z1146,Z5421,Z1146,Z1146⟩,⟨(R u38 Z1937 38),(R (R (R Z6314 u16 16) u80 80) u99 99),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2783 u102 102),(R (R Z7072 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z434 65),Z4822,Z7836,(R u65 Z434 65)⟩,⟨Z1337,Z5611,Z1337,Z1337⟩,⟨Z2197,(R Z6498 u99 99),Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5136 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),(R (R (R (R Z5860 u60 60) u62 62) u124 124) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),Z6734,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3314 u126 126),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,Z7526,(R u1 Z99 1)⟩,⟨Z1004,(R (R Z5325 u62 62) u126 126),Z1004,Z1004⟩,⟨(R (R Z1760 u97 97) u102 102),Z6146,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u49 Z2587 49),(R Z6909 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3881,(R Z7700 u99 99),(R Z299 u102 102)⟩,⟨(R Z1196 u88 88),Z5458,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u38 Z2044 38),(R (R Z6348 u16 16) u80 80),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u103 Z2821 103),Z7123,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z502,Z4855,Z502,Z502⟩,⟨Z1360,(R (R Z5660 u60 60) u124 124),Z1360,Z1360⟩,⟨(R Z2241 u99 99),Z6546,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2999,Z7322,Z2999,Z2999⟩⟩,⟨⟨Z722,(R (R Z5188 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1494 93),Z5968,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3353,(R (R Z7439 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3694,(R Z7589 u104 104),(R u12 Z152 12)⟩,⟨(R Z1036 u88 88),Z5352,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1825,(R Z6202 u104 104),Z1825,Z1825⟩,⟨Z2651,(R (R Z6942 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z342 103),Z4768,(R Z7736 u99 99),(R u103 Z342 103)⟩,⟨Z1213,(R (R Z5519 u62 62) u126 126),Z1213,Z1213⟩,⟨Z2139,(R Z6402 u88 88),Z2139,Z2139⟩,⟨Z2847,(R (R (R Z7193 u16 16) u80 80) u99 99),Z2847,Z2847⟩⟩,⟨⟨Z550,(R (R Z4902 u60 60) u124 124),Z550,Z550⟩,⟨Z1396,Z5733,Z1396,Z1396⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6596 u99 99),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R Z3049 u124 124),(R (R Z7362 u99 99) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z906 u17 17),Z5211,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1529 93),Z6006,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2467,Z6801,Z2467,Z2467⟩,⟨Z3432,(R (R (R Z7455 u16 16) u80 80) u99 99),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R (R Z7476 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z960 u17 17),(R (R Z5256 u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1591 93),(R Z6056 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2522,Z6832,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3767,(R (R Z7643 u88 88) u99 99),(R u1 Z195 1)⟩,⟨Z1119,(R (R Z5405 u60 60) u124 124),Z1119,Z1119⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z6293 u16 16) u80 80),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u113 Z2714 113),(R Z7009 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4800,(R Z7802 u104 104),(R Z378 u16 16)⟩,⟨(R u93 Z1299 93),(R (R (R (R Z5584 u60 60) u62 62) u124 124) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2177,(R (R Z6458 u88 88) u99 99),Z2177,Z2177⟩,⟨(R Z2888 u88 88),Z7241,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z581 12),Z5101,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u12 Z1425 12),(R (R Z5787 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2321 109),Z6668,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3264,(R (R Z7409 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,Z7495,(R u65 Z66 65)⟩,⟨Z992,(R (R Z5308 u62 62) u126 126),Z992,Z992⟩,⟨(R Z1655 u80 80),Z6090,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),(R Z6858 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z275,Z3830,(R Z7673 u88 88),Z275⟩,⟨Z1153,(R (R Z5429 u62 62) u126 126),Z1153,Z1153⟩,⟨(R u38 Z1948 38),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2787,(R (R Z7077 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),Z4827,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5639,Z1347,Z1347⟩,⟨Z2207,Z6508,Z2207,Z2207⟩,⟨Z2956,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2956,Z2956⟩⟩,⟨⟨Z671,(R (R Z5146 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1474 29),(R (R Z5864 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2362 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3318,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3642,Z7552,(R u1 Z103 1)⟩,⟨Z1008,Z5330,Z1008,Z1008⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6175 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2591 49),Z6919,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3885,(R Z7705 u104 104),(R Z325 u39 39)⟩,⟨Z1200,Z5467,Z1200,Z1200⟩,⟨Z2050,Z6360,Z2050,Z2050⟩,⟨Z2828,(R Z7151 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R Z506 u76 76),Z4864,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1380,Z5694,Z1380,Z1380⟩,⟨Z2247,Z6560,Z2247,Z2247⟩,⟨(R Z3022 u60 60),(R (R Z7334 u88 88) u99 99),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5192 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1498 93),Z5976,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6783 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3368,(R (R Z7443 u16 16) u80 80),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3716,(R Z7606 u104 104),(R u12 Z161 12)⟩,⟨(R Z1040 u88 88),(R (R Z5360 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1829,Z6220,Z1829,Z1829⟩,⟨Z2660,Z6946,Z2660,Z2660⟩⟩,⟨⟨(R u103 Z346 103),Z4773,(R Z7743 u104 104),(R u103 Z346 103)⟩,⟨Z1217,(R (R Z5529 u60 60) u124 124),Z1217,Z1217⟩,⟨Z2151,(R Z6414 u99 99),Z2151,Z2151⟩,⟨Z2851,(R (R Z7197 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z556,Z5061,Z556,Z556⟩,⟨Z1403,Z5738,Z1403,Z1403⟩,⟨(R u45 Z2297 45),(R Z6606 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7373 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z921,(R (R Z5220 u62 62) u126 126),Z921,Z921⟩,⟨Z1553,Z6016,Z1553,Z1553⟩,⟨(R Z2484 u80 80),Z6811,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3451,(R (R (R Z7460 u16 16) u80 80) u99 99),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3505,(R (R Z7481 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z969,(R (R Z5265 u60 60) u124 124),Z969,Z969⟩,⟨(R u93 Z1595 93),Z6064,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2526 49),(R Z6840 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3795,(R Z7647 u88 88),(R u65 Z221 65)⟩,⟨Z1138,Z5411,Z1138,Z1138⟩,⟨(R u45 (R u38 Z1879 38) 45),(R (R Z6298 u16 16) u80 80),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z2731,(R Z7015 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4809,(R Z7807 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1321,(R (R Z5595 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2182,(R Z6468 u88 88),Z2182,Z2182⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7257 u99 99) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5113 u62 62) u126 126),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1441,(R (R Z5848 u62 62) u126 126),Z1441,Z1441⟩,⟨(R u109 Z2325 109),Z6696,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3284,(R (R Z7413 u16 16) u80 80),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,(R (R Z7503 u88 88) u99 99),(R u65 Z70 65)⟩,⟨Z996,(R (R Z5312 u62 62) u126 126),Z996,Z996⟩,⟨Z1712,(R (R Z6110 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2558 113),(R Z6862 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z285,Z3854,(R Z7679 u88 88),Z285⟩,⟨Z1160,Z5433,Z1160,Z1160⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R Z6328 u16 16) u80 80),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R Z2811 u39 39),Z7084,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4836 u62 62) u126 126),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1352,(R (R Z5647 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2219,Z6520,Z2219,Z2219⟩,⟨Z2982,(R (R Z7303 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R Z695 u16 16),Z5174,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R Z6756 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R Z7572 u88 88),(R u65 Z117 65)⟩,⟨Z1019,Z5339,Z1019,Z1019⟩,⟨(R (R Z1791 u33 33) u39 39),Z6184,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2612 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z331,Z4753,(R Z7709 u104 104),Z331⟩,⟨Z1205,(R (R Z5501 u62 62) u126 126),Z1205,Z1205⟩,⟨(R u109 Z2110 109),(R Z6368 u99 99),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2832 103),Z7177,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z510,(R (R Z4887 u62 62) u126 126),Z510,Z510⟩,⟨Z1385,(R (R Z5699 u60 60) u124 124),Z1385,Z1385⟩,⟨(R u12 Z2255 12),(R (R Z6572 u99 99) u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3038,(R Z7339 u88 88),Z3038,Z3038⟩⟩,⟨⟨(R Z772 u80 80),Z5198,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5984 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2446,(R (R Z6787 u16 16) u80 80),Z2446,Z2446⟩,⟨Z3393,(R (R Z7447 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z177,Z3737,Z7612,Z177⟩,⟨(R u93 Z1070 93),(R (R Z5370 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,(R (R Z6235 u16 16) u80 80),Z1833,Z1833⟩,⟨Z2667,(R Z6972 u88 88),Z2667,Z2667⟩⟩,⟨⟨Z356,Z4784,Z7748,Z356⟩,⟨Z1221,Z5536,Z1221,Z1221⟩,⟨Z2159,Z6424,Z2159,Z2159⟩,⟨Z2855,(R Z7203 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5071 u62 62) u126 126),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1408,Z5742,Z1408,Z1408⟩,⟨(R u45 Z2304 45),(R Z6618 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3211,Z7388,Z3211,Z3211⟩⟩,⟨⟨Z926,Z5231,Z926,Z926⟩,⟨(R u29 Z1557 29),Z6036,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R Z6819 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3458,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R (R Z7469 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z932 u81 81),(R (R Z5244 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1568 29),(R (R Z6043 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),(R Z6824 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3759,(R (R Z7635 u88 88) u104 104),(R Z188 u76 76)⟩,⟨(R Z1091 u81 81),Z5378,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1838,(R Z6260 u99 99),Z1838,Z1838⟩,⟨(R Z2678 u124 124),Z6982,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z365,Z4789,(R (R Z7773 u99 99) u104 104),Z365⟩,⟨(R u29 Z1255 29),(R (R Z5549 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2166,Z6436,Z2166,Z2166⟩,⟨Z2860,(R (R Z7229 u88 88) u99 99),Z2860,Z2860⟩⟩,⟨⟨(R u12 Z568 12),Z5081,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1413,(R (R Z5752 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z6636,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3244,(R (R (R Z7402 u16 16) u80 80) u99 99),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3546,(R (R Z7487 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z984 u81 81),(R (R Z5275 u62 62) u126 126),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1630 u16 16),Z6076,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2531 49),(R (R Z6848 u99 99) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3818,(R (R Z7660 u88 88) u104 104),Z244⟩,⟨(R Z1143 u88 88),(R (R Z5416 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u38 Z1928 38),(R (R Z6308 u16 16) u80 80),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2773,(R (R Z7068 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z406,Z4815,(R Z7814 u104 104),Z406⟩,⟨Z1330,Z5604,Z1330,Z1330⟩,⟨Z2187,(R Z6484 u88 88),Z2187,Z2187⟩,⟨(R u113 Z2927 113),Z7277,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5126,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5857 u60 60) u124 124),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R Z6723 u104 104),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R Z7418 u16 16) u80 80),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R Z7513 u99 99),(R u1 Z90 1)⟩,⟨Z1001,Z5322,Z1001,Z1001⟩,⟨Z1754,(R Z6134 u99 99),Z1754,Z1754⟩,⟨(R u49 Z2578 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3868,Z7696,(R Z296 u102 102)⟩,⟨Z1192,(R (R Z5451 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u38 Z2041 38),(R (R Z6342 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2818,(R Z7107 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z491,Z4848,Z491,Z491⟩,⟨Z1357,(R (R Z5652 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2238,(R Z6538 u104 104),Z2238,Z2238⟩,⟨(R Z2996 u124 124),(R Z7311 u99 99),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5181 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1490 93),Z5958,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6771 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3339,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z7582,Z141⟩,⟨Z1030,Z5347,Z1030,Z1030⟩,⟨Z1822,Z6196,Z1822,Z1822⟩,⟨Z2647,(R (R Z6939 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4765 u60 60) u124 124),Z7718,(R u103 Z336 103)⟩,⟨Z1210,Z5515,Z1210,Z1210⟩,⟨(R u109 Z2128 109),Z6384,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4899 u62 62) u126 126),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1392,Z5711,Z1392,Z1392⟩,⟨Z2273,(R Z6586 u99 99),Z2273,Z2273⟩,⟨(R Z3046 u124 124),Z7351,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z894,Z5207,Z894,Z894⟩,⟨(R Z1526 u62 62),(R Z5998 u104 104),(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R Z2459 u16 16),(R (R Z6792 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3401,(R (R Z7452 u16 16) u80 80),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R (R Z7473 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z941,Z5248,Z941,Z941⟩,⟨(R u93 Z1582 93),Z6050,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),Z6829,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3763,(R Z7639 u88 88),(R Z192 u76 76)⟩,⟨Z1111,(R (R Z5400 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1864,Z6276,Z1864,Z1864⟩,⟨(R u49 Z2700 49),Z6996,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4797 u62 62) u126 126),(R Z7788 u99 99),(R Z374 u16 16)⟩,⟨(R u93 Z1287 93),Z5576,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,(R Z6452 u88 88),Z2174,Z2174⟩,⟨Z2871,(R Z7233 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u12 Z575 12),Z5089,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1419 12),(R (R Z5780 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2318 109),Z6656,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,(R (R Z7406 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z7491,(R u65 Z63 65)⟩,⟨Z989,(R (R Z5301 u62 62) u126 126),Z989,Z989⟩,⟨Z1645,Z6084,Z1645,Z1645⟩,⟨(R u113 Z2551 113),(R Z6853 u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3824,(R (R Z7664 u88 88) u104 104),(R u38 Z262 38)⟩,⟨(R Z1147 u88 88),Z5426,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u38 Z1940 38),(R (R (R Z6316 u16 16) u80 80) u99 99),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z7073 u16 16) u80 80) u99 99),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4823 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5614 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2198,(R Z6500 u99 99),Z2198,Z2198⟩,⟨(R u113 Z2939 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5137,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z5861 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6735,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨(R Z3315 u124 124),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R Z7532 u99 99),(R u1 Z100 1)⟩,⟨Z1005,Z5326,Z1005,Z1005⟩,⟨(R (R Z1761 u97 97) u102 102),Z6156,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u49 Z2588 49),Z6912,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3882,(R Z7702 u99 99),Z300⟩,⟨(R Z1197 u88 88),Z5460,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u38 Z2045 38),Z6350,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2822,(R Z7129 u104 104),Z2822,Z2822⟩⟩,⟨⟨Z503,(R (R Z4856 u60 60) u124 124),Z503,Z503⟩,⟨Z1368,(R (R Z5661 u62 62) u126 126),Z1368,Z1368⟩,⟨Z2242,Z6548,Z2242,Z2242⟩,⟨Z3017,(R Z7324 u104 104),Z3017,Z3017⟩⟩,⟨⟨Z724,Z5189,Z724,Z724⟩,⟨(R u93 Z1495 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3357,(R (R Z7440 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3707,(R (R Z7597 u99 99) u104 104),(R u12 Z158 12)⟩,⟨(R Z1037 u88 88),Z5353,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1826,(R Z6204 u104 104),Z1826,Z1826⟩,⟨(R Z2652 u60 60),(R (R Z6943 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z343,Z4769,(R Z7738 u99 99),Z343⟩,⟨Z1214,Z5520,Z1214,Z1214⟩,⟨Z2144,(R Z6404 u88 88),Z2144,Z2144⟩,⟨Z2848,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2848,Z2848⟩⟩,⟨⟨Z551,(R (R Z4903 u62 62) u126 126),Z551,Z551⟩,⟨Z1400,Z5734,Z1400,Z1400⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6600 u99 99),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R Z3050 u124 124),(R Z7370 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z907 u17 17),Z5212,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1531 93),Z6008,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2473,(R Z6806 u88 88),Z2473,Z2473⟩,⟨Z3433,(R (R (R Z7456 u16 16) u80 80) u99 99),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3498,(R (R Z7477 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z962 u17 17),Z5257,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1592 93),Z6058,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2523 49),Z6833,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3773,(R (R Z7644 u88 88) u104 104),(R u1 Z207 1)⟩,⟨Z1127,(R (R Z5406 u62 62) u126 126),Z1127,Z1127⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z6294 u16 16) u80 80),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u113 Z2719 113),(R Z7010 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4802,(R Z7803 u104 104),(R Z379 u16 16)⟩,⟨(R Z1304 u81 81),(R (R Z5585 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2178,(R (R Z6460 u88 88) u99 99),Z2178,Z2178⟩,⟨(R (R Z2889 u88 88) u104 104),Z7247,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z585 12),Z5109,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u12 Z1427 12),(R (R Z5840 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2322 109),Z6676,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3272,(R (R Z7410 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z7496,(R u65 Z67 65)⟩,⟨Z993,Z5309,Z993,Z993⟩,⟨(R (R Z1656 u80 80) u88 88),Z6092,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R Z6859 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z276,Z3843,(R Z7674 u88 88),Z276⟩,⟨Z1154,Z5430,Z1154,Z1154⟩,⟨(R u103 Z2019 103),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2796,(R (R Z7080 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z452 65),Z4831,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1348,(R (R Z5640 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2209,Z6510,Z2209,Z2209⟩,⟨Z2966,(R (R Z7300 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨(R Z692 u16 16),Z5147,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1477 29),(R (R (R (R Z5866 u60 60) u62 62) u124 124) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6752 u88 88),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3319,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,(R Z7567 u88 88),(R u1 Z104 1)⟩,⟨Z1009,Z5335,Z1009,Z1009⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z6176 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2602 113),(R Z6924 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z3886,(R Z7706 u104 104),Z328⟩,⟨Z1202,(R (R Z5471 u62 62) u126 126),Z1202,Z1202⟩,⟨(R Z2055 u39 39),Z6362,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2829 103),Z7158,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4865 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1381,(R (R Z5695 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u12 Z2249 12),Z6564,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3023 u60 60),(R (R Z7335 u88 88) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z748 u16 16),Z5193,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1499 93),Z5978,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),(R (R (R Z6784 u16 16) u80 80) u99 99),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3385,(R (R (R Z7444 u16 16) u80 80) u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z164,Z3719,(R Z7607 u104 104),Z164⟩,⟨(R Z1041 u88 88),(R (R Z5361 u62 62) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1830,Z6224,Z1830,Z1830⟩,⟨Z2661,(R Z6947 u88 88),Z2661,Z2661⟩⟩,⟨⟨Z347,(R (R Z4781 u60 60) u124 124),(R Z7744 u104 104),Z347⟩,⟨Z1218,(R (R Z5530 u62 62) u126 126),Z1218,Z1218⟩,⟨Z2153,(R Z6416 u99 99),Z2153,Z2153⟩,⟨Z2852,(R (R Z7199 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z557,Z5062,Z557,Z557⟩,⟨Z1404,Z5739,Z1404,Z1404⟩,⟨(R u45 Z2298 45),(R Z6608 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7375 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z922,Z5221,Z922,Z922⟩,⟨(R u29 Z1554 29),Z6020,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6813,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3452,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3506,(R (R Z7482 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z970,(R (R Z5266 u62 62) u126 126),Z970,Z970⟩,⟨Z1606,(R Z6066 u99 99),Z1606,Z1606⟩,⟨(R u49 Z2527 49),Z6841,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3797,(R Z7648 u88 88),(R u65 Z226 65)⟩,⟨Z1139,(R (R Z5412 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u45 (R u38 Z1880 38) 45),(R (R Z6300 u16 16) u80 80),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨Z2734,(R Z7041 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4810 u60 60) u124 124),(R Z7808 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1322,(R (R Z5596 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2183,(R Z6470 u88 88),Z2183,Z2183⟩,⟨Z2893,(R Z7265 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z589 12),Z5114,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1444,(R (R (R (R Z5850 u60 60) u62 62) u124 124) u126 126),Z1444,Z1444⟩,⟨(R u109 Z2326 109),Z6704,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3298,(R (R (R Z7414 u16 16) u80 80) u99 99),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R Z7505 u88 88),(R u65 Z71 65)⟩,⟨Z997,Z5313,Z997,Z997⟩,⟨(R u38 Z1723 38),(R (R Z6112 u16 16) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2574,Z6863,Z2574,Z2574⟩⟩,⟨⟨Z287,Z3855,(R Z7681 u88 88),Z287⟩,⟨Z1186,(R (R Z5440 u60 60) u124 124),Z1186,Z1186⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R Z6330 u16 16) u80 80),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R Z2812 u39 39),Z7085,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R u12 Z471 12),Z4837,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1353,(R (R Z5648 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2222,Z6524,Z2222,Z2222⟩,⟨Z2992,(R (R Z7305 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z696,(R (R Z5175 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1486 93),(R (R Z5871 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),Z6757,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3328,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R Z7573 u88 88),(R u65 Z125 65)⟩,⟨Z1023,Z5340,Z1023,Z1023⟩,⟨Z1818,(R Z6186 u88 88),Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z332,Z4755,(R Z7710 u104 104),Z332⟩,⟨Z1206,(R (R Z5503 u60 60) u124 124),Z1206,Z1206⟩,⟨(R u109 Z2115 109),Z6376,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2833 103),(R Z7180 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z511 u76 76),Z4888,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1388,(R (R Z5702 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u12 Z2257 12),(R Z6576 u99 99),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3042,(R Z7341 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R Z773 u80 80),Z5201,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),Z5988,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2452,(R (R Z6788 u16 16) u80 80),Z2452,Z2452⟩,⟨Z3394,(R (R Z7448 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z179,Z3738,Z7618,Z179⟩,⟨(R u93 Z1076 93),(R (R Z5371 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,(R (R Z6236 u16 16) u80 80),Z1834,Z1834⟩,⟨Z2670,(R (R Z6974 u88 88) u104 104),Z2670,Z2670⟩⟩,⟨⟨Z357,Z4785,(R (R Z7769 u99 99) u104 104),Z357⟩,⟨Z1223,Z5538,Z1223,Z1223⟩,⟨Z2160,Z6426,Z2160,Z2160⟩,⟨Z2856,Z7217,Z2856,Z2856⟩⟩,⟨⟨(R Z561 u76 76),Z5072,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1409,(R (R Z5744 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2305 45),(R Z6620 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3234,(R (R Z7398 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨Z927,(R (R Z5232 u60 60) u124 124),Z927,Z927⟩,⟨(R u29 Z1564 29),Z6038,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2495 49),(R (R Z6820 u88 88) u99 99),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3467,(R (R Z7470 u16 16) u80 80),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z933 u81 81),(R (R Z5245 u62 62) u126 126),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1569 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),(R Z6825 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3760,(R Z7636 u88 88),(R Z189 u76 76)⟩,⟨Z1095,(R (R Z5379 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1858,(R Z6262 u104 104),Z1858,Z1858⟩,⟨(R Z2679 u124 124),(R Z6984 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z366,Z4792,(R (R Z7774 u99 99) u104 104),Z366⟩,⟨(R u29 Z1267 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2170,Z6440,Z2170,Z2170⟩,⟨Z2864,(R (R Z7230 u88 88) u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5085 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1414,(R (R Z5771 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z6640,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3246,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3547,(R (R Z7488 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z985 u81 81),(R (R Z5295 u60 60) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1631 u16 16),Z6078,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2532 49),(R Z6849 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z247,Z3820,(R (R Z7661 u88 88) u104 104),Z247⟩,⟨(R Z1144 u88 88),(R (R Z5417 u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u38 Z1931 38),(R (R Z6310 u16 16) u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),Z4816,Z7833,(R u1 Z408 1)⟩,⟨Z1335,(R (R Z5605 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2188,(R Z6488 u88 88),Z2188,Z2188⟩,⟨(R u113 Z2928 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5132,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5858 u62 62) u126 126),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2333 45),Z6731,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7421 u16 16) u80 80),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z7516,(R u1 Z91 1)⟩,⟨Z1002,Z5323,Z1002,Z1002⟩,⟨Z1758,(R Z6136 u99 99),Z1758,Z1758⟩,⟨(R u49 Z2579 49),(R Z6905 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3875,(R (R Z7697 u99 99) u104 104),(R Z297 u102 102)⟩,⟨Z1193,(R (R Z5452 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u38 Z2042 38),(R (R Z6344 u16 16) u80 80),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u103 Z2819 103),(R Z7113 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z492,Z4849,Z492,Z492⟩,⟨Z1358,Z5657,Z1358,Z1358⟩,⟨(R Z2239 u99 99),(R Z6540 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2997 u126 126),Z7314,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z720 u80 80),Z5182,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1492 93),Z5960,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6772,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,(R (R Z7437 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3690,Z7583,(R u12 Z146 12)⟩,⟨Z1031,(R (R Z5349 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1823,(R Z6198 u99 99),Z1823,Z1823⟩,⟨(R Z2649 u60 60),(R (R Z6940 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z340,(R (R Z4766 u62 62) u126 126),Z7722,Z340⟩,⟨Z1211,Z5517,Z1211,Z1211⟩,⟨(R Z2133 u97 97),Z6388,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2844,(R (R Z7191 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R u12 Z522 12),Z4900,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1394,(R (R Z5714 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2279,(R Z6588 u99 99),Z2279,Z2279⟩,⟨(R Z3047 u124 124),Z7352,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z904 u17 17),Z5208,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1527 93),(R Z6000 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2460 u16 16),(R Z6794 u88 88),(R Z2460 u16 16),(R Z2460 u16 16)⟩,⟨Z3403,(R (R (R (R Z7453 u16 16) u80 80) u99 99) u104 104),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R (R Z7474 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z958 u17 17),Z5254,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u93 Z1583 93),Z6052,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),(R Z6830 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3764,(R Z7641 u88 88),(R Z193 u76 76)⟩,⟨Z1114,(R (R Z5401 u62 62) u126 126),Z1114,Z1114⟩,⟨(R (R Z1865 u99 99) u104 104),Z6280,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z7001 u99 99) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4798,(R Z7797 u104 104),(R Z375 u16 16)⟩,⟨(R u93 Z1292 93),(R (R Z5581 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,(R Z6454 u88 88),Z2175,Z2175⟩,⟨Z2877,(R Z7239 u99 99),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5099 u60 60) u124 124),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1421 12),(R (R Z5783 u60 60) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2319 109),Z6658,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,(R (R Z7407 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R Z7492 u99 99),(R u65 Z64 65)⟩,⟨Z990,Z5302,Z990,Z990⟩,⟨(R (R Z1653 u80 80) u88 88),Z6086,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R Z6856 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3825,(R (R Z7665 u88 88) u104 104),(R u38 Z263 38)⟩,⟨Z1148,Z5427,Z1148,Z1148⟩,⟨(R u38 Z1943 38),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4824 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R (R Z5635 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2199,(R Z6502 u104 104),Z2199,Z2199⟩,⟨Z2942,(R (R Z7297 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5142,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),(R (R Z5862 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2356 109),(R Z6736 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R (R Z7425 u16 16) u80 80) u88 88) u99 99),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R Z7533 u99 99),(R u1 Z101 1)⟩,⟨Z1006,Z5328,Z1006,Z1006⟩,⟨(R Z1762 u97 97),Z6164,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2589 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z308,Z3883,(R Z7703 u99 99),Z308⟩,⟨(R Z1198 u88 88),(R (R Z5461 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u38 Z2046 38),(R Z6354 u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u103 Z2823 103),(R (R Z7137 u99 99) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z504,(R (R Z4857 u62 62) u126 126),Z504,Z504⟩,⟨Z1369,Z5666,Z1369,Z1369⟩,⟨Z2243,Z6552,Z2243,Z2243⟩,⟨Z3018,Z7330,Z3018,Z3018⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R (R Z5190 u60 60) u62 62) u124 124) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3359,(R (R Z7441 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3708,(R Z7601 u99 99),(R u12 Z159 12)⟩,⟨(R Z1038 u88 88),Z5357,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1827,Z6210,Z1827,Z1827⟩,⟨(R Z2653 u60 60),(R (R Z6944 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z4770,(R Z7741 u104 104),(R u103 Z344 103)⟩,⟨Z1215,Z5521,Z1215,Z1215⟩,⟨Z2148,Z6408,Z2148,Z2148⟩,⟨Z2849,(R (R Z7195 u16 16) u80 80),Z2849,Z2849⟩⟩,⟨⟨Z554,Z5057,Z554,Z554⟩,⟨Z1401,(R (R Z5735 u60 60) u124 124),Z1401,Z1401⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6602 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3051,(R Z7371 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z908 u17 17),Z5218,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1532 93),Z6012,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2482 u104 104),Z6808,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3434,(R (R (R Z7458 u16 16) u80 80) u99 99),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3500,(R (R Z7478 u16 16) u80 80),Z35⟩,⟨Z967,Z5262,Z967,Z967⟩,⟨(R u93 Z1593 93),Z6060,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z6834,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R Z7645 u88 88),(R u1 Z213 1)⟩,⟨Z1128,Z5407,Z1128,Z1128⟩,⟨(R Z1870 u104 104),(R (R Z6295 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2720 113),(R Z7011 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,Z4803,(R Z7804 u104 104),Z380⟩,⟨Z1307,(R (R Z5586 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2179,(R (R Z6462 u88 88) u104 104),Z2179,Z2179⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7249 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5111,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u12 Z1430 12),Z5842,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2323 109),Z6680,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3273,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R Z7501 u88 88),(R u65 Z68 65)⟩,⟨Z994,(R (R (R (R Z5310 u60 60) u62 62) u124 124) u126 126),Z994,Z994⟩,⟨(R (R Z1657 u80 80) u88 88),Z6094,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R Z6860 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z281,Z3847,(R Z7675 u88 88),Z281⟩,⟨Z1155,Z5431,Z1155,Z1155⟩,⟨(R u103 Z2023 103),(R (R Z6324 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2808 u39 39),Z7082,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z455,Z4834,Z455,Z455⟩,⟨Z1349,Z5642,Z1349,Z1349⟩,⟨Z2212,Z6512,Z2212,Z2212⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7301 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R Z693 u16 16),Z5150,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),Z6753,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,(R Z7568 u88 88),(R u65 Z115 65)⟩,⟨Z1017,(R (R Z5337 u60 60) u124 124),Z1017,Z1017⟩,⟨(R (R Z1788 u33 33) u39 39),Z6178,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z329,Z4751,(R Z7707 u104 104),Z329⟩,⟨Z1203,Z5472,Z1203,Z1203⟩,⟨Z2083,Z6364,Z2083,Z2083⟩,⟨(R u103 Z2830 103),Z7164,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4866 u62 62) u126 126),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1383,(R (R Z5696 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u12 Z2251 12),Z6568,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3024 u60 60),(R Z7337 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z767,Z5194,Z767,Z767⟩,⟨Z1500,Z5980,Z1500,Z1500⟩,⟨Z2435,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2435,Z2435⟩,⟨Z3390,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z173,Z3733,(R Z7610 u104 104),Z173⟩,⟨Z1042,Z5363,Z1042,Z1042⟩,⟨Z1831,Z6228,Z1831,Z1831⟩,⟨Z2664,Z6954,Z2664,Z2664⟩⟩,⟨⟨Z353,(R (R Z4782 u62 62) u126 126),(R Z7745 u104 104),Z353⟩,⟨Z1219,Z5531,Z1219,Z1219⟩,⟨Z2156,(R Z6418 u104 104),Z2156,Z2156⟩,⟨Z2853,(R (R Z7200 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z558,Z5069,Z558,Z558⟩,⟨Z1406,(R (R Z5740 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R Z6612 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7382,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z923,Z5223,Z923,Z923⟩,⟨(R u29 Z1555 29),Z6024,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6817,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3454,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3528,(R (R Z7483 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z979,Z5267,Z979,Z979⟩,⟨Z1624,(R Z6068 u99 99),Z1624,Z1624⟩,⟨(R u49 Z2528 49),Z6842,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3799,(R (R (R Z7652 u88 88) u99 99) u104 104),(R u65 Z227 65)⟩,⟨Z1140,(R (R Z5413 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u38 Z2750 38),(R Z7045 u104 104),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4811 u62 62) u126 126),(R Z7809 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1323,Z5597,Z1323,Z1323⟩,⟨Z2184,(R Z6472 u88 88),Z2184,Z2184⟩,⟨(R u49 Z2895 49),(R Z7266 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5117,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1450,(R (R Z5851 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u109 Z2328 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3299,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z87,Z3614,(R Z7506 u88 88),Z87⟩,⟨Z998,Z5316,Z998,Z998⟩,⟨(R Z1736 u33 33),(R Z6124 u88 88),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2575,Z6868,Z2575,Z2575⟩⟩,⟨⟨Z290,Z3856,(R Z7689 u104 104),Z290⟩,⟨Z1187,(R (R Z5441 u62 62) u126 126),Z1187,Z1187⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6332 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2815,(R Z7086 u99 99),Z2815,Z2815⟩⟩,⟨⟨(R u12 Z472 12),Z4838,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1354,Z5649,Z1354,Z1354⟩,⟨Z2225,Z6528,Z2225,Z2225⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7306 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z714,(R (R Z5176 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1487 93),(R (R (R (R Z5872 u60 60) u62 62) u124 124) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z6763,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R Z7577 u88 88),(R u65 Z126 65)⟩,⟨Z1024,Z5341,Z1024,Z1024⟩,⟨Z1819,(R Z6188 u88 88),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4758,(R Z7711 u104 104),(R u103 Z333 103)⟩,⟨Z1207,(R (R (R (R Z5506 u60 60) u62 62) u124 124) u126 126),Z1207,Z1207⟩,⟨(R u109 Z2116 109),Z6378,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2835,Z7181,Z2835,Z2835⟩⟩,⟨⟨Z512,(R (R Z4891 u60 60) u124 124),Z512,Z512⟩,⟨Z1389,(R (R (R (R Z5705 u60 60) u62 62) u124 124) u126 126),Z1389,Z1389⟩,⟨(R u12 Z2260 12),(R Z6578 u99 99),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3043,(R Z7344 u99 99),Z3043,Z3043⟩⟩,⟨⟨(R Z774 u80 80),Z5203,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),Z5990,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2456,(R (R Z6789 u16 16) u80 80),Z2456,Z2456⟩,⟨Z3395,(R (R Z7449 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z180,Z3741,Z7622,Z180⟩,⟨(R u93 Z1077 93),Z5375,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1835,(R Z6246 u88 88),Z1835,Z1835⟩,⟨Z2673,(R Z6977 u88 88),Z2673,Z2673⟩⟩,⟨⟨Z359,Z4786,(R (R Z7770 u99 99) u104 104),Z359⟩,⟨Z1224,(R (R Z5539 u60 60) u124 124),Z1224,Z1224⟩,⟨Z2162,Z6428,Z2162,Z2162⟩,⟨Z2857,Z7222,Z2857,Z2857⟩⟩,⟨⟨(R Z562 u76 76),Z5074,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1410,(R (R Z5747 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2306 45),(R Z6624 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3235,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3235,Z3235⟩⟩,⟨⟨Z929,(R (R Z5233 u62 62) u126 126),Z929,Z929⟩,⟨(R u29 Z1565 29),Z6040,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2496 49),(R (R Z6821 u88 88) u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3462,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R (R Z7471 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z934 u81 81),Z5246,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1580 93),Z6046,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),(R Z6827 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z3761,(R Z7637 u88 88),Z190⟩,⟨Z1107,(R (R Z5380 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1859,(R Z6264 u104 104),Z1859,Z1859⟩,⟨(R Z2680 u124 124),Z6987,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z369,Z4795,(R Z7776 u99 99),Z369⟩,⟨(R u93 Z1281 93),(R (R Z5574 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z6448,Z2171,Z2171⟩,⟨Z2867,(R Z7231 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z5086 u62 62) u126 126),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1416 12),(R (R Z5776 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2316 109),Z6644,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3254,(R (R Z7404 u16 16) u80 80),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R Z7489 u88 88),(R u1 Z45 1)⟩,⟨(R Z986 u81 81),Z5299,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1632 u16 16),Z6080,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2549 113),(R Z6850 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3821,(R (R Z7662 u88 88) u104 104),(R u38 Z256 38)⟩,⟨(R Z1145 u88 88),Z5420,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u38 Z1936 38),(R (R Z6312 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2782 u126 126),(R (R Z7071 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z429,Z4820,Z7834,Z429⟩,⟨Z1336,Z5610,Z1336,Z1336⟩,⟨Z2189,Z6496,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5135 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5859,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z6733 u16 16) u80 80),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7422 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z7517,(R u1 Z92 1)⟩,⟨Z1003,(R (R Z5324 u60 60) u124 124),Z1003,Z1003⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z6138 u104 104),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u49 Z2586 49),(R Z6908 u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3880,(R Z7698 u99 99),(R Z298 u102 102)⟩,⟨(R Z1195 u88 88),Z5453,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u38 Z2043 38),(R (R Z6346 u16 16) u80 80),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2820,(R Z7120 u104 104),Z2820,Z2820⟩⟩,⟨⟨Z495,Z4852,Z495,Z495⟩,⟨Z1359,Z5659,Z1359,Z1359⟩,⟨(R Z2240 u99 99),Z6544,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7320 u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5187 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),Z5964,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),Z6778,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3352,(R (R Z7438 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3691,Z7587,(R u12 Z150 12)⟩,⟨Z1035,Z5351,Z1035,Z1035⟩,⟨Z1824,(R Z6200 u99 99),Z1824,Z1824⟩,⟨(R Z2650 u60 60),(R (R Z6941 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4767,(R (R Z7733 u99 99) u104 104),(R u103 Z341 103)⟩,⟨Z1212,(R (R Z5518 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2136,Z6392,Z2136,Z2136⟩,⟨Z2846,(R (R Z7192 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z531,(R (R (R (R Z4901 u60 60) u62 62) u124 124) u126 126),Z531,Z531⟩,⟨Z1395,Z5732,Z1395,Z1395⟩,⟨(R Z2289 u124 124),(R Z6592 u99 99),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3048 u124 124),(R Z7354 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z905 u17 17),Z5210,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1528 93),Z6004,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2461 u16 16),Z6799,(R Z2461 u16 16),(R Z2461 u16 16)⟩,⟨Z3405,(R (R (R Z7454 u16 16) u80 80) u99 99),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R (R Z7475 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z959 u17 17),(R (R Z5255 u60 60) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1590 93),(R Z6054 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6831 u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z194,Z3765,(R Z7642 u88 88),Z194⟩,⟨Z1117,Z5404,Z1117,Z1117⟩,⟨(R (R Z1866 u99 99) u104 104),Z6288,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u113 Z2713 113),(R Z7004 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4799,(R Z7801 u104 104),(R Z377 u16 16)⟩,⟨(R u93 Z1293 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,(R Z6456 u88 88),Z2176,Z2176⟩,⟨(R Z2887 u104 104),(R Z7240 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5100 u62 62) u126 126),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1424,(R (R (R (R Z5786 u60 60) u62 62) u124 124) u126 126),Z1424,Z1424⟩,⟨(R u109 Z2320 109),Z6660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,(R (R Z7408 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7494,(R u65 Z65 65)⟩,⟨Z991,(R (R Z5307 u60 60) u124 124),Z991,Z991⟩,⟨(R Z1654 u88 88),Z6088,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),(R Z6857 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3829,(R (R Z7666 u88 88) u104 104),(R u38 Z267 38)⟩,⟨Z1149,(R (R Z5428 u60 60) u124 124),Z1149,Z1149⟩,⟨(R u38 Z1946 38),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7076 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4825,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5636 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2204,(R Z6504 u104 104),Z2204,Z2204⟩,⟨Z2946,(R (R (R Z7298 u16 16) u80 80) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5145 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),(R (R Z5863 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z6748,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,Z7546,(R u1 Z102 1)⟩,⟨Z1007,Z5329,Z1007,Z1007⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6174 u16 16) u80 80),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2590 49),Z6918,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3884,(R Z7704 u99 99),(R Z323 u39 39)⟩,⟨(R Z1199 u88 88),(R (R Z5462 u62 62) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2048,(R Z6356 u88 88),Z2048,Z2048⟩,⟨(R u103 Z2827 103),(R Z7146 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z505,Z4858,Z505,Z505⟩,⟨Z1370,(R (R Z5669 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u12 Z2246 12),Z6558,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3021 u60 60),(R Z7332 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5191 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1497 93),Z5974,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6782 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3361,(R (R Z7442 u16 16) u80 80),Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z160,Z3710,(R Z7605 u104 104),Z160⟩,⟨Z1039,Z5358,Z1039,Z1039⟩,⟨Z1828,Z6216,Z1828,Z1828⟩,⟨(R Z2654 u60 60),(R (R Z6945 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4772,(R Z7742 u104 104),(R u103 Z345 103)⟩,⟨Z1216,Z5526,Z1216,Z1216⟩,⟨Z2150,Z6412,Z2150,Z2150⟩,⟨Z2850,(R (R Z7196 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z555,Z5058,Z555,Z555⟩,⟨Z1402,(R (R Z5736 u62 62) u126 126),Z1402,Z1402⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6604 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3105,(R Z7372 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z920,(R (R Z5219 u60 60) u124 124),Z920,Z920⟩,⟨(R u93 Z1534 93),Z6014,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6810 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3437,(R (R (R Z7459 u16 16) u80 80) u99 99),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3501,(R (R Z7479 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z968,Z5264,Z968,Z968⟩,⟨(R u93 Z1594 93),Z6062,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),Z6838,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z218,Z3794,(R Z7646 u88 88),Z218⟩,⟨Z1131,(R (R Z5409 u60 60) u124 124),Z1131,Z1131⟩,⟨Z1871,(R (R Z6296 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u113 Z2726 113),(R Z7013 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4806,(R Z7805 u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1316,Z5587,Z1316,Z1316⟩,⟨Z2180,(R (R Z6464 u88 88) u104 104),Z2180,Z2180⟩,⟨(R (R Z2891 u88 88) u104 104),Z7252,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5112 u60 60) u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1440,(R (R Z5847 u60 60) u124 124),Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z6692,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3274,(R (R Z7412 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R Z7502 u88 88),(R u65 Z69 65)⟩,⟨Z995,(R (R Z5311 u60 60) u124 124),Z995,Z995⟩,⟨(R (R Z1658 u80 80) u88 88),Z6096,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R Z6861 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z284,Z3850,(R Z7677 u88 88),Z284⟩,⟨Z1158,Z5432,Z1158,Z1158⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R Z6326 u16 16) u80 80),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R Z2810 u39 39),(R Z7083 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z459,(R (R Z4835 u60 60) u124 124),Z459,Z459⟩,⟨Z1350,(R (R Z5644 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2214,Z6516,Z2214,Z2214⟩,⟨(R Z2970 u60 60),(R (R Z7302 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5155 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1484 93),(R (R (R (R Z5869 u60 60) u62 62) u124 124) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),Z6754,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3321,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R (R Z7570 u88 88) u104 104),(R u65 Z116 65)⟩,⟨Z1018,(R (R Z5338 u62 62) u126 126),Z1018,Z1018⟩,⟨(R Z1789 u33 33),Z6180,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2605 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4752,(R Z7708 u104 104),(R u103 Z330 103)⟩,⟨Z1204,(R (R Z5496 u60 60) u124 124),Z1204,Z1204⟩,⟨(R u45 Z2084 45),(R Z6366 u99 99),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,(R (R Z7173 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4886 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1384,Z5697,Z1384,Z1384⟩,⟨Z2253,(R (R Z6570 u99 99) u104 104),Z2253,Z2253⟩,⟨Z3037,(R Z7338 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R Z771 u80 80),Z5197,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5982 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2440,(R (R Z6786 u16 16) u80 80),Z2440,Z2440⟩,⟨Z3392,(R (R Z7446 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z174,Z3735,(R Z7611 u104 104),Z174⟩,⟨(R u29 Z1044 29),Z5368,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R (R Z6234 u16 16) u80 80),Z1832,Z1832⟩,⟨Z2666,(R Z6963 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z354,Z4783,(R Z7746 u104 104),Z354⟩,⟨Z1220,Z5532,Z1220,Z1220⟩,⟨Z2158,(R Z6420 u104 104),Z2158,Z2158⟩,⟨Z2854,(R (R Z7201 u16 16) u80 80),Z2854,Z2854⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5070 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1407,(R (R Z5741 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u45 Z2303 45),(R Z6616 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7384,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z924,Z5224,Z924,Z924⟩,⟨(R u29 Z1556 29),Z6034,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6818 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3455,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3531,(R (R Z7484 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z980,Z5271,Z980,Z980⟩,⟨(R Z1627 u16 16),(R Z6070 u104 104),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2529 49),Z6843,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,(R (R Z7654 u88 88) u99 99),(R u65 Z232 65)⟩,⟨Z1141,Z5414,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2756 u62 62),(R Z7060 u104 104),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4812,(R Z7811 u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1327,Z5602,Z1327,Z1327⟩,⟨Z2185,(R Z6476 u88 88),Z2185,Z2185⟩,⟨(R u49 Z2907 49),(R Z7267 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5124 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R Z1460 u76 76),(R (R Z5852 u62 62) u126 126),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2329,Z6717,Z2329,Z2329⟩,⟨Z3300,(R (R Z7416 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R Z7507 u88 88),Z88⟩,⟨Z999,Z5317,Z999,Z999⟩,⟨Z1752,Z6128,Z1752,Z1752⟩,⟨(R u49 Z2576 49),Z6873,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z294,Z3861,Z7691,Z294⟩,⟨Z1190,Z5442,Z1190,Z1190⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R Z6336 u16 16) u80 80),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u103 Z2816 103),Z7089,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4846 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1355,(R (R (R (R Z5650 u60 60) u62 62) u124 124) u126 126),Z1355,Z1355⟩,⟨(R Z2236 u99 99),(R Z6534 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7308 u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z715,Z5179,Z715,Z715⟩,⟨(R u93 Z1488 93),Z5954,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3335,(R (R Z7434 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,Z7578,(R u65 Z128 65)⟩,⟨Z1025,Z5342,Z1025,Z1025⟩,⟨Z1820,Z6192,Z1820,Z1820⟩,⟨(R Z2626 u99 99),(R (R (R Z6937 u16 16) u80 80) u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z334,Z4761,Z7716,Z334⟩,⟨Z1208,(R (R Z5507 u60 60) u124 124),Z1208,Z1208⟩,⟨(R u109 Z2121 109),Z6380,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,(R (R Z7188 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4895 u60 60) u124 124),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1390,(R (R Z5706 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2269,(R Z6580 u99 99),Z2269,Z2269⟩,⟨Z3044,(R Z7345 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z776,(R (R Z5205 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1506 29),Z5992,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2457 u16 16),(R (R Z6790 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3397,(R (R Z7450 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z183,Z3756,(R Z7633 u88 88),Z183⟩,⟨(R u93 Z1082 93),Z5376,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1836,Z6256,Z1836,Z1836⟩,⟨(R Z2675 u124 124),(R Z6979 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z360,Z4787,(R (R Z7771 u99 99) u104 104),Z360⟩,⟨Z1226,Z5541,Z1226,Z1226⟩,⟨Z2164,Z6432,Z2164,Z2164⟩,⟨Z2858,(R Z7227 u88 88),Z2858,Z2858⟩⟩,⟨⟨(R Z563 u76 76),Z5075,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1411,(R (R (R (R Z5750 u60 60) u62 62) u124 124) u126 126),Z1411,Z1411⟩,⟨(R u45 Z2312 45),(R Z6628 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,(R (R Z7400 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R Z930 u81 81),Z5234,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1566 29),(R (R Z6041 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2499 49),(R Z6822 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3463,(R (R (R Z7467 u16 16) u80 80) u104 104),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39879 ok39879)
