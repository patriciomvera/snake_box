import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s33671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 1071957877524906022) (lf 57349)) (node (lf 990895282651873428) (lf 7895909108658213191704) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559225) (lf 117660629778496) (lf 12953559225) (lf 12953559225)) (node (lf 17114603743) (lf 639585916024897544) (lf 17114603743) (lf 17114603743))) (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 7379508363183486566428) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 882790748243132424) (lf 15772262603) (lf 15772262603)) (node (lf 598057) (lf 1071933684510359564) (lf 598057) (lf 598057))) (node (node (lf 1171597) (lf 900806791725080606) (lf 1171597) (lf 1171597)) (node (lf 29140480991253) (lf 112160789856286) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309199059) (lf 882787998591647766) (lf 16309199059) (lf 16309199059)) (node (lf 1144050110474928310) (lf 1071957876316946452) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 87421443301523) (lf 1135012667535679552) (lf 87421443301523) (lf 87421443301523)) (node (lf 417835) (lf 7527136368864564609070) (lf 417835) (lf 417835)) (node (lf 123709622395033) (lf 138004548485228) (lf 123709622395033) (lf 123709622395033)) (node (lf 3522841) (lf 16376070176) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3490127) (lf 1071971072872398928) (lf 1335435)) (node (lf 8191210140077751713934) (lf 94568200896536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111747322053) (lf 9371900862525073948744) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709958095056) (lf 118756382867464) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1006739467) (lf 864780748853870616) (lf 1006739467) (lf 1006739467)) (node (lf 11611234469) (lf 109961632350236) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114897932) (lf 138005219180552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 1062968268711362572) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 112163272884264) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 900819985864507432) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237829) (lf 108859906113568) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544365527102) (lf 1071939182068498454) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7896026205551489900690) (lf 963882476215304259) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056363) (lf 100067638165556) (lf 2056363) (lf 2056363)) (node (lf 1827037) (lf 1130533261996294212) (lf 1827037) (lf 1827037)) (node (lf 3195173) (lf 1071971067906097184) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 1071975471724216388) (lf 9463472261)) (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 963880284776317062) (lf 123158993305676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925315) (lf 1062950676256882696) (lf 1925315) (lf 1925315))) (node (node (lf 9887797121270128132100) (lf 89620666974236) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 9372080982320913285148) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 138005219213324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 828752500919402510) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235091) (lf 11678277678) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 14362001448) (lf 105015777091751) (lf 105015777091751)) (node (lf 12617996332616565440534) (lf 101166076878884) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 794689) (lf 134152767848470) (lf 794689) (lf 794689))) (node (node (lf 101715094462601) (lf 139646433083459) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559197) (lf 7527136373262611120182) (lf 12953559197) (lf 12953559197)) (node (lf 6510321749) (lf 138005085470790) (lf 6510321749) (lf 6510321749)) (node (lf 3506479) (lf 8707610890496253411364) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543626759) (lf 3309933) (lf 8781713142954398154832) (lf 1543626759)) (node (lf 88859811084653856798556166) (lf 7895918118056491204636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125765) (lf 139652339056726) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547813) (lf 1099008060578168840) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 963856087936163868) (lf 1171471) (lf 1171471)) (node (lf 12953444525) (lf 100066161770526) (lf 12953444525) (lf 12953444525)) (node (lf 53331750412365) (lf 1130534357884059662) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513980628) (lf 828744804740546580) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822230220957683957892) (lf 1008906378532118582) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 1008900880974069804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 891803996086911014) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 118758261948448) (lf 3178765) (lf 3178765))) (node (node (lf 1269907) (lf 1144037459110920259) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 123157516910646) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 16846340312) (lf 14832803997) (lf 14832803997)) (node (lf 3359035) (lf 8707755005684329529380) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 134154915463206) (lf 155659)) (node (lf 18144022421519) (lf 6641539518842936737816) (lf 18144022421519) (lf 18144022421519)) (node (lf 614467) (lf 9372081002112122585152) (lf 614467) (lf 614467)) (node (lf 17114587295) (lf 8781289765007005958152) (lf 17114587295) (lf 17114587295))) (node (node (lf 9740205143286557491204) (lf 3506559) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 100066027552796) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921925) (lf 1130512367248523272) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 7231862344203410636812) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155209) (lf 86866653634590) (lf 1155209) (lf 1155209)) (node (lf 11363464594523139899412) (lf 116558836432926) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8929188018558074372242) (lf 135250333319190) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089211) (lf 1107993270405333012) (lf 2089211) (lf 2089211))) (node (node (lf 100615985504407) (lf 109956397858883) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548467) (lf 7896107279136445759534) (lf 1548467) (lf 1548467)) (node (lf 1008925627905540248) (lf 16846340280) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3473693) (lf 118760409694240) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 135255769415788) (lf 7158066364012550996100)) (node (lf 35736342749209) (lf 7379508360984463310872) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111747289221) (lf 123158724870216) (lf 117111747289221) (lf 117111747289221)) (node (lf 827427) (lf 828752500516749320) (lf 827427) (lf 827427))) (node (node (lf 13624254603) (lf 83568118751256) (lf 13624254603) (lf 13624254603)) (node (lf 12684992677) (lf 9298077833243826683932) (lf 12684992677) (lf 12684992677)) (node (lf 112713566560397) (lf 76974068596748) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 675618011578810382) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7748434236364146507923) (lf 864785690951942188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 954868679756480552) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 14496784416) (lf 119311307415701) (lf 119311307415701)) (node (lf 1148555360443547838) (lf 7231862349700968775702) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1253401) (lf 13690830915) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 109963242962996) (lf 4362575925) (lf 4362575925)) (node (lf 1810587) (lf 138005085454404) (lf 1810587) (lf 1810587)) (node (lf 3260711) (lf 16376332320) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 1108016363371085892) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 10201186328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 14227767374) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 7674728314962298044424) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 864780749122306076) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 86866653413406) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 52232238784527) (lf 738675560569667598) (lf 52232238784527) (lf 52232238784527)) (node (lf 16577896691) (lf 972867688995258382) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339658901) (lf 98961281540148) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 6715398563727063498796) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 891802894427799588) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293443) (lf 1107994370051194902) (lf 3293443) (lf 3293443))) (node (node (lf 119307280490633) (lf 14228676692) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091061) (lf 7896107283534492270646) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 138003206504528) (lf 6241820749) (lf 6241820749)) (node (lf 3375413) (lf 891813892295540772) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764917767) (lf 3252619) (lf 135255769677932) (lf 4764917767)) (node (lf 127005875364007) (lf 810733698323644444) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125705) (lf 129752774959212) (lf 119310502125705) (lf 119310502125705)) (node (lf 843815) (lf 1098956383799328780) (lf 843815) (lf 843815))) (node (node (lf 43433863667727) (lf 10940022812) (lf 43433863667727) (lf 43433863667727)) (node (lf 12886327468) (lf 7896071241543333707806) (lf 12886327468) (lf 12886327468)) (node (lf 12396644407632502292552) (lf 138001058529300) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 9298262528114529304756) (lf 882786895388737556) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47830433718291) (lf 1144014369366499382) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115288719513) (lf 9298113870836938735660) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076770979996205891734) (lf 118758397141030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162383) (lf 101166210138144) (lf 3162383) (lf 3162383))) (node (node (lf 51129505521685) (lf 17046986878) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575599) (lf 900825483825446976) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 138005085782124) (lf 1826911) (lf 1826911)) (node (lf 3506491) (lf 8707800041680603316260) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 936856486981271620) (lf 1204357)) (node (lf 86441664234464075638292494) (lf 711652309242986520) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1663171) (lf 9371864833728054919240) (lf 1663171) (lf 1663171)) (node (lf 6510321745) (lf 972859992011096072) (lf 6510321745) (lf 6510321745))) (node (node (lf 9740205152083657170948) (lf 878287699444989976) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926403964941) (lf 7896071240443822080028) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 118757658787848) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 1098968478427414540) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114358739894408) (lf 1008913529518686238) (lf 114358739894408) (lf 114358739894408)) (node (lf 99517816152213) (lf 9371909846634584522782) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544200348022960848916) (lf 12349300768) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 14020088513050138345532) (lf 1108015260638216212) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782161559) (lf 13423370312) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564851) (lf 963865983540903982) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 1130512371275055172) (lf 761931) (lf 761931)) (node (lf 3408159) (lf 135253084110880) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 972886384317087812) (lf 2483101701)) (node (lf 53328528777241) (lf 100065759117336) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412634141899923931268) (lf 9372081006510169096264) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 1098968478158979080) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 1008913529116033048) (lf 1155085) (lf 1155085)) (node (lf 15906349229) (lf 8265096193911231774748) (lf 15906349229) (lf 15906349229)) (node (lf 114912724033677) (lf 138001058463756) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413527748780) (lf 101164599476238) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 29139004497941) (lf 1008900880973979692) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437260579116744491030) (lf 13422362664) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9003002018649834406084) (lf 130852286480416) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523849825) (lf 8781388851895389683734) (lf 8523849825) (lf 8523849825))) (node (node (lf 18143619751945) (lf 116553870327875) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094074925) (lf 12080234548) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 936857584546742342) (lf 1826971) (lf 1826971)) (node (lf 3391789) (lf 135255768793120) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 1062968272603676742) (lf 13221666949)) (node (lf 125906229502117) (lf 123155503644696) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 17046683726) (lf 5436416071) (lf 5436416071)) (node (lf 827429) (lf 972886380290555912) (lf 827429) (lf 827429))) (node (node (lf 11611119757) (lf 918820090991370268) (lf 11611119757) (lf 11611119757)) (node (lf 16040452267) (lf 94568603549726) (lf 16040452267) (lf 16040452267)) (node (lf 100949364644900102929465414) (lf 882790748645785614) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577880243) (lf 828753600431046670) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 1008905279020490804) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418967) (lf 100067101294636) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881943) (lf 118758262923300) (lf 122610110881943) (lf 122610110881943)) (node (lf 3514795) (lf 1099008061517692950) (lf 3514795) (lf 3514795))) (node (node (lf 972861642219094152) (lf 14362894422) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9298023808193998979228) (lf 1008906378532208694) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6241755165) (lf 138005085552720) (lf 6241755165) (lf 6241755165)) (node (lf 3506485) (lf 134152767963172) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208302727) (lf 3375485) (lf 135256306712684) (lf 11208302727)) (node (lf 1035927981061849222) (lf 963856087935942684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311039013001) (lf 1130484879457419272) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 6051207673089068548108) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961593105864873598982) (lf 1144000075715338268) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12282405043) (lf 9371810767442782191646) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 936833944576983060) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310323415) (lf 135249862590484) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47830433718279) (lf 107215269249088) (lf 47830433718279) (lf 47830433718279)) (node (lf 101717040857240) (lf 9371909854331165917228) (lf 101717040857240) (lf 101717040857240)) (node (lf 119311441764553) (lf 138001864130628) (lf 119311441764553) (lf 119311441764553)) (node (lf 3195157) (lf 1071947978161569824) (lf 3195157) (lf 3195157))) (node (node (lf 51129237020685) (lf 1144052856904466556) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819292319) (lf 9298059838636526469184) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 138005219999852) (lf 6510338079) (lf 6510338079)) (node (lf 3408193) (lf 1071975469576732708) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 936857586492899398) (lf 1204359)) (node (lf 855771350710796430) (lf 810731499300388888) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 46734143692805) (lf 1135017065582280776) (lf 46734143692805) (lf 46734143692805)) (node (lf 123710025179345) (lf 101164196823048) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 13490004101) (lf 89620398538776) (lf 13490004101) (lf 13490004101)) (node (lf 11068532865973856059428) (lf 7527172387765978988572) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344237589254090412032012) (lf 1071941932593037320) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 1062950676525318156) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5570207763) (lf 1134993975838007326) (lf 5570207763) (lf 5570207763)) (node (lf 134702859493557) (lf 11543085096) (lf 134702859493557) (lf 134702859493557)) (node (lf 119311307530437) (lf 107760394469408) (lf 119311307530437) (lf 119311307530437)) (node (lf 1139548161054572732) (lf 891795194289324054) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 118208171532423) (lf 112155421147203) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466539) (lf 117659421818926) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 118760410406980) (lf 1007711) (lf 1007711)) (node (lf 3522847) (lf 1071965570347876384) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3473751) (lf 972891881875308612) (lf 4630618117)) (node (lf 303139) (lf 9371810764144247308312) (lf 303139) (lf 303139)) (node (lf 47834058006599) (lf 9298113888429124780108) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990887) (lf 1098969577670623240) (lf 1990887) (lf 1990887))) (node (node (lf 24740957888517) (lf 1134990677303123992) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709974640019669132) (lf 9298122869240100470812) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 936833944040112140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203773485231) (lf 118756785520654) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83417800140907063963435012) (lf 1135001672419401772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1396149973036613654) (lf 117653516173352) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 9003002017000365523092) (lf 16509788192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523620417) (lf 882806692101259286) (lf 8523620417) (lf 8523620417))) (node (node (lf 1261025489527668744) (lf 1335374) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8389107757) (lf 117659824472116) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 138003206422598) (lf 2056395) (lf 2056395)) (node (lf 3359023) (lf 7231871364596804927524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1099008064738918470) (lf 1006706695)) (node (lf 1026919682161262724) (lf 6715326497336932417564) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 139652204838996) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 8781587002582412951560) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093893) (lf 107212853329948) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452239) (lf 98966650126366) (lf 16040452239) (lf 16040452239)) (node (lf 100949364644900102929432590) (lf 1130512367651176462) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 134706483601589) (lf 1108015260235563022) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6641530511650192507012) (lf 1135006070465912884) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 105564659515436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 101166211096614) (lf 135804116164807) (lf 135804116164807)) (node (lf 3211529) (lf 101166075904032) (lf 3211529) (lf 3211529))) (node (node (lf 237595) (lf 15033720928) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 116560447045686) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 16376332443) (lf 16980386013) (lf 16980386013)) (node (lf 3424567) (lf 8781532974780047196196) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (node (lf 2751782921) (lf 94568469331996) (lf 2751782921) (lf 2751782921)) (node (lf 972891882211803272) (lf 747682759421771784) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16577781927) (lf 882782497342226444) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 774706001822973982) (lf 11745222791) (lf 11745222791)) (node (lf 16308953267) (lf 109961766567966) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 85222217744406) (lf 1728595) (lf 1728595)) (node (lf 1144050111280365782) (lf 972867689397911572) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 47832447049751) (lf 1008913531800387648) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007677) (lf 98967723868206) (lf 1007677) (lf 1007677)) (node (lf 119311441666201) (lf 138002669437008) (lf 119311441666201) (lf 119311441666201)) (node (lf 3277079) (lf 114361557975072) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663781805736280076) (lf 7084252369413516525592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 9371864829330008408128) (lf 17114325151) (lf 17114325151)) (node (lf 8523604047) (lf 16846340340) (lf 8523604047) (lf 8523604047)) (node (lf 3195205) (lf 1108016361223602212) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 135252279607334) (lf 90117)) (node (lf 990895282651873420) (lf 8264843990133075312664) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115624304824) (lf 123158187999296) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321375) (lf 6051171642093026263048) (lf 15101321375) (lf 15101321375))) (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 7896017197248293535772) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1130511267736879112) (lf 13758980235) (lf 13758980235)) (node (lf 1621351947657871400) (lf 135249325719564) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 14026924173) (lf 918821190502998046) (lf 14026924173) (lf 14026924173)) (node (lf 11363464594523139899412) (lf 9298077834343338311710) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14295916691) (lf 118757658902550) (lf 14295916691) (lf 14295916691)) (node (lf 1024123) (lf 134152767832084) (lf 1024123) (lf 1024123))) (node (node (lf 100615582834835) (lf 1144019866924638272) (lf 100615582834835) (lf 100615582834835)) (node (lf 1007667) (lf 105564793733166) (lf 1007667) (lf 1007667)) (node (lf 8265118743802991411352) (lf 130854233006190) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3375389) (lf 16510287904) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3539279) (lf 130856380727406) (lf 1597579)) (node (lf 18144022470681) (lf 7084333434206809341976) (lf 18144022470681) (lf 18144022470681)) (node (lf 125907840344261) (lf 117661166649416) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709958062288) (lf 1062924286098145288) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 2885804043) (lf 878307490654584856) (lf 2885804043) (lf 2885804043)) (node (lf 11611234445) (lf 9371846795140289593372) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082885) (lf 1130481581190922252) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 1108015260101345292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 1335336) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 100060793061416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134705007239381) (lf 138001997414432) (lf 134705007239381) (lf 134705007239381)) (node (lf 140204310388959) (lf 135249996808214) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7896026202252887867526) (lf 963882483530252364) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056347) (lf 7379562419573154644020) (lf 2056347) (lf 2056347)) (node (lf 1810643) (lf 1130534361507938372) (lf 1810643) (lf 1810643)) (node (lf 3227941) (lf 135253889515552) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 135254427336772) (lf 10000343173)) (node (lf 1400995) (lf 9298059816646293913624) (lf 1400995) (lf 1400995)) (node (lf 1035937878814244998) (lf 138552156323916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925283) (lf 1071957875511640072) (lf 1925283) (lf 1925283))) (node (node (lf 10537246859) (lf 107212853018652) (lf 10537246859) (lf 10537246859)) (node (lf 11142112669538808283150) (lf 864777994169024542) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535523139599) (lf 698139315632504846) (lf 44535523139599) (lf 44535523139599)) (node (lf 139654017663150) (lf 7231862345302922264590) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 99516339626131) (lf 11677491246) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 15033172008) (lf 105015777091735) (lf 105015777091735)) (node (lf 1540282755446358038) (lf 882795697320525860) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 3162371) (lf 135252279476246) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507017) (lf 963886874261880899) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980123837) (lf 864791189248278582) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 135253219041350) (lf 6510321741) (lf 6510321741)) (node (lf 3522863) (lf 1098969579549671460) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617368583) (lf 3162479) (lf 1099008065410007120) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 8264852999531353325596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 110514274869385) (lf 138553498501216) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 1108015259832909832) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603750411) (lf 1008895937198424092) (lf 25840603750411) (lf 25840603750411)) (node (lf 1433773) (lf 9297978755151535980574) (lf 1433773) (lf 1433773)) (node (lf 53331750412361) (lf 138005085011982) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135041812513980596) (lf 972859992816402452) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822230220957885309060) (lf 12215148598) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 11543363628) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 1130512369261789222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195149) (lf 1062939679260966944) (lf 3195149) (lf 3195149))) (node (node (lf 1269899) (lf 16912769148) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 138550679928886) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 1071986464089030764) (lf 16980353229) (lf 16980353229)) (node (lf 3391803) (lf 1098987171735978020) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 8781713119864653971494) (lf 77978150488493595035746308)) (node (lf 52229017165847) (lf 7084261376612771282968) (lf 52229017165847) (lf 52229017165847)) (node (lf 680003) (lf 918844280381472840) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 828743704423596040) (lf 1843297) (lf 1843297))) (node (node (lf 9740205152082650513412) (lf 3539327) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8633859947400709554314) (lf 7527136358968959959068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 936833943771676680) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 7305649320498383061004) (lf 15906726059) (lf 15906726059))) (node (node (lf 14026907785) (lf 954849988058832926) (lf 14026907785) (lf 14026907785)) (node (lf 1387141674136010772) (lf 8265105202209998159902) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 1744981) (lf 90170355646496) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 8781587009179482718228) (lf 2056435) (lf 2056435))) (node (node (lf 118208171548823) (lf 109964249645128) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 109962840309806) (lf 1548459) (lf 1548459)) (node (lf 1008925627771322520) (lf 891820483057057819) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3490077) (lf 1062957271447273504) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3391829) (lf 135255903633518) (lf 1089541)) (node (lf 53328528793625) (lf 98966247473176) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377182341) (lf 9298167929425630068808) (lf 125908377182341) (lf 125908377182341)) (node (lf 106994141370981130044981282) (lf 7674584199774221926408) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 954846689523949592) (lf 11476787339) (lf 11476787339)) (node (lf 11611185293) (lf 9371864809538799108124) (lf 11611185293) (lf 11611185293)) (node (lf 130305886871693) (lf 137998104789004) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598572) (lf 6051207674188580175886) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1220629) (lf 94568939372588) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 12885426216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771093) (lf 14496522272) (lf 134704738771093) (lf 134704738771093)) (node (lf 1148555359906676926) (lf 7305649325995941199894) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 18143619768341) (lf 13691805772) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575917) (lf 9298059832039456702516) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 135253084823620) (lf 1827027) (lf 1827027)) (node (lf 3309863) (lf 16510550048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 972891882009526342) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 116558433779736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 14362001486) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 972885280778911752) (lf 1876069) (lf 1876069))) (node (node (lf 10537246853) (lf 864776894858919964) (lf 10537246853) (lf 10537246853)) (node (lf 11142328850567594819598) (lf 1008893184392364062) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028331806735) (lf 747682759824424974) (lf 61028331806735) (lf 61028331806735)) (node (lf 16443662547) (lf 8781388847497343172622) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525703317) (lf 954862087988478004) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 95669054717996) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 1130512369127571492) (lf 135804250415315) (lf 135804250415315)) (node (lf 3326211) (lf 8781587010278994346006) (lf 3326211) (lf 3326211))) (node (node (lf 119309428007061) (lf 1135023662652096579) (lf 119309428007061) (lf 119309428007061)) (node (lf 12684992669) (lf 109963377180726) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 1062963871671484496) (lf 8389369941) (lf 8389369941)) (node (lf 3391797) (lf 936849888569327652) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 16510779608) (lf 4765048839)) (node (lf 819750800901554310) (lf 864776894657396764) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013061) (lf 698134917183275016) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927751) (lf 666609712812425228) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961448981879698046982) (lf 10469531676) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 1513254010252525640) (lf 882790749048438804) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1135041811574325428) (lf 118757188173844) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 17044108140551) (lf 918839882200670272) (lf 17044108140551) (lf 17044108140551)) (node (lf 106115288703129) (lf 9371900847131911159852) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002144061472918) (lf 1062940781927301158) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211535) (lf 882796790993436704) (lf 3211535) (lf 3211535))) (node (node (lf 33537319477261) (lf 17046683715) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953575583) (lf 7822320312737077985344) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 135255768793115) (lf 6510338135) (lf 6510338135)) (node (lf 3522875) (lf 8781587017975575740452) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1062957276547874884) (lf 1335429)) (node (lf 86441664369572614550798358) (lf 7895918115857467949080) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1728707) (lf 963880277192065096) (lf 1728707) (lf 1728707)) (node (lf 6510321697) (lf 8781325793804024987656) (lf 6510321697) (lf 6510321697))) (node (node (lf 10268778631) (lf 734173610880778264) (lf 10268778631) (lf 10268778631)) (node (lf 33538124849165) (lf 8265006121918684200988) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 138003205914632) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 1107975677682155532) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 10940039198) (lf 1204243) (lf 1204243)) (node (lf 134702322573477) (lf 123155906297886) (lf 134702322573477) (lf 134702322573477)) (node (lf 1531274456545771540) (lf 16845832224) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 139104664527037) (lf 738672804677025814) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100615985488019) (lf 1135017065582231619) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564843) (lf 1008901980485697582) (lf 1564843) (lf 1564843)) (node (lf 1007709) (lf 936856485035114564) (lf 1007709) (lf 1007709)) (node (lf 3440927) (lf 936857579513495584) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 8781541999571487998020) (lf 4630585349)) (node (lf 53330676293661) (lf 864774696573861912) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 13690847308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 828753600028393480) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888523) (lf 10939990040) (lf 24740957888523) (lf 24740957888523)) (node (lf 15906218125) (lf 116558702215196) (lf 15906218125) (lf 15906218125)) (node (lf 130306155323533) (lf 882790748511567884) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 882783596853854222) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 11544059948) (lf 46731190542357) (lf 46731190542357)) (node (lf 1396149973036711974) (lf 13690830888) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 8117540287063797563540) (lf 138004682096672) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523849793) (lf 972868789043773462) (lf 8523849793) (lf 8523849793))) (node (node (lf 10330320810210796666888) (lf 117653516173379) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4094074909) (lf 7896161325630509187124) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 1130517868967493702) (lf 1728715) (lf 1728715)) (node (lf 3440941) (lf 135255903027232) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 134154915725382) (lf 13221798021)) (node (lf 810742502000967812) (lf 138548666662936) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453641) (lf 117661971955796) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693637) (lf 8781541966586139164680) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758603405) (lf 918841536836894748) (lf 13758603405) (lf 13758603405)) (node (lf 12819226791) (lf 7084333437505344225310) (lf 12819226791) (lf 12819226791)) (node (lf 100948774286038799349235726) (lf 882783600545136654) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224480056519836713138) (lf 1071957875914293262) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626117) (lf 12080930868) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 9297978762848117375020) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 1062939682415673380) (lf 135804250415303) (lf 135804250415303)) (node (lf 3547567) (lf 1108015260772433942) (lf 3547567) (lf 3547567))) (node (node (lf 972878684850667656) (lf 1135024762163740739) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 12214452278) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 138005219770448) (lf 8389369885) (lf 8389369885)) (node (lf 3522869) (lf 7305793448880598712356) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 10469310492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211819716) (lf 698140414741495816) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040911047) (lf 738667307118886924) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 1144021518205829148) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 7527172388865490616350) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 1130517865612050452) (lf 14027432137) (lf 14027432137)) (node (lf 140204310323383) (lf 7231862348601457147924) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47832447000599) (lf 954868679756505152) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565532897432) (lf 123156845821996) (lf 105565532897432) (lf 105565532897432)) (node (lf 119311441764505) (lf 108864000450630) (lf 119311441764505) (lf 119311441764505)) (node (lf 3277077) (lf 135251070599200) (lf 3277077) (lf 3277077))) (node (node (lf 85835946946058649289785356) (lf 5829873772398985314328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17114325175) (lf 9371846814931498893376) (lf 17114325175) (lf 17114325175)) (node (lf 6376054863) (lf 138005085798510) (lf 6376054863) (lf 6376054863)) (node (lf 3440961) (lf 135254427074596) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 1071965575314260038) (lf 1335431)) (node (lf 999886538786652302) (lf 864774695634141208) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115943860034904130) (lf 1144024264971239496) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709890961617) (lf 882780298318970888) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13490135177) (lf 83567380332568) (lf 13490135177) (lf 13490135177)) (node (lf 11068532865973856059404) (lf 900805692616146972) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827885064449117683724) (lf 1130534357481406472) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639757) (lf 1071957875780075532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3422740499) (lf 1144001175226966046) (lf 3422740499) (lf 3422740499)) (node (lf 101716973625493) (lf 11677319208) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771155) (lf 138001863180320) (lf 134704738771155) (lf 134704738771155)) (node (lf 1139548160517701820) (lf 936831191234117654) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 118209782210711) (lf 112163272900684) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466523) (lf 123156980039726) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 118760410144836) (lf 680011) (lf 680011)) (node (lf 3244321) (lf 135253218344992) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 8707800059272789360708) (lf 2483200005)) (node (lf 319523) (lf 900803493592891416) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 9371900864724097204300) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 882806691161735176) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 1143997876692082712) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 123155772080156) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1130517865075179532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773452463) (lf 1071934784021987342) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840614172431630340) (lf 1144008871808360492) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 123151745400872) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 16846340128) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1024097) (lf 936849887629803542) (lf 1024097) (lf 1024097))) (node (node (lf 84122774184073) (lf 639043) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107741) (lf 123157382692916) (lf 8389107741) (lf 8389107741)) (node (lf 1663131) (lf 1062958374113345606) (lf 1663131) (lf 1663131)) (node (lf 3408175) (lf 7305658340891777351716) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 1108015263993659462) (lf 1543577607)) (node (lf 8412526040113556504708) (lf 7084261378811794538524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899512329) (lf 123159664394326) (lf 4899512329) (lf 4899512329)) (node (lf 15906676933) (lf 1062968268442927112) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 954852741669879836) (lf 112711552835717) (lf 112711552835717)) (node (lf 131403384971407) (lf 7084369466302363254814) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644899552838074382) (lf 936833944174329870) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664461525) (lf 1108016359747207182) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822122132367603810436) (lf 1144013269854871604) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 109962706092076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 138001058676774) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 882795691481792544) (lf 3227913) (lf 3227913))) (node (node (lf 253979) (lf 15033172035) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 9371900852629469298742) (lf 4228309039) (lf 4228309039)) (node (lf 15101304989) (lf 16846323928) (lf 15101304989) (lf 15101304989)) (node (lf 3473719) (lf 1107993271479074852) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 2751766537) (lf 9371720694350722990108) (lf 2751766537) (lf 2751766537)) (node (lf 1663051) (lf 101165472743432) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 891789696731185164) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745353871) (lf 864780749256523806) (lf 11745353871) (lf 11745353871)) (node (lf 16308920467) (lf 9298059819944828796958) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 738675561106538518) (lf 5839167571) (lf 5839167571)) (node (lf 1144050111280365750) (lf 8781388850795878055956) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 84022336846697872777953286) (lf 12886237248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516147) (lf 7084369475098456277038) (lf 516147) (lf 516147)) (node (lf 123709622493385) (lf 14497022107) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375385) (lf 14497021984) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663780156267462668) (lf 7379400274593406222360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 12885540928) (lf 1581121) (lf 1581121)) (node (lf 6375989279) (lf 5239505895649074839560) (lf 6375989279) (lf 6375989279)) (node (lf 3227973) (lf 891813892429758502) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 8781532975879558823974) (lf 155653)) (node (lf 8117414155484147122316) (lf 85772107743256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 565315) (lf 138551351017536) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 828740405888663560) (lf 17114587351) (lf 17114587351))) (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772000427) (lf 8264952078723155656732) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 891787497707888648) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 6125057699778824273932) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171593) (lf 918841536971112478) (lf 1171593) (lf 1171593)) (node (lf 1387141674136125476) (lf 9371864810638310735902) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 16309215443) (lf 118757323137046) (lf 16309215443) (lf 16309215443)) (node (lf 1040507) (lf 135252279459860) (lf 1040507) (lf 1040507))) (node (node (lf 118207768879251) (lf 109956397858851) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558540946620442) (lf 9371810776238875213870) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1008925627905638552) (lf 138004682702958) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3391773) (lf 891820483057057824) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3178833) (lf 16376332472) (lf 1335443)) (node (lf 35736342749213) (lf 7379481339386699038744) (lf 35736342749213) (lf 35736342749213)) (node (lf 112713432342661) (lf 9298122893429356281928) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709823844560) (lf 1071931485487104008) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9597722763) (lf 918817891968114712) (lf 9597722763) (lf 9597722763)) (node (lf 15906218155) (lf 918820091125661724) (lf 15906218155) (lf 15906218155)) (node (lf 130306155323595) (lf 1130484879725854732) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307497500845) (lf 1108016359612989452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 1597480) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 12214255656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237781) (lf 114359611818016) (lf 121510599237781) (lf 121510599237781)) (node (lf 1148555360443678942) (lf 6125057705276382412822) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 7896026205551489900678) (lf 1008918473160097859) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9224227824150015983770) (lf 105565196386356) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810635) (lf 134153573195844) (lf 1810635) (lf 1810635)) (node (lf 3162407) (lf 129756868476960) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 1099008064604700740) (lf 11074084997)) (node (lf 1466531) (lf 9371846792941266337816) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 139651667968076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 135252279361544) (lf 1990851) (lf 1990851))) (node (node (lf 11610988683) (lf 774704902311346204) (lf 11610988683) (lf 11610988683)) (node (lf 11142328850567594852390) (lf 900806791724859422) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 61028331806791) (lf 85221680873486) (lf 61028331806791) (lf 61028331806791)) (node (lf 139654017630382) (lf 7305649321597894688782) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117108525670547) (lf 13087653934) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 16912449576) (lf 135802505339063) (lf 135802505339063)) (node (lf 1540278906820018198) (lf 891802890870751259) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3195139) (lf 8781532967083465801750) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007063) (lf 1008922871206674499) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685058221) (lf 105565330604086) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 135253218779206) (lf 8389402717) (lf 8389402717)) (node (lf 3309875) (lf 1107976778804412452) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 1108015264664748112) (lf 4764852231)) (node (lf 88859811120685952352403462) (lf 86871887822876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013063) (lf 139653010145376) (lf 119311039013063) (lf 119311039013063)) (node (lf 909415) (lf 6051171644292049518604) (lf 909415) (lf 909415))) (node (node (lf 43432789794827) (lf 1008892084880957468) (lf 43432789794827) (lf 43432789794827)) (node (lf 1581231) (lf 7527136360068471586846) (lf 1581231) (lf 1581231)) (node (lf 53331750395977) (lf 698140415546802196) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513849524) (lf 1098960782382776340) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 1144008871808450604) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191327264458147414166) (lf 936839992360697894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244301) (lf 1071946878649925664) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 139650191573046) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 1130534364192292972) (lf 14832738461) (lf 14832738461)) (node (lf 3440955) (lf 1107994370990719012) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1099008062591434790) (lf 1106053)) (node (lf 34636831121423) (lf 7379409281792660979736) (lf 34636831121423) (lf 34636831121423)) (node (lf 1614019) (lf 112163608428616) (lf 1614019) (lf 1614019)) (node (lf 53332689952801) (lf 972858892499451912) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 79791760605869319544422404) (lf 734172511369134104) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 864776895597117468) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 1130517864806744072) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943819) (lf 7674584201973245181964) (lf 16040943819) (lf 16040943819))) (node (node (lf 1712269) (lf 963857187447791646) (lf 1712269) (lf 1712269)) (node (lf 101716973740197) (lf 117658348077086) (lf 101716973740197) (lf 101716973740197)) (node (lf 46734814781461) (lf 90168208162848) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056427) (lf 134154915315732) (lf 2056427) (lf 2056427))) (node (node (lf 100615582834823) (lf 963880277192015939) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548443) (lf 9298059828740921819182) (lf 1548443) (lf 1548443)) (node (lf 778333) (lf 891820488761327684) (lf 778333) (lf 778333)) (node (lf 3522845) (lf 1071964470836232224) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3424597) (lf 16510779576) (lf 872488965)) (node (lf 53330676293663) (lf 7379517368183718068248) (lf 53330676293663) (lf 53330676293663)) (node (lf 8412670172896167502018) (lf 138551887888456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 972867688592605192) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 963853888912908312) (lf 13624270987) (lf 13624270987)) (node (lf 15906218149) (lf 10469621788) (lf 15906218149) (lf 15906218149)) (node (lf 121510062301381) (lf 738675560435449868) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 738668406630514702) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 46731190509587) (lf 954857684640227372) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424645268) (lf 918844280247222312) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 129752774836256) (lf 134705007206597) (lf 134705007206597)) (node (lf 9408965512754617893054) (lf 7674584207470803320854) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13745439023113) (lf 1135019264605519939) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575901) (lf 9371846808334429126708) (lf 4362575901) (lf 4362575901)) (node (lf 1827019) (lf 135253084561476) (lf 1827019) (lf 1827019)) (node (lf 3326247) (lf 1071986461069115424) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 8707800060372300988486) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 8265105198911463276568) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 15033172046) (lf 4899528773) (lf 4899528773)) (node (lf 893029) (lf 8781532959386884407304) (lf 893029) (lf 893029))) (node (node (lf 11610988677) (lf 878307490923020316) (lf 11610988677) (lf 11610988677)) (node (lf 11745452199) (lf 10603528222) (lf 11745452199) (lf 11745452199)) (node (lf 61028197556239) (lf 1130494775464869902) (lf 61028197556239) (lf 61028197556239)) (node (lf 16443662515) (lf 1098968478561632270) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 954862082686738484) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617327796375) (lf 98967589650476) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 936838892849070116) (lf 119311441748119) (lf 119311441748119)) (node (lf 3449251) (lf 1107999867609415702) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007049) (lf 1144030862041055299) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091053) (lf 112162400469046) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1130533262801600592) (lf 6241820701) (lf 6241820701)) (node (lf 3424565) (lf 118759605174308) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 1099009166800699500) (lf 9597689991)) (node (lf 1035927981531652258) (lf 918820090991149084) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455598217) (lf 698136016694919176) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 6051198665889813790732) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593097067773902854) (lf 13087506460) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3691421747) (lf 105563719991326) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791076936) (lf 882786899080019988) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140204310421719) (lf 1071938082556870676) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30238650343447) (lf 918841539252813888) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565532897460) (lf 117659287601196) (lf 105565532897460) (lf 105565532897460)) (node (lf 9076798001593970114710) (lf 138005085208614) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 936839987327189024) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521677) (lf 17047249022) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114341567) (lf 7896107289032050409536) (lf 17114341567) (lf 17114341567)) (node (lf 6510338127) (lf 135255769178220) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 1098992669294198820) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1071964475802632260) (lf 1597573)) (node (lf 86441664369572614550798350) (lf 8264852997332330070040) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 1008916274136858696) (lf 1613893) (lf 1613893)) (node (lf 6510223393) (lf 738665108095631368) (lf 6510223393) (lf 6510223393))) (node (node (lf 13490004103) (lf 711652308504789016) (lf 13490004103) (lf 13490004103)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 1062934733338279944) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 882806691430170636) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 10603749406) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 138549069316126) (lf 134702322573461) (lf 134702322573461)) (node (lf 1531270608053633044) (lf 107756703186971) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1139548161054703836) (lf 747680004065984534) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 118208171532435) (lf 1144024264971190339) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564827) (lf 11677581358) (lf 1564827) (lf 1564827)) (node (lf 761883) (lf 1130517868833275972) (lf 761883) (lf 761883)) (node (lf 3473695) (lf 118760543928352) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1098987173883461700) (lf 1409392645)) (node (lf 53330676293657) (lf 8265006119719660945432) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172895966150788) (lf 1135019264605536332) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 972868788104249352) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932939) (lf 10201096216) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460010125) (lf 9298113862040845713436) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 1130511268005314572) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 891790796242812942) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801155093) (lf 11543273516) (lf 46732801155093) (lf 46732801155093)) (node (lf 1396149973036711958) (lf 1135019264605519912) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 9003002018649834406036) (lf 16509042715) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040481) (lf 8707610882799672016918) (lf 1040481) (lf 1040481))) (node (node (lf 1261025489527685140) (lf 123151745400899) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8389107765) (lf 8265096207105371308084) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 118760543928347) (lf 2056403) (lf 2056403)) (node (lf 3457325) (lf 16510779424) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 135254427353158) (lf 7231862348606289805445)) (node (lf 1026919682631049378) (lf 139648178307096) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4899528713) (lf 123159530176596) (lf 4899528713) (lf 4899528713)) (node (lf 7315693605) (lf 1107994369111670792) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758734477) (lf 89620667285532) (lf 13758734477) (lf 13758734477)) (node (lf 11745419407) (lf 783713201815928862) (lf 11745419407) (lf 11745419407)) (node (lf 100949364581849158054887438) (lf 1130511268139532302) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104664576213) (lf 8781713106670514438158) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117108525670533) (lf 12080144436) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 9371765739143089799212) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 1071946881670430756) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 1108016360284078102) (lf 3383707) (lf 3383707))) (node (node (lf 972878684850651272) (lf 1144031961552699459) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 1135007169977630774) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 129756868862060) (lf 15101305045) (lf 15101305045)) (node (lf 3359031) (lf 7674728330355460833316) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 1134992876326158364) (lf 22542605918217) (lf 22542605918217)) (node (lf 936859236700815496) (lf 85221278220296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911015) (lf 747674506507845644) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222795) (lf 89620801191966) (lf 11745222795) (lf 11745222795)) (node (lf 16308936883) (lf 900806792127774750) (lf 16308936883) (lf 16308936883)) (node (lf 15101206733) (lf 1062934734143586324) (lf 15101206733) (lf 15101206733)) (node (lf 140204310192311) (lf 7305649324896429572116) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47830836371475) (lf 963875879145463872) (lf 47830836371475) (lf 47830836371475)) (node (lf 105565532881048) (lf 138550008840236) (lf 105565532881048) (lf 105565532881048)) (node (lf 123709622509769) (lf 138001998348358) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162391) (lf 107764488110112) (lf 3162391) (lf 3162391))) (node (node (lf 85837127537679366701088780) (lf 702645107438092312) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12819226783) (lf 7822338327135587500096) (lf 12819226783) (lf 12819226783)) (node (lf 8523604055) (lf 135255903027227) (lf 8523604055) (lf 8523604055)) (node (lf 3547567) (lf 8781713118765142343716) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 134153707651142) (lf 1597575)) (node (lf 999903581552459926) (lf 900803493189976088) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 116561655005256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 891787497707929608) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 900803497552822404) (lf 783709902542848024) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90673421238057828838834188) (lf 7822320292945868685340) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 138005084962824) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 8707754992490189996044) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5570224147) (lf 98959536488483) (lf 5570224147) (lf 5570224147)) (node (lf 134702591025317) (lf 954862082686615592) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 108856349032475) (lf 119311307530389) (lf 119311307530389)) (node (lf 9335178535360133824700) (lf 118757322391574) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6715326495144419672198) (lf 954875276826345539) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056371) (lf 138550143057966) (lf 2056371) (lf 2056371)) (node (lf 1007699) (lf 138003206406212) (lf 1007699) (lf 1007699)) (node (lf 3277089) (lf 118761215098912) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 8781587035567761784900) (lf 4630683653)) (node (lf 417827) (lf 7822320290746845429784) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 117661435084876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 936849886690279432) (lf 1892515) (lf 1892515))) (node (node (lf 9887652997285959254020) (lf 711654507528044572) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 25841409253391) (lf 138548935098396) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132620) (lf 1062934733606715404) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017663206) (lf 135249459937294) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 86321931657363) (lf 963865983540813870) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107957911) (lf 639016) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 747687708499165220) (lf 1761367) (lf 1761367)) (node (lf 1024065) (lf 1062950677196406806) (lf 1024065) (lf 1024065))) (node (node (lf 101715094462613) (lf 1597518) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559221) (lf 138550545711156) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 1130533262130511942) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440943) (lf 7674593222366639472676) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 1108016363505303622) (lf 2617319431)) (node (lf 1368103) (lf 7526983236581629083676) (lf 1368103) (lf 1368103)) (node (lf 5436416009) (lf 9298167937122211463254) (lf 5436416009) (lf 5436416009)) (node (lf 15906676901) (lf 1071975467697684488) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 954848888547205148) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384938639) (lf 7379517371482252951582) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1062934733740933134) (lf 1712209) (lf 1712209)) (node (lf 139104664461493) (lf 675621310113693716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230220957885309074) (lf 954863182198366262) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925142) (lf 9371846803936382615596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 882796796832153638) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293449) (lf 891802890870751264) (lf 3293449) (lf 3293449))) (node (node (lf 1286299) (lf 15033983072) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 8265105215404137693238) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 16510550043) (lf 14832804045) (lf 14832804045)) (node (lf 3506487) (lf 7674737337554715590692) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 6715398554930970476572) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 138001058430984) (lf 5302231115) (lf 5302231115)) (node (lf 1108016365720617126) (lf 936825693675978764) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 783713206178758790) (lf 864777994370547742) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8929043885775664726162) (lf 9371846796239801221150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7718215763) (lf 747682760361295894) (lf 7718215763) (lf 7718215763)) (node (lf 1144050111280234678) (lf 936849887495585812) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 84023517438318590189256710) (lf 12885450816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516139) (lf 819750794927980590) (lf 516139) (lf 516139)) (node (lf 123709622493337) (lf 16846094520) (lf 123709622493337) (lf 123709622493337)) (node (lf 3408153) (lf 129754720993312) (lf 3408153) (lf 3408153))) (node (node (lf 846763051944411276) (lf 7526974227183351070744) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187619047702560) (lf 1144019866924728384) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8523603999) (lf 630578716770140168) (lf 8523603999) (lf 8523603999)) (node (lf 3260741) (lf 936849888703545382) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 8781587019075087368230) (lf 90119)) (node (lf 1302559) (lf 711652306692849688) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 139650862661696) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 972855593964519432) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740061028098481635332) (lf 3473791) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745452171) (lf 98966515908636) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 891797947497889800) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 828752500785184780) (lf 16040960235) (lf 16040960235))) (node (node (lf 1712271) (lf 89620801503262) (lf 1712271) (lf 1712271)) (node (lf 1387141674136125460) (lf 10603839518) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 14430134419) (lf 1062934734277804054) (lf 14430134419) (lf 14430134419)) (node (lf 2072827) (lf 8781532965983954173972) (lf 2072827) (lf 2072827))) (node (node (lf 87421443301511) (lf 109962102161480) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 7527172397661583638574) (lf 1564861) (lf 1564861)) (node (lf 977398781112287384) (lf 16846323896) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3440925) (lf 936856480001851424) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3244369) (lf 16510550200) (lf 1597587)) (node (lf 53328528793629) (lf 95667712540696) (lf 53328528793629) (lf 53328528793629)) (node (lf 125908377247941) (lf 9371909869724328706120) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 135249057284104) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 918841536568459288) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 112160655638556) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 85221546655756) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127393965) (lf 6051198666989325418510) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161207443) (lf 139646432993320) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 900825483422728232) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 14495776795) (lf 134704738771141) (lf 134704738771141)) (node (lf 1148555360443678910) (lf 828752501456273430) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7896026205551422750854) (lf 13691543628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 7822320306140008218676) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 134153572933700) (lf 2056413) (lf 2056413)) (node (lf 3211559) (lf 130856380121120) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 1108015263859441732) (lf 13221568645)) (node (lf 29140078370853) (lf 112160387203096) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035945575395639430) (lf 9372081008709192351820) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 7305793433487435923464) (lf 1990819) (lf 1990819))) (node (node (lf 13758472331) (lf 810737553593761820) (lf 13758472331) (lf 13758472331)) (node (lf 11142328842320922066958) (lf 918821190502776862) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 44535523106831) (lf 137998239006734) (lf 44535523106831) (lf 44535523106831)) (node (lf 1990771) (lf 7674584203072756809742) (lf 1990771) (lf 1990771))) (node (node (lf 86321931657349) (lf 1144009971319988270) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 17046683688) (lf 101717107859607) (lf 101717107859607)) (node (lf 1540282755446259734) (lf 891802896575283236) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 3219847) (lf 1098986071284809750) (lf 3219847) (lf 3219847))) (node (node (lf 101715094446217) (lf 14227767363) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058205) (lf 900819986267308086) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 138005219688518) (lf 6510321693) (lf 6510321693)) (node (lf 3326259) (lf 882806693040783396) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617434119) (lf 3482023) (lf 134156258050156) (lf 2617434119)) (node (lf 100617059360903) (lf 9371657643955939688476) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 139654889193596) (lf 114912455614601) (lf 114912455614601)) (node (lf 843847) (lf 8707502790911056789516) (lf 843847) (lf 843847))) (node (node (lf 25840603750407) (lf 1008913529384468508) (lf 25840603750407) (lf 25840603750407)) (node (lf 1581229) (lf 864777995108745246) (lf 1581229) (lf 1581229)) (node (lf 12396644407632502292552) (lf 85222083526676) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1103514964915290292) (lf 101165002129428) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 17044108140563) (lf 1135007169977540662) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107974297) (lf 116559775957036) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061571222) (lf 1130517866820010022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260685) (lf 135250936365088) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 16913031292) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 7527172407557188288576) (lf 12953575607) (lf 12953575607)) (node (lf 16980353181) (lf 134156257550444) (lf 16980353181) (lf 16980353181)) (node (lf 3473723) (lf 972891879727824932) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 1108015261846175782) (lf 1138821)) (node (lf 86440483642843358226989070) (lf 7526983234382605828120) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1630403) (lf 9298077857433082495048) (lf 1630403) (lf 1630403)) (node (lf 6510338081) (lf 828744803935240200) (lf 6510338081) (lf 6510338081))) (node (node (lf 9740205152083657170950) (lf 702645109250031640) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 24741897609229) (lf 7822284264148849655836) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 118756382826504) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 972867688861040652) (lf 16040943787) (lf 16040943787))) (node (node (lf 1712265) (lf 1008893184392585246) (lf 1712265) (lf 1712265)) (node (lf 134702591025331) (lf 9298122870339612098590) (lf 134702591025331) (lf 134702591025331)) (node (lf 1531274456545771588) (lf 91269867290656) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2072701) (lf 1099008061383475220) (lf 2072701) (lf 2072701))) (node (node (lf 118207768879239) (lf 13423108168) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056381) (lf 112161863598126) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 891820486613844036) (lf 761939) (lf 761939)) (node (lf 3359007) (lf 134153572483104) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3473749) (lf 7674737355146901635140) (lf 1409359877)) (node (lf 35736342732825) (lf 8264961083723387158552) (lf 35736342732825) (lf 35736342732825)) (node (lf 7822338331541218279556) (lf 139651399532616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 8707601867903835865096) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 1008895936929988632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684992653) (lf 7896161312436369653788) (lf 12684992653) (lf 12684992653)) (node (lf 130306155323589) (lf 1130494775330652172) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930401964) (lf 747675606019473422) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 46732801122323) (lf 963864884029186092) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 963880277192015912) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 129750627352608) (lf 134704470204565) (lf 134704470204565)) (node (lf 1040509) (lf 972867689532129302) (lf 1040509) (lf 1040509))) (node (node (lf 18143619768329) (lf 1144026463994478659) (lf 18143619768329) (lf 18143619768329)) (node (lf 8389140541) (lf 112162266251316) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 138005219672132) (lf 2056415) (lf 2056415)) (node (lf 3375405) (lf 134156257165344) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 8781587036667273412678) (lf 11074183301)) (node (lf 99517413499013) (lf 117657945423896) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 16912449614) (lf 40136939708425) (lf 40136939708425)) (node (lf 827461) (lf 7674737322161552801800) (lf 827461) (lf 827461))) (node (node (lf 13758472325) (lf 900805692213452828) (lf 13758472325) (lf 13758472325)) (node (lf 11745452175) (lf 6420241643651337650206) (lf 11745452175) (lf 11745452175)) (node (lf 61028197523471) (lf 101165472792590) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 1107975677816373262) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235077) (lf 963869282075697204) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968418983) (lf 8264961094718503436332) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881991) (lf 1130517866685792292) (lf 122610110881991) (lf 122610110881991)) (node (lf 3482023) (lf 135254426959894) (lf 3482023) (lf 3482023))) (node (node (lf 828746454143238280) (lf 14362001475) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091037) (lf 9298077847537477845046) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1130534362313244752) (lf 8389369933) (lf 8389369933)) (node (lf 3473717) (lf 1062950678135930916) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 1108016366055440492) (lf 10134560903)) (node (lf 1035923583015338118) (lf 954848888546983964) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 698139315229851656) (lf 119310502109321) (lf 119310502109321)) (node (lf 6912794663) (lf 1107966881589002252) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961593105863866925062) (lf 1134992876326379548) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 92487031301390908245950482) (lf 9298023791147809767454) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1513262256791060552) (lf 1130511268542185492) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204310421687) (lf 134150350962708) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47830836387863) (lf 105558351306816) (lf 47830836387863) (lf 47830836387863)) (node (lf 864792845495992472) (lf 9298122878036193493036) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509781) (lf 107764488822852) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260687) (lf 118758396182560) (lf 3260687) (lf 3260687))) (node (node (lf 33537050976269) (lf 1144052852273938499) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819292335) (lf 109964048269376) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 135255768916076) (lf 8523620447) (lf 8523620447)) (node (lf 3375425) (lf 1107999868548939812) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 135253085061188) (lf 1138823)) (node (lf 86441664369572064459407374) (lf 86871619387416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412161093) (lf 13422411848) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600452128) (lf 747672307484590088) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10268778629) (lf 878288798956634136) (lf 10268778629) (lf 10268778629)) (node (lf 11068316684945203691532) (lf 9298023790048298139676) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939109294114947140) (lf 1130533257969762312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 936849886958714892) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3422724115) (lf 13087522846) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447589) (lf 139648580960286) (lf 103916265447589) (lf 103916265447589)) (node (lf 1531274456545656852) (lf 107762541953056) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1139548161054703804) (lf 101165136347158) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 100615985488007) (lf 112161125417036) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056383) (lf 116559910174766) (lf 2056383) (lf 2056383)) (node (lf 778323) (lf 118760409694235) (lf 778323) (lf 778323)) (node (lf 3490079) (lf 1062958370958917664) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 1107994373138202692) (lf 2483134469)) (node (lf 10625756950164884652056) (lf 105563317338136) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1630279) (lf 116561923440716) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 8707610875103090622472) (lf 1925351) (lf 1925351))) (node (node (lf 42334217674763) (lf 13087473688) (lf 42334217674763) (lf 42334217674763)) (node (lf 130303739076749) (lf 117658213859356) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 1130512367516958732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503584176538450182222) (lf 936826793187606542) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46732801187861) (lf 13087637548) (lf 46732801187861) (lf 46732801187861)) (node (lf 1396146124410372118) (lf 1144026463994478632) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 9002984002601856041108) (lf 16510050336) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040449) (lf 1098969578610147350) (lf 1040449) (lf 1040449))) (node (node (lf 1261021641035644936) (lf 639011) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4094009373) (lf 116560312827956) (lf 4094009373) (lf 4094009373)) (node (lf 1728667) (lf 118760544624710) (lf 1728667) (lf 1728667)) (node (lf 3506477) (lf 828753601907441700) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1105927) (lf 3178857) (lf 8781713137456840015942) (lf 1105927)) (node (lf 1026915284114751620) (lf 711654505716105244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 138552693194836) (lf 5436416069) (lf 5436416069)) (node (lf 6778560549) (lf 972891877848776712) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 85767142006812) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 95668115193886) (lf 16040452263) (lf 16040452263)) (node (lf 100949364644900102929465358) (lf 891797947900542990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664576181) (lf 1099008060980822030) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117110136348821) (lf 13087703092) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968320663) (lf 7379562415175108132908) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 135250937339940) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 747687700647411744) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 15033172003) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 1144014369366589494) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 138004682965102) (lf 15101305037) (lf 15101305037)) (node (lf 3408183) (lf 972885282657959972) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 2751782949) (lf 1144000075715117084) (lf 2751782949) (lf 2751782949)) (node (lf 972891882211819656) (lf 738675560167014408) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577781959) (lf 101164465258508) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480967) (lf 107212987236382) (lf 10671480967) (lf 10671480967)) (node (lf 12282388627) (lf 7896107270340352737310) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 138005085061140) (lf 15101206729) (lf 15101206729)) (node (lf 135805189939383) (lf 7674584206371291693076) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832446984211) (lf 1008911876090257472) (lf 47832446984211) (lf 47832446984211)) (node (lf 516157) (lf 139649520484396) (lf 516157) (lf 516157)) (node (lf 123709622509721) (lf 114361558589520) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211543) (lf 108863999754272) (lf 3211543) (lf 3211543))) (node (node (lf 85837127663781805736280084) (lf 6641530511643681980440) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325167) (lf 112163071557696) (lf 17114325167) (lf 17114325167)) (node (lf 6376054815) (lf 135255903395950) (lf 6376054815) (lf 6376054815)) (node (lf 3178821) (lf 1108015261711958052) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1062963873617641552) (lf 1204363)) (node (lf 999903581552459918) (lf 10200875032) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 9298113886230101524552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709958095064) (lf 936823494652723208) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1138699) (lf 819738699561877528) (lf 1138699) (lf 1138699)) (node (lf 11068532865973856010252) (lf 8265042150715703230492) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939107644646129676) (lf 135250333204488) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 1107994369380106252) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 109955995164712) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 12080021544) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 108862053597216) (lf 134704470319301) (lf 134704470319301)) (node (lf 2089087) (lf 1062931982679539734) (lf 2089087) (lf 2089087))) (node (node (lf 7895918115861830975622) (lf 954875284275494988) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1400987) (lf 139649654702126) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 1062957274601717828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178789) (lf 1062963868517138464) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 1062968272469459012) (lf 4630814725)) (node (lf 1351843) (lf 7896107267041817853976) (lf 1351843) (lf 1351843)) (node (lf 1035945575462789314) (lf 9298122895628379537484) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990891) (lf 118759604944904) (lf 1990891) (lf 1990891))) (node (node (lf 9887797112474035109892) (lf 878288799225069596) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 34637770711055) (lf 139648446742556) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854107422429315212) (lf 1130533258238197772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983726) (lf 6125057700878335901710) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516071190675) (lf 1008901980485607470) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669491) (lf 14227767336) (lf 135802102669491) (lf 135802102669491)) (node (lf 1540282755446358086) (lf 747687706351681572) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 8389402689) (lf 1071957876451164182) (lf 8389402689) (lf 8389402689))) (node (node (lf 119307280507029) (lf 138546787237955) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559213) (lf 139650057355316) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 1071965573368102982) (lf 1810525) (lf 1810525)) (node (lf 3457327) (lf 972868789983297572) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 1071975472529522768) (lf 4764803079)) (node (lf 30239724216359) (lf 711654508266242076) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614661) (lf 138552827412566) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 8781713103371979554824) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 954870333855924252) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959233624260750) (lf 8264961087021922041886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523156041) (lf 1071941932995690510) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104664330421) (lf 6051207677487115059220) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230218758660702340) (lf 963870381587324982) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 112161729380396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 1130511269750145062) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 936838887815544864) (lf 3326217) (lf 3326217))) (node (node (lf 1302683) (lf 1135030259721961539) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 117659958689846) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 16510550139) (lf 16980353237) (lf 16980353237)) (node (lf 3522871) (lf 972886382169604132) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 95667980976156) (lf 3154485291) (lf 3154485291)) (node (lf 5302214667) (lf 882780298318929928) (lf 5302214667) (lf 5302214667)) (node (lf 843817) (lf 1062926485121400844) (lf 843817) (lf 843817))) (node (node (lf 9597722761) (lf 878307491057238046) (lf 9597722761) (lf 9597722761)) (node (lf 1482805) (lf 918821190637289502) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 138001058545686) (lf 14430150867) (lf 14430150867)) (node (lf 1112522164304265398) (lf 118759605043220) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 84023517546404981246148614) (lf 13087801408) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1007679) (lf 100067235512366) (lf 1007679) (lf 1007679)) (node (lf 119311307448473) (lf 129754721378412) (lf 119311307448473) (lf 119311307448473)) (node (lf 3424537) (lf 130854232637472) (lf 3424537) (lf 3424537))) (node (node (lf 990878240020267148) (lf 702645109988229144) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575609) (lf 116561118134336) (lf 12953575609) (lf 12953575609)) (node (lf 15101321431) (lf 828739306377019400) (lf 15101321431) (lf 15101321431)) (node (lf 3293509) (lf 1062950678270148646) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p33671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215431547138d521ab4389913aa39b14bc18f86e6a3973bdc048c1b11ebd023e34386ac8003023c0008090a3930d2413851c7880a00cc20f51c58d0e1b0287cc1bd21f115ae2b586a8a3871e143c8515785120e923fcd1570ff1470611d866f04c5027e0bd800b040e027c07280fd1d8d46fe1208270a37b0fe48ddc609043946e6006801d0cbe149c21951b78a52056a157c2af05460e928dad0c3100946ce0068019236314ac18f815e8aa31bf437f8671094115362a8854d0b7946be8a288568ad718fc37045698ad216ac2b551ad80fe43728a5c65f0a4e452a842c40d210946760d78f5e82fb101c21e817d233a20228d5c84b0eb946a60e1806f01390d8633b807308890d7e1af839106c1469e030820902f9467e11d919ea34b21a43b651a3802200340ce51a1801a067a8cfc66900ce098a21fc40f087d46764328778865b01e42214329865a0e24194519b8baa46662ff861ca18301fc86051978316181c2b351958aa610fa0d2c5a70b420fcc39441a1834a00640d051939c3209ec7ac5191847e012c129518f823e0562375c5d50dcb15ec30e46b18dd618c437246af8d6218bc357518d871e0e1c395518b89e2175c260518990f21ed643387b4a30f09fc16451858cc6096a8c1c6c90dc5087e1c683870c06087a8c0c345067e0e92139c3f107ea09ca8bfc3ef06b145f608f819ea2f70fac20151798fda2172125c239006e0a541254701823e057a37ec6fd0c721c0284fc1df213e16f2445c67904e5189620685d50bae10d2311c6250b42188a3f5c88b070a1fd43f547d990d61f628bbc40d0cbe10d42f0852f20e5080e0ee8202a2eb180c30e51738a021b4a8b8c243050600a28a9c05f22a545be15d86c0a2db19bc8b4516b8cea1b028b4c4070875459e2068431001e12128b2c40700d610f28b1c2f1074945861958374a2bf01440ad515d8d8a1d5a8adc1270a9a14228acc08b0f431e848abc86f0eb145568a28824a2a7101c21d808b22a3200c4368756a29f143c8a6c877105b21ac416514b881a11bc02384328d9f192438586cf0b7945263408b2aa28f287c3408a40883b101420e514590da200a8a1c5a90b7612e28a0cbef15f208a45204ee18472092a639c1b1035e3b82637cce518e606ac6374ce5836206bc67246cb8e161b2a89fc30f074944f6202864f08ae107289dc2a507491b2e36585bca2731b7c38c5137823e056a89ac21d07f20fd4361513388fa170c24c51318c120fe4395508787e2421a897c5dd084212e2896c7090c0a1bd4394512b83b60f740b68212a253076c1f080e90429449e36d86d50c9108760ef821ca24b1c241f686010e5219c41e185d90e361a1c0b144a18c02448a24dc49b0b221282891c70922430fb4395511f8a8644763a68792a23716a42d0821ea2331cbc6325117980631943998c62a22b178c38d41638e0e1c6438d86c90cb219220aec15d0022058a889c009000a124405f5111847e0114330831d04b1443e028842e8e8f002c3a38744a21b1a34242444780fa111a3bfc86b0efd111e20785610cee111a885c3f70e594426328824aa20f090488350eb881e43aa883c34704e114b61f987268a3f147c29685bca20b0d5c87751038d920d2c37f51018bba12f287fc2f106b543f6028815ea1f7007c0cf50f9823e068a396c7090e5943b620790eca1ef103411f8053005143d627f85bc90c721b44314cdf99c2337c2de50f38cc6014c21847ff90961ffa878c86f0f4143be36486fea1db15542328440a1d715542328444a1d304841d242d3805202be0f180ae859b0b4c16683a4827704ec20f50e7881e1102872c40f0885437620790dc96c317c42fd8b60a1ab007c0d3478fa1aa1e3a871c4d321071d3c3ca481fa106207a870c6870d79437e38482730cea19e439650dd8cf6110a86dc67904e1436608f819ca1af0f2c100481990324356440884c82ab05540a28028829f05040a780288403178410050d38bba14ca868c40f088d433e207867b088d42ee0ee90baa19b090433d8272a197175c27884b8a1731fec3b2c8690ec91ff60ee90b88ee7220440c413b82761ff4432877290bf21a442f50c98d921b823e9c5d709711d4e3a987d2a18f17641e490c58e0e1c6a861c86f0ff1430633d82709067220441950bf8f0a213a3a7c74f103d1ec643a87b09077214c41d474d8e9a20da85ec83b10a61f7240ec7d910d62072859c1dd216542ee2f290b98782080a85bc7cd10d61e1a859c5e721651c9e3848726a16b1fe44378858a1670f3c10150b18d0e1aaa857c62d0df542b6316862f0d7942ae3a8887aa1530d8c1cc82dea14f090c12283a4a14b038416f50a387aa422a850c7f10f0b21d43c2509f824e08723e5c8750f95427620884130b79426e1768306a1331b24372509789f6144a84ac4fb0a85036e06d824f0571424e178909185020f141d2508f83b2174c0fb508d878e052483947558eaa20cc2a1508b85da0cd2844c15103a9421e0ef81890439421632f84328d8b21b43d246c38d8618dc36247c38ea61f0a841c867110d420616488870f7f219c3df47b991021ee283fc11f005141f60ef821ea0f713fc29a487390ea21ca83cc7ef20ef22043c7487f91121e5e42987968f17220443f47518ea21e2a100c1dd0296080283ac63f0c6e077c10e818b03121bfa839c1dd0401) (ReplayFast.packedGroup 6 0x3fb238dcd4f1fda1b2418f91db06ea42640ae86590802179c38d47458cb6474a21dc3ef21250d1642987e8867f0824076409f813e3f9a168c0712141027e04f8fcb1fde0b447f643198fda1eb2168c0050392010c295831f0d9246c40ae909923b6009c01283cf0bce18b4317816282fb168c2b1417b87e20dca09dc33b074903960f380be813f3f740028fe7013e11347ea914b1fd9027e7e58fe704e23ef477b8fdd02763cb47f68005039a199c6a78d4d013e0394197825f06e20dcc18c830f07fe0e940bd91eb1fd505ee1688a2681cb00148a58fd5007a04540e6823b0cce101c7f78a31067e0d140be82650f4e1eb43d4886f0fda21943a2880b0ef2002c21d817b01ca48020bec00502fa3fac160920082fb00147f781cd1a9e3534338876d06ea10040be476d9fde19c46a78d4d063205f61d2868f22dd027e002914b1faa00f408a81cd0cce353c7f7809f1ebe1db40be820924011db6197853d02f243bc37e8a070ce244c204fc00522963f543278667013e1a0a09dcfed1dee00147f381cd1a9a04ec3b6832f06e20dcc1de8f5f02123a340fe8fef03ce155c500476d8eda00140e68a30827700147f383571faa00f4327806f039a101c29e8775065e0dc41b981a31fde0bfc08986c90aa21614285813a8eeb00147f381cd14621db61a58fee813f08ec3338407000a216442b886f10da1d143ba87a51006002c0bd82650876038c15d809f00da3b1a1abc04708de46a2138cfcb000a01c48ca41398ce21a1c32440f184820d5c86d4091a35e1a0a002ce2b1f96001402f92111fb9001609c8e2b1f9609e47de90c11fce024477b8fdd0cce101c715845521f214f421e880710d21db409c82791f7a09047e581cb000a3cb41a3807b220e43641358675040e0aec16a8feb1d8e133c07840059c5646747ee8667080e38ac22a90f90a7a10f440488650ef2200c4368757027209e47de827100ee3b1c0448005239109c67ee8667080e38ac22a90f90a7a10f440488650ef2201c434876d027209e47de82412396000c002817f065e09c4135867505760b547f58ec7099e03ba048ce2b005e02448e5cfdd0cce101c715845521f214f48a8843ca393469c7af50f99c563f7422a813904f23ef41208fcb23920d1c03d90f904e209ac77b867505aa485c0178feb1d8e200c40384cf10da21a43ab876d239606a404451cb9c5604e413c8fbd00f609047e5834704d60b5476382bb0342081c07851c99fce3cb48e58ef71f9647240e591b31fd947e612083490cf209b28e6c24104e209bc19d82cca39738ac7ee802f035a3fbc7158455027209e47de82411f960d2433c826d22a2485a8e4ce2b027209e47de8fcb232b42847f75151900621b43ab8088a14309048e441399c5604e47f384551fba116c7ea84491fde10347f4c677232920ae43a882a8ee342841fe413982723f9a3aec07d219d098e36585bd024e142209cc263242604e2131c1391c563f2c9088fef04c604e48e68f2d00fa3f2c715834b0ee23fa2131c1390eba45444258fbd0f5608ec33491cb04c5107e202841ea39b38ac8e6919d1fd1473609c875d10961eac8a88fbd233e472e7f7832f0cee47f28a8cfcb0272430612090c106923fba7f4c0011c552b2e11d8262827304e456585571fdd2b2e7968e2b1fba04e429e919d15950b3e34582ce9597199c2038e2b00be454421e4ac987920e9209cc1391fdd21761a3837282733f2c09c834b16723f2c8ee834b0dfa18241fc8d4f0e551dc687c91ca82733f747e58ac91f7a3cb4715919d1e5a04e47e58e2b00be0234019802f239a3f5209cc23b1c56017c33384070eb21d7c3ae91f910de1fb44258771101621743d5843d233e0984197817702f22ce47e586fd0cce38ac6a78d4d1fd60b0476386830c9619343278fed1fd23f5436490ef23b6149c31e86371dee1b9c1679131005e0bfc18c830f02720e945038ac507da16047af8ac304662b2a59cc67123f92b267968fdd1a9a09041a486790dfa09c413683f700ee0b5c7638feb099e2ce4591817904322b2290cc6712389222e03d824106ae222a90bc2d505ae3b1c8fa8feaa41f0904907521180ba48441208fbca42b14fc41bc59f106e21ac42152138aa63fba908c05d00b63ef4796920f868e4302906c0a90b79482e03c90d0a39b3bdc7f686c90cbe47328e4c679239145e63af91790d0548268bc875ea3fb43bc7f641c7838e47f22acc55f0ab1147628e85bca40f103c03e85610889110e207807308854816207807f0885480e103819ea4030414763476990da1da28eec1c523b947fe0e491fd808602728fdc6010c4147de004817a8fc322043f08384944b28348fb8a24a3f319bc203875f0eba1fb4425880b0f5610f40b991c0a3cf133c8f391f4a3ef0fd410c51f58cd6133c8b451f38c7e1b0229dc241218114de29b85a30a7547c62ea91ef8c0618828f6cef703563d7a219c40d086547ae0358109020a3a3476380a1099e47a6160916923cf03bc8f2d1a5100d478e2f081fea3c318bc36051df90da1dd28e9c40d009a474a8eec557069606828edc31f0a561b9a34cc6850d31476636883a4a3af04540bf51d58c7618f401451d3896a10c22acc5590b790b3e16782a501560a2a8e8c1bd06e145468a8800086ab0d3c1aa83a4a39f175c89dc4bd10ab16b4310462b90de)) (q (ReplayFast.packedGroup 6 0x24c1694175800a046454d8803039206a43b391070ed610143b78061014200e42488175098e3bd48948115017e1d843b2800b0ff618a420e4175880a01846098985130e262c04b809305a62bd410481751eba002c3a587f7101607ba3b5c76f00c23a247798f5b1fa6028408a80350412101c26380ed0ed626143a34c15982a43ba76fc0611d123d6c7e980a10cce0824263879da2d24794076476f9ce23cac7948edf014200e424884c700ca02fc3b08765228a1fec0f74767a1f2441c8b780610ece112c2638e891de63d6c050803503ce0824076876b0ede1d8c3ce80bf09ca08da3b3c0611fa63a2c7ae9129007212440508209017e1d843b387690f3a03b42718236a2df3cac2258f289007200c764516d8bba456e29985b3097144ce2d6861c8edb00e487786670ed94486038886aa1bf39c47958f290cce131c03280390eda43ba401d107000a2a6c08c8f2f00c23f7c2638802a153209c3fd48039fae3a3c7b0833f0072200c8774a9b953642a47648a9b9536011c2068119000a441c86f81c9039a3f24263898701264484169c21b0b560b4a76fce711dbe3c4a86fd1070c46437a898c603043544a67458f5d03ce3bd286fc00515363f7c26390df1ec13b7e0f38ede867f3a3c79780a1067d44863138af4a10b14bc842510780e6439a169c21904360e441c985ad02520b4a793c60904412a6e0028f2700e62a6a854c1cd1d813c9e00290e71535352e6a38d4b0b792a6e43681cd220d2a661f790a890df3c941048f568c4f3c9c1048f5883e3124420e41ef883a189c8b44119a242011c008806f000a44a48989133033e068c1f88a9b023203c40f78ec510d621ba0f7c4c71fc9046610380430082011c0158005022e39947618ea7092241f475685a10b5a079c0ff84b91531045e26384c3099235146a48e8b1fa63bd47dd80a1080a43bc11d80630fee1fec00587690eca046408b911301d607c40f782bd057e0d1254dd13300de448400881a3033e0fc40028047008244a40218a9b1475305600587f69537001483e85a10b5a180c0ff84b9182a2a6c60582311eb612447395139900603b2899c097224144a60379128a26301bc873512da16a4422894d0e7224b114422b8fd2a24301bc04e91a9223707047e65115a212193c01e88592186107a887d0f31fcd44363339168a213193c341510788a23f2287cc4571d8543ce8aa84eca1df124489e4fe1890e12442498fd31fc243b632d8430a1bf185460a4a35818600a2501c60320f922062ed83c7040521d62ed81fe90df131c2628eca90db11447ef486b85ae21a633a826e90cf182c2c44865946a28541128a0290a728141198a36909719ec22247138cb21c4a131d09d04c5212612090de813f103404f4847839646c2422c2392211210e38391389043449425047f589c244ca0fbc1d903ed083e0ed820e842b076c10a47118e061c42124c2390491093611c824c83f307640fc41fb83b207ea0f9c1d903e507d60ec81f48837101420d421783b6085a109c1db042508460ed821084cb08ec132443d880e10f2130c23b04c11c8638287208fbf1fd43ef47998fea1e623c6c7f50f191e063fa87808fcb214c3f2481590a620823f6c85310291d0e3f687428e971fb43a5475f8fda1d7a3a4c84b0e91204e43388128f9b21ac3e647e390ea1f8a3e2c8750f89203e43a880e8fcf22043f347d591021f523cec8650f39209e43488268f3721a43cd476390de1d8a005c86d0015167e424859e9083210c2cf483f908a167a3f3c83f0b3d1f96423859e8fc721042cf43858fca0e123e3c7e707091f163f1838485df1f1417747438f8e0bba005c74300151d263a4800a8e971d2c00550eb8cde01ac2639168a1b707748f150cd8ce610fa860c06523e942660e591b2a12715bc8cd4fef80d64702196c40f065909ce12082729fdb08fc8c246558e1645ca125c65504953fae209915a9fcf01ac8b64fdd8c0246327eac41122193f2e38391149f7b17ec8944f5f881a443a796c3eb22353bde03e90ec9d8f01ec8834e8d80fa43aa094c1e102511b4e38586d28517090c14547258e121c92394c7090e511cae384872a84df0904137426d848209b2242c411090907f60ee81fc83ff07740ff420583ba081212dc23f04b5096611f825884ab08fc12a4257847e095a135c24104d510be206842e886b103421a46918e1a1a4238cc7070e311c5e38387168e2b1c1c38a4445881e111217ec24505f91426209850884a708fc129421b83be086a110c1df044108660ef82188e3b1c1c38e4431881a10c2216c40d085903c603d80f09c5719dc90342cf84860b3a6a7c3f3225935363849130967301fc8664271881a43ca04fc4b1086100160028fdd013e01ac1388fbc901300a431d826e888313fc2b14067830200a2002c00500ce01bc2078fe708d21102401c7690fed11062aa84408fd303cc01440678fd200147f3806700e23cb403487ad1fb91fa60028fe700ce01c404f87ad8cf61ea623490e480cf3cb47de80671fcd0d162cf8385068a211a38dc67721c9019e00280670e351e9603987798ce6439238dc09f1fde0d86234840f0aa60d8204fcfe71f961c6c04f81a91fde353c2ab834b23ba1bf41b98609167244823bac6870d511c6e04f8f2d0e3647b23b6d1b522d11c6e7f3809f03523f2c7f7871b0a56) (ReplayFast.packedGroup 6 0xad618b82b4812302448b44a1d905a2102437c66104b121a631690e490cf035425d476982a241ea075c18502510186030876923be47dc07548478b56187215ac2b504a51ea68d38fb08e9712c4832443ba37e09bc12c843b04ad1476331825881df043c832874b0a3a403c890906f00e2041476c87a920b6019486084cf100a201c86191a5104e042475180a1021e419407782bb04de18b450684eb208e121c023843108de41a23f4c66304ad1ea628e900f0cf601c43d490688a3b147483445258556095a28ec51d020a3b64292846f08d211c4823905b20ca43ac40290c3141a042475147ab849a3fda292c51d0a4a3c44087810920ca3ec47519029039a1eac0d58f5323520d5c022904709763fdc248827716591eae7888fb11d46079c50e89fb04ee07f47fb83cb078e1dbe02282528a3b14743a5d06908ae411c8a590708a4b010c83481c90a4a416c03984690139149683481051db20194087810920ca3ec475184c708a21d2c80791210a4a4304837474ba0d2043c8328451020a3b6426381091d463ec403290eb0a4b028440288072186469407682091ea60d5c50690468a3b043c83244ed82920f1c2f2907289d3283485c80c089cf11242309109208d1326334827904c113063eb8334897712ec2d284c08987199c2289169100e451441388570edd11ce08f87e922f90b7616e886885a344b450642a78a4a147201ac6792209002e00580351d820b4476740a7854e1a2c053441b823e43f21a2c2f106450be633c826e822f0be432a41138512192201ac345022e073408c846f00160b440028113098e01c4224886b02123f6c7fc8e930c9e43042488034822f002c08b83458232044c7e6846f000a112403284c7021228b219fd1b521810c66297843484cb18dc35441138016044c7e482d11fc905d634780a7814e0a2a08bc2d11fe5044e0058071219d002e005811908920014764846f1d8604247568e65141a12443fd88270c2a13ba01ac807104e2014861841b09ce142c305858480170464002800b006a131c032809b02263efc437846f1f722bd40848e848227019400284c7023211248758807234a044c08c846f089200148758807104e469440290c300ca131c21b81170c9e28340848e711ce608240ba411b891e44f208bcf2902123b7a089cf6102120cfa01ac00b02320014274811300c600d42348d451a923d7479582650986132408b820900c6046a132cf2b1eba08240028af5022f042474540359ec23f7c797820900e628940848af51d1d002e08c8449000a0d14084800b098e019408b80350eda3a1201ac119086e10542398065000a131c203806f0212112433790eb100a201c40590c3234a209c18c80350c9e05d60768003083e142c2c2860b09d9045e08b8fbf08de3ee208bc065098e101c0378109089208ec33790eb100a201c40591a50632045c2378e89006a099208bc74b1f99002e00581139f7611a47df400b89d2101420a834500de08ec031886708d23a2c33480a10072002c0ba87ab0226045c7e48043108e3f8a433c06304763a3c7ef8a25001513a6274846910cd13a67ef84631fad0d160e1911a84cb028407641eb9fce455427440e5807a028424880e4823b0fcc1d24035a186018c11d8207033e06848be8113065e09940718747006a3a2401e8e6c806b283401a8ef28237028450681750fee1fec08e811b0ed21d940759113057e0af40f581ed068905d62028063047605d257ac0a1227228323a5c06f0382042474780a101da081c0cf917d02263be401a874a95bb176438a47ab80c608ec10380e9033e0684089832f0e921eac1324ac58716080a54dc33d0345289626590d10ce63fc2005c4050142283401c800b0fed21b633990d080171da400580ed0226480a433c46f1fa51dae1fc86278c1241f20e3c5d7096d05d60508039182904660e3862700e2212c436817502320014433809d0056011c02080430ed6289251dd15509d528b6743876d1f8d28967e98e8b141a124405087fb0eca44a405f4a0d807243ba433c07110960274023804121bd1dae263876b147520964128af702da2f22412c17302de2b723b5cc1302e605bc5e3876b15e9189e31381c782323aac0ba8ead1d82451c0d58ea71d92071c84c8ecc8f3b14a4219462782ea441c4368119000a189c2638f2b1a8e3eec7ae82090f3a3f2441281ab1dea3f7c0e390991fc520965068a250432097c1f88a2c8f3b2a6c3b58ac48c4f05d4084910710da04640028b2100c22094313886f1d0a199c050879c8c4f001408c817510da441c5908109104a28ec03090eb100e4694313886701da02847398e8f035639b40e390991d21219e436816f1825189e030862701da0284743482580c23d747458209014228ec07681ab0ed23bd47ef882500863f8443384e8964305d4084910710da04640028f2b1e4a3c4c738806521d6028440391a5104e03b4520822b09d91dbe2758683090e1dba562ca1d165e05bc5624a9b943a2cbc0b98b2093170e1c1b1486da20e00144369125229611447f1498780e20272436c005220e21b24c2c3c120e5200e1f582188edf192c218476b87e208623b3c2f3025118a65c8817916f905d6084817483df0bdc09441759006073476081191536200c0e4800503521d9c883876f02ea3a2c73984c70412261c4c58af5012e))) (q (q (ReplayFast.packedGroup 6 0x19a402c87590eae43c43628845049a132456582ed07620af415f80038fc21ebc14d4001813e403c32580511e5241a433485291e263a8c0778e631db201643318df10f3a10cc24384b120b6112483290eb098e201c405915303d646943af800301da00041158fb09e53027c792d00f01de09e47314f138c960144789908520e13c4e04f900f01de398c13c8ed908922bdc3ab914520d211ac230906521d6416a77cc63923e5192e32590289dbf012c12b47a98cc6014c12b464b9e2241a404f900f0cd203bc7318279005e3b6402c87a9011646ac42d9109208e1a0c32586511fee3b7c838475d8cc61d72746d0bd0a851ea60778e63005e016402b844908ba1154832905b0ce63a3421f8f530a7a04540d680870eae477c3d4491d8c0e41f221dc6cd05f901861048060825b198c029843a817b430c0778e63005a2df43b1825504b20a3402980bd208e1014327841f026e04b448e87469deb29242708a509de720d429f4ead809a10ba3cec4610f3937c6331805308690ad60548fd4813f0ad404f4b2f854228b6347828a856b015c16b867523c2015c16b867504de003413680ef1cc637c46f6827b20523fdc1a0833b165d027e02b86751db203bc731809f056a112422a920520b50ad60778e6300b22bdc75182b51fee00c404542b59be237b402582b48cdb00cc046409f80ae0b5c33a8df11bda027c7fb826f04da003436186c107e618bc347825704b20aa48b1409f813e40a2261c63f0c5e1b9a04fc75921e203bc7318031108a0a3402b82d70cea37c46f6826d06820cec36082e90d1e10041d2405780ae19b47a984c3013e3a8c8378665145a03bc731885b23562bdc76c80751d5a03bc7318a2d013e3a8c261885b23563b2202bd06f145a130c02b8ff70ca219943414ec9805a022a57bc02d15eb016404544e7823e0c6c0af4057a0d2015c8d5885b0986027c751906f0cca28b40778e6322121a0c76490470c964194029907115ee149c82d84e70865015e3368f530986027c751906f0cca28b40778e6315ea015c756c05d00be403c82d8ead20ca0b4482390690aaa11844254ead8cf63a348344af5898603bc731809f1d4600b4516808a8cdb130c0778e63013e3a8c0168a2d00b62bd48148ead1fee1d64861809f1d4619b48328a0d208e014c0778e6320de28b4261805b1d8641c43258ecc8cdb19b48344edf80a63b32767c04f064221ba766c31d04b13b26261906f0cca28b434191090c96411c838846b0a4e1d7602984328cdb1d5c8a286c501de398c02d84c3013e3a8c516906f020e3b64860866d20b6403c3ae846521b92bd657a808c9d8700b43328eaa9d5b19440778e6300b6130c04f8ea3005a41bc3328a2d1d5745e404544c39d56130c7a94eab81de398c22e906508aa416c77b90688987027c75180ef1cc600b4516805b09862bd404344c381de398c22d904720d2115482d845d20ca11246f88ded0eae1b143ae8eab0986040c25190e50c5a18dc8b344c3895a1484261842c8ebb41bc0778e6300fe01e43ae4eab81de398c22a905b0892439a3aed00f1d263b62081c54f0a9216f204fc0ef1cc6040c22e845508b6419482d9047013e130e32f907082073aac7fb865120de1994516810322f2130a081c10320b603bc731805b00ba3d4c80790690aaa1d72261c4c3145a03bc0458e629d57130c51680ef1cc6040476c8059011604047558ed8979303bc5e48e629d5703bc7318059009641bc3ab86c51d56403c749c2c10991130e0778e630066411c0188ff7005e3c4401584c320e1027e22f809e8987198c2978321086a035412d4103a0de199451680ef1cc610dc02f810322d2454c403802b006200cc01788271fee411c7888e930cc6419427584c3090e11dc838852b0869040e26784c51db2040c8324eab9be237b415ac2b520513a9e2948f5e9d2703bc731803100663fdc8238663013e11ac83440918cca13140484e9180a2421204fc04d013d3a3e20f841d0b9213ec24e8e8b902620fa744c31b04b1351632b841c8cdb19b40168d4483e3195c0f84e878cd62bde0168af69d0b12043484e7185e20d72736c8010ebe022a732c66d04c135262ec90c49a8b0b04045915d04c12bde2629152945b41bc57b8a2c979306c47d84af7801a03bc731827904f6403c8148ff700a6013c02590471e223a8c22d8bc920b6017c57b8f53068e09ac15d82d51db202848f34af781de398c0d68af6979303bc731827b1fee40a413c900f1be237b433d91cd05520c5c12a8b7d8cc241c2516d06f01de398c6f88ded145a3a8c5be8d451fee09e422a900f20522f2482d4d4581de09ec7314b7d81de398c5be81a9005a37c46f6827904f6403c8148ff7182a006403f807b00ee416c7a98ed9035a02848608f11100a0c6c3b1825302b20a340f280bc982b2f1c8e6862d04b2095c18682a1059a0e941a0826a96fb03bc7318df11bda2df482d827904f6403c8148ff7179301fc33d91cd178f0aa418b8252972319ec1374b7d81de398c57bcaf720ca2c840838ed8965f096412b8317165b0a841d24b21805a289257bc66b00be00b4262915122d1289602c8a24945b03bc7318a2d04f63fda57ac1af1f6128b60778e63205228b413c900e945b37c46f682b5856a0aac12b91910c5a18bc18691cd059a005c136828b06820e92512d1512181) (ReplayFast.packedGroup 6 0x1bec1ef870505ca1a1c344870709ee17d43c587c91f7638145d48b5b17163ee41d882ed04fe3f4e6fa87eb8fd61c82702cddd1c093eee5b18bb107620bb418282471679377635a843920b91e2e2fa827d05220f0c2ec8719218a196427a86ad0c6e18fc320864310421bec1ef82e509ee1a24383878b0e423ee46ee8e059b862e526eec5f507be1e2c39087050d6a2d8c5d8827f07620bb43f081d71bba18647024fb9982e1ad45c54dc38872370c702861920a9381630f881d8a3616f220ac4390a8d0a4627a8291082a310c3a8c72f188911ee2ed8984882b0a4440e847b08fa38145de8c67082a3d7455e441584fa2f8c1ef8705076213dc26e81e50ba202ec3a88c570baa3eec24c84151f721e0c0fd812b0262294c2be85330b56187a7dcc1d904fa2f8c1ef870507620bb47dc4fbb83b20ec413e8be305da20347dcc7e104fe0b945ce4e0588f60a4440e83b90d2a173c23e84dd1c0a1c4443c8813093a02ec7d8c72f157d38161dc86950b9e13742ed83c1040602c47dc447b903a13d427b84dd182e2ec462783b10b9e1a5423d8c49082e1c4443c8813093602c46f78bc888f709f4148881d189e13d435785d508f6208e2ff882288f71a5437e80008523207427a86af04fa13dc26e870907da18043948f5d0522305c5e98c33155a2f245d88c4f0d2a3ec462485d50c3e15bc702855108f61b242808de70b793ec620b87d11e5e126a3a8c5c907623ec434a871110f221ec4098751092e1f4420b8aa09f6317246168abd082e02ec3e88f2f09311f461d885c9017604dc0fd42919eba18041f6881d04fa13d47d88bcd154e2ebc62182ed03b20edc2e987031f761f443e6875110ee1c447e981fb05220e141ee83db16022e3c7edc0fb14053f4e0988137148e3f3661b8fc98afa3f1e2ea861e9f770edc182824716653ec67ae881d04fa137423e8fc707623ec45f18a890b9e3eea7e3c47d150e2ef42e883b71f7702ec34a8fb9893a204c43c87109f6311f440e84dd1c0a13dc7944f5d8bb60f04703c10d0405381634a85cf07620bb4388887710f21f344098307060a12740958247016202ec43a8a72904715bc30f481d84fa2d445a68b1905da208c25083ed0d6613d45af8b6308fa09f45a884dd020e0b945018b4b15a20f8412f85fb1c0a0ccc40e84d6904713dc27a8b5f04fa2d4458c8b6308fa2d6c26e8b7707be3ec408383ff05ca280c5a58e0715a2097c7028f5d05961f0e3e188229f632c645b18b51021e0b945a586c31c0e097c721900108aa14ec80d4f5d96ee381c2fc84d69ea71274797c8130f113cae41d88889cc7198412a4b7d9cc6399c8a386951f4a2df41118a729e5330b43408b449e4b12142de4f1381a2080a3bec7850ef93c4660e8681167d3b6602890ec9da342dc1854ec1809e094a13ec3e709ee041c501827d1d5f2be4751c6811599399e60686811665398e58c868116b5381e5a586b516ed09f608682e505ce043c08384f509ee09f2702cb4b01d22d8a6fdcc4f01d22e726f7c5db0ff92f265b18c3301762ab213ec3e704fa100c1de83c107861abc5e48dfb01d22d8c6198aad1bde313a6fdc6af171e2d2c53f8b9d1bdf02ec34a8e9897931abc5e48b33163229cc5a28cc781761a547334bc99c0a09ec13c8ec11da21e7612a82530c5a0034137427d87ce0da4200879d0f562df45e483e11bd63ef407487951c02331466387bf04f20b0c757827d027537ae3408c1697931a045c54b7da28e1a04564c22315411eae2ed82028f3b13745988b33167a287c58d8b1908fa03a43ce8dfb1c0e02ec30d820314e51e761f085fb01d2115426988230f323ef40d7821688ff01f487342bf87ce0da4201429380ea41fa147c6e70dc20bc456440ef82420bf205eca2d0749002632880310eb21d5c87886c5108a093426483b104fe002202bc60704390026334805d099211fc5654001857e000407080570d6603bc7318deb1bde027c807805d00123fdc01880bd01161d643ab90f10d8a040475186690ca221142648acb049a0a4c147847f85da0f6c23f464b87f21824394447f8f8a1eec16442dd8c021ca205ec00100ae03bc7318449017a096603c87788013015c0778e6308fe00242248779017b115482d4009817a11fc004905b00ae19cc8688259208e03bc731802f00ae000404f900f00ba0afc334864f20d215547a981ad22f2023212cc47f0012416c02b877908c241a2004c009017b1e747884009a0521eac02b8001013e403c337840701de398c02e82bf005e02343ac8757228a3f9c21e864b0be603bc731802f21862df402b8001013e403c02e82bf01c21acc6f58def04b2014c02590471d46193c20f8a0d017a13ec00482dc8f571e745e48f108f3b3b3c838447fa05211fc325c31d20e111fe0068b7d04b10b76861805d047600cc3278747083e107423f85c909ae1d3c41f42bf8002015c792809f80ee0b72000cf290c9640a400081cb20d1000681482bf01de398c76c80590002411c019808b0eae1b1404f900f0f3a2b2c197864f06e240a415f80ef1cc63b6402c8001208e00cc045875921e2192c17f831b0f551e7604f8669201d1d2e31f86e6857f03bc731800108b6411a000c64b013e403c0778e631db201646f58def1e263a8c79490690a5200047fb803101da022c224845d0e963d7a076c6510062)) (q (ReplayFast.packedGroup 6 0x1dc13551b384fe097c162435b9c56212c1ad4fc78afa3f1a8d8c57d0c4546be27a8622a34f1f3418251a587da100a8cec6052245466e1d88247061546560a481fca31b197412b47c385921f0c26b5185876e1f443c6887d225943be38c8f5da18a1d2e32c874b0d592b262ed8f5d23f503be36880ee84fb2be413e8ac9148121fe0bc872110fe085a13eca9f15f246141e085db20e6463438c827d21dd46362ed8cc70f1647ec6175185985208ac52051738fc21ebc14c516fa2aa0b2279ecf3d1ffe459e03d826aa2bb197412a4fbb84be1f1e1ee81db070a1f1c3ec87bf1f7545563cb87c0a2a3097c1615147877a0afa855d12d215607ea411c5d5104544f6330865d0e3942ee06990baa27309fc14d512d8d2a173c3885129879e4312892c3cf04011ece3e687b2a1fb1ec43e590fca23704ac288511388fa1272882c5ff0c4143f614d8381060d43e632c808ea1df188431185ff21d714ac2c34a9f953e2be286fc26722fd437627a8f24953f0b9c54f8beea173041405750998a2642644144ff38bb20f3430083f3218a1ca4395869d1fe542663f3908588fa2fa283fc4f50bae187283dc0cd018a00a2838c2f1064d399e27a80d50d4e399a837c5ad09792a7e1128a9f154141a625e90658972417632d8432a0b71f9443d4a9f9fb62a7a823c75310612a7e1168225153d410e23e8496a05317dc0bc9094a02f072c30f4f1187963c42807c7d90f2540062bb86229fef19d41364fc78c023f1a772c179026e3b927edc3cb1fb53fce33881629fe3180430e4fe78a0604a27f2c5ff0c3d3f8e418875306153f86300861e9fbf1e344184fdb8bb63c4a54fca9f21661cf46154fbb866208241614fb98bf603a410b4f2d8e5e1cd46154f2981a242ca199c25f06653c4606881fc953f034454f4ea1998e188a74ec5ff0aee187a734c47d09ad399e89984bc9c0f05441934e058f7e1f6a6fdd08309ad37de30190869bd70bb412f87c70f7e0b123f5c70505da1faa6e1c3f51fb536ae33886f89b4b19dc21f481f81d217ec35a881e998f0b9c13e4b7d8d961b9a441c13103ed126e3978a548523468c8d4427d85220ef413e84f509ee1374172849b0baa210c4118b7d02ae331c2508da51106313c5f18c67162a36ac23e85f907ba37ec40fc4d7103e1c826d2cc45179a30346198b8f187a2c041ee85f90d6a10e40748721103e1362663c5d510461b0c5e4c3ed0c021ca42a8867123e5055e0ab90729107220c5bec3eb020e280a441c107094213d424d85d505220ef442186af05ca1cbc0868cc68937137427b84f504fa0a44172849b0c36176c2ec8df71792041c08686af077a2df420183ed1106331c6334b7d86d61abc7578b7d1e512f260838f2c89f31a5455e449b89ea13dc7338291077a381c26e84f704fa13d414882e509f236946e185cf0e061abc5e4810d09352f265ad8b6316da2d9c53c847d0be610e427d81d92429126e2e783b90d2a2f24397849b1892307462c89c918a60fb4300872908723a847f48e9c8937173c38888791026127424d847d082e305a5e4cbc9017611f45508ab71566105c2f9843909f6125c29f88331019370e6278c2d16ea315c62f847d082e17242f9843909f614fc6f58834998f2c5c6288b77173e2afc0748cc69b4b137427b84f504fa0a4417284f9110637dc6d285ff0c3e30b45f18b9d18ae319c20b870909420fb439486f10a961b04317868d168a09b421685bd04be35726d2c4f71e220a4426e84f709ea09f41de82e509f217fc30f8577110637dc6e184a107da1ca47ae86f11b4a1bb42ab86c1082e041c08691350c5e305c5ad8b8b15422be437080bb01d239a26e1cdc30d2a2dda6d2c5ff0e1212841f687290de21bb42a586c10c5e1a34370842d1b4a16f26fbc4f509ee399a441c8831beb1cbc62148838f161cbc6278be316ea315c6d585f908fa0f7c2e484170e42220c6f5c80f093202c405d8def157936ae62786b517391e2e3978c2c89f30ef43838719218a1b5c36e86930d5a10b432086430c6e1a2434388210df61e2c2ff861f0aee370c3828dab1796303460b8c1d1f720f7c23e85c90bf237d46fb87210b7a220c27c87e29b5736ac6f58b3c9b573c44733847d0b92105c24b8811105a143c27c8dab0b79370e6178c51188a316452a847d0b92105c24b8811105a145c095813320e62afa3c5c43f0f1630bc6288c4518b2318420b8439206d1e2e382878b07be370c6068c17184630747dc847d0bf2172427d87211bea37763f288889b87370c6198c49082e3eec2c3836b202d370e6e18c53187a2e6420b86b52091370e21c8ddd206e2e3c20b8b968f172f2c5e98b7f1bba2f7a148c27d09ea13dc14885d907861c6486286590d5a18fc32086430c6e1a24343882105ca1e2c3738be517a62f2c2ec87070df6208c21f8e0517bd1e2e27b84f504fa0a442ec83c30e32431432c86ad0c7e190432188210d1218dc383878b0dce1bec4118c51185e318421f8dc29fa720b4287478b85220f0c27a85d90e32431432c86ad0c7e1e2c3734fbb882e410a3c5c2910bb2208c13e82910786176438c90c50cb213d435686370c7e190432188210df60f7c38282e50d0e13dc21f878b17322db46258bb90d6a09fc2fc83b105da3f4a3c5c27d05220f0c2ec8719218a196427a86ad0c6e18fc32086431042) (q (ReplayFast.packedGroup 6 0x354c5198277113234b246ac083192a23540398dbb03be0254696892b88a2046246ac083192a13742dd85a9016212f40f081dd03c623546cf8491132e266a46ac0b1073e07841c681dd03c6244487b88d5132e0ae405d892a954b020c64a84dd0b7616a405884bd03c207740f1824100e224446cf91210922378c265899b93362a940148d2d0086480e0f38cf4a3d301ec573c34704d5020e04180e1016213740884a5f8b0215dc21f4a33812e026c508d1d521c927fe0ee81df14222a3452f822913fd28465088ae7044628ca508c22f044a28428cfc2791ad542a603c92029b7f003407e4d1f83be31d4916811899a342a420e4cc584f2467a47dc64d04f21a0a471c1e303be01dc07e48d399ae232626584c71b7d230622b8cd0914307840f181df0232026404d888d0051224e6628ca71a3e34c468780a1098a19ac03291e8911b07740ef88931192223411a88e29127224c450822311f5224e1178892915f077c46988c1045e22ba5c8c07f1721355622e865104f63b0a66fc27b1aa9335e2dd85b10b5216dc66d8cdf098a335a8dbc1e103ba46da90dc5b10b521882743c4531d0d320664384511902322c90e8c90a41319cc8e24db789161f9a6cccd99089a36da659c6330c6a00a2236c65b008e11b490d4971996635bc68b81e7063633aa4b6d2091a2d23d6320863309e61ab246cc45108ae3632460c8d303be25b447f897112f2089c46048d383ba077c46988bf11ce2364466822d1183138469247e5826a1f9244cc1dd03be23d444c8223118124460f081e3081a011c01448b19162239c1118910a45f08fc02280288f4307840f18cad21ee48ba124c7a1049148a62359228a45f00b40198cb2995b00c40168cac96af013c5ab4c81990e1134640522da45a116c22e8d92a45b322c22b8c80a45711ac25792298a4e10b2913c5730889463e028918ea44b017c21e52238cb6486a910c20913e5487e0f081df0aaa067a90ec65b08d6486e2578430a3ab07840f191d4a42f077c08c8d2ca42711943bc521181420302904c44d1a3d39b6736841ca40f482404551d78a7a0cbc02d81ad23ad48162a9835ca407078c0ef80fc842305bc10848438bbe0f24421412d8cf601fc0965201863a09528fac0bb03f1472e27085c3017607e47979098a32b196c32c8530a29b1c348a0c68d0b7944e62e38882a25342cc0248bec833306540cc802896af0c845ab5113881a104425b50998b86444a842c6d70dba1922834c3f10c0e066c10e505b8c7218b4373418987e2062410c50038c0e062c10d4fc1887214fc7a9c4d31e071d3c41c4e2f8c0e062c10e4c2787e2065c10c4bf38cbe3a4421980d9040922be458822d112d224e449822d115d1f962e58711229a425a13ec5cf0fc9046613e914104fa2be408c8bef045a30a25f6c5e720052fae1d5913897d3179c1e7871897cf38bc13c8fc09747179c8944b578cc2096a551c5e723952a7e302872890f7052c86d4879878e465208cc27d15f247d408c47e5893a204c43c912c8f9311f47a941199e0609f457c81db153e2a842ed91f715462d5c5d183b117e62fc43e4811917d63a745f685f709f62fa43f28be710aa41a23f2cbf117460ec489687e510f52fa638184f517ce2fa4896847d20b51f965f88beb0e06076c2fb84fb210a1f9208cd1f717462d5c2ed814b0afa07540ff9201008203fc14f8253164e091c08c47c98b96173c5f587c917cd2fce2ed81db079e42cc801820101a604ac5f58be7021a0a7c8f68bed17e617dc38284fb0b92426260dc4fb0fcd30462ed862095472a7c57c8aa10bb6480c14f873723ee076c9028b5d175a309c1d585f7240e0f3c8018aa3040204ac6088c210b9213ec289882910621d4c18383830fce11f460d52078e6e481439e8c30a40b480c2ed91faa4071cf4616810d216541a62ed80d320d221d2900c1d5021607fa834c147029641a28fec3f70e5547de2ed908ca3eb08945f751cb8292400a781c27d15f2472c7814aa3954647ce06990b2a3db17648fd51cb97de08942ec91cb1fc23f428e5c5d903962a84801c3cf20e53f4639b8c2e859303a435a82c89e0709f45f78ee58e7a30b23e4c14b0f67034c0ff429f8bfe15dc30e427d95f22a7c13e829f077a0f0c1e087b316b62cc45508ba9048e331c3e486230afa307435881371fa23b0478147c9877a2ea41e08aa107860da45e586230afa15dc0e581c5183a1ac47728c22853f2cc48f582bb04fa2a7c57c87b3053e42041b587c90aee0afc5e5825f0dfa308c0bc8f4322ce400a840c3ed23811f2657c8a9f04fa3a843d9429f853e2a7c57c827d0f662d6c5988aa117520edc1238cc7057e0b943118bcb171615f42bb83dd04be0bb460e8c23026e05e418183310faa1f223e7c6b521021c8214fca9f15f209f43d982010bb637bc80b907302920a7c1ff8c2f23961e2a14fc5db20e605240a38253025637bc058820116b62cc45d483b1048e466c7e887cf0d621ed414f90c4a3d70b945c547b396b647ac61483c116620b945c5827f0e7630b42f390b320e602c4095814917520ec4123919b0f660a5a8f5cc29044e2a828f2c67904d9478e34991c8853f1a4c14f51d387860afa8e5d1c9080643bc0e584b30c4547261e190c490ff17f41f2887ea02f176c1e0907307da180480b8402a3830ef41b58402a36b) (ReplayFast.packedGroup 6 0x3404786ad193218dc8f382bb058209bc63c448d808231d4244c1df07371a0408c423784f6342a106c27b1a81067613c827b1a79028e13c8d58810731e413b8c768083020c02081df033a44846c1820d023208dc0518d73021e35dc262809b13fd028e207809901450836038824112220e541cd820d0a76433c6bd8555240908de1ca838d080506760208043033908366b9844d1add075e32e82b704ad07060e08225045a239a0e0c8cd044e25e20cecd4104ee3562041cd11008316c42db81df008207340e081d70106090485089110ace026c4258d99023234da041c1d7033a103c44c8041039a020a0cec1050082026c020819d038216c42db81cd0aca075c0f081e303be04646cc846d21ee12220ebc0930081067610680431a1502de16084cf0c522b52020c04103c2077c02180b719f601bc0ce834b1aad02de05b804100e201bc13b8cfc816f02dc02085bb0b6216a42db810909ca1434335834b068e08dc2b1835703ae11c42ba84b9089202643ad87e90d5a0b9c45788a083af077c08c810f091a075a11bc04109ca14343358347243e08da335c5b10b6e09dc67e90a10ada1eb42b3450d83c216c42db81df033a09dc67e90a10a7615b2272c1e103be067c13b8cfd2142342205bc043008207840ef8cf900de06741a388c88087011403640418a1a139408780410086011c90d8099020a02da272c50d008213943438047021e16ec2d484b9194e345c692921b092216c41ca872b1882183639a8c4489cb143430685bb008e16a4020810f09721e6a05bc5bb0b5212e40ef81190cd606ac27281ab03ba077c65c80b719b513960ef88c1041228542728a0e8cd733ac22b8cf08c1b14340068041008a011c2dd85b10b52043c04c82e70972183431686a90c420dd41b988430b1619ac85080828cd705941ca839b03be0d8c33d8d99023234a2306c50d008601141c6839b0c1a19648b04083810635a2306c38d07361aa48b08013002a42141ba450d82ca16ec2d4810f00da0414286809d021247543ad860d0f5e12e43f486ad05c6078c0f0809d23aa16a41378893005216c433584690c3a2234464c20d1a1519ae8ea826f0b52027422485b1238a19ac31088a09127112420791c50cd627fc66b88c903ae00123f4c1e103c632ca3d7c5b10b5216dc237891108c6159430e824100162234106460d82ca16c42db81df05ca0b9c137879b228611bc48884630aca002c8e281d7041a183410488c9120d1e6e1c685a90d5e1ab432c87188eb707840f186410c8600a2335c8931a49183613b8cca8a1b01cc038806d021e16ec2d885a90b6e077c04a850d000a352c4958d0a8a1b077c0eb820d0232123613b84511ac11226005823784ee35a2106c2771a1d075e13b8d64825f19c436040b783ce4882041c2771aa101b6156918c800701b40018dcb091a020c6cf820d1aa6195c01f8239080a01b4224800318d2075c11b8dbb00be12243ac8757218643c48a2841f083a1724333827b22a610f411d824d0be611f427d87e71d1e20a405b8513025e1d1a244c2371b76017c0418d9f041a354c01f806d089209ec045423780da000c11b8dca841b01b40018dcb0912083401580831b3e01b4224838d0b52193c306841f1bce142c330850c8c1b01b4333820d008a325402f804f19ea00ac006844903c2077c3fb8801228a1d7c912853d011206a40d6819f1a0d14366f686c9218a1b82246cc9508e23752244cdbb046f11946ea420d9afe379c043c6611d99020e0018dcb00da11ac6ea406d8106485c1068cdd00f201b4043420da42e020c1068d0700de01f4043420d8006372c106810f19290836106919f03be34b41048acc841b485c041807f00e2021e6dd84551929020e0418cbd0006372c0f081e303be043c0838c951a5a33743d081190142016422a845b1b76367c6ea90f71aa609ec508805119ea06c40f380870eb21d8c05f84871bce05de32f922881db113c8b440b58a4e1b9a041c003021a372a001c083197a04240418cbd00060134206817719ba02d46a98c6903ae32540188059041a1fa40518d6b133603b4045420d82ee337464a80b51aa600c46dd84c708a635fc106827b22a50836335866f1bc635ac6f682d723f1028e0f081e3048201fc0144003816a354c6cf8657007e101426e85a90b7612dc0bb8cdd0472020c65e8c6903ae07740f18109192a116402c87e9011608ec3ac875b051a430c878879b01be351420f824d0092123424483b119ea14341808135026e04bc3a380a31a5a000c14d820d0f5e08dc30687e68fd302d413d8d528477195c01f91591dc105de0418101197902d60418cbd09ba0aac02585bb03ba16a40f180df0fd212da041c08319ba28cc05a88e31ad502d646a8c9504ba467c552823f11aa32540418cdd09ba16ec2d480b1097a07840ee81e3016a43dc6cf8491124229b4014804f240634b205ac02d00ba022c3ab91450d8a1d6411d85bb0b5202c425e81dd03be01e403a8dbb1a0e101c3378fef087a05e40bb8ac714ae02d43a34aa591aa3254016808318d2075c6a9845d04f619445528d6b00ba3b0c004808a954b020c66e88e385aa238a519c8d51337117464a499784ea022a46ac083020a337244cc1e103c648ba041c1e103c6020c64a8aa51ad6235426584c71bc636ec207867300e6439404c8029047e))))) (q (q (q (ReplayFast.packedGroup 6 0x393a6b0c2f106b121f643e87109abb087403a907c9ab31b841924d51826635426abc67900ee09ba6a9c5090b7935467ef90969a971ad46264d498faa1e0a6a3c07700f63aa2037c06f034535167fb91e50e4d332e1fb8cca9a8705b419a4d418bfa44aa59cd1e5167209ac03d85688c4f18241fc86269a7b1bd43964d2d8ee207ca348c5bb0d21332e35d86b9199534a639e8c629a4b42740b14d1f87260ae2687cdf11ee9342e0e2821c9a1309146674d07892a404267ec5a120dd33ee38682850749019e0c38066830306047f34cf58aae1612678c25f1ed133ae3da878899cb01ec1374cdf8c12421a66ec6e1064d336e3dc87829093050c0a980288c4f212403b862697bb1fbc83b8fbd1899293631691e0942b29340bc8a1495bf087484f81a2945f28bc5ee816f15bd1b4e17a86d299af0c94193804f04ad27764ec89dd0c91333e179802899970f1484890a705ea1922664cfbd07c245ba439c8730e2132063798c8099871204241828a8227429c08983a4997b0bd41d24cb98c6218b437f4c6b98d60caa659d07907f92cb61e2830d165932b60268434993f007c0d1407180e209aa162c38105893266055828a992b192c0978d4c99230c341d24c8b8c120fe43964c878d761922640c6ef0c9123562f088d498f70a147424c798d723a1263bc6b31a991496025852482af0f1c0ab4c6d82f217dc1094c6b87320ae23f6c31105711ede3f687b68edb0f1c839444b88961db2495c90712551e6e228879a91f719a447d4c69876e472a5f9c5d91ccd2b5603291e68123114404842d188ae0b42460c65f11811f962f5909481db017c07643b5876a1f92563c4e121312a961189138842317dc10848838766220a0f8c05d1d2500de01b81f09537049454d42ef847a0bba3a1c23d0e85239e1db88e6911b0eec4464a6d807e351251dc661240128ce1e191a494230ee489649ff87963c4a0abc5e102ad27e62ec8fe0806b155c01a49f3881e3fa24cdc3eb140510ee1e08200856f197415b4315862a10ea18cc65f063125e61e18d48909701fc425497180a63fb209cc3ed224604e4394492b8c1235343259087122319c437f490787d638ba473c5d123e9238e2e8877123e92366301857d0c3d23568398203014a0552469c5cb02660eec0fb48c98c020fcc39448c1885a17945f948af81a621ea450d11f042522662fb816f0425224e83e8118911b174c0fc47e98bca080a353c6a71f950dee2fd87290e4a0f4c3598dfb04290ce61fc8f26856f012c15b825a866f0ce41bd833684e709cc10e47af8be613ec7a985408877048421d44c980ba132218cc05106311eb633986bc8ad719642b547a18cb648aa3cdc06b01211d6e03a80fc8eaf23646d8844d1b2518a601f86571dc115e6119822d13e5143611389f889cb16c41ca872a8913131c8a9420d8c9e10720ebc45f2445067633986c082ff012c0eb40a380a601b2030c00302fe197415680a3240201846ec417f808205fc0308c9082ff018413d8d50814735ec030c04100c2028c471817e8147028c63d417f891205fc036804b008204420bfc061008231ec1068061833a0acc030800d00da1224020817e833b0184006806d091201040ce8487010601fc03b866b0af2337c3ad850d09ca09ec00244e5899e114c2724579991631b464c8c871902234c272ca3b2181123639a8c50833b0184006806d091201040ee81e301be05fe04180770221018624481e1071a16a40f1819d00c201b415690f72402139438c86ae811303f4088406189120104041806104de2e448ea80410106238c0888089009a11d2030c4890082020c471819d05c6018431b91d50d5a033c088411580a246da044c0410e8a1232030c04101061224471824103c2078c030840d0052013408840618082020c120848903c2078c0308029081e11d424640618082020c8df832f1d8e0b8c17282bb10d61224471819d071a16a401584e50d5a1abc31f871923b61234224847521a214f42bc879b046e18a4672805b01121d5c8ef806102fe0454661479b991631d46368c99099627fa0cec489008218b4317865b0cba1fa4272879b0107067404144e58b7616a406784b8891b347c3d78236891312343d6848909e613940ce87a10c5a18bc3cdc26f05c61e6a3d0c7ad09121234272819d00820834279846b021a0e342d4888d05c609bc31c863723aa1e84354488d8f5a122424684e5033a0104106824109e611ac08681e1071a16a40f188f50d5a1abc014863f0f4301548ed871889cb1224279846508921eb42468107021a0e342d4865d055a023c35686af0c6e1394900871889cb1e84051826f05760b946b98d83199e017c27244898f5a123408684890cba0ab444682791a1e34448508d36911b09540f181e121ee07740ef8119010a09e422d84551aba35bc4b88d8d0a760d9c5024489891a122411b47af83be046413d845b1a851eb6246800d00da1eb40ef819d046e01fc08c84550a191eb6246810d001a01b46568107089211940ce807b0a1a08dc31481af0cd6337c512875b84f63322335c67505ae4712314c27b19f5143613d8d4689cb133c51291e7035202844ff8ca6891b041c086804118d631b4050848d089211942798c8700ca139463b827718f631e428682bb05ae479c64c450d808247e464f44e580ca010432e806d055a) (ReplayFast.packedGroup 6 0x6060a0818098f30a2463c48d98baa2362552c3b31549002613c80089f8317e47e04deb87b637aa877c5d921dd43f61d890fc8fd70f7c3f5481f87ca207a239c07508e50d6e03e835aa4ff0f1c4248d09065549f693e88bf0462225a93ec227045622427dbcfb7140e08c452b52758aaa49d2725c4571c953ede113822b13e907e61db81f88383182c0e0424f849e3eda93dc017001a037a404c241101103ae09f80ea8383070447f8233117d17be2f785f10bd62c4293cc65f08690c9e2938326a4ef0f6444c527580fa1112939c67b0c9132b625a8cac81e303c42b14c6b98d610ba938c3b703ed49be1e4871ca4db125473e46d98bce1c7217ac2f50db149ae22d9038a4d30eb40fc5267a4ce392c2268e50a4cf115422d903081d7141c075526584e210b47af865f0651498e92e842ea4c304cc0da4c6b80a631aa471c3b711c5497e1e490850e3949761e38153009a07f292dc5e3096d222e2f284b684e719e4445827285e710c40098648819f033c01440eb85e603aa2bcd1f90af20dca92ac31b24a936362e285c70b862aa236cc6d90ca920766c68f588a47148c40e4e2b99160fe4715821c9a0f20ac2874a5b9a0e407a505d04b08aa395a2bcc3f30e5914362bc850d0af2282c1188a5a8af308d42bc450d845614327dfc65b085932b632d8cac9f6f053402a4e358f1e084a648c3171921047638482f1023938ce0e8831b03a538a6714827704f638ca714ce2904f23eda716ce2d04ee09ec71a4e2d9c5a09e47df4c6b878a01340288c6aa4b305bc78e525785e604fc094525584e20c7429b5253a0ee44aa928c3c703ba333e8538ccf0749493e31c862d0dc1356611f82451ab11fa606987e89ab3191c31a8d58a49b0f1c0ee863f193232f2199c3db06653c9e2e285c30b8230e266ecf2719b9492e2f5853e993f005c64f427d8d2a0ee413e52498c8a18ec37f52478bc227fa922c019001a0582107c3e103b6083a921c5f702f2085a920c6450c661b9a847c3f9211d48fe1d9824704fe0f6c12f8d3f1bd543e65f490f91745487e3d4915d23c7464425d40618b52478c03043318bbe449c38c42bd82de3fa444c420fa0ee1f543f0820f057a0cc2517c1dd247d285650a8a2ea3fb47f490f523f8bce3492915c3dd24552c2e33086e286a30d441d24a159616285205ec01f05ee02f284cc3f903ba1c241e790a721311b4606b814703f90d461a886d0a3a3192c1e0917b07f2182410e834b0ed635340ee87090da20e9405582af23a207f2163c25f058e381419b523d8c0a1caa5dac133176948ee17e83a4a11f077c38490a7211d1b4609286d105f9403e17683dd201d0b1612f82c5066544b60ec81db14c503662f2814701b106ce0d9912d041d47d61ef91f4956304c455852399686091c5b952379cc6457438b5235816242ca919c3a9060d036606c81fe8d9f19dc367523190661502917c4fb082e143a916c135212d48ae3c987d91a8512762e4849ca45309fc1d887c49a870bb46a152238b3244aa910c7cb060d057e5f6912902bd455e631915716e5487e3668c86a4370f341d252178cba1aa2446c3b3111a476a902c69d0d4632026bfc3f90e12077c8538d7f2189480e8a6812e9aff1a746bf4303876604c41818882a40338bc37e46bd8c7a190c35e51fd8c8a009c17e46a7879a1a9a8fac5f50e412ac609a8ab09a97352c632488d826e22326a5cd4b1735479e0ae81331dcd47860b781b4a34f469c1c251df8e3e399a7a9c6c90df534f61f98d3c860304dc183422187e2088214bc301052d0b6e7a9878681570b6c05550759a9a192c165d075025d0b1e165837d058d434e86985b3225d476e1d985cd026e07da636c3dd18d947568f28ff70e591476029851c86071e1c3e68302a01f05e42fb8335201e084a446d0b7060d21f62e983bb10fa2232437c04b10dd472e1e48db10805321e35c8c86832f065c19c429b87560a6a8dfc00d02b53a4e1e48e930e3946de193804f064946962fe83e50425467e1e486df0bbe1c728c4c76b05b235328b7d0f7008a0c8a8b4c3ef22c30ef48acc3650805455e34a8c40a2a70f541fe4b0b82e605b458551398c7e18dc37f512d8efe1e4a869c42121a5447e8078330a1ef0c8c7938256a1eb197435550cf8e1a455a857c197032600a265ec70b1979385e6948c029c2b177487a4a2d9c2e09dc70a40ab815628b284cc5e703ba2e8c6bf86871a99423e2f18fcb0d3635fa837c6c9215e1b827f6c5070b793fa63c98f538efe06d276fcf271dbe0c8a793c3230cc20c9a789c07d03453b861dc829b1d9b46243884ec382562fb2754cd4f18b53a4e192865d19ad1f3e2fc87ce911322243904cc399860e92675cceb0535166e13f829689af135c2cd85429d1f0fac8e04e679b76300a6f6c5cd1bd9393e2478a6c9bdb04cc28b4de787d641f2110c607033608826f1c6770df53766675829690fb1e3443e4d619ac20be41ae4dd58b6a169c2994dcb9c3209e47b44dbb8e6e319224ec49d0b36144a450c4fb0bee22823bec77d0371364e2e68d929b632fb418f8be89b3f1e6c7bb4d998b9a0eb46c9c13303ed363613b8f689b07063486f4d7f8e0e192c6a686090ce234926bdc133212d35de31d86410d7935ce00a802702b51afe33a86be9adf0f1436e86a30e2d35ae1dd908e9ad318148fe4d65889a)) (q (ReplayFast.packedGroup 6 0x107465881011126344a21ec3a1047e216447d8d5b24e619846c34349886e043c21e885910ae1b145858349193a2c2c29281f11ad914960f390c30cca19341d085b504f20174565832f0a4916d66af8ccd083a040465745259616378c6fc443d9616079c1d08c9d1bf223ec6ea8d6c886f043c0f3864d006a0e846c88c891aea10dc861885911f6358c6ea8dc6886f0e8420e8cb710de37021a4c5af0b6a19ec29d807f241e0d2487290d108ca159a0f3c03503ce2a4c6de41e7952637a4549840f0e1a16e41d185af0b4e08fc33086cf000101ae6e880351b66103c38685b9074616bc2d3823f0cc21b3c6e94035806a1d7403581e7086e374432783a10e1a1c243308b350a4a373465d8495083a1fec42f866f051a1a646e786bf1ace09e421e466f947635e221ecc8d222235e221bc1e7086e123c24880350eba2cd465f85250cc237a221bc0350eba10dc1d08c0d08ea041401a875d087a1c248568c330a4a131c65187090e1a10f435f81e700ca28343fb914507421c2c384844b0cde14f44038dab1b11201e035844b04f22c2c6f0479b8eba2cd2225cd6d1616356a032c065098e112a21ec1e7087a00d43ae8b351bca123c61984c719c200d421b83a10eba30340828474887b00d43ae84c5186600d43ae81e7086e13141d0843d166a305c23a8491021232fa21ec48f1865079e01a8d950eba0e840f3879b19aa042c4038827166a36844908cb5087a1492490c49309d51e6e6b8806b020a320c13c8d5f00ee42846d741e7806a365403584c5098e368c66a809f1abe09e40828c8282170194263910c80d701ac0858cef1d9e36a2085c06b071e169c095810b1b4205fc65a82050e0e1e6c39781e714e91e6e3848a7703cf079c68d410b80d6042c21ec6611b51042e0358daf00d6193401a8d950e1a1c2c11f810b0c9219e43388d5f0f36368a085c03500d636543ae89210926149465a406b887a01ac01e803507422cdc3308dd1023642d40854b37887a01ac01e80350742149432986670d062164861811b083a32ea59ac70d0e0e485a21ec43d166a2a4c6f44b358e161c1c95a443d80d60e8428586672229042e333910880d701ac76780350216374220ec0390839042e035810b0922123c21e8cb102fe360221ececf1b7219746f4441f89f6287484b410b806a1d743838b350e121cbc59b406b80d600d467985a70b6a14e433086670a4a0b44652406b80d61c2c38386e119ed01ae3308cf6806b01ac01a864f1ae100d6035803510b2430c6c3806b1ae23b3c33083a10e161c1c370850b083e471c01e803918e2042c65240359926199c03583a11b0e1a0c76786610cce01ac1d0870b0e0e36246b88ce9007a1b84285841f0fee45146688035257e33fc29e806908793346333843707420e5c384839d2566356c21e82790a7a31f437e8dc906b101ae1d08b0b1bf2199c6688dd51ada01ac42b868304f23a260878c9c80d737546b6806b0cce1c2c38486c5228a10f429e86f90dfa19c41978df31fde430413c8de199c6041464e4dd58e161c2433c83490df5324e6ed866119251afe16b86be9b93011423891a89b73013c7444c938e161c1c7678c929943305c35a8c2e99273754370475d8b72169c25c817f096d0e861d08ca114c611243ae8db91926149c64e4db988aa36e42938dc094c7298c644844d1905367605182709943043c1d08ca10cc64ada650c3a10086043c02284490b72169c12b82ab097a09c495b40a38b72169c051916509790e861d0844910d21d742d7840f047e169c38685b90746198c3678de10a4e37e2434c70b0e12367495d8dae8743103c38685b9074616bc2d3823f08b621a436783a100e632821d0c45b047e21a4224845707421c3420785af0b4e16e41d186cf19410e8611f840f074216e41ce85b5008a095c83d810f1b9121a622d84490cc221a40398c9ca0f746a48ff8129005241ec85c52c18066046a939c70d0e16103c93943278eba14a419352bf8e161c2433c86f889cf013c2734de38e161c246f152bd9616327295dc6770aa61be28e3c64f08b6471a585c70b0e0e0c7458550f58e1a16e41d185af0b4e36bc6c8840f0d9d107624a841c95d7149c3704a938e1a1c1c54947ad8e1a1c243d64a93855a43d2336c45b0cd9298e22a845b1b212196286886514c608a41118a9294c72bac1178a62a573155423f52b7a56e114422b8d90a56f36cc2268d94a56b198437052b39aea01ac6ad52b18c5a1be2957c70d0e1608fc20686630c9133463278da889df123c3298cd109dd4ab61e18718a55718c428452a984360462953cfd50b794a9630d8102a547056c8e08160945b0f040fe46978e5e1a5a444ca2d04f609e47ab420f87b20ea417683fd041e1fba3cbc5fd07c63ef435a879711114a8609982db1b25332e3848ccaa53f087408c529d8c060fac10e529b82da3fa4895486f863a21ba848c3c5212233ec360455f8abe36924cbc031132d459615587a88cdf19bc8b252999eb23da413a8e18a52f370c3605239a4722eea94ac84b06b14a4e5238a2101762812948ce411f9e09d47ff51bf803246fa947c1f5251b42fc30b528b87861c5a8e1c88323862262703c2f106ce381a944c3f70e4d4a1e12380049d0b1a6c742528581d237ea941c3b303ed085e1f28216a4ef08a493b524387ba490a940c3c122f5) (q (ReplayFast.packedGroup 6 0x35dc54988ed1aea35dc06e8cf7096e33ca0cfc027003a067c482899f114e1d744d144b783821b3c4c841c1922e2a4c013801d0b0215ec2ba8d73116e27240cf89d102661d7206eccf71aee33cc320863b01ba4a5c54981c1082723b448b8223116d070626e8d230ca617548f681c10dca1804549864508260fb484087291aca0efc47689e7126e26ac4e4918512ad104e476897f044a245a0e0c6410c661aa42eb84b681bb33dc6bb8cf30c8218cc06e866f082632240e044138e12077c30483f9043a104c37d41c1966e07043ff8ce300c2225a337cb3709ba1044206925b0cdd037659b8cf709ba190431988bf11161aac06e86a8917f2cdc45f8ccc911733dc26e8411081a222c3374cf79aee33cc6ad8cf71ae222fc6b68d5f0e12103c2068a930c0235e444885810232359c2eb861b11f64134226903a9acf00540118d670c4213d406f4d6d9ae2356c6bb8cf3002a1044206802319de2a4c6bc8d6d01be13d40e34d798bb2358c1c690c49aeb190431d92969ae3356c32086330d561ab467b8d5f1aee13d48f64cff8c8218cc67f86ac9adb190431986ab0e1218046b385d70c3623ec7cf4d678c8218cc3558411081a427425f800311f723ec4f34cf591ee2cda670c6050b1123de39d89e691872fa42958bec8df7192c30486fb19e922fe6708d76912f230c11388f69123224444b88be9acb15dc15f85509ac717643294d5f99d22cda6adc6410c760b8c3604d238b5247ea68dcf8724da3e7a29cc40f081a346c2268d22882710442068413054e148c29c40dd882210342f280dd097133fe2f186aa991b17946464cf78c8218ec17286c099c3190431d8ce099e722c4677cb370c8218ec360874105ca25fa674c74112fd338e38480270c8a0fb41e182e523820afc17e8cd499c346243604cb58b8e32d266cc6cf081e10347c3844d1f2533563208023074a0b9c1454cd1851648ea666c917044e23b246fc5c70b82237a65fc40d197e1134664c4551c913306207840d206e116c72a4cbf881e103435f902e8efb364c099877c997710e42684cb5846232d265bc78f1f7932d630b90bf15491e3e3c7861699630f848e14303848e0bb41814caf826206d2655c0b103f132967de847d01d213846fd46fba10e1bec3254ca38b9a425a64ed1db19373f7c2894c97882e3ba2649c27f01d23322646c0d30971322679491f30d59320e3568ba2840b0f3c10246fb8c76191437f86fb18fb0fe471747b38bca1eca29cc5df0a7131c67bb84551c312cde32286330c7619044ee4b35877a0dac8e0839105ce43da58ec27f1dc12c2e38381dd0bce427247fc3e706b1225e44888ff045e225a4cfc99f0266229a56ac7730f0512de32086330822103425b84b905661aaa479c23102664a3a466c73711e5228e1ec88e29123224445182231199224611482251121201e2ec87070822104c4034acb8bb23fc2549c1dd0bb6194a48ec91d13cd29de48e89f094df418482b84c71da929a64bf873d13cd201e0ef880694331e6c4c84921a52e353248ec72f13d923ee4d58695126d22c6311879b09ee2642437c5ff0ac921a61f5891c90c3180c413c5db0c3d201e30185bc8fff49f4458479b8f36103c20687ff2062043c22b904a8fff043c228844d20711eb625990b28f37103420792668ebb05bc76e470d87ea41f2372c5d7222505660e481588d9f103c206845708a23e1235fc45b1ac919ee3c3882d0a2119e62498f8a8cdf26f427089aa8cc332ac84e46538e12180484e45b58456089c5024525954e2c041128bf682770d0409d44ef8c5a18dc35644eb826a04c4537444b963a29a40998a18887b016422e808a886f1944341441d81422b521d1c6030c3d0e8636f8e06873b37dc9004361844a08bc50343498ca61072193c5d50c39028e5a18681185101ae2ec92ac806b028c01a851d00d60c746be40a39bb601ae01a851d071e0e74051806b08d60c9a035c0a300d635e2051c035255e028c33c851d063a37e2051c0350a3a0c740518e89006a147418e80a31ada00d423583a104f22cc2051cdd100d700d426e80a31be236742d785a70dca01aa0f3c5af0b4e1882035c7070e120114633873518c5011639d9118806b0e8411f806b008a00d40f38349172201fc939866110d60b54434848f25821fec41384eb1be6132c6714349869221a401a4349874201140f3806b2582430c42c88fb089502fe03f886a806b00d421b8d74808b01ac26e875d006a0e840228d9119120d846de8109196e28343fd8765196e00e424785af072e348c277810519b2224c050809b017e08c4523404580d613743ae8349008a2cd464b436180d613743cd4045992601141d085af072e11a41b091a9253e34ea1a4c3490746011421e8dd700e611a404e81cd1b0910f611f870b0e1a103c33986490cc201cc02283a10b5e0e5c6ed846904b2027444981cd1a250e8e1a4840f0e1a1c2c11f8c9b0ce60e8c324434986924af463e43a38cc232721a4c3490c5a110c1a4866108d2376a1a4c04504ae0aac01a823f21ea011412b828d0b5e103c11f85a70e1a16e41d186cf0c9a01ac247869910c21ffc5068cc080d700d40358349086f2c2c6e04349806a35d2035c06b06922c2c3d68df2869301ac3d68d8480d701ac1a48437021e079c63e843d218635f423281e70c9a0e842d783971ae2) (ReplayFast.packedGroup 6 0x2f8464e8db11e52472c1f48be90bce0f0483983211bde2e8c59290bb021213bc1368e28993b326c5f08963078242ec7948ea1118643ba64dc96317d22e8c38383c103ba2fb4859831505ca029c1d283ed190132364bf872892c70f041728b7f21762f345f1896315c20b9c5a886af0d2a1cec5f08ac90f562f94361810117a61ad40748ed492c7258c5638be121762f4c5e684e125020b9c6418b2516a244a48598db1021a2e841299286991303cc00a4ac78782176c3d58ac720e5321e83e8d5d1121320e39d8be299031cd45f24c738de21bb43244ac7a53a268c4cd49e7a12e279c44c4a35a46a2b1a24ec2290c0212743c8927717be15d45e5873d17c628d45448d990f0e20b46f68417126e2f3251ac963079e286c1fb8a3516fd12761148785101e20ac6cc8a89093a12ce39e8be2893b47b48598bed1746137405884b302561a4c24e8bcc966f18041f687288a6314d48c78530966b18143924b0b8c06280c00a821c95d7176430f4ae784520f64549cfe9042529de29e86fd1e9d29be64d81f694d30f2438c4a359f7a2f4a50dc6010bb21ca44bf872a94334a147de4a078bb63f824f8c5cd13e127d627b862293e304dc64e49ed82de22824f3c82d0f2518ce22c863293a30d1c03849c98c021b0a4dec5b1214d26ae019845900ba39b24d1c0a5009200524cfd07d132f0e1c10149918bb2180c1e790730f5644a4501821d014a00524bfc671218a1a1c0b1408d835a02324abc07921cd251634386730c9124de2eb84f50c4124962f88e350c2d247633a82d7027609b248bc6ff023a1be247dc04d195a10d432f871c85271a240548484802b005414942f3802a0bca47bc01524fd23ce00a925e91db005468448df802a333a46ac01524a10cc600a83309093005442448cd802a481245fc015215d019e00a80669163005464348a7802a332a089c0150225225e00a8c809123005446a4139802a04e20ccc0150331053e00a814e911700548424155802a0552410c0151fe511ce00a847285a700541694807802a45c23fcc015224d1c2e00a882082c700540b14649802a1922014c0150051198622c8e4e8c8b017400485388c831144879810a883714a40df841a86bb011c21742f985f20d74135408d8062016c046463b977a2d3434a8bae8c6700dc3fc8ec88a7301744cb44eb85aa2b9a25bc70b0e0e197c575444ba4521fc2208cc4b17321ad4630440f99422e2a091c123213e0e1c83941f5826607d2067c3bb017642aa063c015018e033a206c015019628d20e0c1c11e2e38640d68ee6838331cc70581ab1c1d03fe275844a81bb281c50d822513e9009e00891a0802b23dc00a891d004e27b439b88f2802b22c400a857701ba03fa0cfc82d102103fe30088de804f03742728d62803b18043924015802a26444458b371162103c206801d0a7233644b6861b0c32427200ec88b166e22c400a801d01fe201c4488b0b0c32009a07fc01d14d1009e458801d0bb2201c31088910bfe2fb48758be8802b229c47b80dd1162005448e8a931a9a07044764015914e225c47b88b109ee03742ba857b0c761044322840d100e47b437c89bd096e3e8c07f863321963ecc013801502b626f4207840d11e623340cf84c509223e12319c0dd081e198474084c51cf512de32086331fb612dc64148a791ee13dc320863303ce229c0ee85db1fb612dc84e86ad174622fa47bc01d1abd23d6421858491e700744bf48df8e561c941f99248914f00744538890917f180448e48b787e61caa453c0dd1a9a201c48e4897803a103c206847509ee357a445cce9003b0b9c00e48099a1645ea3cdc60922451aa615290c48b173dcc7d982c11d79104e1b28a32803b1e6c2098b370b1623dc1e185df114e431400e88f5143100761e1801d0f36104c06e90c5224623d4670458b8d5223b4404801d0826162c50c480988262cdc3cd86a91392237c279893708262cdc00e879b09ba22dc4de89ab0bda1d723d6c3b71b251d7605d88f28d53222c2f383c10f36190431990c50f5a1ab217ec3e51131008e54d83a4803b0074013801500460b94404879b021e18cc12b86a9124a009c3228e2901060da41b582fd0eb91c9e1f687268f3722fc3cd8945081e1034084847481ff03fc06e8897098a131c75d479b93221e6c47d8cbe8f3722fc4a280ff21761e6c00a91a9122d2516208840d097233fc25d491799b2104c59b8803199923ee2098b3709c626f245fc0dd1116190431986ad239216848918413166e229e39a89ec9117104c67a46a988262cdc38387090d51104e20985d911151d761ff840105ca3352209c88b100e23ec458875d114e160420948a781ba128445f85ff0c76191437c88fb114e222c03588071162007400a8119122e02748ff8b350afa490248bccc108a232fa482c45108ba391a47dc8bf0bfe037445384a10c76191437c80dd081e3e8c7cd8fb3098a26f245fc621114f222c38388b10c3242740308924912f03742078f931d6a132c7cc488b81ba128448e47ff81aa12e23aecdef01ba128432086331fb642ec17286ad12f223ec0868101137a29dc06e840f14de1ad44a2470d84ea08ea37dc10d0c411b96082800a8cc322c473e861b0c32329c33046cf996649da354c7350e7627c2337c0fb0e19194e248848f1cfd037606e8cee896f10442068c8c81bb)))) (q (q (ReplayFast.packedGroup 6 0x3e0a01dc0871ee600ec7cd866704f600c42448ebd00ee013205ac03508d63eaa043c035016a108c7c18009010e36e47b34087810e46ac42d82790cd200d42248436816b0024046c3191f69021e01a8449010e14e47b34087810e3e0a026c00900a234dc026827b1f0630547b3404d809a21ac7d9404d80763e6c7d5805f006a0024294846b1f460244743864d1d0632b4000403b806a11847d5403580123a447da40099f060024017c667017e3e6a004cfab1de234dc69d80091ee60234713803b005e3d9c0298663178e00d460a82571f3601dc03d82a108aa3af4791891d035a218a01dcfab00123dcc0468e270ca209ec0268e8303ae21ac7d980b5007611842358f9b1f46017c04840b59f560234713845d1f4612c40bb8fb4807700247b98fab011a389c0eb886b1f6609ec0268e830e8a000434286511de200ec11c891f086e2164878862b049a1b1c7da82ff0cbe02d20ebc27b1de200ec7d5807700fe3af47cd84891f4611ac8dc8fb4811b011c23781cd130d01360048f731f563bc47da914b1c4e0134322808d15ee3c8c75e8d4709d50136778804d08ba1ddc7d190f108bd013622484551f36483c29d884b23ae3c8a004c009009a3a0c0438f6704ee075c3cf8e2700ba3b24322c65122f100260438f6704ee075c3cf8e2700ba3bc401d8fab1a6a34e43228e831f6a197c293843308c211ac7cd8fa31d0e12240048ec88c8b021c7b3879f1c4e3ed413b8ef100763eac32f8527086a10cc25884611f463e6c32284891d791e7e7d5914b1f69075e0438f671f56075c71380471449075e224827704ba3eac02e845508ba3e6c7d181d7001a01349098e8308be1e7c3628261020e162a22fcfab04963ed43d0800083af075c000845f052a153e0868e82888b040c222445f83ae000413b8ef1007609747d58d371a7621143cf87a30d8a217c13082bb0a9e3ecc2c58a8908be121c31684308a9f19cc360843f0c5e153c2514a258892073404e810f00e63e8c2288f9a810f014c0438fb4817f19a43328f73017e3eca4cbd1ad1ee5117e22f832c90c728947d9448988a6122235bc1071f45191632281011d0519160708d351a720414713805d08ba355432246979f6a28ec7c1403d891e199422b864f0d2e046c536803d1ece3bc47678fb48d2f131434287f70ff6218c42f86970d6d129e00690e6815302a42538fd491432fb45f4852b13f11b661e786d8895b086c10c85a1132d128e2188433095a128c28c85bc86c3004400681a281bb03744508a5706c22b0a450c223045229aa2a3c5f50a8d1da62b98768825b0f744504035806a04b20fac5cd03e9033e2e880ce994704dc6514a898c9a1a6235fc4570d7d264666c899089cf08bc6cc43a187920e82255c1bd09cd042e228810a842f17f410b449d893a2a22149c4ab052531ee34f8c7a88cf119c3d24adf9aba2b7a692c7071a49002602e8008945f1c1c51742c587b60b126c2c3c321dd02f60f080bc9b0309148fe47eb8bea1faa635cfbf18d52cb601a8b2c8f9f0f8c3e74c15806a30526bfc6091c5535f60ab9262992300d46484d4387ba350a6bcc3cd1afd35ce302910b051231ca6a9c60518e61ca267ac735168d33a63028ce387860fb4646cc8d224532268dd8c890ed526e60ab91d0931f15dc75042438486091438483ed074925b6383921a91b7236c4bd494189ee16048ba46578cae26aa490c4f70b02188a030c921128225ec6b9892112f60f0c3838243048a0e94030892292832484321863d0c6a006c323802112f627741728cf50bb2331c360894101fa244c4dc91ed0c4203a44f485ff0d6a1be476d49218e0e190c31e86350c8e1d044ee85d91ace18048f689f9124233a427b8913131e25b41ca83f319c6152c37f496d8c7a18d427b85d90036439400989370862008432184850e0e090c1228cd911d208944b683a519c60f342a586ad1aa61c52490c6430c7a24826bbc693174535d617692329ae70fb439a89e89ae318043954d6d8a123c926a9c0250c8e187c2918d5299eb077c3838cf49acf1cdc4f44641898e19026b1c4fb13e1357e301821c9ab7090411f88889a4715d43114d098be244aa450c1791141252e0b2854091b71cf44f148c7918e236c4a542058bce081243fc6b501d221fa67fc9a7126533de27b86ea934f278c34a89a699eb0fac1e190a699e738fc0d88efe99df33bc0d781b11dc533be70681ab1c21236e09888da99d3190c31e872919d21c9247fc241048a23fa674c3f70d81231e0998135118d338e32180210c324372573c5f702de2b9a670c4f10c4533660ee8707079e429a66ac8970a59333e3788b348ed31b7c3b44ccd8c163bd45234ccb9e763bf40d68e3c99830fac3018d5d253a266c0ef8707078625e420182cf004532fe0bc83dd2115327617890de9937005c0068c9a96fb10e482a4a778e06172c3f149638c0624da26cc43909b10a261448e8487eb0fd407d8218893b12745f0896309671d045e2449d96fa28c42ed849d0c3e281c30185ff15c206845ef816f14ed12764b18bc50966258c5e2849d0e6e2f9224ec8c317b22df45188963178a127484c8ae096fb176c4b18bc503ba47dc64e87370e7a2f945f1860121662e8c5f48937052619645be4c9d92c62f14100857d079e281c5f1873317c9326e301806701ee086a4b1c9631936) (ReplayFast.packedGroup 6 0x4e00980368847004c646441d8026338a206c01319d10d360098d528693004c6b943418026322219fc01313450cee0098c9a8663004c66a431780262512186c01318e50bce009897e85a7004c58542d18026286a166c013190d0ade0098ac684bb004c20640c78026031a00ac0130029093600988f6848b004c479424380260cc2120c013109108fe0098a2e8473004c46641e7802622fa033c01300cd075e00988b08333004c44b4163802634920acc013112104e6009813882ab004c0cc414f8026053a08dc013111503c6009815481db004c41040b7802611ca05ac01305a5024600987f8811b004c38540878026058a041c0130c9100a6009802880ff07f40ff838700ef168410e406d8d6a324a034c57d1d4101863018c1080bf17542c3405b97ce010e13d82771c6d00961e486e680430f1c3f4401b845244aa009c0211ace25ec030863d0c6a008432182410036191c11f80431246004c20083ff004a043c08384f709ea356c041899b21ca0bcc08c8a63214d009602d81e7137a1882009c0211246010c1738241047e38a408781090c4637bc02f8013038623fc0344013804a18d432386e30c861aac021801300360274459846f0af6231c8c58cff1e1d01a631a864705ce00840218923047e18f41208e29021e188c02f86e3020a266c08486430d560b9435e80130136070c2be857714be10cc25d8cff20b240347a88ed7016e41b2012c013004a056202fc635048a08fc1de8cd7064614ac6ac402180c2190c31e801b047e008446d82e505ce1b0425091231a9a24cc2d8860501fa090c1de84011246017c087800b048e254a02fc6350c861aac120823f00be4a62032c6531cf1010e02186430c7a18d432389dc80c7346c329867880bf4a4449989d9134e244c116822712f642ec47440438086278a02dc5a70b52429a026c3c50239010e39889e8807f3fac2de403d87ee35c201dc7a9009e14da01bc14f21b100d629d80f080673fdc8f28724805f15d48cc400986a60d341d2400180123e44000845708b63e8c0878e2680033e0c01d8009006a00dc23a8f911c4e00cc00081d7240e00240178f910002442201bc0091f2200d47138033000200dc7cd805f011600dc7cd866700123e4400091ab10b6442201bc03b08ca3eaa01ac00100123e4401b8fa3007a19a433280351ee500f6168808c806f010c01d4001807a000401f80371c4d010e2388faa807f010c7b98d371a7609ec7c1804d1ecd00de01e800100863dcc01d805b1f6600247c8803f1ece3e0c7d5846908e23e6c7d18109098a3a0c01b80650fee3af48a282d5221a27440348f22807f00f401f405b80b63dcc021c27904ee389c0218f6680b734dc69d8f83009a44847b3827b1c4d00f601e8f7304f209dc0318e26807b00ec0048f9100b63d9c13d8e271f56448423484711f663e6c01e8fa280b73e0c0048f910c9e34dc02d886b1f6630540258e83069212543fd885f0d320a3434b405b80123e4469b8d3b002e003403b807f1d7a3e6c7c18bc700b60aac1508e83123a021c1a4405b978e094c12b830d0c5a18bc166826d051604ea026c65d055a01b412a800f001a0c5c18691cd059a18dc145813b04d500ee02d80091f2202d4861804d1f6a024474180091f2200ec7138033016a430c1068487238e142c878856b21662a8405d833b16b5024601d8e2701da02447b380bf1f0502460048f910c9e02447cd82390d06216c8d5803b1c4e00cc05a90c3238e142c878824d05fe416c1968af51d79016e0488f9b00123e4401d8e27006602d4861820d238e142c878864f1f46124408d8e83000203b47d58f831f6a02fc7b3824d05fe416c93a8f2300b63aac11cc669132d02fe18e82b6812300247c8803b1c4e02d486191c70a16199c0488f7304f23eac884866700be215c42d914523564894336853d0352161a048cf830076389c02f80091f2200cc05a90c3041a193c05f8fb304ba3e8c0488491023608e212ec0bf1f6600247c8803b1c4e00cc05a90c3041a121c8e3850b21e209740868e83067613bc08386af1d8e3af48598f23083a2c8415d81ad04de0ba47788019001a0ffc951433b80123e4414682ad1ece09ec314425d80123e4405a90c3009902fe01d8e2700be00247c88033016a430c10684870cea027c16b826d1d7a0cec1a080bf221a202c3af825d1f46013469b8d3b0d0e1c4c7da425d80123e440198491023610f411cce83000203b613d817f1ecd02fe0048f91098e19ac0268fa2816b00ec71380091f2234dc69d87a7100a02fc13c827b0cfe3e0c7b98f67235a3e6c07682391f6621ac05a8017001a3fdc5e38b2f027508e686084c50d6e3af20ebc05d00b63dcc9078f22817f21640048f91005e442205ac2bb05ae13247b9403b807602d47cd403b932e00ec031cf671f0644447da403f8086000201dc66904ee00ec42c81d6807702d47cd80091f2200fc13b90c321e208344228487051a08e442b86c5017e0004277803b1f462834046403b84ba119c1968ebd00c600ea05fc0091f2200fc861811b017d08e633481d7801244247c840b5816a02fe0878fa2816b00247c88109020a3a0c0328ebc811b04247414087867e3eca026c0010692153a01dcf731f66162c7324035a2423eca004c0090f3e389a004c009011a00d40048423016a3e8c01d8f671b72)) (q (ReplayFast.packedGroup 6 0x17fc202840b081224dc4ce88a50b9a04cc28888290dd6240c94e855713322cdc4d7870511651bae4a288c70ade23142ff8937133a1734202840b0aee2294099851110621e3441481d90812088c4698d93135a0de404686ea92bf17fc6084945928a23aa4a9c5c90932067c2884945918a37bc2ed85ff0df524ce85d88c4924717244628405081610244bc86931009191e202840b0c8d247e26e8620923b117c0bb87149227155c00048ffa37a155c32548f78f1a239a479c3c30d36021a474c4810105236e4ce843b114923360588498918f3a84462c20b12f922fe0ec88d68c5718ac47785d1135922ce2fc87e68eef102c20387768c7b175c1d1420b841618f2458c73713dd082e445820b1351225e3b582591afd224627a9092911f03cc07887b29117180449b48638be6262242fc5230e29216e0bc8c6d223a1502363c43f21ce18b40068430841718f410589f90d8d205e2b2867706591bae32687e68c7b1cdc4f5420b8e6e082c4f544eba3de246a264c4c91de5082e36391ed09ba1bac47585d10c7a273c202840b080e1024275896501da24d405d8499101a205c419878d0a8a14fc9348165041646f448a44eb80c21bac47585d10c7a273c27588b50afa271c28d891510b3089409644eb939e0f540d4822f02e613ac2c3884312a91bae42c857d0c7a22d44e786790dd6245242cc5db0c7a121c030858723ee1b1c1e78be91fb63d7242bd00f093918f62b785770e6e27ac363863d109317641e78203021a47b231ec63d11d5208638f832f0389202e50e85108c7b22d431e89c6900b125c0cf850e8a3735343258671252e1a1c6a6868d0c7e0fe48de87090c96180c0ef85d913f2453438a909f0aae146c28447f9872a0e34168470b87ee0b42278c4f71a45018627b806109e247b436344f189e2018439b873d13dd13c603084f10e161cdc48d470b8bb213dc8f746eb87f22644363c73d13c918f6202840b0b9a04cc33d84e6838b1bf400040618e161b1c301806109ee1bac94e8165038a18f469187f703b21c4e39787050816101c20487128fef174c2e689ca8eef132441a85408e171fdc31e84f70eee174c38186c70c060184375929d02ca076420584071362348c4e185450be61c2a3fbc4f70eee18f42e686c700c21014205850f1a461fda3bbc0610d8e071431e877713dd1fde4168877105220cc94e81650c06102c203893705ce15144d08a11125d1b1e31e81d909e213dc36389190fee246c30086eb1a46242c48686430be624223fbc4f10d8e1cbc48c46c789e213dc31e84050816101c2ec802f0c42188c48685e90af6160429f890b112a20d44158dec8c7b0184278863d0d8e246445e8bed025613c448484f7080a102c20386231a4615ec486890b0be61e8e35b85148d8f0adc0e288ee8c7b0184202840b0c7a0adc301893709ee0b9c46886c7118a173c3d0c69507721b8e8a787108c7b018427888bd15921b8a030c4f111fa13dc03084f709e223f4301863d0d7a260231ec4f709e223f430186eb12e617340ec896f0c4615d431e85f312e91e7e2e984050816143a3bbc08d0c0213c4202840b080e246494e91fb0dd6188c0b285bf139615d42c089d3117215140998745906a1c7641585108e27274c2fa88370a8d1c2e26488348dc71cbc36246c7856e180c37588dc8d8b246c15b88f080c3018446546bd8bb2188235bc53f0d3320cc41441c5878617641f5929d0c06100c30f81c50aea330234bc3cf05a11a1674584988d07281c46b46678bee076c205840914ee199a33fc1db081610242cf8799042519e62fb92770f261d3431a466d83b6102c20485f70fc6199e41a86348c3b176c30e465d81360742326c5fb0bfa2702315c5d30b9e2342278c9f50aea15ec2c084f10c55190e2e5863c89e315d4202840b0c8620ac4e785f70c6a20f43cc927709e2193432e8667011a19b446585cd02661442336c08d0bee18d441e879924ee101420581e50a1e17243324667880a260c28a8ded025611ec478465d8bee18d441e879924ee05bc41581db0816102438291a50fc6088c2e4865d0ccb25ac8f988ca8cbb101428a812b08f623aa326c57b138d13c62ba857b0c86273c2fb8635107a1e6493b86490b7e19344e585cf133a13c48fd872f139919360ed840b081229dc2e485cd130226b485d88ee8c9317dc31a883d0f3249dc41581db080a102c264870306fe272c4c088990a22088c095847b11dd191e2e5850e8c8715d441a86430b1a18d44e746438af615d432185fb0bee26ca321c8350f22076c20584090c6a270c31e89d30c8620a441887e70f1a1c144ea808d12ea139c00d88e112be0f3c322c3f305a1190e202840b0a2204ac0998bed11c118f6202840b08121c0c7e988408c6b102c203816f0a8118ae2058407115a22ac2fb8ef303b6102c2048a77117218a42e485cd114a47cc4474629881620ac202850e8b1713743114517877a458a28ac5150b1e145a2a7d1170e82445c39d8735181113ae4418d4921151326204840b0fc512c62c7858d0a7d12267ba844d1eed11ce2ec871c80cb097456280ae80c7018c0324471827a0972233c60303ce087222fc4af1f7d048e0ee81230b79108e1f683c30bc6108a21ec287015d10de79491f309de2e8a01bc037086e27ec09b8a3c886f04c409a8a9c806f2a045148133174d) (q (ReplayFast.packedGroup 6 0x18ac47885db1bde26141e080b1025619243f489ae8c931014205840912a518ae25888c503d2142c067806109421acc31586490cda1a0e80b85868cdb231425086b3096218ac26a88d68c931354341459f89aa13ac06789d5140e238226ac59f09d6033c4ea864903d21734202840b0e3a1352324c8c503d2033c0998137115a42044a744d58c92167c06788c509d6275425086b30962206c4d98407081213542fd80e10ed62432324c59f019e231427589d5011a274c25086b303b212c40f4840b080e102453b881b09a226ca2cfc4eb0b3e17dc324866d0dd605bc45d46eb918a13ac2cf86490bee19b40bc896903d217340ec91d30e2627ba336c1e90b9a101420584070a82193668388348c9317dc0f485cd03b2231428584050816101c046853f099220d4381882b0c9222e42889081026e25622cfc4eb096223142cf84eb096223140f484070812266c94e80e102ca1ebc4e088c5133603840f484070962102494e81650f5e1734202840b0a8a20d44158511026604dc45490811291167e48d84a10d6618ac48444eb89d619340f485cd0dd513ae32684eb0b3e1e7c336896311791e7e499859f89d619342fa879f11a2176c2cf479f89d619342fa88c503d2101420587c303b61e7c4068811106620b43ef85db223626123efc8c50816101c45e894b25391e7e25888c5080a10243cf47c389d6193425888c5080a1024153880d0f3f12640588def11d51e3613f87c289d707a42e488c511d642ec4d444b183d213ac2e585cd0b92231425888ef135a034c6f744b189d607a42e688eb118a13ac2df81e90b92033c2028407130a04ac28a8829106647cc25889a089d71374067806109d626343c689950f3e1884301866d12011e7e03085d90e5e264a3c6c0cf00c213ac4c684dd118a02348fd89930bb61c0c46781d910c61322275c4dd09d647ec4f584dd09d6188430185e90c9a167c3c686eb83b21baa3c6c8bd0cdb076c375459f918a07a4202840b080e261409586b70a2113ae2ed85d709d617642cf89bb0be6137c38989ac8b3f033c4d084df136513ae0ec88d109be22fa153c40b08121c142fa87e6841719944c041e9841625f40f482a70b3e1b1447880cf080a331c311857d117613ac4f7806b1982210c29585271236256c11181311dd113ae2ea8cc70c4615f445d80cf13aa1c0c2e9866d09d51c4e38184c88d8b175433fc601198e1882315c40b080e10242f984d11e0614fa264c40b080e13222cfc1e9139a023415388dd0fee0fb40ec859f2102272c38180cf1386102c20386b10c56242c2fb84c88c5701840f489cd0c02101c44b90531a1640722cfc061019e161c46342a783d2033c030859f054e273480b8587140d0a9e21d85db03ca101c20482a7140e187c31186c5117617a426e8635138220e43a784d301d20b944a342a78876176c4c281e5019e018420284070a5614a415391fb0c550a9e2ed89850a5214ac21d81e5019e01842028407054e18ae36288bb02de3d1c23f9034854f18642ed89851bde077438482a70941167e2ed89851bde07740f480cf13aa270c3848601094247ec50382a781520a9a0f4c8c503d2271c39789e511863a820f4c8eb041625f439789e503d219342fa840b080e167c8e9853f107a1f7c4e3891512ca210c65f89548b3f17d420584070a7e20f43cc8915116a12d61f281ed844622620f4c64d0b3e07940ec871f019e4a740b2867f0ba61c4c0f48cc112c618aa0f4c5d307d64a74202839d000207b40f4857d037e272c4ce8e6f1e1212d44bc47138b7e266c070860300c2102c204917515d613744c98fc1137d193606789ce8bfb0f9c8b0459f83b21744389859f0f1a1bac2fe80cf03b2174438986eb13861754301864d0c3d17f60678061131a17440ec87050816101c204890d0bfa1f8c4d9881b09be134c07482e112791e3606786eb125d1c4e067820b0dd625d22cfc5d103b2033c2cf878d0c064a7457581650e251e3605d85d103b21bac2e881d90e0a033c0308405081610244c6890d0bfa20fc40989b309be12622cfc5d103b21c14067840b0812193437589c3121a15f42fe88ad0b3e088c47b46eb8e0a102c20384090bea4852326c5d103b24a740b2864d0cff1c142fa87768c9b033c4e1857d19821cbc4e940cf80c2101420388c70ade23144a286eb090e193494e85550aae0b9c067892d017640dc7568e9e819f2314463864d253a155c59b82e7128a1bac2e88577080a102c459867f02661444414878d13de033c49d478d83b2102c20487050fce17e439789be8cff22e439788ba8c9b23144a288c70aee193433f88b3026622e43cf872f105222ec172889b0f721f542508d4f113a1acc162889e8cff23144a286eb0ba2076446385770ade102c20488ab1216088c3c689cd0e0a17f43f3878311ce0b9c496464d918a251437585d103b2231c2bb856f0816102432688ab1216088c3c689cd0e0a17f41f287e70cfe1e0c0b6928303ee25744a683a7123f0f9c8ac478d918e15bc2bb88ab128a088c4628407166e353c2ab855312ba05b478c464d928a1bac2e888c70aee10142058511105220c43c688b50c9a2452459c6eb0bfe176448f89228c9b23144a286eb0ba2076420584090446234c3d68d9306f21f9c32688a585ce24e2326c8c5011a1932375c94503b2231446385770ade) (ReplayFast.packedGroup 6 0x7f403f85a1070e059483e80e1137e13843d746298bd6102c20383830c5220d42a0816500fe19b21c1c0cb018619b403391bd0e621cfc4c14309880a102451680b10196030c0688077123223e44818695093e2044416864680ef019c03b4295817e106c202840b080e076c2fb862b0dd61ddc38e87330e8a1e044d68295145a02c41848541106a203c3fa89be861328b40b2817912ce0da408481ce852b1014205840902560524288852f12b220bc41883790706204c3a987130c92125c14a83088f031bac3bb8405081642cc5f68583025611c4288878110511d1638e841b017e1bac3bb862b0352101420489cb11b642cc5f68583016211c43c0880d0e891e062fb81db0816101c20488330fce19e42a047338c561ccc4e58f2912591cce37587770c5617dc0ed84050816101c45290b317da160c09584710a2214bc33c923110511c7620d80bf0dd61ddc31585f703b61014203871d0f020f2c0688f2903fa272c4c0812b028e08b4399852e8f03076c2028929127224b41168bed0b0604ac68c852e8eef17042e1899c8e3b02fc20d86eb0c5617dc38e880d105221343bb89ad130208b438986168eef1014205840921662fb4058812b0a2226743a2cd77093d1c76375862b0bee076c202840b080e102441987e70a821d1438e896b135a08b42c18d188e8b101420390b3130208b468c8d211a5632a46f884611a1a3efc14a8d2e8e3b101420380cb0e3a2fb44c0822d0e6734646908d2b08c210ba38ec0b1025611c433c85830e2619244e5471389c226fa33cc405080e19e2375c62b0bee076c03084050816101c20489df138a26948598bed0b061724238812b0a2220a441987e70a8219e668c8d8f041201e46694643880a1024494866712d518ae38787030bee076c20584090c263c9c31587e70eee20a40bc864707820afc4ae461380c2190c4e2441b817e01842f288af2176034c846820321661ecc06c8389070e04f4153841b121e277c30989c503b6190a20dc41b0cda19e2153c203070e1a0c10c899f030e0a9c033468381ee1a0a0c4c189036e1a0e07980288cf324644c083411161106e2f5812b0a7a101420381db0c56272c4c0852f045a34646908d2b0cca118420d81cb252a259a315c1db0e7e18aa105c067237a082a336c73f11f91996205840710b518ae32189728c2701842f989b48b3f1d044be452f880a102c20485c1101502fe05f88b488c7101c20484d11032185a032c1b707e2178410c907d032616b412e8065076906de07b8c26817f0b3405f816502de06dc45e8735237a23c20dbc0bf02de0b340db874102ca23f48de89830cca1cc44c0420b8e7e1ce44f741b782ca05bc48a83eb043208742d081010ff9033e4e58731139902fe16685eb019e102c2038541106a20f43c0820b0b3e118c48a83eb250218ac5f48ba321323ca48e58bed216602fc349812b016206d40db86130a5e253487e892c8a5f2fb45f48405118614bc3758fd7124e24ec123895a8c57167c10589150c561cd439d89ee8c5726e439d89ca88c7033c166859f0416101c20585eb0a8220e43a78835101e18ac2314665a1321cd44c144638cca101c20585eb0a8220f43c0846317d919963a085eb080a101c47e89810e06171439887771306347468a8d2708c2225a315c2350c26185447e866513021cc44c18c770c55199620284092166233433246678d2a127a2cfc20b11ba167c3a088ca8b3f22f439a88f10c12107439d88ee883b177c20e45458c12108a105c407081617ac2a0883d0f021e640ed86790456084c1bf87770b7e170c2e288eb0456082c4c28463825606d21dac0f121b50b3603089da854f16b403241ab81ee223a0cfc3c107d60b32067c061019e151434188e5121e06ac030866d134a199c4ef85cb033e16842d382a712a20ed434a873312620b9c4bb42a78a1637c4202840b078e49746be9177054e20a4288812b065607f41c883990186357446a42a78bea14f4205840710660a9c2a0859f035e118a0cfc5cb00c21014205840913fe24c434a83b512a20f1c3b68203025602c4288819f093d19b6030866713be42ec39989768ccf17d4202840b080e179c1e7907302561e8a2c1c3cf0bce23ec1028051063210d432d86d88357018434188e50a8a142c29e866d0b06199c38985f50e0a101420582a70eee20a428881ab1f11199e29e850b0ccd160e0308405080e365c6c58c7f08d2160a336c0610d0623942a2866d0e2717242e589a523e6277a336c5f50a1614f4336859f080a102c20381af03621d142a0466d8bea1c14202840b054e1ddc414866c8dd717d438284051b2e3e240d787768d071cd42a2466d835a1442231c4631b6a11bc642446388c2118c647466780c216122cfc061080a101c6938d1d0b3e345203bc3eb00ee261231ac82b2235151606789150a8a27aa315c76b01c2101c20485eb046a136c4b74545a37a0594203840b0a8a20d441584050c561704287462b80c2239484c864713bd167e230858289d705948de44d58e822602258c25f066d07a609a8514819f0184205840903b619e42fb816f0c6a199c41a883d0e9a20ac3cc80cf04260dfc42085c10b9223944bb90bb1349033e0308405045623944ef8bed02561452030c8c503d2142c067806109d6135425889d511c21a0c2cf44b189aa13ac25888c503d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d1e0f08fec8e8b011c02881d08e7f31c402384888e670dbc812472386de3dea160c2c11edd1c7634680ad09091c4e097872a87330e643f646eb85e20d8a34fc6a50d3e020a36cc6bf199240ba369c37506b11b462d280ae8ccb0a1415c40d7831e1992064c0c901ad19e635186e68cdb063c2b2807303a1199e2e085c3187519960c280288cab1cec58a46498e6a3182323cbe90e962e8a321c1311a5918d639b8c60852f1ec41d483d704fe0a5c91440d781ae00a2315c6a30d3a020a314ca151e2d184e09a92328c1f1d0460045e585da2232165c3eb0c0612841658b36864f15f41934499882e12622cfc3cb0da1018603087488b2b01843a3406380c6346a2c1c13102662eca2b8cead1ebe21d22a2c5d3110514be65e89168a0f1cec62f44d189a2318226dc16d124913463988c5e89930fe438381df07861e6c49580ab23b2192a256d1b504d601ec401449781d21f3a024c5db0f5641cc024846387e2119c0528a0288c30f34168440ba45644aa204c60307d60f0c660880915d5101e1ba835e880b19c4383812f21220bc489c403b84a6398c01d43178bba031c214915a859b19dc268428f966a333c0b1423985e60c5c2b1419d8c0a0e1c1c6872b229a0d3209cc60509fe177c3838715218a1b6c1c3838d069a450439540bf8cbe10b2030c23909b60b3403080bf044e08c420483ed122a22d4304864b23120b2a05fc409017e26ec11c86b300c20b342e385ed08c6160c26d8545059a13844d440bf922a136c1f682390d6602fc09c834d0d7226ec0ce89428273273c16685f10cca136c1f682390b060f0c38380bf00c2171c0ec84c912ca101439181990dde0bcc20e81390d1e16a4147928a880b10142038ddf1b5a37143398461087d08e605f84db059a018411c840907da1e6c1a68331122a273c4b28227095908e62048061059a08e411882270b06136c891879b0e4e28cc302889506d244e211cc58309b6102489187270b42181489c91c904721a4c34d82cd00c226a44dd8c69126910264f58735059906761668061044e0b342f684070812067205fc58309b615c403082cd0b8e1014204873513d6141c20592ad251616843499123092e1acc4068773017d102e31785830c5a136c1e18243059a271c39a89eb00c20764202811b0cbe255420581370462183c2978ced146622d40e58d9a8b070b3439d89e48ae326ec16684e10a0f136c16689a90e7627941e185e30d42431226dc59f059913562ef80910e291346868844700f20ce2256c2cd0bd619920cecfbd01d20672205c061081627c2254c5df0e321c541c486a10d360664198865503ad127e1f986ef0e5911c628286d2883708947de41638e121cac272838702c616f434490c484b3322c27f8609067209642b343f581f60ce21c1c13121350d0627990d2833b420c26d4103861a0d3459a83f7033901de1e78103118201dc102420187f20d0203fc20110f60e241c380cb018601fa153c7b301a6179406c813d054d0c2630384ff0bc2077410d907d133e05541cb920c852b181c341821b0612267a081c0511d22417436c4061859a1cd40304077995a1b62030c2cd00ee23ac14a806113d627942f0838280c31d0403b88eb052a1014205840907ea27bc4c189cd067e170448d80610a1e076c2f8882902061f9a1fac29513ca01dc47585e7070710342cf42598ada15c412c41038bce1c1c0ee8405080e42cc5f68d2b1a3234842948103095211847af433f8c0e21a41f590b317da0cfc10e40618bce10341c188bb0456018448d438397da04ac85985e7081a1014483843b123627340ed85f10a5e42ec2388583031e19e468043098186055203bc077139d018685d8061135d0a5639d82cc8417155c7ce40bf9376101c20485ed09a1018603089e1080a102c30383eb10d2067c10e8d5d138203844e6819504ba138405f8a2d0c6a206a0dec507032a050c3b341818c0a108a05fc407081217b4269407791d6106c05f806100ee10ec89290d7040221ec1c483870196030c03f8181037a26b42e189de837b01842e285cf134906060588061080a102c204818113be269448789310e06076c2fb86950fce203424f41818162102c20485eb0302076c26a87030e7e1f9c40686428313060c0c6825c83030e0c48c407f83021a0c033821880ef02fc20d829500ee42cc5f69129018604f403f81bd0312242c84c868300ce2734401873912e506265f6812b080a102c2038188837b2fb40958061080a102c20389c5121e144484c882913c220cc2fa853e80ff01843bb89c50b92269203bc06100ee16342ca8f270c26277a03bc061080a102c2038077025601fc4ef89cb031314444148833249501fe03b813d028e04ac202840b081201fc288882f1062204c3a98189016203440de89030cce23e20dec0d1018602c4030868300ce200c1c18643041626920c4c149027a051c09580610e76243c4a88189019e25840de8d75250225da067c683095901fe03089c512161a0c3b580ce80ef018403f89c51396242c03b8a2d0e7e25ca03bc0cb018601dc1c1407f80c201fc4ef89a5121e0c2406580c3041601dc4bb430980c2101420581fd07961e84498420b80c2101420480b10196030c068806712620fd434a893f093e1edc5f5407f861218a448c89ad130201fc06580c3041501fe203840903fe) (ReplayFast.packedGroup 6 0x21440ef906910d222ac462819e91570fb43028709078628cc89182e70e5248640558371227e4a2a0cfc19f108222a611888958e762af2428c33f017a067c4288895081a179c2da8a16912b2104428c33f017a067c118822b10a210342f38a6490a3067c41cc22b0ca916461ed91b2867f223c05e859110720cfc4314839833e199e11586118e6a2c5a2e2cbed0e0e0f040ee83e70a2e07840af4591833e223c2aec23105831cd455f420b8e6a22d20cfc19f171e067c05e82c1144e164420685e70c0a448c1f687291a9e0b9c2e2855d04162b5a2aec5c30be2157430b45c5833e13845ca4591833e20ba2aec84d109e41dc3c2912b11510b0641f819f817a15742c885bf0b1a170c2e2861105821c7c3029123081a22b4359819f1606286461a42c19072157433385bf017a0f0c86287190cb2170c2e38851111e2a9c356819f130a1a1c095852b21663e9c45582c11609199e39a866690a3170c2e38f29154d20e641c855c900f1cec554455d912a157405e8d4f10a2201a2aec55d0c1922ce0b68a928abb02f444a855d0c0a0fb420687292246179c45988bb119a233e2708aac919b082c53248bb9166157430280bd112a448c20e860b117613841738b63076e3bd45838c49226a0594950480786e228ca105c807041644d245dc8bb10a318141f687290de210342d4912307861c1c40c91c50d1e214494548bb8c0a353c20e82e7119a02ec45d880710d2040473e48bb96122b642f28ae0916702f42ae860522461acc44a840d0bce22ec55680bd0aba181489186b3117617c46a788b305ce2f4c5b188e70f0641dc8958ccc919b2d34465cb670bca2d42459c5f10c0a448c17388b30c2e213c3c288e7144122ce35988bb07c2353c492816d17a515a6098929a8abb02f439a855d162e0fac3038807043a15a442dc4e1091915a64898f9c8abb223c44a87070e6a02f4173855d157e07745d18be9086e42cc05385690a2e3d4c000456997462fa432c86ad0d0e2fb409590b307861d2c46182c18be24a6c5f283e7080604042b482c08abb0b9c44783c310b62efc421891f0be21574895879118b222cc5bb485b840e223c441878320ee216a2aec5f116aa2f6c2ae84e117ad231e39d8c42917f239c05d8cea912b02f4431860507da353c3949123117e195431391350aae1cec5a2889517c5231608e91d091831cec5ba48bf90c6353c42085f10e762f8c895816d0f261f6419b825f168922f6270928c917717c465248b98be23ef4895873b17a922d639d8ac091671e143d648b18bce10320cfc607033d22b62e385bf1b1a1034555419f867e067c79348ab8d6a30ca33ac67519c90b0675c82c11f4d22a653e88e71691229624e88e716a1227e5568a7f0d6a2afa42dcb171f7a3142428c3a5061e28ca403c10710d1032640380c88a0b13fc28248218bc623ca32bc2750cad15a62b48b388fbf33cc7bd438387660e0a1ccc3c50731145e1f3851688cf0fc423347818a7a20823aec7c31c2d03fe0d480fe8e67088c65845ed8446470a11fc3cf047d17861eb83d915ad02f63a080bc89b70f2408d871884b7138436840bd817a06f65fb84e117f502f63a085e1037a02f45c08a2315a6170c12d8d4f16f60f7426d45e18e8202f439985e10e6a2fe42e185f10bda185a2f0cbf70e6602f40de8a370b86353c1f085f1124a185c0b6884d20ee1782399c1bd15d917b642690771f7a2ff22f0cadb1f7a2f0a2aec5c30eb90c4e4218ba4837b1d040de43098c961bb43788d4d07f2077c1e683091af218ac38b88190bbe1a3c2618cfb06260ae20dec1bd0f850c2606680c50f010ad6142834c837b048c0de8bf684b71cd45c241bd8f6e28dc05e864b1a9a1bc48e2813917f6353435985c30bda185c42688510ee61dfc42d80e10672059454a926117fd06560aa821c817b1d0405e41758bc2181c18480cb133d047630381bd023a032c061868302aa086a08ec607037a054c06781550d06096a05ec60b017a153c6a78194817b0654834850d1e52157411580bd0e6a2bc205ed0b3079e179c38381dd07e6181469e80bd056a05d42de811d09fe057a2aecd4f052b1cd451c4195946e0a5411582310fbe182c2a7860703be1c241fc8d4d0c961dac8de8d5d0e3a155c07981950aba05542de889f04ba17840a986b10e65054e1e3815303f9227e39d8a96852b28dc115823115da2a54091c6070e0e2e8c2f390b322520a4c09182948da31cd45fe425ba0fa0e4c368899e809f413c226903c8097096c027804b040922767bc8f7f1b3e3da212cc19b0dea096244dc3bf07da2cb42014569972247e41a38568912b097c7b7488f8e6a2952446c73b189d218e39a873b18cd1096212847490b717b473448418e76294a41fc735173d20e62e285c30e6a311a417c73b1739206e39d8c5690331b0c0978a9e902f431438b85df20b5204e59285e5167d202e39d8b44901316dc1d247f78c0a34f23fac5330a6a1b6c21847ed850602ba132c62d04c907860f090e8819300a406480ae8fbf1cec577437b88fa03a41bd47c38e821cec60247b78e6a301a3b4c5df0ed1036e1e280da8f5f468c89b47a3885a197c635479f8e6a31623c0c155237909162f182448cf3075c1a44505879a168c28287190cf243123bbc18b0c0e205c8cb47498e921d9e226845b1c391d267c284551c35)) (q (ReplayFast.packedGroup 6 0x23e62f9847d09be32ea0cac6070329221e44387bf110a1f6416248f5a0d21022477c3731039050e1e3876d0286097410148cf8ee2476a453c0bb1bb2239a225c3d705da112c1bb440587f2353432581df1ade229c184840481db03b4528480783321cb224dc2f1065503b624d80ed05ce25e4349808d148e288452a82e5144e09fc4038a05076e22fa403ca2714420adc50b806d149103b624d80ed146e22a45108a47119e289c1eb880711c62812403c6010bb20f3c5d18be90c8a13bc32c86ad0d0e00744038162919f2884523870b079e28144518dc3142d231e27b91ec900f44e42a589f881db126c4638a37119a287c513860101da00cc4038a30919b1cdc52a48c789360f3438588a994aa229639b8a36913737c415c488d890a098a24dca51148e2234173849b14a521f63588fae8937126c510869515922814949887c911b294c42dc73d146d201e1b98cf08fcf23d478e43b583420ed20cfc7e503da22b442d8231033e1f9c141880690b707b44728413915a1f9441c828303da182c55385c7187a2c040b7841303420b6c5d788430b0a49645804413915a07b461e87e510720a0c5808aa70b8e21442098bae90a305bc16d483983da231a16dc2db11051e6e3cd828a8fcf08d41188a8a8da32b7c38e86d10909054e8de81b70ed6064c12e81530d051f960f6860c867f0cfc3c145ef91ce2d9a2aec3f117c914b61d483fc83db1d040f6450d9d862b9a270d07906ef0eac1a7c3d707f90c5602c823a83db03e40f6834f062a426445d434f86ee07b42e188ad152a30045ac82310bd60d3a1bbc31503da03e44568a95046222ec6008d790bbe2ffc27d8d4d0c960fe454a81df13e22e941718404869f239c3c2884f11990c560f687c2849b1e0c41987e483db03e40ef83eb03da1c1c1e1824d25023ca45d18be917da42cc32c81010d5a086434583a5067a0c52126c1ed01f222b4141824c867f20cc84a428385ce008a126c55d115a0b9c2e18649116a0b042f588e70f0a213c42d861684231cd45df41ed81f222b40f6821110c60f041f581df1a9a192c3b591d10ce202ac2974211a5020fac0ef88630c12353432591bd23a23574338834b05060d84881889b049907b645488ad05ce07b42f585c3118222544738785109e0cfc30b41ed98be2adc5b6869518d2312a07cc1ed01f20ddc077821104562bb2108c1ed01f20ddc0778aed03da03e41bb80ef17462fa432c83cf03ba22b427086ad0d161a1c60081bd02de17c438485c30c2e2494426885107a60f8483b852d074a2e0c108834f2149138607c8f2906ed03be1f691cb01dd0dde305875d107223e20fac7930fb212c207cc1ed120203e42868aed115a2a5460081bd02de17c40ed85c30c2e32d4492884d174a0dfc42187e681f323f445680f905ce07d41bb84e10be2233c4468843082617bc3c88785114a239c0968b6686ef05bc2f885c3124a0ddc1f088ef05ca29fa477c5c30c2e213c3c288fb1b26239c4218b6683eb22b417385f10b862adc5b688e70f0a213c477861681f32c3407c8a650bd6170c30b8cb5109a213c56c87851056210c0fa488d89c222343c3877f11d604c45d8490191fa23e43e148fd846208ac53248f9915a23e428348fb8b86185c4278785196a239c5a648f98caa0cfc0b785c3124a0f84172882e911b13842e188cf11062ec22f7d12b17a50cfe270888c83db07b419f88bb0cce22b443186490bce17bc58b898502de0b940958b9f07c22a4a19fc1ed067e22b4431864917462fa432c86ad0c7e13bc2e188fb0c2a22b437c8000867f218c79481ed915a17bc47c8649067e185439a8b17180e2afc5bb88e70f0641dc0f683e105ca2e7a19fc5c311fa0cfc30b884f0f0a2afc47388b491fb170c47dc611045605bc1f2892491f30b9c45d42db82620b6a47bc25f1e650ed61b78f1682b3138465b40f182e64252032c1b700ca03cc0ac83b501e20e24065825d03ce3f9a479c24704be3d5a1e5c101216502de1e580d1016d23c689c928883eb29940fa8b0885070a0c0268c9e91df138462547e78bd6170c5ff84fb0fce11f45fd479b81561b42077c3c107da07743848ba317da42cc1728a33086e47140538727074a460407740238c120fe46ae91bd0ed6077c38483c30f3628cc05580228b07160c5418135155d02de8de876b06c202dc0fe46d1a272322a1bcc1e7237907d60ec84fb1b2607d409983788a2319c42974287850e1b421bcc51106f236da2a1c1730a8523ae11591e08e0344a43808bec915b02f445688e58e822fda470c741152923763a08bfa8cdf1d045ac425b8bbe465409c40bd84b6181c33780bc91b71a24356425b84b622b4462c741146d1d1e51088e71409057e3a3815e916b1cd45bb480f95a21a5458a46d187de458a12dc0bd0c1622b4462825b0c0a0fdc6b487290eba1ae435d823e84b71b4445688b50e8208ac2f885c304b6185a368c8c5115a1d04305854f17461a4c427880f146a1b4207cc4e1160d03d607a80f90051235e2f38ba309de136a46ac4172085231645680bd05c62314468c74115d9231628688bb1a9e23142f885c30e821434466c1bd0c2d23162f8885091771d043db48b58e6a1d0457848ad85ca02f2428c84d109e41dc3c2912b11490cfe118822b14cd067e0cf8a0f044e27f20cfc2310456297205ec0bd067e) (q (ReplayFast.packedGroup 6 0xc121e5c01b1806474c1e544c985ca2e6a1e5cb7317760ec400d8c03168648e41e58be105da0b945cd830586661f5c3e583048797006c60182e50036300c1798a5109922dcc5cd827f07ce48e463283c3080648dc62686c30d6a0f2c58987cf1ff203841a588028797088c0748abb07963b2a264cb9b247231941e19237189a1b0c35a8f6488171bdc1b142f396e6006c60180ef15760edc1f682f31086470462a8a5108162c4c11192a102da05bc7548be085e72d0c5dd92390036300c1e1923716e603bc55d83b707da0b945cd827f09920bcc15f8b1317c23514176825f1a7e1f1c7ab44c98036300c1728b9b189a2eec0778abb07da2dcc528840b02622c4c1118c9307c21acc15e923d18b512fe04d857f03a90c3e8e487190d360c3c1d282cf051621a464f88028953390c0d78f3e893f091c77d4483826e3f8c6514429820e1daa205c1df2312008c3b5906911550ce65c9825f16750bce264876a858717341a2812b14dd096609b91db216e466a0ebc31f0e3105c60b692a0817304c40b780b385b606d42c787550ef5006e6dd80b30036310405c8be103ae05c20f9c3d507560ff421487f083af31341fb85fb03ae29448f98abb044a171462d8605048a48f43948bbb0d720c342f2825b18a9075e11485c518b609142058bba817302cc05c8171a3122c4a05cc01b188202cc1ec8b73075602e48f9811b15762eec11283fd0fe21e148ed8c5502d30bcc254869b0d421b540eb833081730f645b983ab14a208a448a83fc816736ec0598be116e62e6c1d5801b188247cc55d80b914a208bc1bb87f10f0a10a43d685228173006c6208b73173624048f98abb044a120c1bb40b39b76127c5898b9b16e6006c620909908e2337c5288abb045e0ddc3f887850f5a315412c8c5b0fe61dfc3f787b903b20cbc13f83d70756275c5dd813103e632bc0dc80b9016605940b881690672165407087a7198a0b0a24fc01b18822e6c5b991f3157608941eb83ab07fa006c6208b9b23e62aec241c22517b911c61e4908e885304c41769220869325c48ae84be8237178c1b382f11d260f241fb86dd02350c06651904706010bce63c84a909aa1b6c35d8330852f3be424f4289897612f42148483005107ce3c281f903e6164c14b4245848a1a6c3508679061a1b5c23842458bc649bc63c82450dba1aec1a44269a2aa461a08dc6d705e6075c87f828904d2046a179c5e305e60a240cc444b8d361a840cc41138d42091207dc22f11c5006e6dd801b07f6121c0678b7316260eac84c8abb0ba208bc47387850fe20ddc5cd80fb0672059416d92a10a45006e6dd83fb090e033c225811304522dcc5f08bbb189a17ec00d879120ee1e143f785c511ce0ddc62d8abb173635a435c88d6889736ec08983d907f6121c06782291a9e2eec62d884313da3152089c3fb1cce0fec24380cf0a1a0f6411481130ba2220c3c1907711c62462089c50d05fe0fec24380cf04521c1c22583f7093a2aec2e281dd079e2e8c5f4864718b613bc32c86d51ad2360408944e185e61ca2225c2ff04522dcc5cd84e1089524665b0801b169d112e11481db093a488c225450d87b20fec24380cf123236ec1fd8487019e353c55d850d18b5012e1e785e7227a012a48cc5d10bda245e7548dba922b1fbc83b88991d51243e814911d24851dde3bb9002921b09bc1b1490b88fa1bfa1c2c3850fb31f6419947eb8d6a1faa451c4e11f7914460ef876b07f2192c6a68c990a21061e79488da819f228c62040c981a21a0c06781870191228e8ef88a288972e6c5b98bbb08962f82467c3ad119d228e4518c02896305e481490bd09610c061d98300921338142584903821a0012454c0930051228e69488a305c6319404789011e522aec1038225115119d61f990ff1ce219d439648a3811e3194481918916262dcc46d88a31575240e5b988db1576228c480cb1311fb18241fc907491470894451413f827e053401448db8bce4234892864691532c4c1ec8c4d075a2e6c6598fbc84b715cc27f825a8f1b0f3409c869d048511062b984408b8b04b4807852398aa210c5dd40a79ac63152052c47d0d6a172438284fb1bba1c82047c08f14a202942ff8523198e1af42e240a5811e0b9c291808f14a2029420485c4814b148c0478a51014e171438f82e512f201ac27786590d5a18fc37c871f0d86285c9498a49144e1ad40748ea51db649ec05280fc814f029c2e2c72f14a5029e6f780a71186043431140a788f601ac5ab82e51bde25e405384371b0a17146d8826d021238a450f4523811e0b9c0478a51148e148c454929305ca1e32454ca55011a294a3c6c5cf1442289c34a8b1c8a472b2452a40ed8d6a03a43c6408f946e23340768a51011e148c1fc846110b71cf452946ff8be6306a291cfdb0a46285a047ca510dfe216c5298dc3011e22a237fc85b0dfd12662e4847d09be126237fca5101da22945298a1714aa148c1e7870b011f23f40474523946e0894502408f8c021c242ec89f90ff2023c291854b8e561ca477c8671025e240437f408f8c0217644fc91ed0792210c27b8719218a161c36e84ef011e00740b1c54b02c5148e1c38719218a1d2c29186db11b524062a5914c91fb0fcc30087090bb227e416891ed0ff23f7427b88c91a9e19c42c3812f238a1a3442f48fb87920b42443c8870e41) (ReplayFast.packedGroup 6 0xa565bc82cf052a420441f42cf96f2008c14a8a27105e20fc56b884301de08ac53f819f0b8e1a9c2f1840d172e2d2c5cc8d510f590a563a08b82828b00844324023804623f40a241ab8852487a011c023035628ac0f68bae8357008c0d581450c12108c09741ab8046066e3a08ba4828b008c108406f80ca06ac0a2821900de04420a9ccb9191504be39d8bbc80470a5447e802281b70b344368c8a80470a543a0802301b60f1409740db81b622b2011c15303360b3c0118840859f28dc0a9c76b01e646f430483f90e12077c0cd8153033e11c41de842309920bc41b2851703ce167c8db8675051610a4167862f019e440486444c98ed603cc1fc86091aba46f41b084c9040223b487b44718336054c238819e82a742643b580f307f218246ae8152833716a4456860908460fe41de819b0c4e46f43b581df1016353432584030156155c64882771c5916e611892608b5322b4238c60b08e21d72297c747148d04be1fc81df1a9a192c0978671050a14ba14ac741052a3a3c3db454f8d6a2fea187c3c90a9d0a563a0886307920c3c2a787e505290c3e1e4870703be0fac1738403111e0d943f285e3061d167e2dc8cc288671a9c45a42218fca223a064cf1113fe167c09e85a50191065e07b819681b7192c6a686710c120fe438481df04421bb434f88190c5e0a148de82770852036c2b0855708ee10cc433415382a6090430483f91aba46f41b088ed0ed60f1c0ab924d09923372110ce15090220620cdc3f904421fdc37a819b013e1baa2afc19f21321f922a7d08f1175144689c85108a1b22f447344d98fb21ef2264c70903be2a6c3cd83a489830f642a7435183be1c241fc8d4d0c961dac1a891bc880b0bb41ed922909810f7e1f08fb8876b0f64286434984520ff2021c04300360f7a021c043069210a400d83b505ce0b946a686290b521324325842904ee033c15c8b428693006c1ef8bbb06920404082810700860ed485d82e505ce006c1f68b7318c648e45cd8b431576174c33c8693099233f489187291df2027c33884bb080a028a1a4c01b06920f7e88c8c6286932eec02183b5217644b417282e700360f7c279810d09ba2dcc6318b1317362d0c6268c29076209fc38183e101d217ec1a486b31bd6461c5f087c11a9e205426c8c5a869330a462692390e4e4674891855f18b616842d6843906923b12314d1c50c5a42c21efc043076a42ec89682e505ce006c5b98c6324722c4c5cd8b43157631341d8870304fe0f8407485d30cf21a4c26483df1bd6461c5f087bb1a9e1ec431480b10b350f7e00282e505ce1acc262919d1d8a0f7c5c88e0304f23afa33cc27f07620a6676682988c8f0bb412f8c6d02f2447a314c3df0221153e11486ce82eb06ac0ba44bb8976440421388e88147028c71882791f85010e5a180430036153c17382e50d5e455c3618d4b0c5248e47fa46298ede1e7472f8279201517e6729844d1c9917b61c4898a8b63004400681a68b5346f41fc81df0e1210043b5864b1a9a0d46055835084ef04143b540a384ee09ec71c404380360ed417382e50d5e455c0218b4301461dbc082810f0b521dbc89080710fee48e400545a99f9e09dc7ff40a38086006c1da82e722ae1abc1728b4324723f3c12a82530c5a003413784e48087006c1da82e705ca48e45a1840122ae1abc021876f020a043c0058d4f06e2026c051404380060fb438480430b52016c12a82530c5a18bc00786c10516460439345a98e1247e409d87270d1e45aa021c0030e1235140218be704aa094c318862f001e00446684237846e31d22cac07521f61d6a272ce4104f23ffa270ce4b1cad101677c8a4d0dd10ed600d875c869b003c00680888613003c6df42f98132025401442b98222355c71440a7823e457a00dc01b0d4e029a15ad1b500e20442053c01b05ce029a078c0f11e5647d20d2c2f906b1033e080876a814f029c00d80cf080a399a067c01b05ce399c06781a9034a0dcc2ca886509c2029c421801b1ade0f3458983091efa0ad462082b9019a043421a8f79091e3dd215ccf7d1cee0ed415c42b587260ad2184c0cf0352069427080a71086006c6b783cd0d3a0c24156834d1e2e0e443d7832289c3068431443b5892a343a184c1a5019e05b45f041a580360b9c0d28e66860b37c403141a5814e0bc400d83cd07e635bc144896d19f606640d286a8851316a42d884e109c9029e00d82e7014e0b8c00d42059f7e226a053cc031776029c06781a906de006c2ca82051b762c4c6bc85df02ba2ac418481a90b0a3bfa102c595014e033c0d4836f0036081c1148305076a36ec3c686f10001029e6018205019e006c2ca8dbb1d522eec5898abb1af208bc2ef80a6840b300c1ec80cf040a36ec7548c4117760a2455d4205819e006c068820502562b9c48b43b5835205741da8ee7176a2a122e2c4fb106e40a2067c01b05ce006c35380ce8b2b3ca400d40f18bea03c22c9d16f039d163e1f289ec8a470ec413f87ea8a1b089446744c992e2478a0a0c2f702823f9a1efc76f0dc90f2e1128d62876b05745588ee6860b28541da42898ba217b2063c0c705110bce4738ad511f102ce09880b285930f8c164401b85e6319400d8c03060a13245a18be107be31342fc86b5110d0c1600d8c030786247c5dd8b730036300c5a1923907962f8426482ed0762)))) (q (q (ReplayFast.packedGroup 6 0x1e410c462980ce086a306c137082e19ec3e845f5826204d454745dd82e60b6a26bc7db0fba1d3c41d84d689333cbc24c45c389f6324c262853e8b7316c43a242898512170c85d80ef0b7208822e1c28923e616ec2dcc2890b6b3ca40f742898b7216d414441ed942e07b458045b58b6a218a2dcd0bb0f8516d62da87c3078210ec15f882f11fa206c641880b096219520acc5c302b116d62da91f30b720b942ddc8e503da23122dcc2e303df47cc46d4183830607ba2dac2e50f85167e23e86ff101a2352037c7e9070e1ecc069806e8b1303e42c4822713ed012e859804b120516761f883608b1303e40118a088b0b16a456b457f98ae04dc5de414f829e0db425f455f86da0752297cad718fa2e6228bc1e5044e1082283c137082e1452089c367022513f62da8516818f177406344f399de3baa241c3b3090513b62f98414840b3ab4102434987b20d2226dc3b7114d03262e59096816f032405b44d18bf62862008c00d002113262e68d7a894717d484a44138352104a235c5cb24590c5e45d8e66845708ac68440f985fe03e2071c2ff01c5018617f806083db121c0f6419f8352067a11cc23921890956235891c8023004418b425388d6128a01dc97104a609543b7803b0e9200343169226897b3b043b781d4890316c40e7443384fe10ca238c695180910ce1768fba866b076c0bc83348283060c0a0440591c631121a0c57f068109f623e827c866b0f6c17685eb080a0cd42ce8e8c8317400c07b80f3029e062c2b9865d09fe1dda180c2ed0601109e0a884be884329941198aec866316c493d90d501bd0a762588a72850f16ec2cf41e387aa2b8a0dec12d1789044e1788d83027e078c14340e381c60b8c08981bd051320e442041bd82260bfc07183c9044206f4178916907ee0a2486788c511ae067a0dec113044222b40de82ff01c60a7446b90f911e10a760cf829d142e17c46668617109e1e14297411385fe038c305811305ca1d72089c1bd05fe038c30583c910863f2c2f181130d36136c21088c51176234412286bb0b0a0cc40d08f1d02da05bc5ef442185fe0b9407144198e7630b2187c3b719d607e2177c4f3225d044e316862f02250a762e385c313f908f687082de842b388422d8f88837b0bfc07182e50379082e1db85c703ed06f630588c50eba0c3c2af41458d5a4aac2de40db80fa036a07cc061052a008c07180f9111e06f41f68145044e03e442091cb140906f607c88c482cf03a44874145942e03e633380f907da08c4115853d0c1619542fe8d451086472c0d081491f6e161447b8a5881f308d4115860b028a07b457240e380c2008c07c80e3111e0fb41de88411086456450b8a31025a292a071c0f9077a247c0308295004603e40de88630a7a06840b383e111321e440b780e302ae0fb438488390f0a0f840ed83bd0c1622542e3892509ba08541058d031a0a0b9c2e385dd0f0a230413f83b703ee1f1409582eb22da167c1d28427097a1a2c355420b8416162210ac5c70ce1082e21085dd225e450c2d6854a81c720e440d90bb01c506f601180610a7a068407c816702de182c3f341678bfa1954421853d0c1616140d08f1d029305cc57040f98f86231417486a703da239205ec0bd0456089c50040bd942608c4530406180c206f401180bd161a08ac5278167161a08ac1138a4f06d62a8c51982c0817b06f41738023037a018405e8149090e0fec07c8a4e817b06f403081490179059e8e083ed09a105268408648817b008c14a81bd00c22c342838c3d10860ef47e5869321762adc5b685c70be2293c6298c4b01ce08f2030c1bd004601841058215044e059c24380bd06d60524160420b837a018424380bd06d60a5426482e7053a05248e083ed04160bbc5ba873116ed0bbe13f88e7076e1e0c45f90770d2a3ef4627429d82ce121c05e8aa3058222d4473878320ee3ef424642158c22059e2439081017901860de84c900c2059c11391c107da183427682c082cf018426481bd052a47041f6860d02ce47041f6886282cf47041f683bd057e10cc39a83e117ca31440748fbd0f2a2d1c3df8470829303ac0a488790186032c12e80d70126073a030c4c9037a22b485d8061044e08ac456888f0c0a108c44a4061837a018426440e78be23ef4271878e81c71cec44a8be31a1205b43c9877f0b71018614a88ad2176120444780611086218a030c3e10be2076c43182c10bc610cc8e485c704fe0edc349879f02661eb411e87830f0e41dc4168fbd042a084c89585150a26038c07381670832167427e87e105de26dc030423d876e09fc1f081db02661eb43c187890f0e41dc3da882d042a084c89585150a26038c07381670b3a13f43f0874305de08f4400806114da00e414e4481915a42ec2f883ed0c0a108c6a7919d10822064240868711721e4483b8785109a22542e386290c2e206c26e91010ce302c406a81f9118118a63d685c185ce2302264c1bd00461704264460f812e22a22e0d0810c2116a658386b5162d13260de80230992195228bca1704622992264c8ad0bc61034308447184fe45421b2d1550b210b3e2d287ec837b0a54011860f11a21d04305875d10862ffc2e082cf152a089c1b285f111ba06f465b43658c161d7445d82cf152a089c1e485e30d4e3f2c34d88dd0cde136c66786b319250b3e55180211159) (ReplayFast.packedGroup 6 0x16d40258a73159a089c67a80e7081a177c409404b8096061c2da80e706d2066c48382e507860bfc1739237018e184416088b503b60ecc64083dd107e07d617682471a1a0bfc13f88f322e609b43498816818f039c0c383c305fe0b9c91b83ff009616d41b4819b05ca10346a285df018e07d45cb85e516fd07d646588f304b22f62063ca7f093a23cc53c404b8c2a039c1b481870336241c17f82e7018e184445a8227048e012c16040c781ce061c1e182ff05ce48dc1ff83690336241c172803b116235148ce86b3018e29fc113852e818f07d4113849d14f2031c12f82471a7d07d65328ae115a2076491f419b81ce0b941e182ff007619241f680ef11fa35141739237033606ac11381ed03ea07e44798b4083f300ec5cc41f580762f7a0f6c03b16d906ae01d8ab6833700ec586418781ce0da4405811b8236320a07cc73b01f1046e17680e710c60b9c17288c111fa20bc1d8865503b607e407c919d0d6613642c840f98076317a073c60b062e1d04305875d0076300408d80e7174a091403040e7823600ec600860b0eba23942dd8c7d030e234407c85f111c2066c03082e311ba039c337411b807630046a7811b035607b410588d10be207d446288e10ad212ca0fac1ed023606ac01d8c011a9e1814305875d11c212cc2f28bff09fe04e412d85730d3607d40818562841707b4305875d0236178c17f803b1802353c30281df0c960fe463e88c506de07d409c815d0bea3bfc2a5855707e907d6350869b061907b608d860b23e61d720d5c03b1802182c3ae91f311c208b463e8516823700ec6008d4f0c0a182c3ae85bb18fa03e40c388e1096617945ff85df09fe096c2b9819d0e321b5411c828e81f323442dd860b0eba089c0c38a9481c7238c123837d09b5031e1d884328077182c01d80c705ca0c5a063c03b05ca031c144860b0eba066c071884301f1038e11680e281f303e401d860b0eba031c0cd82e30cde0a2447088dd0bd64624468851701ce239408d812d0965065e6b18a4a818f00ec172803b23122344305875d051217ac46e88e1044e031c25982e30cde065c0b480e711c9065e6b180f98e822ffa073c5c70a19031e14481f511c100ee0738289058200ec447823101f2084443180c7078608846b18aa50f0e1f342f58cb509ba3f2c34986a7116a065c09883b30b8e320441f83e704fe1234271830706160c3c175824701620a1c59f912f1661039e01d80f9018e0a2429e821303560f0c141821901ce082c14a8a2b033e1a9c7e5844b0e4e1acc0accad9169a324c5d840e78512031c01d8213035614f414182190b8e13f40f68851018e00ec0d5853d0506084c144821903da13f42e385eb144e358c525841d0b5a29240ac8fbd01ce291c3c88a410d4e1e141778cab144107b650b81ed159a2a9409886a70f0e2b44115c7cd233508661e18a7f140a29940cf84fd0d4e3f2c2258aad0e4e1acc6498a788357031c01d80f9051217ac4208895105e04bc0cf8cb50b8e1374399865505ce192c1a881ab019e09dc20082b91015084e01d80f9018e0a24109829500462a1c105812f1456067c35384230b5a171c56c8ba1169a2ec4096816f07c208ac0738bb7124a1e445d484dd0f0a32ac89742138076031c144853d04260a0c10c8233154a04c40cb87870efe23ac5704233942e07d4518421989fa215c53242139082320c44a81978462065a105c2310b11065e2e385dc807700ec0638197057e0f0c431419780760a2429e82c10dfa065c0118611044e00020cbc03b19020a2416081970c2207d6113900e832f0bfc01d883f1902031c43183c305120b040ec853d0dfa0b9c256848d116a48dc2918b47048e097c7e2403b818e0fb48e081f5057e0f0c09780c703ea0afc1e1882f032e23f432a83e105ce2304405836907da4704123803b0f3a3d6201dc2e7057e0f0c460880b051222541c48369238217ac1ac81650466084c40d87910f0a082c09584bf083200ec40e41f5818e065c47e83ed1a8a07d456b8b7f201e0a520fac3ed238207d4173821883eb2b645d08b1f02f207d4636421987da470410c83c3146648dc1898235201e2c941238f61039a2222189cacd15a223cc57042199016195410c8c82846b2d4410c8b18832f031c1f691c1032e076411388fd159a2b5c56c83b30caa0f0c15f82e71a8a2b84568923707b60bb412f827f048e34fc1c241f9848e09fc38183db05da469a0cbc615018e0fb48e082890bd629fc543819714ca22541e182bf05ce127419a8a78832f29cc1f691c1150e337c6a6876b237a127455686b301c2059417684d70665031e3a0823503f203e43e182890bd6182c51b8ba5152a2e0c0cf85c7196a1ccc2ee84dd15da2f1418b81df0bc60a2454a86090c9635340cb86f30896358c38a8bff0122031c281914c846b07e4144822d90a608c411a8a9483f31d0445d88dd0bd61f0c1168289152a2e0c1898bc519be2bb42e38fbd01ce05643c8879320ee2fbc47287850e9a2134353861716b249c40fc812b01620d042e18bfe862708b43e1865d15da31b43c9874d02f217ac84a900f049b0c4c5ff4233849a476a116c2890bd618543238739046608b42108abf004635343b591bd19be1acc0708165155a127426b90a28c8f0a243058a950c8e145a32ec60b0c8f23f418b421987c2191a03cd0e708fe)) (q (ReplayFast.packedGroup 6 0x21f219dc2e517621e5c5bc40238046352a19cc0230671006e011801a811f008c047433580461902199c02322ad0cb60118d288627008c88741eb804607aa187c02318c50c2e0118c5a860f008c58943038046300a17cc02317750bce0118a5085df008c5b942ed80462d0a175c02317a10b060118b9a8577008c62042b980462aea149c02318a909a60118be083eb008c61541ef804631920acc0231851039e0118bbb03de2e942ed89ff01ce2efc134820705ca2ec45bc86b502b107be0d580e7804607bc5dd85db0c0207d45d182b9177242cc450829301cd0ae60118bbb15922e940f78a2b03ea0f3c3858b7907b209a444c90770fde0ddc7ed8b4c83eb008c5dd8ac903e907be0118bbb03de2efc56480a903eb07d45d2426980462eec2ed826914560ae474e8bb88573008c1348a2b17760aec5d282b9177e02a40fa42b984d228ac0f7c2b903de0b020a0c87b029605042be80c30312183c0e842c18e5e2ef215dc023177609a45158bb115920f041728bbf057e2de443f8ba084d3008c15c8b4d1776176c1148ba51592331c5df83e50c420b945d885ff16f22ee407486b502de09a41ef42b980463f6c5dd429582a21b7c29a428f8eba00f408b428986ea03fc06e8ee684c311dc1308474850f008c0478283845e088c576426d952a08a453242618af637c212cc6010c46017c31042538e7a2af208bc11702bd092e3c9874d0a8d036e07980db0326079c17c8424848b215425c423f827a0cec12e4239875a1dc4273423587ee0b720f8cf810a4e3dea016cc71235a31c401682351d6100b66e58f691c323dec22d8f7508ba3de463881f1005a1e9a0f8c66900ba3444689826103e20aec7bf86730ef21b0c21f86c1001a18143178252805b3444689876321e200b47ac8031047221147be828d095e117c90e865b09de1ab4290800d0d121112016d1650f5209c473b828d090e00b490842398496043473b4235865a19dc00042338bb61db2115c6ff105107fe0ec85d10e0a11f4115881f03fd08ae5c5859f172d07fe57c859f1611053e01181ff029e006c39e8c5c829f07fc0a7822b043247b44fc84f509ee15f455b8bb9187a314c61187d11fbe141a118c3d9161908ae31a81ff83c6010e011804283c7053c14680c703c60d4428d83d083c7031c0d58df711b21cdc0f140c7829e08ac0ff80c70e7a08cc58a91ed13f213d427b857d16022be458485d1046108ce30082251ac6403c7e38c5717b247b41f984f509ee1cac6248c37183a1acc179423189f61832063c73d14ca2af40ed85f70bb247b44fc84dd09ea13dc2be8255155a2a9c5508ab3087211f42e48417245e13ec41487731066031c2698541041234620ffc14f025e08ac11683d9044a1cdc0ff91b109ea1012116c737157d08ae0d5873d150e07645de85d923da27e426e84f509ee15f412a8ad917622ebc5d48bb70bee089423e85d10176105c27d8d190d0906ae39b8bbe829f06ac0a782198e7a317a0a7c023029e010a105c5f71f7a11f421c84df01d2438a0a7c73d04161cdc0d58abd04320cec6fb8c6717c646f43b58301189e05940798c5721461f740a78227907608862768c2c8433319c58a8601044a358c7e48c568427462447e42118bae1ffa105c1ab03eb1cf45de41ab835607d439b8bbf0046006c4fc857d03f107d639b80230036082c2be89f918c207d4011801b0afa27e45f98c51188a2c5c55f847d04220b8c5cf42118be6106c07487950e9e188c26e84f709a610e4617420b83ea07e40ffc1ff18c107e601183cd00361c2c0fc41ff962e31641e58abe83f30f342ec90c50e321a7482d8087238a00720fac023003637dc0fa88d903c731845f28c5906022afa0e6c6b50b1613420d5cb4d0046006c2ec81ab067637dc4a08737039a15f40fa81e316e107d6011801b03db370c47e41e394f62d541808b6a839b008c00d89f921ce2d945b886fd16fa2d720d5c73715a2008c00d81ab0afa27e45bb41ab96da2d9c1e58a78833f138422e926a833717fc41341878b023382030c5cb00c106069338e29164d045e39e811682eb2d1439e8b2a82bf319c39b8c04825f1cdc58b411b8e5e2e7a08bc72f180d03e635a8c4e815342cc8928be9174619642f381dd0c0247b482d84c30dce08fc36580a9003903be2a78b828123024408b40e78e0e057a037c17500dd031e5598aad12162a9a05ec3d903c5018620b87a080970ea48a9403ba3223b040ff40238076039c030804b0046084202bc3eb00ad008e02580e70076008c030812f145602f40778181033d018617280608047039c1f6804b238204bc1e18a3301de0b9415f8a870046351456c8227163e039c025812f07860b9c91b82e5052a0afc44481cd1ede097c5d040bd809600ec5dc404b81ce02f4063804b030e33d2025c0bd009628cc07340c781ce02f41e1804b05fe0afc2da917b14660b942018c8119ea184416082e7107e0f4c0ed8227076648dc0fa88b4817b039c40580f9018e320c05e8841115a42ec44a85c704620c0c2e040bd818e046a025c2ff0076012c1b880bd19ea353c5a040bd81ce031c05e81878442223c85d86a7058222d41d98aa50262091c76840bd818e039c01d8d4f01de0a0c05e81ab030e104c55281310d4e1e1c11581ec830f00ec52740c790c6353c07c404b81ce0da40c3819b120e) (q (ReplayFast.packedGroup 6 0x93c169819301b6094a0c9c8c705d5036e1f88d5f0326142c29e86031b860a5c28487091406077c0d485db01b50b4e1f88abf1322045a127c6030e6e14f439e824f157e319c2ed86fb2165093e3018dc303be06a41fc876b237a093c0798361157a0b4c067887485b7006c18740b38166163416d43518bb23f921a2c5ff0aee2baa1a0c5fd01590cee2ec8a6883cf006c0f3875c816b024c04b81c30392042408280b4867317e422a845b20650c368b781d485f346f44fc864b0aae0bae3b583f90e12370c30181df0bb20b448f689f91fba13d464a85870e3a1a1c42f42cb8baa188215bcbc909410a2e4cd8603020e1af212ec9f923da13dc2c3425b845e0eb495040db8b7a036c38e8d4c81b70fc45018603043a41a427a863d01b6161a127c5d90a9627e2107c7770b460e8a025c16d0452012c10787ef0b32494a120c13515cd080e5ba872f16ed07f6089834483cf17f402141b78262210c05641a396961a545c74149901e2c02092ca7909f22a9a065c16f0291030e6378ce718ea06b467c4015802a0adc08e804280cf39640d78f4a804709d43194015824a00540db8802802b005406180cb05ce42ec15b8067036e379c3b585a1130a047c78981a300f6043400d82e50d86008c19986af1daa402c8309057098e0ce417541b7820200561f583c103fa080c2d08de7043a03cc00a814706c1049615b83c1036e04940fe82030b42379c0798241008504960db82e507d6032c12e80d10186079c1bc812505ee0a2c31f86370df22432092c3eb078207741278de7043a049400a83a50b4e2612127c3eb078216842d781e11309090e7b882791c490296066824e80930f2438c86d7218a1a4c07d80a517f62ffc5fb8c010b9211f427d85f303562fbc2c0808f017e20cc2a18bc50c8a301c38284a30dfe05bc0ec8aed00922a5205fc5c91052425c26480be83ff41dc41983df09462e0c3858c0683f3172440241ab88fa172420b84df100902961e48409011a048c047836b23ee474c2c08d65080649941e983e9014a2c246248c5318b22f6443f8b96814b06ac0ff80a516022be453281f9162d07fe3618c3d1846104420b9048814b17ec0ed81ff17ca2f340528b7e83ff04b4487811901d22e7c53f8b8f03f3137c0ff41ab960e30cc60b8c4b17a6172420b84fb0c9a40a2091c08d081206a42c3812303562c1c6288c4b02de163c11185fd155a06842a88db11e8506ae0468409035607642e6813303f217ec1118243188a318423e89ed06fe107a121c2230bf604cc2e683e513ce22cc2fe8bde83f32c345808b170be611f4382841e8357023420481ab161a299458b91cb07d20f9c2c280f115c106ae04681ab157e31848e583e907ce2e7c0b3849c835710240d581a9011a102455b91cb1bde36c41f483e70d862e6420881a1021212a43cb41ab87ca17ec0d4816f094620f43a685fd0f32221424e81a10aa2490c39084cb099e3d342328f48824702342048b091892314c62c81231566472c1f483e7033b2e5c43f849c824730dc0468c59044612d43cb8791172e1e1417085ee81f70f2486286930bfe15dc2ba808f0c42039e26e8cc717f62ffc5fb8bef0b92105c8218811105a37b428a80bf952a04ac11940ad85f202fc56c81df0c06039c5de87070bb201dc5d28409253a266c03589790d7a2bac411854d015a130c252848480ef039c5de8077145603ec2da8a8681f70be405f8ad900ee28ac0738bbd0bb203ec5dc8577074503ee0f2807714560fec29e814e80ef03ec5db80bf15b201dc5dc8123033a2a1c1d68737254213ac5df419d81ce2ef405f8ad905f20f3c84c8049177e1e045d0412381ce2ef405f8ad9045e2a1c84c81aa80ef03ec1fd80e7177a02fc56c8077045e048c5434077835202fc56c906906de2edc0738bbd05f21c8c2ba8ba9033a2a1c03b8f75082e47cc5d7419d835207948f340fb85f202fc56c80fb12c62eba07dc0bf15b20be46e18b7907ae090c515860301ce2ef42ec87370c3e2efc46183f908c22a1c07d8b4c81cf0be405f8ad901ce07e454340e785f21cf43978ba5177e1b1417c80bf15b21cf45d285d3077606745dc80e714561c3c5db84c9105a21dc38882e712c618ea0cec2f9033a0be405f8ad90e7a2e9494e80e71456096c54381330a16057438786b10e5e2efc7868557166d096e05f8ad905f207e615b81f8848702fc56c88d905f1039e0fc80bf15b20be46e1872f05962efa05fc0e7150e02fc1118a2b044a2e9417c8ea10b022c7c3408ba8833b208c5db413989fe176438385ff0ff204e412d85bd0d1206741868243003a19cc22041f98e7a2e9205fc33b174a0f640738a8705f20d045a680bf145607e45dc85f702de22643c887930f0a1d342738bb717620d4431184f7082a2ea21a8c16f05f215ec2768ba883f30be441187370e7a2efc0fc8bbc817f0cec5d280e705f2053c2ff88230aee24dc5db8623175e13dc5d484171f1202fc7d4434186762e940738a8705f20d04515814f0bfe208c2bb8937176e188c5d78bb109ee02ec473849917510d060738a8705f206a41a08bb90bfe208c49b8bb702ba2ebc09980bb1cd613c45d78bb717523ab464b434186762e941ec80e7150e0be444c87910f0a239c5d789370c0206aa19dc2e706820cec5df434185f2331c300808d23f624dc2ea86af0c76) (ReplayFast.packedGroup 6 0x17f42ea8bcd02e230da054c069011e0aec06580db015230dc2b78c3d01922c040638ae6819301a406582bb015230dc2bd8737188a0be406440a98a1602a406d8069011e0eb41178737188a032c15d85750e7a310c17c8d4f160205c45e640db8e6e31140658069011e2a9c06d8c3d0e7a0aec7ed85db0c02310c87c843702c61c92065c137057627e406440c78e7a06dc62140a980c230f2034c0c700d204e46214069857602a45fb8069015a47dc0658061187a15dc4fc8136818f02a45fb80c7026d04e6054873d17ed031e054813917ed02a603480ad077a02a415f8bcc815302a415d8069015a42046228781187a0d146fa40a9857601a405691f70152031a09cc2bb00d202b41f988fb019104de39b8c4480d30bfc09c82bb17ee263c15d8bf700d22f348e98c43026e2a9c5648750826f0aec5fb8069179a474c621872f188a18047e68069179a0afc1df8b5f187a04dc65188310ea6466c5994069987a01a45808015154e0c040af8c3680d30aec65f87dd107640a40348c3682bf236415d4139857604e455385db00de3a7461e413987f607940a782bb0aee17fc39e8aeb188504be1d6864281972fdc5e680cb015a04bc292818b029d04be39e8c43057623645808737201e311409c8c3c81972fdc42180c98e7a310a063c2bb210231141fd80c70e5e310c2ec80491d41031e15d9081198e0dac2be8427212642246068c3d0dfa441c5be8c3281530aec6fb91470a4901fe300839305020a1438982dc80df018406d807f05e604bc04784f523e601bc1108a1680ff018405480c7057201fc18340c7815201842be80c700fe4494457924710f62c1c58a862316022b4405884dd04f9031e03080a911b22992054c0db00c214f41fd82070442093c2ec91250afa078c1d08151052a467c36f85ab0a6e0c9c490907f08da43b42d881d080c3018405480c701b607e2063c24f018e0b4c054824f018e0324466813315cd0326054824f018e03241d682250e6e314420d90770fde0d3a064c0a9044a358c05680c907921c1c12784fb10b20eb4063853d0e6e0cec5f28b9f0dba0d9c17882c305c60fbc0898257061a164c2c0835b0e7e30ba064c24f0482031e05480610a7a0fec30080c7019206a40f181f9044a032c42c815f11f624dc1f983f7179a2f4c1058b7e82bf032c05480c9035201840fc8859044a0fec29e81e3018e1124445873d17c6310c1b3841724ca3dd2065c0c9035202a403081f9044a0fec29e81e3018e080430088fb126e0fdc0af40c9818e112405480610a7a161c09782250192032c09981310e7a02b462b88fb15960fdc27a815f972e30dc1058c488197031c224853d0b0e180483f808e818f018406380cb025f036c50240cb8152031c1d680c90196130452540cb844a21646b18133146202b41f988fb10b503261d6822515ce292c0cb88590b9a02b451881f707e61e1c47d882d0192294a063c0a900c214f41fd81a903c607e44908c1d10b22f2c1f988fb1dc902a61278065018e07b416980c7049e019405481ed12423f42054c24f018e370c03288fd09f6031c127806500c20fec29e81e30e7a1cdc0af89630bb20f246228c5101524312063c061049e0194584812f09f60fec29e81e30c021cf458a85d913f20f242c08937218a2be45838b0101531a4c0d54065849e01840328a171612299412d8737045e139c09980cb162e358c3c383f3015a20b447d80c91629019629e80650e6e316412e820080cb02a4032825b0e6e05940b991bd0aba357a054c8cd011e13d48f6885a80c3079406d80c7045a031c11381e501b608ac2c0806116121cdc0f68c5880c3079406d812d00c242cc5f680a9047e04ba030c4fb1fb60a9c030873d0e6e07b4633406195a22be458a806116010a9e15382d08457023c4b18a16818f089c0f280db018d089e0f280db044e079406d822b045b0bcc00d8307061e084c022422b940e218409741f9849e088406389f90459031e12782210bb2081c29e83fb0456137427b84f50b0e16d455980c715422a9c55684fb0792105c23e90c50d2607e2115c221049e47b411580ad025a08b2115c53d07f60bfc113814f1409089e11091f30b6a023a110c24f03b61cf45298abd23ee176c11086b10e6e319c3008a070b0218846168c5709ea310c2b88c4f0b92105c23e922f1b4e08aa110cabd23ee02b40a0857d093a188c0bc90a3189e13dc11387dc825b47dc010808e81b7093c03281a90a7a0fec06d849d0342032c0968a650442055c1b78f4319721bf445091831e8108860d4853d0e7a2c5412e812e825b08a4573900f025a04ac056823304a6210c55940db80ca036c110824117da04ac573812e84830fec08b42218bb60fcc34b822120e604ac57382d084430fcc34b8601078e02b412082eb02de49dc3c9873d0e9a33dc1108c4e85d70fcc34b82d084830904168c73d1629090612082018e7a315a06dca650e6e2afc06d8252832702b409a8ab281b70fcc16883a7098101960d4853d049e01940c980db07e2264411640db8a7a06a412780650326036c116853d0352064c10082d38e6e3162100c53d03261bf41fd815706de230c8134065849e036c0d4853d0e7a315c55e806504021cdc6334201a37a0d84100876b01e60fe438486030bb61ecc36840db81b6093e00d832c81b71cdc0d4853d07f6))))) (q (q (q (ReplayFast.packedGroup 6 0x54a062c603022208ac10d4091801e007c06280f301220444115c3570c45029e29480a680a7180c33180530c4a1882026c373009a0dd2113d2b92352076a110c00d21ce076c0828a030b3a086a107c011011e222c008808f05ce082e353811684030fcc40341ff813e448408841f9870e347a0fbc15d051107be1ba808f03de15ec2ba815d086a009c0e041ef86ea023c753842d086207042b7802683c70e6c06e41db8db21afc48241ad814603720cecf21035a3bb20c6c08f033a06320dbcf17104a05b475140ff81fe0eb456684c1168103fe5388a7501fe295a0d5c2ab055a0c120cec08f045e094a0c6c2831529062e141826c82c7404c80f84911d31029611480a482a33c5c1488dca81ff0ebc26040d78dfa0dcc89b80d701fe3c12093c6fd000239140d88f0481af0dcc19140a584462a2a03fccef09e638840d68f1c8023063406589f505ce01540658fdb031a004403f82e305ce057c052814f015a17fc1078e9d0b46176406b8191031e049c0a892671ebe157a0a8cc1d15f20ed45504127888e1de459a811681af07442b38565248a1c6a052c18d0196188c083810d05c601fc008815f0f46029406b860307460b3c31440d780fe004417180cb02be1e8c052818d0c46041c0868fdb05ce058c08b81270c0238cc30f85a50fda035c0a8847f24cd058e2ec89f91d3a062a093c117024e18040b1919311120d9c01941978cbe11ca0c6c0cb0b02004417380550b0215dc09c80610d022d020c5c0610c69058e39e8b4482bf13d406a896302220c240734127824e094a0a8cbef027301846114127844a0b42091c9f3219a0072008c2e7002215f406440918d0644c2008c01102a2010c0a582e70122208c0a740918022054417380430c4613dc02ad14917dd004600889f50195004603f82e305ce049c091800d019a032c0ea81d1002204e438383cd13f21b0c0af80550856058c048826b06da1da437e919f21ce0bd433e862a81230d1c0c8834b21ce19f40484163879a1a7433240918122020a0afd2550a3a0a841b68533067a0d0c404401189ea004209cc0cb05ce3f2409bc601022d04a61a58000824f177c2ea81288247048c093812985ce1d72093c61f0b5614d4299865f235e10c2091c07f05c60b9c00d81d503a227e45f986c30fea16ac2d981270a0213fc193847f021a041c3f68029031a01ec37e836d0cfa18ac8cf40fb8b4a2152073c5d7126e33f42d6906481b7169489940098012459a068c26f103901fe06581050212043c17380d100fe045a068c0cb021e188c2be81c30392041408485d9079a188486287190b5616b435182a5015e183c094925705f61b9a03fc623038607242bb807f0c0218842d185a5015e183c094839105ee0bec16e89110e55032e17380c980361d7205fca9500de2ada054c223045202a405f80c905720c2c181801b05b6055c17285fd05821274176825f02da036c39781ef07da18148ea80fb05ce043c2b5831d0666016a064c0bf015208a41118069198e13dc54a8c0102ae176c7ed85ff0c3e2d64024847101cd02fe0548229044603242fe82e5093a05b406582b9156e29cc53f8ea10bfe097c35e80bf07da2cdc17391d50aae04943578f348197088c11480a9019217f424e816d05ca032c1858b4117322b247ed8c4b08222db41b283de8197088c11480a9019217f424e816d05ca032c2d085e70bb60c3c17682c104be034451680db063e011407dc3ed23aa1ca479b85572011036e17386af06663cf2068c5db0bce0c3c2df80b101a20ccc58e82ee819701a43fe89ff0162441400d82db05820ccc17785cf1639032654a830312be300205fcfb1157902a60b78229044601a406d80cb01520b6c0648c05152a0f3c5fd81ff017d032616d80db019617f4172849d1d42032456485db0092319c627887f1739036e0ab82b9152a331c2ea85fd05ca47ec556849d14fe21fc55f40cb85262ffc5598ac90bfa0b9462c819d189102a603485cf0e0617dc114822303b602a454a8303046604ac5fd847d083d02a611180690bfa0b9424e80c901520bb425882c081930a7453f40a99592173c38185f703b61cbc2e2847d18a101a606d8c3d0192031c62280a917ee01a43c085fd179901a60638c4501962c0406d80c901522fdc034808f0576088c55381570e5e310c0358ea10dae048a06dc0c7188a37d406d83510575036e0638c451bea02a406482bb0ade176407d40c981522fdc034808f0576036c0b2929d160205bc0b68c3d179a17fc1f380c91886176403591c90cb204dc2b78d850dce0b8428286c90d9a15b45c88362826f0aec0548bf701b60594034808f253a2c040b78c3d01920d4462140db815a031c6228069011e0aec0658b0107ca032462180db154e04c41d98223234a1e443c28d93186e208c15e8c3c81b702a45fb82bb08f601ac7508f290a563612065c2bb01522fdc1458c4301931d44063c0a917ee01a404782bb011a2cdc62180c7253a059406480ad198e3a848fd8c330aae175461e8c370be611ac34c9094819302a45fb82bb018e266c070929d02ca180489186b30bfa46245998bcd058e2e3a063c2bb01522fdc5648aa7011a310c034808f1602088c06380ad0a8a1e0c3ea8d43179a353c61e80b98bee02e2063c069011e0aec0548bf715922a9c5808223011a310c1dd8cc723f6) (ReplayFast.packedGroup 6 0x43c086810709ea13dc2148e251d023aec22d8059051a00ac24a8fad055a3d9413d823a80572e1c60580e915e5008e00f80230b5a0314034820f0046180c044802b05c61b0c0528fa1091e12447d682b31d01029610780230c06022417186c30c323e9a033c0a500ce2972062c4f5042102261738fdb0315019e1178ae4809f043c0668fa08057008c30185ff0b5a0b8c361801f041e3f6c00882e71f1a03740158e4d021e084414385ff017d00ae0d881af010a3c1c7a2904101de45f42bd91be80470b8c361801f041e3f6c00882e70046013c80a802b207a043c08384f701de03148208ef7067100ae027802305c61b0c00f820f1fb60044173828d00ce39340d881af1e0e3d1482091e9023e401404480ef19ee12ac0ae815b1fb20bfc0158275049214e2044c44908a64ae48194067809e008c17186c3003e083c7ed801105ce041406780ef00ce114481940678892441c82085550436078a027c02305c61b0c1078fdb05ce019c087804f204203dc033804f05c61b0c011801101323f6c67b8109020a043c81080891e0244dc811846904363b4c74d8f3f203612441048937098e2bfa044d0231da63a6c23480e520361d848a2810a809f019c087802305c61b0c00f820f1fb6004417380f301fa02240779107009d03f6311857501de0dcc834868101b903ce011820f1fb60b9c07980f788ae03ba079c067019f008c044c099020a04240878fdb00220b9c1b980fb0c4224dc3f685d908ce0632033c2e700ce1374044409d8922195a033c02305c61b0c00f820f1fb60b9c0339021013a13dc077409d819e12a2033c2e31fb6083c00f86c300460274173828d01e63964033900703623c2c82f80f70892113c95c904e81ef0174077857b09561c3400240f380460b8c361801f041e3f6c00882e7020e13dc06280cf01df2a841178bee819f0ce477b845b1cb9031610d80dd023202147098e0904120a0c532409d97220ce404e91e900ce041c27b92a8813b12a48b383532042041c27b889280470b8c3618f7f013a007c17186c31f1a0044173828d018a3e8401180cd821204147408ebb0072124405084e880470b8c36182e70022007c04e80c51f4234cc6988f8d1c4a0dd41b9885d067a0d0c7b88b2d055e01747b280231d0103163618107018a3e9c8ee8fb2818b05ec501409d85c61b0c7bf82e30d86083c00882e7013a043c7d38e250c3606741ba8117078a075a04ec2e7011303dc310407f88d2441a039c0ef180d014e06e8f80803f01fc00f8622808f168c42340278ca2227200fc20f1fb600441738027008e15ec237801f02ba0dd40e0401f808e11bc2bd807f00a63f6c00882e3013a01cc8af91bf0632007c06a808880e701cc023846f004e0704107409d80e6011c237857b004e01fc029820f1fb607041e2801105c6457c8df801f024203f419282ab022101ce1e2804708de15ec03f80531fb6004417182e700e604548af831f237e007c07e811105460acc0268473022d01ce00882e7008e0dcc2bd807f05c6027432f807323da180414b86e080e70274023857b05c6014c03f846f00220b9c1b9807302220c241059278813b011c2bd801105ce0dcc039807f01220ab48e78df080e7035406682ab24f20242023c02700fe014c1078fdb00220b9c0628109020a011c8a5898701e61754849852900e60dcc1ba8091055a44ec13840738a52011c04e80732296033c1e29071024e078c7bc81511eee1144412412781ba06dc7bc8f771d62131c59140cf8a3a033c06e81f081e70314023810900fe039c21740cf83c62072053c3f303321bac2034027819e00447ed80a706ae01fc029820f05c60b9c2bd85750342009c07980d50b2a0442079cdf124f210d4048862d03ee0dd46728e28819f0d5c062c07f00a6004417182e7018a057c2178ead069903162ea90930a4e096406282b10e32045a062c715022d02461e2849a80ff014c00882e305ce043427a84f704e201fc30d81770c320244067856f004e43b421881f90e2a0312067c07f0c3213d430d84f704e2043417182e708be10b412a81f9018b29343958116812301fc30c84f709ea05dc30d8271021a043c029820f1fb6004417182e7012210b421787a30c5a003413781ad111207da048cea7018609c428c80910562196c0f7832906560bc41b9409183f21c5408b82dd24061caa03fc4f509ee043c10782e7012201fc0288f5f1db210c4316862f0baa135409b861e812313d427b8271021a043c029820f1fb6004417182e7012243b421784310baa18b432f8ce50c3e208c2d581a1035a14d42988399078a04a4192409180a2009c3ef88230f460dd2029c0110c06014c086810709ea13dc501821b043e09c41c981f907e20814876882306c1014e062896300a6180c0ef801105ce02441b9837508ce0fc41e282f100a233ec19584850cbe033c38491ed0402424428f924e819f258c04881df00220b9c062837307e20dd41e282f119f61214301821d00a6119c028832b20d2188c8f884b701ee098a062c603041e3f6c0088091018a04240668101019e188c231821b014e055409340c585ce031407991ef01ef176408b40f385ce0044082862301ee02444b180530c060b8c8f682cb237a180c0798153085a15d41b088c904e60656714817482a718bc64a40f387f2119c21a8195149a)) (q (ReplayFast.packedGroup 6 0x14e8738017003235b2027c5ad0c3d013657482231521011662c873717fd010e0f280371ad62eaa005c043009a0bcc0f380ad00160114181822f04520ae418381dd078e047402787090c1246f43b583f9016e35741b08c9f11be02ac6a6404f862e011616d8045009a0bcc0f38269015a002c027830705da014c8c482c105ce192c64a82ef00ae44e2005c0ad0192014c1de82db009a079c13482e505da0b0412f804507da35140038f1505de015c00581a080af467435989090b21014e02682f303ce09a40b2816d02e60c1c02b830a80870bfc021404d8192010c840804c809f088c05490bb0571013602282da80831e2c6174039941611742288e50806718c4958402f815a2b341238ad08057176400d402780d22c6434a8b4480131c1c0044023815a04c40c9401f97962a845f78c1d07aa08e200ec17d0c3d004611782388017144432540098e12045a003c0cb003a002417382e31fb6083c003800b00e616140168681081e348c20884c1075a02fa005c01d00120b9c17180111fb6083c00f800700461acc300802b021204140198cf700722cac02085d720fe31ec43391430d4a00bc23482a5055a0134100800b056a009a020d1ed00d2018c07f856b0fee0dcc0294039805600cc04a8109003a47b417382e300223f6c107801f000e008c02c804f054a0ab40208265009a0342019c03300b200ac0828109003a47b417382e300223f6c107801f000e008c01c405980560424300801d05ce0b8c0088fdb041e007c00380230d6631ec43380890d4a0804038403980d2018c152804104ca01342218f791d620cd47bb40338056042400e91ed05ce0b8c0088fdb041e007c0038023166200cc0348063054a09942218757009a1222019c02b0212007417382e300223f6c107801f000e008c4339143054a01347bc84571ee900ae00386b305ce0b8c0088fdb041e008c00e86010056004417182e700b2020c15a811107e6355c396401d85ce0b8c0088fdb041e007c00380230d66043c08684f509ee00e40198b310e9208544f9801c8067180402c80330af2464a019c60100b21c2415082a900ba344401983f306aa1cb2019c601006501761ba91e9009a0c6c06140599112372c15682a106ea0dcc02682510d22080201cc40f0e922e44034802d111202141568e1b1bfa1254711402d96362cf435a8b4680130b9c17180111fb6083c00380230012043c08384f70852280c20783f106e600b2004c60305ce0b8c0088fdb041e007c00380230012086c10e8101020a0fc402c8373056a0ab473b8f751ef238647b4809d1eb10026171800705ce00240088fdb041e008c223800080130b9c30180390c460b8c00380111fb6083c00f80230012103c113822120d20dcc244400985ce180c01c82e3000e077c0088fdb041e007c0118cf71a4611d408481050132016410f8a03054a0ab41c8839707e2002447780d680b3007c433804f80c601a201ccc77000d008e359818b004608bc6a680728047062c3598a73017e2ab453f90690d6a0dcc24e8abf04be10a48de8c8b0c4e3ff422384c51ff5001e00f820f1fb60b9c01180070072013c27b80590ed6062a027c023000e3f6c00882e7009e10a40f1404f85ce3f6c107800701de008c00f804f04ee225c0ed404f85ce00440f14039800e008c00f820f1fb60044173803901de078c13b8897067100e60038023003e083c7ed82e709ee062c13b91bd1916111c23a402ba3da05d2003c023000e13743008709003e0b8c146802b08ae193c01c804f1c4a02445988cf708ea2e447b8805d135608ec24381ab1ec9024669884dd05c63894121827b1eca3dfc15582a1055204ec15a403988ae00e459884dd08ae00e404882e3149a47b4050877500d2194c24782ab1c4609ec7b140a181aa07fc044409185c629348f6801f021244840528b3100d2022600f801105ce219c8a182a5055a013440e403989ba47b4173803902e90166082847508f219cc2ba920a807313741718a4d23da007c00882e7010607fc0528059020a11d44448dcb215200e2041c01105ce042415182ab232608dc026405989ba47b41718ef9149a180467b86e10e123f6c00882e703fe044404c8059103a0dd41b983c501220fcc89b815b014e0a140f0405989ba007c156886700d100ae011800709ba47b4300801f05c63e345268ef9005633dc3708f8e80730a84026402b89ba47b4384801f05c601640158e1b00722cc2015c2e3149a1374084810504ee44840528eb31ed600ac43392091f0a131c0f5405988ba114470d87a51f09001e01186010e12007c17180071a2e3e347c38a4d021e13dc70d803916621d247c490cd0a92186c8a681028073345c13d82791eb63dd40628f6a800f008c00f8059010647b401c8449000d00e6003845b089a387c3d28f92800f0b8c526828d011239f40ff80391eda029410687fb10021d943af80c1000e028475b81051c3e09e404540a5890e1dd40314089851a042415581011c3e001475b827b0629020e27a806900b213d427b802308521c241718a4d1df2043c086808301122cc413d8279014a39cc6538e751cee031615082a902763fda052c4f709162be45c584d1182d02261718107021a043c6fe8e010056125471182ad0cd62224598408388b61d9c63a90cd0ce63884952868d0105016601182e31f42) (q (ReplayFast.packedGroup 6 0x312002cb99173e2d2c58d816f01120f9c2fe840322ba02b4123800502423fe41a58f308243132c262824b042d02260e28b7f0446022453f411d9d42002a08cc5f3083d045613f811387be4554164410b8f52071c0bf87d2820701743be40c187921c1c2eb84f505e20d9c08980c11dbe1ea4122410189e2002a07fc3bb077229e207eccdb03f503e61d584c081ef2a3c01b8a970b9613ec2878829106613ec54685f300c614fa079c0c5168103be35786b1004e419a076cf9501923e2202ac0bf00aa089475740e58c46002a071c5a31d39013e2d2804e81bb03d421e408b8892022a00dc45b0035035e26f801a81ab116400d40d188ae006a067c45500350336228801a8197113c00d40c9889a006a063c45d00350316340801a813317ec04c40c3845e04ba060c36703f902de1118170815703e463340a7845e07ca052c02b1d2502861fd814e813b00ac937409987c603b204ac3b90531024600382e8804b43140128714803b17fc00e408982da2b2400a81a9065e068437e8f4301120cbc0d483708113000485d80a8807f18fc344803e810f07543ef808e810b16dc2d985590ab60d8a041c19f08f2006a03bc49314b501b6111858e80d743b40cb843080c710e400d405f87764a8202ec085003500e623b80390035015e6e1800a8097058c74a848f1d2d010e23a81db00350106933801a806f105c00d401f867e364a00dc01b17de002c00f8119198e180c01b804b0c42017c750403782b2007c08c828b07d6181c94f8ea10aae2cdc020401f8016007c2ea8043198e47ba00fc037003e2a8402b805d11a6307202ec00b00864a74301804b011e022483f40578016010c1458c2c8087010c02e800b00d625e402b806320b62084000406380860174005806b011a01dc02b801f15420b9427a86230d86103c2958eed026202b202ec00b0086023457c806d05ca30bc02e8063170e302c6508c9280db002c021806d00d625e402b874a80db0a34031405982620af2021c077006e007c55080430a8a220c2e88c0f23b6307c0988af90016006c02c83e111220af4612404380ae00dc005804b003e2a840218bab0baa1cbc33f8bac80af002c025808700da002c2fe8bcb15f205b4041804101220b9c02b409185ca0ada02bc00b166e0ef404180910bfa2f2c17285ff126e1abc02b8f1f23ba3e9202bc0271716015c5ad409188060fb402040878f16020e005808d0bb217f40e28cc7220900de0058083006e0a2c57c40378016020c0468787105a1e0c83b804b003e2a8401b8843010e291461081330b9a144c2cb912b0121021e01b878320ee012c2fe8bcb1a82290201bc0370159020e00580870baa19fc04140918bfa2f2a041c083185d021e04380770016012c3118587012a353c5e58b370aae154c0488af90f061f5483b912b02da17ec78c8f1b06260cda04ac09100ee00dc00f8aa101062bf46188bad18420eec2fe81711795020e0488077006e1e0c83b872f17562bec2fe80828123002c30180870c42188c2ea800b253a012c044c9130b0d021e663800a80ef012c5204037806e1e1c3e6877f0016012c00f8aa1010e01dc044840917962be41c1900f147d02260258a41006e002c3c3877f010e01dc0468c2f11ea2be43c1907705fa308a043c0370f0e1dfc005804b003e2a842e98a41184632bc4288165253a2be203bc00b0096007c5508a43184a32bc0b2816f253a2bea01bc01f15421e1c3e6804b006e2f2c1c18a40806f002c17f804b003e01c401b815d00023bbc37b84c30d620f0c2ec808680e3208c005406d811e222c522404b8016012c41183450aee241c311811900da01c41b590811f0241bc00040718096241c08c800b0aee0d1441186b11f5101b61b48191021e074a025c06d23a60104005806d1bee04641b491d300960bfc7e386b11f0101b6025800b179601c47e3801f00da2a82038c04b1796002c00f8aa1038a046446c806d98460c0460e404b80da04640258ba880db0fac8e08ba8809717f484081c4803f006c00f8119002a2fba00fc01b17de002c00a8ac91fb630bc57c8b5b23d601b460b401b8e6e30bc00d8ee50096176409c801f1d3a290200fc01b1dca012c09c8d4f182e02245c5807107f606a400f82f91fb62be44518b5a80973b94044807100363f443008fc91086024426e84f51716290417c807715f2031c60b83a90982012c1bd8095184502267e883f70036022434b8ee481132a8403880890036024427a80991fa20fdc61680c711f601dc0718b308133024426e801b1fa2022403885d309ea031c60b869511ce02ec3e440918e7a024204ac6f51795024600d8fd123da30b2044c737185e2d6c00d83f708c23b92041cd41179501c603881191fa229041178aa121323b92038c1191fa207b400dc01b0e7a07d202ec05d00c7001c5ad405d80ba006c796405d80c61e4424383e50e3e081c08c872f0e6e2fbc1728cc72126071402e807117190176103811907860afc02e8899011d0176103811900ba3ef460940719f7a3062031c487040e04643c288e715421cbc031801b17da4494095808f0e6e020c038847d1046304a041c3e5057901c65f7801b040e046402e882311860734609406383ea0f9410381190e6e2fc423d843b0256023c15e8823184901761728823171101665c682e517e100de095847b006d) (ReplayFast.packedGroup 6 0x1c35780790071007e0918116803b007c21f401ba166281c08b40139cb6006c81f400f827a21d2004c38b215a0b7a001c08f001e000c04d810f0212002c00981c90afa0d74004807f0091002600588750011004e08780e48013001402b80548007003c005808f00ae001400985810afa00740018015001216c40e7814700a90026009800b011e1604007857d000600140488009004a00fc029c86b051d00fe047800f0016004c2c0857d000600940028117000e023c007800b002616042be8003004a001404882351972095c0ca402580ae007400a8005007d007e31c862d09de0092004c00b0b02015c2be801d002a0014004801f007f16d402a401f800a024400cc2d7051d0026005858100ae15f400e80430c3618640838005001202440038081003205d47148257003e045a00cc01700a613bc00c8395073e1fe411e4019807e006400b84850289014e8628715071a0f24261888c8007002c04780130b020014004857d001e001c42580750c32186c873843f001a18e4316863709de095c01280531c52009c00140758016023c0098581001e129c047800b001e004c2c080050122001c8738957219a10fc00b811101be10dc1474039a08a398406a9062803b10bc7af84808027023c00581d3001e015c043811f034e01ec03e80750b62001c01c8331003a044465c84f70862095c71480128073002c0478087000e176c096803b029600e4714810d216603ba00ec00b03a6015c043811f034e01ec03e80750b62001c198811109ee00746e58e29097a46341908311014a139404cc079009f02740a4401d810e001c00e8013097a0c84816401d8132021a009c0050302028484480611681003e005808f00ae00142bb80910146027c27b810f021a074c0c28013001e013c06e4013831e15dc04380131ebe02ac00e90e520b640b200ec577003902ae2b08040814700140478091001615dc07580a3020a0424087860f01b610f2051c0eb000a0244005857703a6021c0c7814d027e03d404f810d009e10f204fd00100150276112812481330c64816409588fe010a03bc9f50015015e00280570121012e0b180770095023618f809c80f300140038b5908e201a2036c3ad075629e2015cd4f0bfa00ac08b4049809203440668f8480bb0d9c1788593070e0692024cf9301923e1a016c049001600b452a4049800a2292016c88b011d005600a802c805f2bb40de8bfe805b386c0648e1c803f32e411a4015819e006c7c24005802a002c750801f198e0014003802d005e01b4633828b009215f402e406d80d202342508ac90cfe2d143598abd0b7e175405d83b700da07ec3c187890f721ed42c8859b17c6091c1a0406d811a315c5648abd0afe04cc840808e805f00140168015003e01a400585cf0d2a09fc5088ee1012a21c405880bb0f721f546f78a73157e091c25080ad0d6617f4162849c805b00540058ea1003e01a4663800716c62ddc58c847d011a2b2433f8b7514f216fc2ea870303b22d9c0628d230b022db40478133023100560058ea1003e01a46638005000e1c7c016808f002a1cbc02e8b15005e080a02ec5d9220a0124461857b10860172024c5d907f601246c2402f989e11f408a809902de035c6918c5e802b007c016808f000a0f8c38f80690016331c003860313360054145862101c2080c2df85d50e5e2af40558c5701760edc8c3813301f900b638f800b1d42331c17280070b0215dc2be802f0c06266c14583eb073a421c05a8d0b00f246d436191c100861ac43d480a3005a40aa017c00b1d4215f42bb8581000a001c38f806c803f002c6638005000e175c44590bb003e0a7c7508963030e15f4017806d9d5e1cbc04f827f00d9027e5ba91d3013d01b624b80b7189e474c5e9402f968e2c5c6308b77157e31642588be50bfa046c056401f8016258c85d800b1116175c663800505ca001c75080fb220a042c361802f0af601742fe86fd0342027c13f801f01e601b4062802c80db3d540bc8eae80bb02b402e8eaf01e609fc0368a55092e2922036c3e102de016455f811315590166111805880bb2d8c5b68a2115a22c6453c80e900ba0f840b78223026206ca017c0f10bfa00bc13f8b6d14422b445bb8a7900da2d9a017c02f16c62b4424b8b76805f02b40ae86c3023a00bc5a08a4f0822160c24f402f805e2c2424b8c48805f02b40ae802f0242120c0118a04805f02b40178247092e2cf2090c6c30906227c77d411d968e31646308abf0237091c24140f1813e09fc00f80f118a2316458b816718c103c605b8a17161a2c242d480f0816f125c59e8c4b0962312204fcb6316da2b445a8887f16ed022693d8110803f2f7c5188be515c22f4c0b78112800b007c00282e50235007e002811d00160b94003888b159203fc00f856f1a9e15dc47f808f15ae29fc5cb80b716fd007e1728007000a002c445811d003e027c1098089159d027e172801f000e0014005888b03461c3c35784a1166e331c58d8ad704b2266c1668277013e098402d401f85ca001c002800b1116047400f808f01122d2a00fc007000a002c56480ff05ca2b245cc8a7f0cfe17dc0b782230baa007c5cb4089959242042be8b9700d202b48c28a7e800b002c172800512f22e72002c11d00160b940038cc716362e7435e83c3011a0a2c2ff89c9172a2b5c0028a270b02)))) (q (q (ReplayFast.packedGroup 6 0x2cfc539800d1599004e5ac8b2b17fe2a541db8102801b0f6400840098bb6050a001c057000a00245768009000600040d48057000a001c00582d10e6e0194568818b162e29944218601015a029c57083f30c8a232445b83890166059400685e105ae1b4a006c6f30dde000400588e3018601a405884f5089612ea004c0030002001c004800d000205bc001853d00ae0014003800b031602fc6038601017202b40098c0500be2ffc00a8bc5119224dc67b8bfb1b4a1abc03c80631f2d0056002800100ae000c0c5853d017e17dc005800d180e18040038b5922561e443c288e7126e01a2009c3c910861914017400d800614f40008057000a1c7c1f28117031602fc02c858f0499002603684c080070004004800d01f2000c00585db0a7a06a4002800717f6003c08b8601140e188449b84f7021a1abc03c858700c6006443a852b20b1003e005800723e642cc5d18be9021a1d2c4618622801b000c0568009000200140038b5907521302004c1e500de0022001c057000a000c576815700c1002602b800515d9000e0058881021a176c002800323f6045a001c0010016055c01080051092000c1f280a913da0112001c001001608cc0958ae7109200146034001801600042eb84f523f600b4004800b000615f40308009001600b400085d709ea0a7c31a40098016000c016857d0b020004004800b0002175c27a802d0c4217a400680030afa160414f8057000a001c05f8c0717f630045768bff022e076438283e500c613ec2e6853f106a20f43a687e30f3222143908073099a490c0608bc4801b002c001802d0afa160400085d709ea0a7c00286210bd202b405f8bfb18022ffc651806309f61ada004c4f501b2034c0734003801646bc000c005000e002c04780010036000c00780e509ee043c0838091002602840068009002a46b400b4015808243b400a4009800a0244005807913f2002442580410862197c019906a80130fbc00b80410862002403540179b4a433423f8a98801b0034873804112e21d140288087068e38b4595401383220744009800d00a201048d690e50ef21bdc54c4013832207441f78027008246b44118161248a0bdc20590e4801f003c005814113ea002c2ed81dd000a15c40418041021a041c8d687ab01220e241c3838b071e0b7c3bc90cd002e17fc04292a6801f002c0828109021e025c04987ab001e036c014838b015d000e000800b011e0014009810d0122007400190b30f5621d41c481cb1b06014c8bf401d811e006c009801f000a002c2c0861b021e15dc2be8057000e00d400e8074806b002c2be80070d621abc01a401f8016160430d857d0ae23efc0bb82550069004e005808f0afa160400d80010026000c00f842d1f7e197c56e8034803f023c009800b0aee007c2c08094806b002c2bb80050142160402b807900aa3eba009c08f0002004c00f8043001615dc2be858100ae0014217842d1d5a3efc32f811106120b5416c803d006617b438b828e8027002c00985db0b0215dc4258035039641cc6d285ec806b002c2c08577109636941af4013801616042bb8013003f002c08481c910ea15dc002857d0b020d7402b807f0071006e000800b011e015c0028007025a0bc41b3801f021e026c04980350afa15dc0e181c906ba017400d803980aa012201ac093021e0424082800b000e011c06d80350c1e04fc0c1403586ce0bc4057843d07260e2c8b781bb1ac1007e0478001003e0d9c00581d30322422407284f724ca11fc020401f811e00041b3800b025a16042be857724ca0bc402b8005012201d400dc3ef10960d6c8bf4013800e00e2001c1bf031221d2000c08f0006004c00d801f001615dc2c08057000a0db401a8055000100d60058007227232e435690c6803f006c0478013001615dc2be801f00f2013c39e807900ae001c05e807b006a2ae45878225007d01ee02b800716122ad45b4822511c500d600380570292015c05e8007024a089442c8034809f023c00580130afa15dc00d801f00f2015c0278aa9160630e461f8859179d013e04780130036007c39e8078803f002c2bb857d0b02001400f804f00f62a4407b8a8a80f7001c002804f180a03fc0028c050ba6016c03e80c500f62ca203ecbc117ea40a4439883480f713ec01b86e280b70014600404f800e01b41ec8253044a0ff43f790770e7a08941ec803518da00fe61f88e316dd00d65a988e3179d007e0058581003e015c168401f80ae00140628ac28037002c0018005025a0db200cc005003e002a009c00b000a004c072810d0035004e005801909e2002c00c808f068a002c0098622804f208c7af4015a0a2033c72d4013800a002c00386af021e0064001808f002a009c01a80130f52016c0ba403580ae001c04c402781c6009a00ac091011e0db42ff8e9d0b46009c00a888902e9005618d87a90cda00543bc828e804f17fc29d803510dd0066001808f00ae0014003807701ca043c048803f0d5e01ec3d486c700fa009c03c804f0032222203ec057000a015471180cf1f2d01ee00380e50d5e043c02b800506da004c0138079009e03b4425847f1c66222201fc08f000601dc0058057000a00fc1b683c90b7201aa01fc007000a023c001807701ca043c01f8057000a01d602a8014807f11fc21f81d109de02341b64039a1ce255c04440258d62) (ReplayFast.packedGroup 4 0x20ac3bf81b5037205ac01d858706ea13dc7bc8f590062091c045875903d2184c86186330702198414d401b801a000c0038b6c802700340018c528023006c00c800d0006000402b801100262c22008c01b00320034001800107b20044629401b8006003455b40198006003402d4017809a08a41178a60802b000c006807701e5004e1188010801b000402b80050026062c0068015035201c40ae80231dd5004e00a819b0015003600a800b0bfe003430e810d1101003603881010002015c002818b000e004c062800c802b000402b8005001615d42b78015021a031400b8881001a2caa00bc00b0aea15bc00a80c509ea01a400081a900ae0014005801b03ee2cfc1ba8571006e3dd200ac00b002a175c8824015802a002c2ff8001035200141b983750056188200ac00b0ade15d4000801706ba3a9c7df8ead00d2006471e8ccb019e005200cc0c71bfe124c7204017801615d400b8f7901a23dd200bc00b0ade15d42ff800100ae00140038019002e042400e80688033006403481090002015c0028007003b012c0c590b30d5d006600081a900ae001400c818b003a2bb45ff80a9006e00943808e3b035e3ce200ec0570002035c1148b0680372cac1148acc8033000402b80050016304403340179c7a40440d780cb1e7600562aa9018801b)) (q (ReplayFast.packedGroup 2 0x2c00885db002a00040d4858709ee1cdc31086011621001e00580110026220408480090bb61db4000800d000600140038b6d012204ac11483ab06921fcc3bf81b502ca05b45a08bdf04ce327418d8888802702b400d801307b20004114800b0022176c00a800d0352001400381350a5a1fc43f987b10f96) (q (ReplayFast.packedGroup 1 0x1a40058843015a312c05388a317be05a45cc400f8006003431a801880130024005c019001a000c10c4009800e055c0074007803200340018057000e) (ReplayFast.packedGroup 0 0xc8007001e006c02b8001000600340028009002e2adc58683d911c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33671 : (runProg 6 (evenMask 217) (s33671,get4 s33671 0) p33671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h52 h56 h60 h64 h72 h80 h84 h88 h103 h120 h124
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u58 := (R u64 (R u60 (R u52 Z3063 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u28 := (R u64 (R u60 (R u52 Z3070 52) 60) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R Z7584 u28 28),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),Z4915,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u88 Z1643 88),(R (R Z5739 u56 56) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2411 109),(R Z6733 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z139,Z3881,Z139,Z139⟩,⟨(R u93 Z1070 93),Z5117,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z5990,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 (R u52 Z2648 52) 60),(R Z6942 u80 80),(R u60 (R u52 Z2648 52) 60),(R u60 (R u52 Z2648 52) 60)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4215,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1315,(R (R Z5281 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u109 Z2115 109),Z6255,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z3050 u124 124),(R Z7244 u28 28),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z539,Z4547,Z539,Z539⟩,⟨(R u29 Z1477 29),Z5533,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2286,(R Z6516 u28 28),Z2286,Z2286⟩,⟨Z3439,(R (R (R Z7441 u28 28) u58 58) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3686,(R Z7708 u28 28),(R u65 Z29 65)⟩,⟨Z776,(R (R Z4962 u56 56) u120 120),Z776,Z776⟩,⟨Z1749,Z5773,Z1749,Z1749⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6786 u44 44) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z4078,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1122 88),(R (R Z5153 u56 56) u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1950,(R Z6024 u59 59),Z1950,Z1950⟩,⟨Z2777,(R Z7017 u44 44),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),(R Z4280 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R Z5353 u84 84),Z1353,Z1353⟩,⟨Z2173,(R Z6315 u80 80),Z2173,Z2173⟩,⟨(R Z3237 u59 59),(R Z7303 u80 80),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z561,Z4599,Z561,Z561⟩,⟨(R u93 Z1497 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2313 109),Z6552,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3489,(R Z7464 u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7750 u44 44),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5017 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1813 u103 103),(R (R Z5807 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2516 113),(R Z6834 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4126 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1167,Z5192,Z1167,Z1167⟩,⟨Z1976,(R Z6096 u59 59),Z1976,Z1976⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7084 u28 28),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z489,(R (R Z4406 u56 56) u120 120),Z489,Z489⟩,⟨Z1391,(R (R (R Z5404 u56 56) u84 84) u120 120),Z1391,Z1391⟩,⟨(R Z2211 u44 44),(R Z6358 u28 28),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R (R Z7350 u28 28) u58 58),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z599,(R Z4647 u103 103),Z599,Z599⟩,⟨(R u93 Z1529 93),Z5654,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2330 45),(R Z6592 u58 58),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3542,Z7496,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,Z7808,(R u1 Z99 1)⟩,⟨Z959,Z5067,Z959,Z959⟩,⟨Z1846,(R (R Z5859 u56 56) u120 120),Z1846,Z1846⟩,⟨(R u113 Z2557 113),(R Z6875 u58 58),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z4167,Z300,Z300⟩,⟨(R u88 Z1229 88),(R (R Z5254 u56 56) u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2032,Z6156,Z2032,Z2032⟩,⟨(R Z2993 u124 124),(R Z7177 u28 28),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z510,Z4495,Z510,Z510⟩,⟨Z1411,(R Z5483 u103 103),Z1411,Z1411⟩,⟨Z2235,Z6414,Z2235,Z2235⟩,⟨Z3372,(R (R Z7404 u44 44) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4707,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2362 109),(R (R Z6648 u44 44) u59 59),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3589,Z7534,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R (R Z7615 u44 44) u58 58),(R u1 Z12 1)⟩,⟨Z729,Z4924,Z729,Z729⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5752,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2424 109),Z6744,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z163 u8 8),Z3885,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1083 93),(R (R Z5134 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1925,Z5996,Z1925,Z1925⟩,⟨(R u113 Z2713 113),Z6949,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z4223 u103 103),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R Z1332 u58 58),(R (R Z5294 u56 56) u120 120),(R Z1332 u58 58),(R Z1332 u58 58)⟩,⟨Z2133,(R Z6286 u59 59),Z2133,Z2133⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7255 u59 59),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z544,(R Z4559 u103 103),Z544,Z544⟩,⟨(R u93 Z1485 93),Z5545,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2293 u124 124),(R (R Z6528 u28 28) u59 59),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3455,(R (R Z7446 u44 44) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R (R Z7725 u28 28) u59 59),(R u65 Z34 65)⟩,⟨Z783,Z4981,Z783,Z783⟩,⟨Z1756,(R (R Z5779 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2494 49),(R Z6795 u28 28),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4091 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1132 88),Z5163,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1957,(R Z6043 u80 80),Z1957,Z1957⟩,⟨(R Z2781 u120 120),(R Z7053 u80 80),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z455,Z4327,Z455,Z455⟩,⟨Z1357,(R Z5366 u84 84),Z1357,Z1357⟩,⟨Z2177,(R (R Z6322 u44 44) u80 80),Z2177,Z2177⟩,⟨(R Z3260 u128 128),Z7310,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z565,(R (R Z4607 u56 56) u120 120),Z565,Z565⟩,⟨(R u29 Z1501 29),(R (R Z5613 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2317 109),(R Z6560 u58 58),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3503,(R (R (R Z7471 u44 44) u58 58) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R Z7764 u59 59),(R u65 Z66 65)⟩,⟨Z904,(R (R (R Z5032 u56 56) u103 103) u120 120),Z904,Z904⟩,⟨Z1818,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z6840,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z4146,Z281,Z281⟩,⟨(R Z1172 u24 24),(R (R Z5200 u84 84) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1986,Z6114,Z1986,Z1986⟩,⟨(R u113 Z2921 113),(R Z7088 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z497,(R Z4439 u103 103),Z497,Z497⟩,⟨Z1395,Z5419,Z1395,Z1395⟩,⟨Z2217,Z6367,Z2217,Z2217⟩,⟨Z3325,(R Z7368 u59 59),Z3325,Z3325⟩⟩,⟨⟨Z606,(R (R Z4660 u56 56) u120 120),Z606,Z606⟩,⟨(R u93 Z1533 93),Z5666,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),(R Z6604 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3563,(R Z7513 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R (R Z7825 u44 44) u59 59),(R u1 Z103 1)⟩,⟨Z980,(R Z5075 u84 84),Z980,Z980⟩,⟨Z1853,Z5935,Z1853,Z1853⟩,⟨(R u52 (R u49 Z2579 49) 52),(R Z6898 u58 58),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩⟩,⟨⟨Z320,(R (R Z4174 u56 56) u120 120),Z320,Z320⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z5262,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨(R Z2052 u8 8),(R Z6192 u28 28),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2997,(R Z7192 u80 80),Z2997,Z2997⟩⟩,⟨⟨Z516,Z4511,Z516,Z516⟩,⟨Z1445,Z5492,Z1445,Z1445⟩,⟨Z2239,(R Z6422 u44 44),Z2239,Z2239⟩,⟨Z3382,(R (R Z7412 u28 28) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z684,(R (R Z4718 u56 56) u120 120),Z684,Z684⟩,⟨(R u93 Z1581 93),(R Z5709 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,(R Z6680 u58 58),Z2382,Z2382⟩,⟨Z3595,Z7541,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R Z7689 u28 28),(R u65 Z21 65)⟩,⟨Z746,(R Z4929 u103 103),Z746,Z746⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5760,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2449 64),(R Z6772 u44 44),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R Z167 u8 8),Z4052,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1105,Z5142,Z1105,Z1105⟩,⟨Z1937,(R Z6002 u44 44),Z1937,Z1937⟩,⟨Z2731,(R Z6956 u58 58),Z2731,Z2731⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4236,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1341,Z5302,Z1341,Z1341⟩,⟨(R Z2158 u44 44),(R (R Z6306 u28 28) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3183 u58 58),(R Z7285 u59 59),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨Z548,(R (R Z4576 u56 56) u120 120),Z548,Z548⟩,⟨(R u93 Z1489 93),(R Z5560 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z6536,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3462,(R (R Z7451 u59 59) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R Z7734 u44 44),(R u1 Z38 1)⟩,⟨Z790,(R (R Z4998 u56 56) u120 120),Z790,Z790⟩,⟨Z1761,Z5788,Z1761,Z1761⟩,⟨(R u113 Z2508 113),(R Z6803 u58 58),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨(R u88 Z1136 88),Z5173,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1963,(R Z6060 u28 28),Z1963,Z1963⟩,⟨(R Z2786 u120 120),(R (R Z7071 u28 28) u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z471,Z4351,Z471,Z471⟩,⟨(R Z1381 u28 28),(R (R (R Z5378 u56 56) u84 84) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2183,(R Z6334 u80 80),Z2183,Z2183⟩,⟨(R u64 Z3267 64),Z7316,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z576,(R Z4623 u103 103),Z576,Z576⟩,⟨(R u29 Z1505 29),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),Z6570,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3528,(R (R Z7481 u59 59) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R Z7777 u44 44),(R u65 Z70 65)⟩,⟨Z927,(R (R Z5047 u56 56) u120 120),Z927,Z927⟩,⟨(R u52 Z1824 52),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 (R u49 Z2526 49) 52),(R Z6849 u44 44),(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩⟩,⟨⟨(R u72 Z287 72),Z4155,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u88 Z1178 88),(R (R Z5218 u56 56) u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1998,Z6130,Z1998,Z1998⟩,⟨(R u113 Z2934 113),(R Z7096 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,Z4451,Z501,Z501⟩,⟨Z1402,(R (R Z5450 u56 56) u120 120),Z1402,Z1402⟩,⟨Z2222,(R Z6374 u44 44),Z2222,Z2222⟩,⟨Z3337,(R Z7389 u58 58),Z3337,Z3337⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4680 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1552,(R Z5682 u103 103),Z1552,Z1552⟩,⟨(R u45 Z2338 45),(R Z6620 u58 58),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3569,(R (R Z7519 u28 28) u58 58),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R (R Z7846 u58 58) u59 59),(R u65 Z117 65)⟩,⟨(R Z986 u84 84),(R Z5082 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1862,Z5964,Z1862,Z1862⟩,⟨(R u113 Z2612 113),Z6918,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z325 u8 8),Z4187,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1281 93),Z5267,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,Z6202,Z2067,Z2067⟩,⟨Z3042,(R (R Z7200 u59 59) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z521,(R Z4524 u103 103),Z521,Z521⟩,⟨(R (R Z1463 u84 84) u124 124),Z5498,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2270,(R Z6496 u28 28),Z2270,Z2270⟩,⟨Z3413,(R Z7419 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z689,Z4732,Z689,Z689⟩,⟨(R u93 Z1591 93),Z5715,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),(R Z6684 u59 59),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3615,(R Z7548 u44 44),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z7697 u28 28),(R u65 Z25 65)⟩,⟨(R Z771 u80 80),(R Z4939 u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1727,(R Z5766 u103 103),Z1727,Z1727⟩,⟨Z2466,(R (R Z6782 u28 28) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u72 Z180 72),(R Z4058 u84 84),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1117 u24 24),Z5148,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1946,Z6014,Z1946,Z1946⟩,⟨(R Z2757 u56 56),(R Z6987 u28 28),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z415 1),Z4247,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1346,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1346,Z1346⟩,⟨Z2164,(R Z6311 u80 80),Z2164,Z2164⟩,⟨(R Z3207 u128 128),(R Z7298 u80 80),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z556,(R Z4591 u103 103),Z556,Z556⟩,⟨(R u93 Z1493 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),(R Z6542 u44 44),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3467,(R Z7457 u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,(R Z7741 u44 44),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5011,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,Z5800,Z1770,Z1770⟩,⟨(R u113 Z2512 113),(R Z6815 u58 58),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z264,Z4115,Z264,Z264⟩,⟨Z1146,Z5181,Z1146,Z1146⟩,⟨Z1972,Z6070,Z1972,Z1972⟩,⟨Z2828,(R (R Z7075 u44 44) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z480,Z4363,Z480,Z480⟩,⟨(R (R Z1385 u28 28) u59 59),(R (R Z5391 u84 84) u103 103),(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨Z2187,(R (R Z6343 u59 59) u80 80),Z2187,Z2187⟩,⟨(R u64 Z3274 64),(R Z7343 u28 28),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R (R Z4634 u56 56) u103 103) u120 120),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u29 Z1509 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),(R Z6576 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3536,Z7491,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R Z7788 u58 58),(R u1 Z89 1)⟩,⟨(R Z933 u84 84),Z5061,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1831,(R (R Z5849 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2553 113),Z6859,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z291,(R Z4160 u103 103),Z291,Z291⟩,⟨(R u88 Z1184 88),(R (R Z5243 u56 56) u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2002,Z6136,Z2002,Z2002⟩,⟨Z2982,(R Z7165 u59 59),Z2982,Z2982⟩⟩,⟨⟨Z506,Z4463,Z506,Z506⟩,⟨Z1407,(R (R Z5460 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2229,(R Z6406 u28 28),Z2229,Z2229⟩,⟨Z3352,(R (R Z7400 u28 28) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4694 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5689 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),(R (R Z6642 u44 44) u58 58),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3575,Z7527,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u52 Z999 52),(R (R Z5098 u56 56) u120 120),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1870 u116 116),Z5978,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2616 113),(R Z6936 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4195,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1293 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R Z6234 u80 80),Z2083,Z2083⟩,⟨(R Z3046 u124 124),(R Z7208 u44 44),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z531,Z4536,Z531,Z531⟩,⟨(R u29 Z1472 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2277,(R Z6504 u28 28),Z2277,Z2277⟩,⟨Z3427,(R (R Z7436 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z695,Z4910,Z695,Z695⟩,⟨(R u93 Z1595 93),Z5724,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2396 45),(R (R Z6704 u58 58) u59 59),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3633,(R Z7562 u59 59),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R (R Z7586 u28 28) u59 59),(R u1 Z4 1)⟩,⟨(R Z721 u80 80),Z4916,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5743 u56 56) u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 Z2412 109),Z6734,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R u93 Z1076 93),Z5121,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z5992,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R u52 Z2651 52) u56 56),(R (R Z6944 u59 59) u80 80),(R (R u52 Z2651 52) u56 56),(R (R u52 Z2651 52) u56 56)⟩⟩,⟨⟨(R u72 Z383 72),Z4219,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1328 u28 28),Z5283,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2116 109),(R Z6266 u44 44),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7245 u28 28) u58 58),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z541,Z4551,Z541,Z541⟩,⟨(R u29 Z1479 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2290,(R Z6518 u28 28),Z2290,Z2290⟩,⟨Z3451,(R (R (R Z7442 u28 28) u59 59) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3688,(R (R Z7714 u28 28) u44 44),(R u65 Z30 65)⟩,⟨Z778,Z4968,Z778,Z778⟩,⟨Z1750,(R (R Z5775 u56 56) u120 120),Z1750,Z1750⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6788 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z4080,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1124 88),Z5156,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1951,Z6032,Z1951,Z1951⟩,⟨Z2778,(R Z7029 u59 59),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4298 u56 56) u84 84) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,(R (R Z5355 u84 84) u103 103),Z1354,Z1354⟩,⟨Z2174,(R Z6316 u80 80),Z2174,Z2174⟩,⟨Z3254,(R (R Z7305 u59 59) u80 80),Z3254,Z3254⟩⟩,⟨⟨Z562,Z4600,Z562,Z562⟩,⟨(R u93 Z1498 93),Z5598,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2314 109),Z6556,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3491,(R (R Z7466 u59 59) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,(R (R Z7752 u44 44) u59 59),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5019,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z5812 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2517 113),(R Z6835 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4128 u84 84),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1169 u24 24),(R Z5197 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1981,Z6102,Z1981,Z1981⟩,⟨(R (R Z2837 u103 103) u120 120),Z7085,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z491,(R (R Z4407 u56 56) u120 120),Z491,Z491⟩,⟨Z1392,(R (R (R Z5408 u56 56) u84 84) u120 120),Z1392,Z1392⟩,⟨(R (R Z2212 u44 44) u59 59),Z6362,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z3317,(R (R Z7351 u28 28) u59 59),Z3317,Z3317⟩⟩,⟨⟨Z600,Z4651,Z600,Z600⟩,⟨(R u93 Z1530 93),(R Z5655 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),(R Z6594 u59 59),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3543,(R Z7498 u58 58),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3818,(R Z7809 u58 58),(R u1 Z100 1)⟩,⟨Z960,Z5068,Z960,Z960⟩,⟨Z1848,(R (R Z5864 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2558 113),(R Z6876 u59 59),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z314,Z4170,Z314,Z314⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5256,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2035,(R Z6160 u58 58),Z2035,Z2035⟩,⟨(R Z2994 u124 124),(R Z7181 u44 44),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z511,(R (R Z4498 u56 56) u120 120),Z511,Z511⟩,⟨Z1412,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1412,Z1412⟩,⟨Z2236,Z6416,Z2236,Z2236⟩,⟨Z3373,(R Z7406 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4714 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),Z6674,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3591,(R Z7536 u58 58),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7623,(R u1 Z18 1)⟩,⟨Z731,Z4926,Z731,Z731⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5753 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,(R Z6753 u28 28),Z2435,Z2435⟩⟩,⟨⟨(R Z164 u8 8),Z3886,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1091,Z5139,Z1091,Z1091⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨(R u113 Z2714 113),Z6950,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4227,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1333 u28 28) u58 58),Z5298,(R (R Z1333 u28 28) u58 58),(R (R Z1333 u28 28) u58 58)⟩,⟨Z2136,(R Z6294 u80 80),Z2136,Z2136⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7268,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z545,(R Z4560 u103 103),Z545,Z545⟩,⟨(R u93 Z1486 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2294 u124 124),Z6533,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3456,(R Z7448 u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R (R Z7728 u28 28) u59 59),Z35⟩,⟨Z784,(R (R Z4987 u56 56) u120 120),Z784,Z784⟩,⟨Z1758,Z5781,Z1758,Z1758⟩,⟨(R u49 Z2505 49),Z6798,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4095,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1133 88),Z5164,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1960,(R Z6044 u80 80),Z1960,Z1960⟩,⟨(R Z2782 u120 120),Z7054,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z459,(R Z4338 u103 103),Z459,Z459⟩,⟨Z1358,(R (R (R Z5369 u56 56) u84 84) u120 120),Z1358,Z1358⟩,⟨Z2178,(R (R Z6323 u44 44) u80 80),Z2178,Z2178⟩,⟨(R Z3261 u128 128),Z7311,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z566,(R (R Z4608 u56 56) u120 120),Z566,Z566⟩,⟨(R u29 Z1502 29),Z5615,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),(R Z6562 u59 59),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3505,(R (R (R Z7472 u44 44) u59 59) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R Z7769 u44 44),(R u65 Z67 65)⟩,⟨Z906,(R (R Z5038 u56 56) u120 120),Z906,Z906⟩,⟨Z1819,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1819,Z1819⟩,⟨Z2522,(R Z6841 u44 44),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z284 72),Z4147,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1173 u24 24),(R Z5203 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1987,Z6118,Z1987,Z1987⟩,⟨(R u113 Z2927 113),Z7091,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z498,Z4442,Z498,Z498⟩,⟨Z1396,(R (R Z5427 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2218,Z6368,Z2218,Z2218⟩,⟨Z3327,Z7373,Z3327,Z3327⟩⟩,⟨⟨Z607,Z4667,Z607,Z607⟩,⟨(R u93 Z1534 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2335 45),Z6610,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3564,(R Z7514 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R (R (R Z7830 u44 44) u58 58) u59 59),(R u1 Z104 1)⟩,⟨(R Z983 u84 84),(R Z5077 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1855,Z5954,Z1855,Z1855⟩,⟨(R u49 Z2587 49),(R Z6902 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4175 u56 56) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨(R (R Z2053 u8 8) u56 56),Z6194,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R Z2998 u124 124),(R (R Z7195 u44 44) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z517,Z4519,Z517,Z517⟩,⟨Z1451,Z5493,Z1451,Z1451⟩,⟨Z2240,Z6430,Z2240,Z2240⟩,⟨Z3384,(R Z7413 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z685,(R (R Z4719 u56 56) u120 120),Z685,Z685⟩,⟨(R u93 Z1582 93),Z5710,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),(R Z6681 u59 59),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3596,Z7542,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R Z7692 u28 28),(R u65 Z22 65)⟩,⟨Z747,Z4931,Z747,Z747⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5762 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u64 Z2451 64),Z6775,(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨(R u72 Z172 72),Z4054,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1112,Z5143,Z1112,Z1112⟩,⟨Z1940,(R Z6004 u44 44),Z1940,Z1940⟩,⟨Z2734,(R Z6957 u59 59),Z2734,Z2734⟩⟩,⟨⟨Z406,(R (R Z4238 u56 56) u120 120),Z406,Z406⟩,⟨Z1342,(R (R Z5303 u56 56) u120 120),Z1342,Z1342⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z6308 u28 28) u80 80),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3202,(R Z7293 u80 80),Z3202,Z3202⟩⟩,⟨⟨Z550,Z4583,Z550,Z550⟩,⟨(R u93 Z1490 93),(R Z5561 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2300 45),Z6538,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3463,(R Z7453 u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7737,(R u1 Z39 1)⟩,⟨Z793,(R Z5004 u103 103),Z793,Z793⟩,⟨Z1762,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2509 113),(R Z6807 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z255,(R (R Z4106 u56 56) u120 120),Z255,Z255⟩,⟨(R u88 Z1137 88),(R (R Z5174 u56 56) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1966,Z6062,Z1966,Z1966⟩,⟨Z2787,(R Z7072 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z472,(R (R Z4354 u56 56) u120 120),Z472,Z472⟩,⟨(R (R Z1382 u28 28) u59 59),(R (R (R Z5386 u56 56) u84 84) u120 120),(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨Z2184,(R Z6336 u80 80),Z2184,Z2184⟩,⟨(R u64 Z3268 64),(R Z7325 u44 44),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4627 u103 103),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u29 Z1506 29),Z5632,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z6572,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3530,(R (R Z7484 u59 59) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R (R Z7779 u44 44) u58 58),(R u65 Z71 65)⟩,⟨(R Z930 u84 84),(R (R Z5052 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1825,(R (R Z5839 u56 56) u120 120),Z1825,Z1825⟩,⟨(R u49 Z2528 49),Z6852,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z288 72),Z4156,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u88 Z1179 88),Z5224,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1999,Z6131,Z1999,Z1999⟩,⟨Z2942,(R Z7124 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z502,(R (R Z4454 u56 56) u120 120),Z502,Z502⟩,⟨Z1403,Z5452,Z1403,Z1403⟩,⟨Z2223,Z6382,Z2223,Z2223⟩,⟨Z3339,(R Z7390 u59 59),Z3339,Z3339⟩⟩,⟨⟨(R Z616 u80 80),Z4687,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1553,Z1553⟩,⟨(R u45 Z2339 45),(R Z6624 u59 59),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3570,Z7522,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,(R (R (R Z5084 u56 56) u84 84) u120 120),Z988,Z988⟩,⟨(R Z1865 u116 116),Z5966,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2613 113),(R Z6932 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4188,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1286 93),Z5268,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2069 72),Z6204,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3043,Z7205,Z3043,Z3043⟩⟩,⟨⟨Z522,Z4527,Z522,Z522⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5499 u56 56) u120 120),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2272,(R Z6498 u28 28),Z2272,Z2272⟩,⟨Z3417,(R (R Z7421 u59 59) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z692,Z4904,Z692,Z692⟩,⟨(R u93 Z1592 93),Z5716,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2393 45),(R Z6692 u58 58),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3616,(R (R Z7550 u44 44) u59 59),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,(R Z7701 u28 28),(R u65 Z26 65)⟩,⟨(R Z772 u80 80),(R Z4941 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1733,(R Z5767 u103 103),Z1733,Z1733⟩,⟨Z2472,(R Z6783 u80 80),Z2472,Z2472⟩⟩,⟨⟨(R u72 Z185 72),(R Z4059 u84 84),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1119 u24 24),(R Z5149 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1947,Z6016,Z1947,Z1947⟩,⟨Z2768,(R Z6988 u28 28),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z420 1),Z4251,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1347,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1347,Z1347⟩,⟨Z2165,(R Z6312 u80 80),Z2165,Z2165⟩,⟨(R Z3208 u128 128),(R Z7299 u80 80),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z557,(R Z4592 u103 103),Z557,Z557⟩,⟨(R u93 Z1494 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),(R Z6543 u44 44),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3471,(R (R Z7459 u59 59) u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,Z7743,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5013 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1788,Z5801,Z1788,Z1788⟩,⟨(R u113 Z2513 113),(R Z6829 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z4119,Z267,Z267⟩,⟨Z1148,(R (R Z5183 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1973,Z6072,Z1973,Z1973⟩,⟨Z2831,(R Z7078 u80 80),Z2831,Z2831⟩⟩,⟨⟨Z483,Z4367,Z483,Z483⟩,⟨Z1388,(R (R Z5392 u84 84) u103 103),Z1388,Z1388⟩,⟨Z2188,(R (R Z6344 u59 59) u80 80),Z2188,Z2188⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7345 u28 28),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z593,(R (R (R Z4635 u56 56) u103 103) u120 120),Z593,Z593⟩,⟨(R u29 Z1510 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2326 109),Z6582,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3538,Z7492,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,(R Z7789 u59 59),(R u1 Z90 1)⟩,⟨Z934,Z5062,Z934,Z934⟩,⟨(R u52 Z1834 52),(R (R Z5853 u56 56) u120 120),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2554 113),(R Z6864 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z292,Z4162,Z292,Z292⟩,⟨Z1190,Z5247,Z1190,Z1190⟩,⟨Z2003,Z6138,Z2003,Z2003⟩,⟨Z2989,(R Z7168 u59 59),Z2989,Z2989⟩⟩,⟨⟨Z507,Z4467,Z507,Z507⟩,⟨Z1408,(R (R Z5469 u56 56) u120 120),Z1408,Z1408⟩,⟨Z2230,(R Z6408 u28 28),Z2230,Z2230⟩,⟨Z3353,(R Z7401 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4695 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),Z5692,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2359 109),(R (R Z6644 u44 44) u58 58),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3577,(R Z7529 u59 59),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u52 Z1005 52),Z5101,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1871,(R Z5986 u28 28),Z1871,Z1871⟩,⟨(R u113 Z2617 113),(R Z6937 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4210,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1299 93),Z5275,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z6238,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3047 u124 124),Z7211,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z533,(R (R Z4538 u56 56) u120 120),Z533,Z533⟩,⟨(R u29 Z1473 29),Z5521,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2279,(R (R Z6506 u28 28) u44 44),Z2279,Z2279⟩,⟨Z3432,(R (R (R Z7437 u28 28) u44 44) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z696,Z4911,Z696,Z696⟩,⟨Z1606,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1606,Z1606⟩,⟨(R u45 Z2397 45),Z6713,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3635,(R Z7579 u28 28),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7593,(R u1 Z5 1)⟩,⟨Z722,(R (R Z4917 u56 56) u120 120),Z722,Z722⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5748 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),(R Z6737 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z161,Z3883,Z161,Z161⟩,⟨(R u93 Z1077 93),Z5122,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z5993,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),Z6946,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4220,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R (R Z1329 u28 28) u58 58),Z5284,(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,⟨(R u109 Z2121 109),(R Z6267 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7246 u28 28) u59 59),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z542,(R Z4557 u103 103),Z542,Z542⟩,⟨(R u29 Z1483 29),Z5541,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2291 u124 124),(R Z6520 u28 28),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3452,(R Z7444 u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R (R (R Z7715 u28 28) u44 44) u58 58),(R u65 Z31 65)⟩,⟨Z780,Z4969,Z780,Z780⟩,⟨Z1751,Z5777,Z1751,Z1751⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6789 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z4087,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1125 88),(R Z5157 u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1953,Z6036,Z1953,Z1953⟩,⟨Z2779,(R Z7032 u59 59),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R (R (R Z5359 u56 56) u84 84) u120 120),Z1355,Z1355⟩,⟨Z2175,(R Z6318 u80 80),Z2175,Z2175⟩,⟨(R Z3258 u128 128),Z7307,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z563,Z4603,Z563,Z563⟩,⟨(R u93 Z1499 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2315 109),(R Z6558 u58 58),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3498,(R (R Z7469 u44 44) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R Z7760 u58 58),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5020,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1815,(R (R Z5813 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2518 113),(R (R Z6837 u28 28) u59 59),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4131,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1170 u24 24),(R Z5198 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1983,(R Z6110 u80 80),Z1983,Z1983⟩,⟨(R (R Z2838 u103 103) u120 120),Z7086,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z492,(R (R Z4408 u56 56) u120 120),Z492,Z492⟩,⟨Z1393,(R (R (R Z5413 u56 56) u84 84) u120 120),Z1393,Z1393⟩,⟨(R (R Z2213 u44 44) u59 59),Z6365,(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,⟨Z3319,Z7358,Z3319,Z3319⟩⟩,⟨⟨Z601,Z4655,Z601,Z601⟩,⟨(R u93 Z1531 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),(R Z6595 u59 59),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3560,(R Z7499 u59 59),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,(R Z7810 u59 59),(R u1 Z101 1)⟩,⟨Z962,(R (R Z5069 u56 56) u120 120),Z962,Z962⟩,⟨Z1849,(R (R Z5865 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u52 (R u49 Z2576 49) 52),Z6887,(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩⟩,⟨⟨Z315,Z4171,Z315,Z315⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5259,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2041,Z6170,Z2041,Z2041⟩,⟨(R Z2995 u124 124),(R Z7185 u58 58),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z512,(R (R Z4499 u56 56) u120 120),Z512,Z512⟩,⟨Z1440,(R Z5487 u103 103),Z1440,Z1440⟩,⟨Z2237,Z6418,Z2237,Z2237⟩,⟨Z3375,(R Z7407 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z671,(R (R Z4715 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1569 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2364 109),Z6676,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3593,(R Z7537 u59 59),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R Z7624 u58 58),(R u65 Z19 65)⟩,⟨Z732,Z4927,Z732,Z732⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5757 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2444,(R Z6757 u44 44),Z2444,Z2444⟩⟩,⟨⟨Z165,Z4050,Z165,Z165⟩,⟨Z1095,(R Z5140 u103 103),Z1095,Z1095⟩,⟨Z1935,Z6000,Z1935,Z1935⟩,⟨(R u113 Z2719 113),Z6951,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4231,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1335,(R (R Z5299 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2145,(R Z6295 u80 80),Z2145,Z2145⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7275 u44 44) u58 58),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z546,Z4567,Z546,Z546⟩,⟨(R u93 Z1487 93),Z5549,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2297 45),Z6534,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3458,(R Z7449 u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R (R (R Z7730 u28 28) u58 58) u59 59),(R u1 Z36 1)⟩,⟨Z787,Z4992,Z787,Z787⟩,⟨Z1759,(R (R Z5784 u56 56) u120 120),Z1759,Z1759⟩,⟨(R u113 Z2506 113),(R Z6799 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4099,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1134 88),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1961,Z6046,Z1961,Z1961⟩,⟨(R Z2783 u120 120),(R Z7068 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z466,Z4343,Z466,Z466⟩,⟨Z1359,(R Z5373 u84 84),Z1359,Z1359⟩,⟨Z2179,(R Z6330 u80 80),Z2179,Z2179⟩,⟨Z3263,Z7312,Z3263,Z3263⟩⟩,⟨⟨Z567,Z4615,Z567,Z567⟩,⟨(R u29 Z1503 29),Z5616,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2319 109),(R Z6563 u59 59),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3506,(R Z7479 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,Z7771,(R u65 Z68 65)⟩,⟨Z907,Z5042,Z907,Z907⟩,⟨(R u52 Z1821 52),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 (R u49 Z2523 49) 52),Z6844,(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩⟩,⟨⟨(R u72 Z285 72),Z4148,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u88 Z1175 88),(R (R (R Z5204 u56 56) u84 84) u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1993,Z6120,Z1993,Z1993⟩,⟨(R u113 Z2928 113),(R Z7092 u58 58),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,Z4443,Z499,Z499⟩,⟨Z1400,(R (R Z5439 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2219,Z6370,Z2219,Z2219⟩,⟨Z3333,(R Z7375 u59 59),Z3333,Z3333⟩⟩,⟨⟨Z611,Z4671,Z611,Z611⟩,⟨(R u93 Z1535 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2336 45),Z6612,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3566,(R (R Z7515 u28 28) u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R Z7843 u58 58),(R u65 Z115 65)⟩,⟨(R Z984 u84 84),(R Z5079 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1857,Z5958,Z1857,Z1857⟩,⟨(R u49 Z2588 49),Z6903,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4176 u56 56) u120 120),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u29 Z1255 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6195,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3037,(R Z7198 u80 80),Z3037,Z3037⟩⟩,⟨⟨Z518,Z4520,Z518,Z518⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5495 u56 56) u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2241,(R Z6440 u58 58),Z2241,Z2241⟩,⟨Z3385,(R Z7415 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z686,(R (R Z4720 u56 56) u120 120),Z686,Z686⟩,⟨(R u93 Z1583 93),Z5711,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2384 45),(R Z6682 u59 59),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3613,(R Z7543 u58 58),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R Z7693 u28 28),(R u65 Z23 65)⟩,⟨Z748,Z4932,Z748,Z748⟩,⟨Z1712,(R Z5763 u103 103),Z1712,Z1712⟩,⟨(R u64 Z2455 64),(R Z6779 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u72 Z174 72),Z4055,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1114,(R (R Z5144 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1943,Z6010,Z1943,Z1943⟩,⟨Z2754,(R Z6982 u28 28),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4239 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R (R Z5308 u56 56) u120 120),Z1343,Z1343⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6309 u80 80),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z3205 u128 128),(R Z7294 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z551,Z4587,Z551,Z551⟩,⟨(R u93 Z1491 93),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2301 45),Z6540,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3464,(R (R Z7454 u44 44) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R Z7738 u58 58),(R u1 Z40 1)⟩,⟨Z796,Z5007,Z796,Z796⟩,⟨Z1763,(R Z5794 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2510 113),(R Z6811 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z256,(R (R Z4107 u56 56) u120 120),Z256,Z256⟩,⟨Z1138,Z5176,Z1138,Z1138⟩,⟨Z1969,Z6064,Z1969,Z1969⟩,⟨Z2807,(R Z7073 u80 80),Z2807,Z2807⟩⟩,⟨⟨Z475,(R (R Z4355 u56 56) u120 120),Z475,Z475⟩,⟨(R (R Z1383 u28 28) u59 59),(R Z5388 u84 84),(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨Z2185,(R (R Z6341 u59 59) u80 80),Z2185,Z2185⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7327,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4631 u103 103),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u29 Z1507 29),Z5633,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),(R Z6573 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3531,(R (R (R Z7486 u58 58) u59 59) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z87,Z3767,(R (R Z7780 u44 44) u59 59),Z87⟩,⟨(R Z931 u84 84),(R (R Z5053 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u52 Z1828 52),(R (R Z5843 u56 56) u120 120),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u49 Z2529 49),(R Z6854 u59 59),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4158 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u88 Z1180 88),(R Z5227 u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2000,Z6132,Z2000,Z2000⟩,⟨Z2978,Z7163,Z2978,Z2978⟩⟩,⟨⟨Z503,(R (R Z4455 u56 56) u120 120),Z503,Z503⟩,⟨Z1404,Z5453,Z1404,Z1404⟩,⟨Z2224,Z6386,Z2224,Z2224⟩,⟨Z3341,(R Z7393 u59 59),Z3341,Z3341⟩⟩,⟨⟨(R Z617 u80 80),Z4691,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5685 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),(R Z6634 u44 44),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3572,Z7523,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R Z5086 u84 84),Z992,Z992⟩,⟨(R Z1867 u116 116),(R Z5970 u80 80),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2614 113),(R Z6933 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4190 u84 84),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1287 93),(R Z5269 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2071 72),Z6214,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3044,Z7206,Z3044,Z3044⟩⟩,⟨⟨Z525,Z4531,Z525,Z525⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5504 u56 56) u120 120),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2273,(R Z6500 u28 28),Z2273,Z2273⟩,⟨Z3422,(R (R Z7434 u28 28) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z693,(R Z4905 u84 84),Z693,Z693⟩,⟨(R u93 Z1593 93),Z5718,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2394 45),(R Z6693 u59 59),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3620,Z7557,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,(R (R Z7702 u28 28) u58 58),(R u65 Z27 65)⟩,⟨(R Z773 u80 80),(R Z4942 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1735,(R (R Z5770 u56 56) u120 120),Z1735,Z1735⟩,⟨(R Z2483 u80 80),(R Z6784 u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z191 u84 84),Z4067,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1120,Z5150,Z1120,Z1120⟩,⟨Z1948,(R Z6020 u58 58),Z1948,Z1948⟩,⟨Z2769,Z7004,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z421 1),(R Z4261 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1348,(R Z5345 u84 84),Z1348,Z1348⟩,⟨Z2166,(R Z6313 u80 80),Z2166,Z2166⟩,⟨Z3209,(R (R Z7300 u44 44) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z559,Z4595,Z559,Z559⟩,⟨(R u93 Z1495 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2307 45),(R Z6544 u44 44),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3472,(R (R Z7461 u44 44) u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,Z7744,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5014,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,(R (R Z5803 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2514 113),(R Z6831 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4123,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1160,(R (R Z5188 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1974,Z6082,Z1974,Z1974⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7080 u59 59) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z486,Z4399,Z486,Z486⟩,⟨Z1389,(R (R (R (R Z5393 u56 56) u84 84) u103 103) u120 120),Z1389,Z1389⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7348 u28 28),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z594,(R (R (R Z4636 u56 56) u103 103) u120 120),Z594,Z594⟩,⟨(R u93 Z1527 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),Z6584,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3539,Z7493,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,(R Z7792 u59 59),(R u1 Z91 1)⟩,⟨Z936,Z5064,Z936,Z936⟩,⟨(R u52 Z1837 52),Z5855,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u113 Z2555 113),(R Z6865 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z293,Z4163,Z293,Z293⟩,⟨Z1193,Z5248,Z1193,Z1193⟩,⟨Z2030,Z6150,Z2030,Z2030⟩,⟨Z2990,(R Z7173 u80 80),Z2990,Z2990⟩⟩,⟨⟨Z508,Z4487,Z508,Z508⟩,⟨Z1409,Z5472,Z1409,Z1409⟩,⟨Z2231,Z6410,Z2231,Z2231⟩,⟨Z3357,(R Z7402 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4696 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z5693,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2360 109),(R (R Z6645 u44 44) u59 59),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3578,Z7531,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,Z5103,Z1042,Z1042⟩,⟨(R u45 Z1873 45),(R Z5988 u28 28),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2626 u116 116),(R Z6938 u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R Z352 u103 103),Z4211,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1304,Z5276,Z1304,Z1304⟩,⟨(R u45 Z2089 45),Z6242,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z3048 u124 124),(R Z7240 u28 28),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z534,(R (R Z4539 u56 56) u120 120),Z534,Z534⟩,⟨(R u29 Z1474 29),(R Z5524 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2281,(R (R Z6508 u28 28) u44 44),Z2281,Z2281⟩,⟨Z3433,(R (R Z7439 u28 28) u80 80),Z3433,Z3433⟩⟩,⟨⟨(R Z718 u80 80),Z4912,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5731 u103 103),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u45 Z2398 45),(R Z6716 u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3637,(R Z7580 u28 28),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z7608,(R u1 Z8 1)⟩,⟨Z724,(R Z4921 u84 84),Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5749 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),(R Z6741 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z162 u8 8),Z3884,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1082 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R Z6948 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4222 u103 103),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R (R Z1330 u28 28) u58 58),(R (R (R Z5288 u56 56) u103 103) u120 120),(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,⟨(R u109 Z2122 109),Z6274,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7253,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z543,(R Z4558 u103 103),Z543,Z543⟩,⟨(R u93 Z1484 93),Z5542,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2292 u124 124),(R (R Z6524 u28 28) u58 58),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3454,(R Z7445 u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R (R (R Z7716 u28 28) u44 44) u59 59),(R u65 Z32 65)⟩,⟨Z781,(R (R Z4975 u56 56) u120 120),Z781,Z781⟩,⟨Z1755,Z5778,Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R (R Z6791 u59 59) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4088,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,(R (R Z5161 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1954,(R Z6042 u80 80),Z1954,Z1954⟩,⟨Z2780,Z7039,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z447 65),(R Z4311 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5363 u84 84),Z1356,Z1356⟩,⟨Z2176,(R (R Z6321 u44 44) u80 80),Z2176,Z2176⟩,⟨(R Z3259 u128 128),(R Z7309 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z564,(R (R Z4606 u56 56) u120 120),Z564,Z564⟩,⟨Z1500,Z5610,Z1500,Z1500⟩,⟨(R u109 Z2316 109),(R Z6559 u58 58),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3500,(R (R Z7470 u44 44) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,(R Z7761 u59 59),(R u65 Z65 65)⟩,⟨Z894,(R (R Z5025 u56 56) u120 120),Z894,Z894⟩,⟨(R Z1817 u103 103),Z5816,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),Z6839,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4138,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1171 u24 24),(R Z5199 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1984,(R Z6112 u80 80),Z1984,Z1984⟩,⟨Z2893,Z7087,Z2893,Z2893⟩⟩,⟨⟨Z496,Z4419,Z496,Z496⟩,⟨Z1394,(R (R (R Z5414 u56 56) u84 84) u120 120),Z1394,Z1394⟩,⟨(R (R Z2214 u44 44) u59 59),Z6366,(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,⟨Z3320,(R Z7359 u58 58),Z3320,Z3320⟩⟩,⟨⟨Z605,(R (R Z4659 u56 56) u120 120),Z605,Z605⟩,⟨(R u93 Z1532 93),(R Z5664 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),(R Z6596 u59 59),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3561,(R Z7512 u28 28),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R (R Z7824 u44 44) u58 58),(R u1 Z102 1)⟩,⟨Z979,Z5072,Z979,Z979⟩,⟨Z1851,(R (R Z5871 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u52 (R u49 Z2578 49) 52),Z6896,(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩⟩,⟨⟨Z317,Z4172,Z317,Z317⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5260 u103 103),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R Z2051 u56 56),(R Z6174 u80 80),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z2996 u124 124),(R (R Z7191 u28 28) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z513,Z4507,Z513,Z513⟩,⟨Z1442,(R (R Z5490 u56 56) u120 120),Z1442,Z1442⟩,⟨Z2238,Z6420,Z2238,Z2238⟩,⟨Z3376,(R (R Z7409 u59 59) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z682,(R (R Z4716 u56 56) u120 120),Z682,Z682⟩,⟨(R u93 Z1580 93),Z5708,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2365 109),(R Z6678 u58 58),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3594,(R Z7539 u44 44),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7625 u59 59),(R u65 Z20 65)⟩,⟨Z745,Z4928,Z745,Z745⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5759,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u64 Z2445 64),(R Z6768 u28 28),(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨(R Z166 u8 8),Z4051,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1101,Z5141,Z1101,Z1101⟩,⟨Z1936,(R Z6001 u44 44),Z1936,Z1936⟩,⟨(R u113 Z2720 113),(R Z6952 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4235,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1337,Z5301,Z1337,Z1337⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z6298 u80 80),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3158,(R Z7284 u58 58),Z3158,Z3158⟩⟩,⟨⟨Z547,(R (R Z4574 u56 56) u120 120),Z547,Z547⟩,⟨(R u93 Z1488 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),Z6535,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3460,(R (R Z7450 u58 58) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,Z7733,(R u1 Z37 1)⟩,⟨Z789,Z4997,Z789,Z789⟩,⟨Z1760,(R (R Z5785 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2507 113),Z6801,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z4102,Z244,Z244⟩,⟨(R u88 Z1135 88),Z5172,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1962,Z6052,Z1962,Z1962⟩,⟨(R Z2784 u120 120),(R Z7069 u80 80),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z469,Z4347,Z469,Z469⟩,⟨Z1360,(R Z5376 u84 84),Z1360,Z1360⟩,⟨Z2182,(R Z6331 u80 80),Z2182,Z2182⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7313 u44 44),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨Z570,Z4619,Z570,Z570⟩,⟨(R u29 Z1504 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2320 109),(R Z6564 u59 59),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3527,(R (R Z7480 u58 58) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,Z7772,(R u65 Z69 65)⟩,⟨Z926,(R (R Z5043 u56 56) u120 120),Z926,Z926⟩,⟨Z1822,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1822,Z1822⟩,⟨(R u52 (R u49 Z2525 49) 52),Z6848,(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩⟩,⟨⟨(R u72 Z286 72),Z4151,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u88 Z1177 88),Z5208,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1996,(R Z6126 u28 28),Z1996,Z1996⟩,⟨(R u113 Z2933 113),(R Z7093 u59 59),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z500,Z4447,Z500,Z500⟩,⟨Z1401,Z5449,Z1401,Z1401⟩,⟨Z2220,Z6372,Z2220,Z2220⟩,⟨Z3335,(R (R Z7381 u44 44) u59 59),Z3335,Z3335⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4679 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1536 93),Z5678,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2337 45),Z6616,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3568,(R Z7517 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R Z7844 u59 59),(R u65 Z116 65)⟩,⟨(R Z985 u84 84),(R Z5081 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1859,Z5962,Z1859,Z1859⟩,⟨(R u49 Z2591 49),(R Z6915 u59 59),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z323 u8 8),Z4183,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1278,Z5266,Z1278,Z1278⟩,⟨(R (R Z2056 u8 8) u56 56),Z6196,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3038,(R (R Z7199 u58 58) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z519,(R Z4523 u103 103),Z519,Z519⟩,⟨(R Z1462 u124 124),Z5497,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2269,(R Z6494 u28 28),Z2269,Z2269⟩,⟨Z3386,(R (R Z7416 u44 44) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z688,Z4731,Z688,Z688⟩,⟨(R u93 Z1590 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),(R Z6683 u59 59),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3614,(R Z7544 u59 59),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,(R (R Z7695 u28 28) u59 59),(R u65 Z24 65)⟩,⟨Z750,(R (R Z4933 u56 56) u120 120),Z750,Z750⟩,⟨Z1723,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1723,Z1723⟩,⟨(R Z2457 u44 44),(R Z6780 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨(R u72 Z178 72),Z4056,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1116 u24 24),Z5146,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1945,Z6012,Z1945,Z1945⟩,⟨(R Z2755 u56 56),(R Z6984 u28 28),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4240 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,(R (R Z5309 u56 56) u120 120),Z1344,Z1344⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z6310 u80 80),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R Z3206 u128 128),(R (R Z7296 u28 28) u80 80),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z555,(R Z4590 u103 103),Z555,Z555⟩,⟨(R u93 Z1492 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2302 45),(R Z6541 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3465,(R Z7456 u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z7739 u59 59),(R u1 Z41 1)⟩,⟨(R Z799 u8 8),(R (R Z5008 u56 56) u120 120),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1765,(R (R Z5798 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2511 113),Z6813,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z257,(R (R Z4108 u56 56) u120 120),Z257,Z257⟩,⟨Z1140,(R (R Z5179 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1971,Z6068,Z1971,Z1971⟩,⟨(R Z2808 u56 56),(R Z7074 u80 80),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z478,(R (R Z4356 u56 56) u120 120),Z478,Z478⟩,⟨(R (R Z1384 u28 28) u59 59),(R Z5389 u84 84),(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,⟨Z2186,(R (R Z6342 u59 59) u80 80),Z2186,Z2186⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7329 u58 58),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R (R Z4633 u56 56) u103 103) u120 120),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u29 Z1508 29),(R (R Z5634 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2324 109),(R Z6574 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3533,(R Z7490 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z7787,Z88⟩,⟨(R Z932 u84 84),(R Z5057 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u52 Z1830 52),(R (R Z5848 u56 56) u120 120),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u49 Z2532 49),(R Z6856 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,(R Z4159 u103 103),Z290,Z290⟩,⟨(R u88 Z1181 88),(R (R Z5231 u56 56) u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2001,Z6134,Z2001,Z2001⟩,⟨Z2979,(R Z7164 u58 58),Z2979,Z2979⟩⟩,⟨⟨Z504,(R (R Z4456 u56 56) u120 120),Z504,Z504⟩,⟨Z1406,Z5454,Z1406,Z1406⟩,⟨Z2225,(R Z6394 u59 59),Z2225,Z2225⟩,⟨Z3351,(R Z7398 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z618,(R (R Z4693 u56 56) u120 120),Z618,Z618⟩,⟨(R u29 Z1555 29),(R Z5686 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R Z6640 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3574,(R Z7524 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u52 Z993 52),(R Z5087 u84 84),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R Z1869 u116 116),Z5974,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2615 113),(R (R Z6935 u28 28) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4192 u84 84),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1292 93),Z5271,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2074 72),(R Z6224 u58 58),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3045,Z7207,Z3045,Z3045⟩⟩,⟨⟨Z528,Z4535,Z528,Z528⟩,⟨(R u29 Z1468 29),(R (R Z5505 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2275,(R Z6502 u28 28),Z2275,Z2275⟩,⟨Z3424,(R (R Z7435 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨Z694,Z4908,Z694,Z694⟩,⟨(R u93 Z1594 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2395 45),(R Z6694 u59 59),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3632,(R Z7559 u59 59),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R Z7707 u28 28),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),(R (R (R Z4948 u56 56) u84 84) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1736,Z5772,Z1736,Z1736⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6785 u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z194,Z4075,Z194,Z194⟩,⟨(R Z1121 u24 24),Z5152,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1949,(R Z6022 u59 59),Z1949,Z1949⟩,⟨Z2770,(R Z7007 u59 59),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),(R Z4275 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R (R (R Z5348 u56 56) u84 84) u120 120),Z1349,Z1349⟩,⟨Z2170,(R Z6314 u80 80),Z2170,Z2170⟩,⟨Z3211,(R Z7302 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z560,Z4596,Z560,Z560⟩,⟨(R u93 Z1496 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),Z6550,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3488,(R Z7463 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R Z7749 u44 44),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5015,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1812 u103 103),Z5805,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2515 113),(R (R Z6832 u28 28) u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4124,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1165,(R (R Z5189 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1975,Z6084,Z1975,Z1975⟩,⟨(R Z2835 u120 120),Z7082,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z488,Z4403,Z488,Z488⟩,⟨Z1390,(R (R (R Z5399 u56 56) u84 84) u120 120),Z1390,Z1390⟩,⟨(R (R Z2210 u44 44) u59 59),Z6351,(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨(R u64 Z3280 64),(R Z7349 u28 28),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z595,(R Z4643 u103 103),Z595,Z595⟩,⟨(R u93 Z1528 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,Z6586,Z2329,Z2329⟩,⟨Z3540,(R Z7494 u44 44),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R Z7799 u44 44),(R u1 Z92 1)⟩,⟨Z941,(R Z5065 u103 103),Z941,Z941⟩,⟨Z1845,(R (R Z5858 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u113 Z2556 113),Z6874,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z4164,Z298,Z298⟩,⟨Z1200,Z5253,Z1200,Z1200⟩,⟨Z2031,Z6154,Z2031,Z2031⟩,⟨Z2991,Z7174,Z2991,Z2991⟩⟩,⟨⟨Z509,Z4491,Z509,Z509⟩,⟨Z1410,(R (R Z5477 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2232,Z6412,Z2232,Z2232⟩,⟨Z3359,(R Z7403 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4703,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2361 109),(R (R Z6647 u44 44) u59 59),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3579,(R Z7532 u44 44),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R Z5111 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1886 45),Z5989,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u60 (R u52 Z2637 52) 60),(R Z6941 u80 80),(R u60 (R u52 Z2637 52) 60),(R u60 (R u52 Z2637 52) 60)⟩⟩,⟨⟨(R u72 Z380 72),Z4212,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1307,(R Z5277 u103 103),Z1307,Z1307⟩,⟨(R u109 Z2110 109),(R Z6252 u28 28),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3049 u124 124),(R (R Z7241 u28 28) u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z536,(R (R Z4540 u56 56) u120 120),Z536,Z536⟩,⟨(R u29 Z1476 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2283,(R Z6514 u28 28),Z2283,Z2283⟩,⟨Z3434,(R (R Z7440 u28 28) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z719 u80 80),(R Z4913 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u88 Z1637 88),(R (R Z5734 u56 56) u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u109 Z2409 109),(R Z6720 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3639,(R Z7583 u28 28),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33671 ok33671)
