import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s23482 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597492) (lf 57349) (lf 57349)) (node (lf 7717953587) (lf 8265042160611307880494) (lf 7717953587) (lf 7717953587)) (node (lf 138553499295956) (lf 138005219508342) (lf 138553499295956) (lf 138553499295956)) (node (lf 9445872513900345000124) (lf 8707800041680603316260) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7453250302387237781643) (lf 1008922875703066708) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 17114325151) (lf 14227767360) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 1071986464089030764) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 1153035866970128452) (lf 3391773) (lf 3391773))) (node (node (lf 47832447049751) (lf 9298167898639304491024) (lf 47832447049751) (lf 47832447049751)) (node (lf 57729796874249) (lf 16844505096) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091565) (lf 936856480001851400) (lf 139104396091565) (lf 139104396091565)) (lf 3211601)) (node (node (lf 1400875) (lf 1144024264971190312) (lf 1400875) (lf 1400875)) (node (lf 1098999269653364932) (lf 138004547862548) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896947) (lf 8707908115977032499214) (lf 7986896947) (lf 7986896947)) (lf 3359103))) (node (node (node (lf 1597579) (lf 138549404860470) (lf 1597579) (lf 1597579)) (node (lf 499763) (lf 524340) (lf 499763) (lf 499763)) (node (lf 17114587295) (lf 140750642700356) (lf 17114587295) (lf 17114587295)) (node (lf 141304359002353) (lf 936845490657034278) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1171471) (lf 7379409277394614468624) (lf 1171471) (lf 1171471)) (node (lf 1728707) (lf 116561655005256) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 96766418583560) (lf 7986798663) (lf 7986798663)) (node (lf 3211559) (lf 140750776631366) (lf 3211559) (lf 3211559))) (node (node (lf 1843359) (lf 1144001175226843166) (lf 1843359) (lf 1843359)) (node (lf 1663115) (lf 138004279394312) (lf 1663115) (lf 1663115)) (node (lf 140203907735787) (lf 129749620555784) (lf 140203907735787) (lf 140203907735787)) (lf 3539291)) (node (node (lf 11068532857727317475340) (lf 11543150636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151174) (lf 882795697320525860) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549845) (lf 96768029392918) (lf 16980549845) (lf 16980549845)) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (node (lf 1466539) (lf 1080980466318344244) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 140754334302278) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 1153052357631524902) (lf 3293443) (lf 3293443))) (node (node (lf 11745353871) (lf 9371729694952907980816) (lf 11745353871) (lf 11745353871)) (node (lf 56630687883271) (lf 123159530176596) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807456308923179341512744) (lf 91262015422472) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391797) (lf 140753058463832) (lf 3391797) (lf 3391797))) (node (node (lf 125905692565637) (lf 116558836432926) (lf 125905692565637) (lf 125905692565637)) (node (lf 53331750363153) (lf 1130494775330652172) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 1153012773467504652) (lf 62129856946281) (lf 62129856946281)) (lf 3211625)) (node (node (lf 25841409253391) (lf 116559775957036) (lf 25841409253391) (lf 25841409253391)) (node (lf 1549287205854937160) (lf 96768164323366) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 17114783975) (lf 1044949469739221014) (lf 17114783975) (lf 17114783975)) (lf 1135014319085289502))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (node (lf 1024061) (lf 1135017065582231606) (lf 1024061) (lf 1024061)) (node (lf 1925283) (lf 138004547862616) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 134152230699096) (lf 3326217) (lf 3326217))) (node (node (lf 114910844559501) (lf 1008885487811166224) (lf 114910844559501) (lf 114910844559501)) (node (lf 57729259987013) (lf 9371954912317672259668) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 891803990382395400) (lf 16040943819) (lf 16040943819)) (lf 3195205)) (node (node (lf 88859811120682653817520134) (lf 4295393320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 936833944174329870) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 140747017994254) (lf 141303419347177) (lf 141303419347177)) (lf 3309941)) (node (node (lf 8781442908838841073806) (lf 1008901980485484590) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728715) (lf 138001864065092) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 882802294994272292) (lf 2056315) (lf 2056315)) (lf 954857684640227372)))) (node (node (node (node (lf 548883) (lf 117660831105076) (lf 548883) (lf 548883)) (node (lf 64324987412517) (lf 131953073193006) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510338079) (lf 1130512371275055172) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902529086) (lf 1153035864822644772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1140957189) (lf 1144030862041055299) (lf 1140957189) (lf 1140957189)) (node (lf 175926223028284) (lf 16912449600) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547845) (lf 140753327054956) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 8707908145663846449220) (lf 3359007) (lf 3359007))) (node (node (lf 1302683) (lf 1008893184392364062) (lf 1302683) (lf 1302683)) (node (lf 114912455614661) (lf 137999849668616) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080994218402152620) (lf 140750642249736) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3408215)) (node (node (lf 3154468875) (lf 16912449576) (lf 3154468875) (lf 3154468875)) (node (lf 1098999269653364932) (lf 137999849668630) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056519836713138) (lf 936838887815544852) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506559))) (node (node (node (lf 872488965) (lf 524323) (lf 872488965) (lf 872488965)) (node (lf 1007679) (lf 138546787123252) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348696) (lf 108862053744710) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358904033) (lf 1153029267886997542) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 25840603750411) (lf 900799095143464976) (lf 25840603750411) (lf 25840603750411)) (node (lf 11953940559313576148996) (lf 138551887888456) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577798375) (lf 140746883694600) (lf 16577798375) (lf 16577798375)) (node (lf 3375401) (lf 1153056757825585222) (lf 3375401) (lf 3375401))) (node (node (lf 303139) (lf 900806791725056030) (lf 303139) (lf 303139)) (node (lf 16040730767) (lf 130850138996744) (lf 16040730767) (lf 16040730767)) (node (lf 16175194343) (lf 140753058463752) (lf 16175194343) (lf 16175194343)) (lf 3473761)) (node (node (lf 97318390243469) (lf 1135001672419278892) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068487) (lf 1044925283906158628) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 891803990382395414) (lf 2023543) (lf 2023543)) (lf 89620801191966))) (node (node (node (lf 1543577607) (lf 963880284506996808) (lf 1543577607) (lf 1543577607)) (node (lf 2056363) (lf 1135030259721961524) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 1044949473161969744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3416479) (lf 107763951403076) (lf 3416479) (lf 3416479))) (node (node (lf 44531361898509) (lf 954842291477315600) (lf 44531361898509) (lf 44531361898509)) (node (lf 98531217821732469624815622) (lf 123159664394326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145191) (lf 129749620015112) (lf 16175145191) (lf 16175145191)) (node (lf 3359035) (lf 140753326932056) (lf 3359035) (lf 3359035))) (node (node (lf 125355399856260) (lf 138549069316126) (lf 125355399856260) (lf 125355399856260)) (node (lf 1513271052884049936) (lf 936833944040112140) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1657386792662171728) (lf 1153029266142167052) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3195245)) (node (node (lf 11142112669538808283150) (lf 138550008840236) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1007709) (lf 1130517866820010022) (lf 1007709) (lf 1007709)) (node (lf 140204310323415) (lf 1062977062656868374) (lf 140204310323415) (lf 140204310323415)) (lf 1335336))) (node (node (node (lf 9740061023700435124228) (lf 16107462768) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362592311) (lf 16107044918) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 17181139032) (lf 7852597349) (lf 7852597349)) (node (lf 3211535) (lf 1108015262517346412) (lf 3211535) (lf 3211535))) (node (node (lf 3422724115) (lf 9298059812248247402512) (lf 3422724115) (lf 3422724115)) (node (lf 44535120453641) (lf 9372026971011221946454) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478765) (lf 1062940778772611080) (lf 68726792478765) (lf 68726792478765)) (lf 3342661)) (node (node (lf 1035923583015338118) (lf 442408) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916691) (lf 1071941932995690510) (lf 14295916691) (lf 14295916691)) (node (lf 132507057660081) (lf 1153011674090078222) (lf 132507057660081) (lf 132507057660081)) (lf 3252619)) (node (node (lf 97318524526737) (lf 95661807026222) (lf 97318524526737) (lf 97318524526737)) (node (lf 1663131) (lf 138002669371472) (lf 1663131) (lf 1663131)) (node (lf 2089211) (lf 1044931881579905060) (lf 2089211) (lf 2089211)) (lf 107214061174830)))) (node (node (node (node (lf 1204357) (lf 139648916504628) (lf 1204357) (lf 1204357)) (node (lf 11363716799950764785684) (lf 8855392014166615818286) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101321431) (lf 107760394633284) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953199) (lf 140748494929956) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 95117487743115) (lf 1135024764781297750) (lf 95117487743115) (lf 95117487743115)) (node (lf 1597507) (lf 1144030862041055296) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1130538762373087342) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 1153055658179723332) (lf 3490079) (lf 3490079))) (node (node (lf 156136825651220) (lf 95668115193886) (lf 156136825651220) (lf 156136825651220)) (node (lf 1044949476249747652) (lf 108862053597192) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1957999) (lf 1062958370958917640) (lf 1957999) (lf 1957999)) (lf 3211609)) (node (node (lf 11611234443) (lf 1135030259721961512) (lf 11611234443) (lf 11611234443)) (node (lf 48934106587159) (lf 138004279394326) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329169461) (lf 140750642249748) (lf 68727329169461) (lf 68727329169461)) (lf 1597475))) (node (node (node (lf 1409392645) (lf 116553870237760) (lf 1409392645) (lf 1409392645)) (node (lf 1548467) (lf 1080973869248479284) (lf 1548467) (lf 1548467)) (node (lf 15101321425) (lf 1130531063107223622) (lf 15101321425) (lf 15101321425)) (node (lf 17248952545) (lf 1044926379995103270) (lf 17248952545) (lf 17248952545))) (node (node (lf 9961448974183116652550) (lf 774698304234946576) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 117111478853765) (lf 8855392028460266979400) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 936826793187459080) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 140751447720016) (lf 3309867) (lf 3309867))) (node (node (lf 1351843) (lf 1008893184392560670) (lf 1351843) (lf 1351843)) (node (lf 1071978771065159878) (lf 138005219033096) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175194287) (lf 140753461166088) (lf 16175194287) (lf 16175194287)) (lf 3162467)) (node (node (lf 130303739076749) (lf 1008900880973873196) (lf 130303739076749) (lf 130303739076749)) (node (lf 135254360342726) (lf 1130534359360454692) (lf 135254360342726) (lf 135254360342726)) (node (lf 69826975162423) (lf 107763951239190) (lf 69826975162423) (lf 69826975162423)) (lf 10940039198))) (node (node (node (lf 2617368583) (lf 14227767331) (lf 2617368583) (lf 2617368583)) (node (lf 4362575917) (lf 116553870213174) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 1130534362313244752) (lf 1876163) (lf 1876163)) (node (lf 3358983) (lf 108863463030854) (lf 3358983) (lf 3358983))) (node (node (lf 1225023080250851336) (lf 1143993478645448720) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 127008023060679) (lf 131956428636256) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175145161) (lf 936838887815544840) (lf 16175145161) (lf 16175145161)) (node (lf 3375425) (lf 8781713156148537688168) (lf 3375425) (lf 3375425))) (node (node (lf 25841275035655) (lf 9371900839435329765406) (lf 25841275035655) (lf 25841275035655)) (node (lf 16174948553) (lf 1062934733606715404) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363565) (lf 140746884317196) (lf 141303419363565) (lf 141303419363565)) (lf 3285391)) (node (node (lf 11142328850567594819598) (lf 9371900847131911159852) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810643) (lf 1062940781927301158) (lf 1810643) (lf 1810643)) (node (lf 2023669) (lf 140753461166102) (lf 2023669) (lf 2023669)) (lf 131952334995496))) (node (node (node (lf 9740205152083120300038) (lf 16912449603) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 4228309039) (lf 1080987063388209206) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 1130533264412213352) (lf 7315693637) (lf 7315693637)) (node (lf 3457297) (lf 7674737355146901635140) (lf 3457297) (lf 3457297))) (node (node (lf 3556941829) (lf 123154966773776) (lf 3556941829) (lf 3556941829)) (node (lf 48933703852101) (lf 129752774959212) (lf 48933703852101) (lf 48933703852101)) (node (lf 13429734148749317144620) (lf 108863462883336) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293511)) (node (node (lf 57727112241189) (lf 116553870213160) (lf 57727112241189) (lf 57727112241189)) (node (lf 1744981) (lf 90170355646484) (lf 1744981) (lf 1744981)) (node (lf 141303419117745) (lf 1044931880103510030) (lf 141303419117745) (lf 141303419117745)) (lf 3219847)) (node (node (lf 97318457409680) (lf 1144009971319881774) (lf 97318457409680) (lf 97318457409680)) (node (lf 8389402717) (lf 138004279984232) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347516) (lf 1107982276363206692) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 1135002771931029550)))) (node (node (node (node (lf 1335431) (lf 116559171977270) (lf 1335431) (lf 1335431)) (node (lf 11437260579116744491030) (lf 4295409716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 17114587351) (lf 1130533261996294212) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 9076861023945032040484) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 774698310208405636) (lf 1144031966183538774) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 680003) (lf 1135030259721961536) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 140753998143606) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 8707800060372300988486) (lf 3260709) (lf 3260709))) (node (node (lf 1288081174635470870) (lf 86865713987614) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 127557309112518) (lf 10402594824) (lf 127557309112518) (lf 127557309112518)) (node (lf 69826572574767) (lf 1062963868517138440) (lf 69826572574767) (lf 69826572574767)) (lf 3359067)) (node (node (lf 59926403964941) (lf 7822203208151649861676) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426781003847) (lf 747687708499165220) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549875) (lf 1062977062656868372) (lf 16980549875) (lf 16980549875)) (lf 79168327147536))) (node (node (node (lf 4630683653) (lf 138546787147840) (lf 4630683653) (lf 4630683653)) (node (lf 1564851) (lf 15033172020) (lf 1564851) (lf 1564851)) (node (lf 17248821457) (lf 1130534361642156102) (lf 17248821457) (lf 17248821457)) (node (lf 3195139) (lf 9076843010646034153510) (lf 3195139) (lf 3195139))) (node (node (lf 10671480971) (lf 783705504295010320) (lf 10671480971) (lf 10671480971)) (node (lf 1026930679425286276) (lf 8855446071655795523656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 114354578161672) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 9076897076931306881104) (lf 3457325) (lf 3457325))) (node (node (lf 29140078370853) (lf 8265042151815214858270) (lf 29140078370853) (lf 29140078370853)) (node (lf 1071978771065127054) (lf 698136016963354636) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040911023) (lf 140746883776524) (lf 16040911023) (lf 16040911023)) (lf 3309923)) (node (node (lf 8707709976289488486540) (lf 109962706092076) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106603593) (lf 140748495478820) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386390070) (lf 140750642249750) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 954870333990141982))) (node (node (node (lf 4765048839) (lf 14362001443) (lf 4765048839) (lf 4765048839)) (node (lf 499765) (lf 139646432968758) (lf 499765) (lf 499765)) (node (lf 1892547) (lf 140754334384208) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 1107999869354557520) (lf 3211529) (lf 3211529))) (node (node (lf 14026940559) (lf 1143993478645465104) (lf 14026940559) (lf 14026940559)) (node (lf 8486466154191170060422) (lf 139654083887216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 1107975676205760520) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 1153056760107286632) (lf 3506497) (lf 3506497))) (node (node (lf 56628540203047) (lf 9371954882630858309662) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174948497) (lf 1130494775464869902) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074417) (lf 78071231315982) (lf 132507192074417) (lf 132507192074417)) (lf 3482023)) (node (node (lf 131403519221903) (lf 9371954890327439704108) (lf 131403519221903) (lf 131403519221903)) (node (lf 1827027) (lf 1130538757541249062) (lf 1827027) (lf 1827027)) (node (lf 2105589) (lf 8560036937906308562980) (lf 2105589) (lf 2105589)) (lf 900814488306475052))) (node (node (node (lf 2885787659) (lf 17046683715) (lf 2885787659) (lf 2885787659)) (node (lf 8523341871) (lf 954873077803057216) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 1108013062084804712) (lf 6778560549) (lf 6778560549)) (node (lf 3162391) (lf 936856480538820676) (lf 3162391) (lf 3162391))) (node (node (lf 30238650327059) (lf 8265096187314162008080) (lf 30238650327059) (lf 30238650327059)) (node (lf 48933166948361) (lf 137998238859272) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057873069) (lf 129754184122376) (lf 132507057873069) (lf 132507057873069)) (lf 3195211)) (node (node (lf 1333122667058085924) (lf 13422362664) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 64327135043605) (lf 138001997414420) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464106941382832) (lf 936826793724870670) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3441021)) (node (node (lf 131953275027600) (lf 963865983540789294) (lf 131953275027600) (lf 131953275027600)) (node (lf 1024093) (lf 138004682637422) (lf 1024093) (lf 1024093)) (node (lf 141304224719085) (lf 7674737337554715590692) (lf 141304224719085) (lf 141304224719085)) (lf 109964249595956))))) (node (node (node (node (node (lf 548869) (lf 116559171977268) (lf 548869) (lf 548869)) (node (lf 16308920467) (lf 116559910174766) (lf 16308920467) (lf 16308920467)) (node (lf 1826911) (lf 17181311131) (lf 1826911) (lf 1826911)) (node (lf 9445872513899808129212) (lf 8781587017975575740452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1155085) (lf 1008922877850550356) (lf 1155085) (lf 1155085)) (node (lf 139650795946142) (lf 14362001472) (lf 139650795946142) (lf 139650795946142)) (node (lf 16443613413) (lf 1130534364192292972) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 1044942872669519940) (lf 3440925) (lf 3440925))) (node (node (lf 47832446984199) (lf 9372080975723843518480) (lf 47832446984199) (lf 47832446984199)) (node (lf 57730333745161) (lf 90170355646472) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590573) (lf 107758045659144) (lf 139104127590573) (lf 139104127590573)) (lf 3244369)) (node (node (lf 3154485291) (lf 14227767336) (lf 3154485291) (lf 3154485291)) (node (lf 120960574963908) (lf 138004682096660) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577896691) (lf 9076861011850404134926) (lf 16577896691) (lf 16577896691)) (lf 3383707))) (node (node (node (lf 1597587) (lf 138546787147830) (lf 1597587) (lf 1597587)) (node (lf 499755) (lf 117653516058676) (lf 499755) (lf 499755)) (node (lf 1843297) (lf 140754334285892) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 96768164036646) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 17043571204107) (lf 86871082516496) (lf 17043571204107) (lf 17043571204107)) (node (lf 1613893) (lf 117661166649416) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 936825693675814920) (lf 7986798631) (lf 7986798631)) (node (lf 3260711) (lf 1153049061244076102) (lf 3260711) (lf 3260711))) (node (node (lf 1843345) (lf 10603642910) (lf 1843345) (lf 1843345)) (node (lf 14027415751) (lf 129752774836232) (lf 14027415751) (lf 14027415751)) (node (lf 16175194347) (lf 17180590088) (lf 16175194347) (lf 16175194347)) (lf 3318163)) (node (node (lf 11068532865973856059404) (lf 954857684640104492) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 103366625961301253300994070) (lf 891802896575283236) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547861) (lf 936838887815544854) (lf 16443547861) (lf 16443547861)) (lf 954852740864573456))) (node (node (node (lf 107763146522757) (lf 954873077803057187) (lf 107763146522757) (lf 107763146522757)) (node (lf 1466523) (lf 1135023662652096564) (lf 1466523) (lf 1466523)) (node (lf 827459) (lf 114359611883600) (lf 827459) (lf 827459)) (node (lf 3318163) (lf 1153055656166457382) (lf 3318163) (lf 3318163))) (node (node (lf 6420178585566483398790) (lf 79169132593168) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12027736550504451858498) (lf 131955623329876) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13282128667113555558440) (lf 108856348950536) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424565) (lf 1071986461069115480) (lf 3424565) (lf 3424565))) (node (node (lf 94569074278532) (lf 117658348077086) (lf 94569074278532) (lf 94569074278532)) (node (lf 62127843385361) (lf 96767426265100) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 936845488912203788) (lf 62129856946257) (lf 62129856946257)) (lf 3309929)) (node (node (lf 61026049810471) (lf 117659287601196) (lf 61026049810471) (lf 61026049810471)) (node (lf 1549291054346977352) (lf 138000521805862) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 17114783959) (lf 1107999865461932054) (lf 17114783959) (lf 17114783959)) (lf 1144021518340046878))) (node (node (node (lf 22541129293831) (lf 15033720928) (lf 22541129293831) (lf 22541129293831)) (node (lf 16980091053) (lf 14227767350) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 130852286480472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 17181311064) (lf 3178765) (lf 3178765))) (node (node (lf 14027202705) (lf 1134986279256588304) (lf 14027202705) (lf 14027202705)) (node (lf 40136939708425) (lf 9372026969911710318676) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 936839987327189000) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3227973)) (node (node (lf 88859811120685952352403462) (lf 426024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 1044920335231418382) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856689) (lf 6125057700878335901710) (lf 132507057856689) (lf 132507057856689)) (lf 3342709)) (node (node (lf 8781505959783715651726) (lf 1080959575597154350) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 2056403) (lf 108863463579718) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 891809494249029668) (lf 1024123) (lf 1024123)) (lf 1008900880973791267)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123156241842228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412501) (lf 138550143057966) (lf 64324987412501) (lf 64324987412501)) (node (lf 8523604055) (lf 936856485035114564) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902398014) (lf 1044925280483475492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3020038157) (lf 1144030866671910996) (lf 3020038157) (lf 3020038157)) (node (lf 175926223028284) (lf 17046683712) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547813) (lf 140754334613612) (lf 16443547813) (lf 16443547813)) (node (lf 3408159) (lf 1153049061109858372) (lf 3408159) (lf 3408159))) (node (node (lf 1269907) (lf 7379472335485979164702) (lf 1269907) (lf 1269907)) (node (lf 128106595147973) (lf 11812429832) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135039063399415980) (lf 936857579513495560) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3490135)) (node (node (lf 7181033515) (lf 17046683688) (lf 7181033515) (lf 7181033515)) (node (lf 134155184283844) (lf 11812429846) (lf 134155184283844) (lf 134155184283844)) (node (lf 2007157) (lf 140748494503956) (lf 2007157) (lf 2007157)) (lf 3539327))) (node (node (node (lf 1409359877) (lf 1335360) (lf 1409359877) (lf 1409359877)) (node (lf 417835) (lf 139646432968756) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 108859906261062) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249050865) (lf 936839987864404006) (lf 17249050865) (lf 17249050865))) (node (node (lf 25840603750407) (lf 9664004112) (lf 25840603750407) (lf 25840603750407)) (node (lf 97926681115941660810297348) (lf 139651399532616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 738668406630367240) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 1044949469739286608) (lf 3457321) (lf 3457321))) (node (node (lf 319523) (lf 10603724830) (lf 319523) (lf 319523)) (node (lf 13624729743) (lf 138004682096648) (lf 13624729743) (lf 13624729743)) (node (lf 132507192058031) (lf 1099008059235991560) (lf 132507192058031) (lf 132507192058031)) (lf 3490145)) (node (node (lf 130304007577765) (lf 1144008871808237612) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553951430) (lf 1130531060825522212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975260759) (lf 936839987327189014) (lf 69826975260759) (lf 69826975260759)) (lf 783715955963707422))) (node (node (node (lf 2617319431) (lf 1135017070347386952) (lf 2617319431) (lf 2617319431)) (node (lf 9224227824150015983770) (lf 1144037459110920244) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 1130531063778312272) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 1044942877501489220) (lf 3482023) (lf 3482023))) (node (node (lf 44531361898505) (lf 1008885487811067920) (lf 44531361898505) (lf 44531361898505)) (node (lf 14430052551) (lf 131955757547606) (lf 14430052551) (lf 14430052551)) (node (lf 15638257865) (lf 17180049416) (lf 15638257865) (lf 15638257865)) (node (lf 3391803) (lf 140753461166168) (lf 3391803) (lf 3391803))) (node (node (lf 1026915284114751620) (lf 139648580960286) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396716473473078722576) (lf 1130517865075179532) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1657386792662138960) (lf 936825694213242892) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3244397)) (node (node (lf 11142328850567594852390) (lf 139649520484396) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1007691) (lf 137999850078246) (lf 1007691) (lf 1007691)) (node (lf 1144050111280365782) (lf 140753058463766) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 548904))) (node (node (node (lf 9740205138888510980100) (lf 16107044931) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362592303) (lf 16912449590) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 17180876888) (lf 7047258181) (lf 7047258181)) (node (lf 3244303) (lf 140753327489132) (lf 3244303) (lf 3244303))) (node (node (lf 115460667555987) (lf 9371846788543219826704) (lf 115460667555987) (lf 115460667555987)) (node (lf 57730333745223) (lf 9298240000213807661152) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930661) (lf 1107976775717404680) (lf 68727060930661) (lf 68727060930661)) (lf 3162439)) (node (node (lf 126455045701766) (lf 123151745204264) (lf 126455045701766) (lf 126455045701766)) (node (lf 16309215443) (lf 1130534357884059662) (lf 16309215443) (lf 16309215443)) (node (lf 141303419314385) (lf 792724803412082702) (lf 141303419314385) (lf 141303419314385)) (lf 3342711)) (node (node (lf 132503030849709) (lf 11677384750) (lf 132503030849709) (lf 132503030849709)) (node (lf 9224371956932425629850) (lf 11812429912) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 1062946280089419812) (lf 2056435) (lf 2056435)) (lf 11678277678)))) (node (node (node (node (lf 1335429) (lf 4496818230) (lf 1335429) (lf 1335429)) (node (lf 30239992635415) (lf 9371900848231422787630) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 138001863344196) (lf 1843423) (lf 1843423)) (node (lf 141304358887615) (lf 8707908128071660404772) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 95117487743109) (lf 1135024762163740739) (lf 95117487743109) (lf 95117487743109)) (node (lf 565315) (lf 1080981565829988416) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 140754334629998) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 1153056757691367492) (lf 3522847) (lf 3522847))) (node (node (lf 156136825651212) (lf 7822203200455068467230) (lf 156136825651212) (lf 156136825651212)) (node (lf 114362699792580) (lf 138001997414408) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826572574827) (lf 140750776483848) (lf 69826572574827) (lf 69826572574827)) (lf 3227993)) (node (node (lf 15772000427) (lf 1144037459110920232) (lf 15772000427) (lf 15772000427)) (node (lf 65426915254343) (lf 129752774836246) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798484) (lf 140750776483860) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1335363))) (node (node (node (lf 2483134469) (lf 116561319460928) (lf 2483134469) (lf 2483134469)) (node (lf 1548459) (lf 1144024264971190324) (lf 1548459) (lf 1548459)) (node (lf 17248821471) (lf 1062958374113345606) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124345056) (lf 1062940778773020710) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 9731956875) (lf 94567664025616) (lf 9731956875) (lf 9731956875)) (node (lf 125907571875973) (lf 9298113886230101524552) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911015) (lf 1044913185854963720) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 8707908152260916215888) (lf 3326251) (lf 3326251))) (node (node (lf 1368227) (lf 1134993975837982750) (lf 1368227) (lf 1368227)) (node (lf 999913480043151502) (lf 17181138952) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718443) (lf 140753863868424) (lf 17114718443) (lf 17114718443)) (lf 3195235)) (node (node (lf 6936768500368374268044) (lf 11543248940) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135254830145734) (lf 1130537657895387172) (lf 135254830145734) (lf 135254830145734)) (node (lf 69826975031351) (lf 108863462883350) (lf 69826975031351) (lf 69826975031351)) (lf 10603749406))) (node (node (node (lf 4764852231) (lf 14228414548) (lf 4764852231) (lf 4764852231)) (node (lf 532541) (lf 123151745286198) (lf 532541) (lf 532541)) (node (lf 1876131) (lf 1130537660848177232) (lf 1876131) (lf 1876131)) (node (lf 3383707) (lf 1044943977013116998) (lf 3383707) (lf 3383707))) (node (node (lf 9731956877) (lf 9664118800) (lf 9731956877) (lf 9731956877)) (node (lf 118210990497927) (lf 138553498501216) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110461640) (lf 90165859352584) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408193) (lf 9003074085033454960744) (lf 3408193) (lf 3408193))) (node (node (lf 56628003282983) (lf 9371909846634584522782) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027399313) (lf 1071941932861472780) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107185) (lf 8707908114877520871436) (lf 132507192107185) (lf 132507192107185)) (lf 3342703)) (node (node (lf 97318524477583) (lf 8265105209906579554348) (lf 97318524477583) (lf 97318524477583)) (node (lf 1810635) (lf 1130533259983028262) (lf 1810635) (lf 1810635)) (node (lf 17249001705) (lf 792724804888477732) (lf 17249001705) (lf 17249001705)) (lf 131948912074792))) (node (node (node (lf 9740205152083120300036) (lf 16913031292) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4228309023) (lf 1135030259721961526) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 1071984265065775208) (lf 7315693605) (lf 7315693605)) (node (lf 3178773) (lf 891820484265033796) (lf 3178773) (lf 3178773))) (node (node (lf 5704425477) (lf 131951059927056) (lf 5704425477) (lf 5704425477)) (node (lf 57729796874309) (lf 85221546491912) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788193594314407980) (lf 114361021104136) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3342663)) (node (node (lf 57727112241161) (lf 123151745286184) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327403610181) (lf 137999849668628) (lf 64327403610181) (lf 64327403610181)) (node (lf 9445818464107210014928) (lf 140749300678670) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3375485)) (node (node (lf 131953275027628) (lf 900815587818078254) (lf 131953275027628) (lf 131953275027628)) (node (lf 794717) (lf 129754184507500) (lf 794717) (lf 794717)) (node (lf 14020088513050675216444) (lf 140749300858916) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 1144009973803499566)))) (node (node (node (node (lf 1597575) (lf 116553870237750) (lf 1597575) (lf 1597575)) (node (lf 11437512784544503578662) (lf 442420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967038111) (lf 1130534361507938372) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099197104318) (lf 1153051257985663012) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 94567664820362) (lf 1135030262339436640) (lf 94567664820362) (lf 94567664820362)) (node (lf 1614019) (lf 1135039055815114816) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 140754334695542) (lf 7986864231) (lf 7986864231)) (node (lf 3309861) (lf 1153035867104346182) (lf 3309861) (lf 3309861))) (node (node (lf 1288081174635470862) (lf 10603626526) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 127557309112516) (lf 8255111176) (lf 127557309112516) (lf 127557309112516)) (node (lf 69826438324271) (lf 1107999865461932040) (lf 69826438324271) (lf 69826438324271)) (lf 3391835)) (node (node (lf 59926403915789) (lf 8264925065921484406828) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426781003799) (lf 1130494776941264932) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662549) (lf 140753058463764) (lf 16443662549) (lf 16443662549)) (lf 79169333936144))) (node (node (node (lf 4630814725) (lf 139646432993344) (lf 4630814725) (lf 4630814725)) (node (lf 1564843) (lf 16107044916) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942032) (lf 1130537660177088582) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3219847) (lf 1153049059096592422) (lf 3219847) (lf 3219847))) (node (node (lf 11745222795) (lf 95667175669776) (lf 11745222795) (lf 11745222795)) (node (lf 8412670170696942895236) (lf 9298167929425630068808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 129749619998728) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 1153055658985029712) (lf 3359023) (lf 3359023))) (node (node (lf 88255274378863047984037892) (lf 8855337962174994251806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1071978770662473870) (lf 1130481581190922252) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718383) (lf 792723703766220812) (lf 17114718383) (lf 17114718383)) (lf 3342691)) (node (node (lf 8707709974640019669132) (lf 8265042159511796252716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348809) (lf 140748495216676) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798700558169410289718) (lf 936857579513495574) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 963857187447791646))) (node (node (node (lf 79187223900077411688054791) (lf 14362632278) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8389107765) (lf 13422362678) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 127553751547992) (lf 1892515) (lf 1892515)) (node (lf 3227913) (lf 140751448440912) (lf 3227913) (lf 3227913))) (node (node (lf 114910844559503) (lf 900799095143661584) (lf 114910844559503) (lf 114910844559503)) (node (lf 1646665) (lf 139654889193596) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 140748494503944) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 9076870070726705397868) (lf 3522881) (lf 3522881))) (node (node (lf 56628003266567) (lf 11543085096) (lf 56628003266567) (lf 56628003266567)) (node (lf 132506252353737) (lf 96767426281486) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363537) (lf 747675606019391502) (lf 141303419363537) (lf 141303419363537)) (lf 3195253)) (node (node (lf 131403384938639) (lf 9372080991117006307372) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827019) (lf 140748629696550) (lf 1827019) (lf 1827019)) (node (lf 2007273) (lf 8707610890496253411364) (lf 2007273) (lf 2007273)) (lf 11544059948))) (node (node (node (lf 5033271307) (lf 17047249022) (lf 5033271307) (lf 5033271307)) (node (lf 8523341855) (lf 1008916274136809536) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304034852) (lf 1130538761970434152) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3277079) (lf 8560226106682844512324) (lf 3277079) (lf 3277079))) (node (node (lf 47830836371475) (lf 9298113855443775946768) (lf 47830836371475) (lf 47830836371475)) (node (lf 57729259970569) (lf 10402037768) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 130853695766536) (lf 139104127639725) (lf 139104127639725)) (lf 3244363)) (node (node (lf 10920940888539839889416) (lf 954873077803057192) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 102762974726248130400632900) (lf 138002668584980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818463007429755056) (lf 8560226076996030562318) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3473789)) (node (node (lf 131953275011216) (lf 1008901980485582894) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101305045) (lf 134152231018612) (lf 15101305045) (lf 15101305045)) (node (lf 139104664527069) (lf 1153030367264423972) (lf 139104664527069) (lf 139104664527069)) (lf 426019))))) (node (node (node (node (node (lf 548871) (lf 117658683621428) (lf 548871) (lf 548871)) (node (lf 133052920774802) (lf 117659421818926) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510338135) (lf 17181925552) (lf 6510338135) (lf 6510338135)) (node (lf 9335178535360133824700) (lf 9002947946860493013028) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1140957195) (lf 1135023665269669972) (lf 1140957195) (lf 1140957195)) (node (lf 175926223028284) (lf 15033172032) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 1130537662727225452) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 1062957271447437380) (lf 3490077) (lf 3490077))) (node (node (lf 10256777031044682629126) (lf 86865713889310) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99135754527527676485877828) (lf 137999715434504) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1135039063399416036) (lf 1044942872669356040) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391829)) (node (node (lf 3020251147) (lf 14362001448) (lf 3020251147) (lf 3020251147)) (node (lf 134155184283858) (lf 17181925396) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443662547) (lf 17180049428) (lf 16443662547) (lf 16443662547)) (lf 3408255))) (node (node (node (lf 7158066364012550996100) (lf 139646432993334) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1007677) (lf 123151745286196) (lf 1007677) (lf 1007677)) (node (lf 12986944728738600517712) (lf 936857584546742342) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249067249) (lf 1044931881714122790) (lf 17249067249) (lf 17249067249))) (node (node (lf 17043571204103) (lf 79168327188496) (lf 17043571204103) (lf 17043571204103)) (node (lf 11953940565910847266882) (lf 123158724870216) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6912794663) (lf 76971719622664) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 9076861042636729712710) (lf 3309863) (lf 3309863))) (node (node (lf 15033680016) (lf 1008893184392478750) (lf 15033680016) (lf 15033680016)) (node (lf 16040730823) (lf 138004547862536) (lf 16040730823) (lf 16040730823)) (node (lf 132507192090799) (lf 1062977062656868360) (lf 132507192090799) (lf 132507192090799)) (lf 3375457)) (node (node (lf 11068532865973856010252) (lf 963864884029063212) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 103367511432038939215151126) (lf 1130512369127571492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 1044925280483049494) (lf 139104664461525) (lf 139104664461525)) (lf 963849490866397200))) (node (node (node (lf 1105927) (lf 954873085252239432) (lf 1105927) (lf 1105927)) (node (lf 2056371) (lf 1008923970718318644) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 114357464399952) (lf 843843) (lf 843843)) (node (lf 3326211) (lf 1153056755678101542) (lf 3326211) (lf 3326211))) (node (node (lf 1187857) (lf 900799095143563280) (lf 1187857) (lf 1187857)) (node (lf 12027664485213765386246) (lf 138552693194836) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282160193960348811304) (lf 114354578178056) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3359031) (lf 1099008059235991640) (lf 3359031) (lf 3359031))) (node (node (lf 125355869642914) (lf 123155906297886) (lf 125355869642914) (lf 125355869642914)) (node (lf 62128917192721) (lf 96766419492876) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913489) (lf 1044931879969292300) (lf 62129856913489) (lf 62129856913489)) (lf 3342697)) (node (node (lf 34637770711055) (lf 123156845821996) (lf 34637770711055) (lf 34637770711055)) (node (lf 1549291054346960968) (lf 1130511269750145062) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16577781975) (lf 140751447654422) (lf 16577781975) (lf 16577781975)) (lf 94568939094056))) (node (node (node (lf 22541129293829) (lf 15033172035) (lf 22541129293829) (lf 22541129293829)) (node (lf 16912982188) (lf 14362001462) (lf 16912982188) (lf 16912982188)) (node (lf 1876069) (lf 138004682096728) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 1099005864239333480) (lf 3195149) (lf 3195149))) (node (node (lf 936845489248256140) (lf 109960827043856) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 48933703852103) (lf 8855446079352376918102) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941613) (lf 91265370996744) (lf 1941613) (lf 1941613)) (lf 3260741)) (node (node (lf 95668720124038) (lf 123151745187880) (lf 95668720124038) (lf 95668720124038)) (node (lf 14430150867) (lf 1130531059349127182) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347153) (lf 7674584203072756809742) (lf 141303419347153) (lf 141303419347153)) (lf 3162487)) (node (node (lf 8781505959783715618958) (lf 1135002771930906670) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728667) (lf 138001998282822) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 936845490522816548) (lf 1040507) (lf 1040507)) (lf 95662008352814)))) (node (node (node (node (lf 1106053) (lf 123158389325876) (lf 1106053) (lf 1106053)) (node (lf 64324987297813) (lf 139649654702126) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376054815) (lf 1130517868833275972) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544365527102) (lf 1062939679261392932) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3020005381) (lf 1008923977362178134) (lf 3020005381) (lf 3020005381)) (node (lf 21475369022) (lf 1008922871206674496) (lf 21475369022) (lf 21475369022)) (node (lf 15369543845) (lf 1130537662861443182) (lf 15369543845) (lf 15369543845)) (node (lf 3440927) (lf 9076861041537218084932) (lf 3440927) (lf 3440927))) (node (node (lf 1269899) (lf 94568603549726) (lf 1269899) (lf 1269899)) (node (lf 128107132035271) (lf 16845766664) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930598572) (lf 108857557303304) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539287)) (node (node (lf 90068884478223274941366282) (lf 1008922871206674472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761367) (lf 138001863180310) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 140748628738068) (lf 68727329415221) (lf 68727329415221)) (lf 10939293736))) (node (node (node (lf 2483101701) (lf 548928) (lf 2483101701) (lf 2483101701)) (node (lf 11585104751533025017898) (lf 13422362676) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1585320401457315920) (lf 138001997561926) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249050849) (lf 8560226090190170095654) (lf 17249050849) (lf 17249050849))) (node (node (lf 81604190059559036492267526) (lf 1008885487810969616) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11953940565910645915652) (lf 7896161336625625464904) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 747675606019325960) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 1062963868517204048) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 954849988058808350) (lf 352291) (lf 352291)) (node (lf 14966907023) (lf 138005084798984) (lf 14966907023) (lf 14966907023)) (node (lf 17114734831) (lf 1108015258624950280) (lf 17114734831) (lf 17114734831)) (lf 3514795)) (node (node (lf 103915728511117) (lf 11543167020) (lf 103915728511117) (lf 103915728511117)) (node (lf 122060220809414) (lf 1062939682415673380) (lf 122060220809414) (lf 122060220809414)) (node (lf 69826975260727) (lf 1044926379994693654) (lf 69826975260727) (lf 69826975260727)) (lf 89620801290270))) (node (node (node (lf 4764803079) (lf 1144024264971190339) (lf 4764803079) (lf 4764803079)) (node (lf 1548349) (lf 1144046255204073524) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 1062963871671484496) (lf 1925349) (lf 1925349)) (node (lf 3514795) (lf 1107993272284790852) (lf 3514795) (lf 3514795))) (node (node (lf 44531361882121) (lf 1080943082922737680) (lf 44531361882121) (lf 44531361882121)) (node (lf 15503794375) (lf 138552827412566) (lf 15503794375) (lf 15503794375)) (node (lf 16175145189) (lf 747687700647411720) (lf 16175145189) (lf 16175145189)) (node (lf 3473723) (lf 140753863868504) (lf 3473723) (lf 3473723))) (node (node (lf 1368103) (lf 8265096195010743402526) (lf 1368103) (lf 1368103)) (node (lf 12396716473473078722576) (lf 1044920335097200652) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1657386792527921232) (lf 8560226075896518934540) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3309933)) (node (node (lf 11142328842320922066958) (lf 8265096202707324796972) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12765696389844770111562) (lf 1044926383417786406) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 17249001717) (lf 1108015258624950294) (lf 17249001717) (lf 17249001717)) (lf 116559171977256))) (node (node (node (lf 79791760605864921497911300) (lf 16107724912) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362592287) (lf 17046683702) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 17181925464) (lf 7047258149) (lf 7047258149)) (node (lf 3293455) (lf 140753461706862) (lf 3293455) (lf 3293455))) (node (node (lf 3556941843) (lf 116557896908816) (lf 3556941843) (lf 3556941843)) (node (lf 48933166964745) (lf 9372026976508780085344) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930605) (lf 140748628738056) (lf 68727060930605) (lf 68727060930605)) (lf 3211591)) (node (node (lf 1035923583015338118) (lf 109955995140136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430134419) (lf 1130537656418992142) (lf 14430134419) (lf 14430134419)) (node (lf 141303419314353) (lf 8560036925811680657422) (lf 141303419314353) (lf 141303419314353)) (lf 3449251)) (node (node (lf 132503030849681) (lf 963865983540707374) (lf 132503030849681) (lf 132503030849681)) (node (lf 1810525) (lf 16845766744) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 1071953479344177188) (lf 2056427) (lf 2056427)) (lf 11677491246)))) (node (node (node (node (lf 1597573) (lf 1335350) (lf 1597573) (lf 1597573)) (node (lf 65424633258007) (lf 9298167915131978907694) (lf 65424633258007) (lf 65424633258007)) (node (lf 17114603743) (lf 1130531062973005892) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106334) (lf 9076843009546522525732) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 774698310208405636) (lf 1135024766928781398) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 581699) (lf 1135024762163740736) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 140753863925876) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 936857580050448454) (lf 3178789) (lf 3178789))) (node (node (lf 1302559) (lf 8264925058224903012382) (lf 1302559) (lf 1302559)) (node (lf 1044949476249747652) (lf 114359611817992) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826572574823) (lf 114355115524104) (lf 69826572574823) (lf 69826572574823)) (lf 3277145)) (node (node (lf 15772016811) (lf 783720896652492844) (lf 15772016811) (lf 15772016811)) (node (lf 48934106488855) (lf 17181138966) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798452) (lf 1107999865461932052) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 116559171977283))) (node (node (node (lf 4630618117) (lf 117653516083264) (lf 4630618117) (lf 4630618117)) (node (lf 1548443) (lf 14227767348) (lf 1548443) (lf 1548443)) (node (lf 15101305041) (lf 1130533262130511942) (lf 15101305041) (lf 15101305041)) (node (lf 3162371) (lf 140748629147686) (lf 3162371) (lf 3162371))) (node (node (lf 9731956871) (lf 7822194185559232315408) (lf 9731956871) (lf 9731956871)) (node (lf 1026937276696404162) (lf 9371900862525073948744) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781959) (lf 140747017928712) (lf 16577781959) (lf 16577781959)) (node (lf 3375405) (lf 1153049061915164752) (lf 3375405) (lf 3375405))) (node (node (lf 1400995) (lf 1144001175226941470) (lf 1400995) (lf 1400995)) (node (lf 1071971074081079438) (lf 17180876808) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040943791) (lf 140753998102536) (lf 16040943791) (lf 16040943791)) (lf 3228003)) (node (node (lf 8707709976289488486564) (lf 954857684640202796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1108007568553951430) (lf 1107975678689460260) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 65427854778423) (lf 114361021104150) (lf 65427854778423) (lf 65427854778423)) (lf 13087522846))) (node (node (node (lf 2617434119) (lf 14227767363) (lf 2617434119) (lf 2617434119)) (node (lf 8389140541) (lf 131948912050230) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 1130538760359821392) (lf 1925351) (lf 1925351)) (node (lf 3490055) (lf 140750777352262) (lf 3490055) (lf 3490055))) (node (node (lf 97316511015053) (lf 954842291477331984) (lf 97316511015053) (lf 97316511015053)) (node (lf 15503909063) (lf 139653010145376) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 1044925280483049480) (lf 7449976939) (lf 7449976939)) (node (lf 3440961) (lf 9076861061328427384936) (lf 3440961) (lf 3440961))) (node (node (lf 30239321546759) (lf 8855446048566051340318) (lf 30239321546759) (lf 30239321546759)) (node (lf 16175079633) (lf 738675560569667598) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363561) (lf 1153049057351761932) (lf 141303419363561) (lf 141303419363561)) (lf 3375473)) (node (node (lf 131403519221927) (lf 8855446056262632734764) (lf 131403519221927) (lf 131403519221927)) (node (lf 2056413) (lf 1130534359494672422) (lf 2056413) (lf 2056413)) (node (lf 2105591) (lf 7674593222366639472676) (lf 2105591) (lf 2105591)) (lf 783720904101576748))) (node (node (node (lf 1138699) (lf 17046683683) (lf 1138699) (lf 1138699)) (node (lf 8523341879) (lf 1144037459110920246) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 1130534363923857512) (lf 7852564549) (lf 7852564549)) (node (lf 3195157) (lf 8560181070686570725444) (lf 3195157) (lf 3195157))) (node (node (lf 5704687637) (lf 138548129792016) (lf 5704687637) (lf 5704687637)) (node (lf 44535120437257) (lf 137998104625160) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788193594314358828) (lf 11811880968) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3457353)) (node (node (lf 57727112224777) (lf 138546787123240) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933972254741) (lf 11812429844) (lf 48933972254741) (lf 48933972254741)) (node (lf 8892402629997261095088) (lf 882783598196326414) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3391869)) (node (node (lf 1080961229026328720) (lf 11677466670) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8389369941) (lf 138004548419692) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050138345532) (lf 7674728330355460833316) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 10939187252)))) (node (node (node (node (lf 1204363) (lf 117653516083254) (lf 1204363) (lf 1204363)) (node (lf 11437512784544503578646) (lf 123151745204276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2089183) (lf 1130537660042870852) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 1153052357497307172) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 94567463469188) (lf 1144046255204073507) (lf 94567463469188) (lf 94567463469188)) (node (lf 1630403) (lf 1144046255204073536) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 738667307118723080) (lf 7449927751) (lf 7449927751)) (node (lf 3326245) (lf 1044943972181147718) (lf 3326245) (lf 3326245))) (node (node (lf 999903581552459918) (lf 1008893184392462366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1486246156182241290) (lf 16845045768) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 69826438291503) (lf 140751447654408) (lf 69826438291503) (lf 69826438291503)) (lf 3473755)) (node (node (lf 11068316684945203691532) (lf 94562295382060) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 65427317907479) (lf 96768030367780) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104664576213) (lf 1108015258624950292) (lf 139104664576213) (lf 139104664576213)) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 13422362659) (lf 11074117765) (lf 11074117765)) (node (lf 1564827) (lf 16912449588) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 140750777180230) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 9076861025044543668262) (lf 3227907) (lf 3227907))) (node (node (lf 10671480967) (lf 7822203192758487072784) (lf 10671480967) (lf 10671480967)) (node (lf 1026937276495052932) (lf 9372081006510169096264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129453998121) (lf 17180033032) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408175) (lf 1153056758496673872) (lf 3408175) (lf 3408175))) (node (node (lf 88255274414891845003001860) (lf 9298059819944828796958) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1712209) (lf 85221546557452) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 7674584201973245181964) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3539301)) (node (node (lf 8707709976289488437388) (lf 8855337969871575646252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287332425) (lf 140754334023716) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783987) (lf 140750776483862) (lf 17114783987) (lf 17114783987)) (lf 963877533244899358))) (node (node (node (lf 11208351879) (lf 14362001475) (lf 11208351879) (lf 11208351879)) (node (lf 499757) (lf 963880277192015926) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 138004279394392) (lf 1990891) (lf 1990891)) (node (lf 3260681) (lf 127555160834136) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 9664200720) (lf 11879456909) (lf 11879456909)) (node (lf 44535120453701) (lf 8855446078252865290324) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 96768163627016) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 9076897092324469669996) (lf 3547567) (lf 3547567))) (node (node (lf 88858040197222780681601030) (lf 1008901980485435432) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 132505178546321) (lf 138000521609230) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419363505) (lf 891790796242731022) (lf 141303419363505) (lf 141303419363505)) (lf 3228021)) (node (node (lf 7010555477762724118670) (lf 95661135921198) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 2056415) (lf 140754334040102) (lf 2056415) (lf 2056415)) (node (lf 2105577) (lf 9076545771971115532324) (lf 2105577) (lf 2105577)) (lf 11543273516))) (node (node (node (lf 2885804043) (lf 963886874261880899) (lf 2885804043) (lf 2885804043)) (node (lf 12819226783) (lf 1080973869248479296) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 140753058881640) (lf 15906709733) (lf 15906709733)) (node (lf 3326231) (lf 8707800059272789360708) (lf 3326231) (lf 3326231))) (node (node (lf 47832446984211) (lf 9371900831738748370960) (lf 47832446984211) (lf 47832446984211)) (node (lf 57730333810761) (lf 16844488712) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091621) (lf 17181310984) (lf 139104396091621) (lf 139104396091621)) (lf 3293515)) (node (node (lf 1333122667058085896) (lf 963880277192015912) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 134704470319301) (lf 138004279394324) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 1062927584633487374) (lf 7986913395) (lf 7986913395)) (lf 3506557)) (node (node (lf 3691421747) (lf 1144009971319963694) (lf 3691421747) (lf 3691421747)) (node (lf 16980386013) (lf 138005085290612) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 936838888352776228) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1335348))))) (node (node (node (node (node (lf 155659) (lf 117653516083252) (lf 155659) (lf 155659)) (node (lf 29140480991253) (lf 123156980039726) (lf 29140480991253) (lf 29140480991253)) (node (lf 8523620447) (lf 891820488761327684) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 9076734923155465437220) (lf 2089087) (lf 2089087))) (node (node (lf 3020005387) (lf 1135023662652096579) (lf 3020005387) (lf 3020005387)) (node (lf 175926223028284) (lf 16107044928) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676901) (lf 140753327317100) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 140750642413636) (lf 3522845) (lf 3522845))) (node (node (lf 10256777044238822162438) (lf 10603528222) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 99135164195684672269221896) (lf 91269867290632) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9298240007368016167084) (lf 1062957271447273480) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3359063)) (node (node (lf 7181017131) (lf 15033172008) (lf 7181017131) (lf 7181017131)) (node (lf 134154714497220) (lf 90170355646486) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577880243) (lf 96768029392916) (lf 16577880243) (lf 16577880243)) (lf 3441023))) (node (node (node (lf 1089541) (lf 109964249595968) (lf 1089541) (lf 1089541)) (node (lf 516139) (lf 131948912050228) (lf 516139) (lf 516139)) (node (lf 12986944728738600517712) (lf 1130517868967493702) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249067233) (lf 140749300875302) (lf 17249067233) (lf 17249067233))) (node (node (lf 25840603766799) (lf 79169132494864) (lf 25840603766799) (lf 25840603766799)) (node (lf 11953868501719538221060) (lf 131954818023496) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040927463) (lf 1044912086343319560) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 1153051260267364422) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 1144001175226859550) (lf 1335331) (lf 1335331)) (node (lf 14027382927) (lf 130852286480392) (lf 14027382927) (lf 14027382927)) (node (lf 140203907735783) (lf 1108013059601661960) (lf 140203907735783) (lf 140203907735783)) (lf 3408225)) (node (node (lf 97318390292621) (lf 1008900880973856812) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804116164807) (lf 90170356072484) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980628) (lf 140748494503958) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1134986279256612880))) (node (node (node (lf 1006706695) (lf 963880282359513160) (lf 1006706695) (lf 1006706695)) (node (lf 1400987) (lf 1080987063388209204) (lf 1400987) (lf 1400987)) (node (lf 942147) (lf 138002668650576) (lf 942147) (lf 942147)) (node (lf 3350935) (lf 936856486444400708) (lf 3350935) (lf 3350935))) (node (node (lf 9346855575561) (lf 9664102416) (lf 9346855575561) (lf 9346855575561)) (node (lf 12027736542807803314182) (lf 139652204838996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960214593576) (lf 127550328324104) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424567) (lf 1108015258624950360) (lf 3424567) (lf 3424567))) (node (node (lf 1026915284114751620) (lf 131951999451166) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1513262256791027728) (lf 1130512367516958732) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 62129722695761) (lf 140749300662284) (lf 62129722695761) (lf 62129722695761)) (lf 3178861)) (node (node (lf 61026049777679) (lf 131952938975276) (lf 61026049777679) (lf 61026049777679)) (node (lf 778333) (lf 1130512369261789222) (lf 778333) (lf 778333)) (node (lf 140204310421719) (lf 17180590102) (lf 140204310421719) (lf 140204310421719)) (lf 109955995164712))) (node (node (node (lf 40134926016521) (lf 15033983072) (lf 40134926016521) (lf 40134926016521)) (node (lf 1564735) (lf 15033172022) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 134148673929304) (lf 7315726437) (lf 7315726437)) (node (lf 3162383) (lf 140753059053672) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 7822320286348798918672) (lf 1543675923) (lf 1543675923)) (node (lf 57729796874311) (lf 9298167937122211463254) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930667) (lf 1044926379994693640) (lf 68727060930667) (lf 68727060930667)) (lf 3293509)) (node (node (lf 126455515504802) (lf 4295409704) (lf 126455515504802) (lf 126455515504802)) (node (lf 16309199059) (lf 1062934733740933134) (lf 16309199059) (lf 16309199059)) (node (lf 141303419347121) (lf 8560027918612425900046) (lf 141303419347121) (lf 141303419347121)) (lf 3211639)) (node (node (lf 8781505959233624260750) (lf 1144009971319865390) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056395) (lf 114361021718608) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 96768029818916) (lf 2072827) (lf 2072827)) (lf 95661806960675)))) (node (node (node (node (lf 1138821) (lf 138549404860468) (lf 1138821) (lf 1138821)) (node (lf 11363716799950764785700) (lf 8265096203806836424750) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8523603999) (lf 107762542116932) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 1107975676206186532) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 9887652990688889487364) (lf 1080981565829988419) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 21475369020) (lf 1080980466318344256) (lf 21475369020) (lf 21475369020)) (node (lf 9003074085041038983332) (lf 1108016360619688046) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473695) (lf 1153051260133146692) (lf 3473695) (lf 3473695))) (node (node (lf 156134677839884) (lf 8264916051025648255006) (lf 156134677839884) (lf 156134677839884)) (node (lf 128107132035269) (lf 138001863180296) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135039063399366828) (lf 1044943972181000200) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3178841)) (node (node (lf 11745468587) (lf 1008923970718318632) (lf 11745468587) (lf 11745468587)) (node (lf 65426915254355) (lf 127553751547926) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727329300533) (lf 127555160834068) (lf 68727329300533) (lf 68727329300533)) (lf 10939293750))) (node (node (node (lf 4630585349) (lf 1597504) (lf 4630585349) (lf 4630585349)) (node (lf 1564861) (lf 1008916274136809524) (lf 1564861) (lf 1564861)) (node (lf 1585320401323098192) (lf 1044943975603830854) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304224686305) (lf 1153035864956862502) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 9961376916589078724614) (lf 1143993478645350416) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 125908377215173) (lf 8265096218100487585864) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 96766552817672) (lf 16577847527) (lf 16577847527)) (node (lf 3244331) (lf 1107999865461997648) (lf 3244331) (lf 3244331))) (node (node (lf 417827) (lf 963857187447767070) (lf 417827) (lf 417827)) (node (lf 16040648847) (lf 135250333057032) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735727) (lf 140753326931976) (lf 140203907735727) (lf 140203907735727)) (lf 3539297)) (node (node (lf 130304007577741) (lf 954857684640120876) (lf 130304007577741) (lf 130304007577741)) (node (lf 135254830145746) (lf 1071946881670430756) (lf 135254830145746) (lf 135254830145746)) (node (lf 69826975162455) (lf 140748628738070) (lf 69826975162455) (lf 69826975162455)) (lf 89620801306654))) (node (node (node (lf 1543626759) (lf 1144024269602144328) (lf 1543626759) (lf 1543626759)) (node (lf 4362575925) (lf 524342) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 1130533262801600592) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 140750643134532) (lf 3547567) (lf 3547567))) (node (node (lf 1225023080250851340) (lf 1134986279256490000) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 13490512007) (lf 139652339056726) (lf 13490512007) (lf 13490512007)) (node (lf 15638241481) (lf 96768029392904) (lf 15638241481) (lf 15638241481)) (node (lf 3350935) (lf 140753998102616) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 8855392005370522796062) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101206729) (lf 1130531059214909452) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107241) (lf 1062926485121859596) (lf 132507192107241) (lf 132507192107241)) (lf 3162479)) (node (node (lf 11142328850567594852366) (lf 8855392013067104190508) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827037) (lf 1130531060959739942) (lf 1827037) (lf 1827037)) (node (lf 16577896681) (lf 140753326931990) (lf 16577896681) (lf 16577896681)) (lf 123151745089571))) (node (node (node (lf 9740205152082650513412) (lf 16912769148) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8523358271) (lf 1008922871206674486) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 1062977065811017832) (lf 7852630117) (lf 7852630117)) (node (lf 3326223) (lf 140753998577782) (lf 3326223) (lf 3326223))) (node (node (lf 5704425491) (lf 117657408552976) (lf 5704425491) (lf 5704425491)) (node (lf 57729259986953) (lf 9372081019704308629600) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 107763951239176) (lf 68726792429613) (lf 68726792429613)) (lf 3260743)) (node (node (lf 22542605918217) (lf 524328) (lf 22542605918217) (lf 22542605918217)) (node (lf 8929188018558074372242) (lf 1130538755930636302) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132506789224625) (lf 936845489046421518) (lf 132506789224625) (lf 132506789224625)) (lf 3187075)) (node (node (lf 132503030833297) (lf 1008901980485500974) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510321749) (lf 127555161251944) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 1098975077108449316) (lf 2072701) (lf 2072701)) (lf 963865983540813870)))) (node (node (node (node (lf 1138823) (lf 548918) (lf 1138823) (lf 1138823)) (node (lf 65424633159703) (lf 9371954891426951331886) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827031) (lf 1062957274601717828) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106302) (lf 1153049058962374692) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 79174300680324) (lf 1144031961552699459) (lf 79174300680324) (lf 79174300680324)) (node (lf 614467) (lf 1144031961552699456) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 140754334679156) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 8560226107782356140102) (lf 3195173) (lf 3195173))) (node (node (lf 1288063580368977934) (lf 9371729702649489375262) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 127556839325892) (lf 138002668584968) (lf 127556839325892) (lf 127556839325892)) (node (lf 62129856897071) (lf 1044949469739221000) (lf 62129856897071) (lf 62129856897071)) (lf 3342681)) (node (node (lf 1417261) (lf 95669054717996) (lf 1417261) (lf 1417261)) (node (lf 65426915254295) (lf 17181925398) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724904574675183108148) (lf 129749620555796) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 117658683621443))) (node (node (node (lf 2483200005) (lf 117660831105088) (lf 2483200005) (lf 2483200005)) (node (lf 2056381) (lf 14362001460) (lf 2056381) (lf 2056381)) (node (lf 17248821469) (lf 1071965573368102982) (lf 17248821469) (lf 17248821469)) (node (lf 3187075) (lf 8707908129171172032550) (lf 3187075) (lf 3187075))) (node (node (lf 11745239183) (lf 783705503489703952) (lf 11745239183) (lf 11745239183)) (node (lf 954873085387358340) (lf 9298122893429356281928) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 91262015406088) (lf 16577781927) (lf 16577781927)) (node (lf 3391789) (lf 9076861048134287851600) (lf 3391789) (lf 3391789))) (node (node (lf 1466531) (lf 109961766567966) (lf 1466531) (lf 1466531)) (node (lf 1071978771065159822) (lf 17181925384) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718439) (lf 792711609138135052) (lf 17114718439) (lf 17114718439)) (lf 3260771)) (node (node (lf 8707655931444491223180) (lf 1008900880973955116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348821) (lf 1130538757407031332) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086116386390102) (lf 17181310998) (lf 13798732086116386390102) (lf 13798732086116386390102)) (lf 954852741804097566))) (node (node (node (lf 4764917767) (lf 14228676692) (lf 4764917767) (lf 4764917767)) (node (lf 4094074925) (lf 138546787123254) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 140751448006736) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 114361021169744) (lf 3178761) (lf 3178761))) (node (node (lf 11879456911) (lf 1008885487811084304) (lf 11879456911) (lf 11879456911)) (node (lf 14430036103) (lf 138554572243056) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 1062939679260966920) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 1153055660595642472) (lf 3473729) (lf 3473729))) (node (node (lf 30239724199943) (lf 9298167906335885885470) (lf 30239724199943) (lf 30239724199943)) (node (lf 15101206673) (lf 747682759824424974) (lf 15101206673) (lf 15101206673)) (node (lf 132507192074449) (lf 9076861010750892507148) (lf 132507192074449) (lf 132507192074449)) (lf 3457393)) (node (node (lf 131404458762415) (lf 9298167914032467279916) (lf 131404458762415) (lf 131404458762415)) (node (lf 1810587) (lf 1130537658029604902) (lf 1810587) (lf 1810587)) (node (lf 2023657) (lf 747687704002871332) (lf 2023657) (lf 2023657)) (lf 94561490010147))) (node (node (node (lf 1006739467) (lf 17046986878) (lf 1006739467) (lf 1006739467)) (node (lf 4228243487) (lf 13422362688) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 1130537662458789992) (lf 7852564517) (lf 7852564517)) (node (lf 3277077) (lf 1153030369411907652) (lf 3277077) (lf 3277077))) (node (node (lf 10182981059645083369476) (lf 139647641436176) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57730333745221) (lf 85221680726024) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091627) (lf 127555160834056) (lf 139104396091627) (lf 139104396091627)) (lf 3162443)) (node (node (lf 1333088032240467976) (lf 139646432968744) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 64327403610133) (lf 16845766676) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445818464107209818288) (lf 1153029266276384782) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3416479)) (node (node (lf 1080961229026328720) (lf 954858784151830574) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 761941) (lf 130853696135278) (lf 761941) (lf 761941)) (node (lf 114852565098911132447113276) (lf 1153029267752779812) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 4496818228)))) (node (node (node (node (lf 1335435) (lf 123151745204259) (lf 1335435) (lf 1335435)) (node (lf 516157) (lf 109955995140148) (lf 516157) (lf 516157)) (node (lf 1826975) (lf 140750642962500) (lf 1826975) (lf 1826975)) (node (lf 17249067261) (lf 1153056755543883812) (lf 17249067261) (lf 17249067261))) (node (node (lf 94567664820356) (lf 711647908646338576) (lf 94567664820356) (lf 94567664820356)) (node (lf 1663171) (lf 1144052852273938496) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 747674506507681800) (lf 7449927719) (lf 7449927719)) (node (lf 3162407) (lf 1062958370959065158) (lf 3162407) (lf 3162407))) (node (node (lf 1302673) (lf 1080950779504132126) (lf 1302673) (lf 1302673)) (node (lf 1925323) (lf 127553751547912) (lf 1925323) (lf 1925323)) (node (lf 13503521126143666995246) (lf 127550328864776) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3490139)) (node (node (lf 11068532865973856059428) (lf 900814488306352172) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 65426780905495) (lf 138000521789476) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549861) (lf 747687700647411734) (lf 16980549861) (lf 16980549861)) (lf 9664225296))) (node (node (node (lf 13221601413) (lf 13422362691) (lf 13221601413) (lf 13221601413)) (node (lf 2056383) (lf 17046683700) (lf 2056383) (lf 2056383)) (node (lf 876645) (lf 140750776918086) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 1153051258119880742) (lf 3260675) (lf 3260675))) (node (node (lf 11745222791) (lf 8264925050528321617936) (lf 11745222791) (lf 11745222791)) (node (lf 1630279) (lf 117661971955796) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 90162369576968) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457327) (lf 1062977062656868440) (lf 3457327) (lf 3457327))) (node (node (lf 88255274414894044026257412) (lf 9371846796239801221150) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 62128917192777) (lf 738675560435449868) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 792724803277864972) (lf 1974385) (lf 1974385)) (lf 3178857)) (node (node (lf 1433647) (lf 9298059827641410191404) (lf 1433647) (lf 1433647)) (node (lf 1549291054346977364) (lf 96768164585510) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577880279) (lf 114355115524118) (lf 16577880279) (lf 16577880279)) (lf 1134996726899245086))) (node (node (node (lf 13355835527) (lf 14362894422) (lf 13355835527) (lf 13355835527)) (node (lf 8389107757) (lf 1008916274136809526) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 129752774836312) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 130853695766616) (lf 3293449) (lf 3293449))) (node (node (lf 14026940557) (lf 954842291477413904) (lf 14026940557) (lf 14026940557)) (node (lf 48933166964805) (lf 9298167936022699835476) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726059) (lf 882796790993436680) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 1153056760375722092) (lf 3178821) (lf 3178821))) (node (node (lf 88859811084653856798556166) (lf 1080959575597105192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1080987069898621072) (lf 1130511268139532302) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507191877809) (lf 936826793187524622) (lf 132507191877809) (lf 132507191877809)) (lf 3277173)) (node (node (lf 8781505959783715651750) (lf 11677368366) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1826971) (lf 107763951951940) (lf 1826971) (lf 1826971)) (node (lf 140753999134952) (lf 1153012775078117412) (lf 140753999134952) (lf 140753999134952)) (lf 13087637548))) (node (node (node (lf 9597722763) (lf 963886881576763476) (lf 9597722763) (lf 9597722763)) (node (lf 17114325167) (lf 1144024264971190336) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 140754334580840) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 9076734940747651481668) (lf 3375389) (lf 3375389))) (node (node (lf 30238650327047) (lf 8855401004873196158992) (lf 30238650327047) (lf 30238650327047)) (node (lf 48933703852041) (lf 10402054152) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057823917) (lf 891820483057057800) (lf 132507057823917) (lf 132507057823917)) (lf 3178833)) (node (node (lf 1333122667058069512) (lf 1135017065582231592) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 134705007206597) (lf 129752774836244) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679219) (lf 140747018534926) (lf 7852679219) (lf 7852679219)) (lf 3539325)) (node (node (lf 3557187603) (lf 109962840309806) (lf 3557187603) (lf 3557187603)) (node (lf 16980353237) (lf 135251742646390) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345131196) (lf 8560226089090658467876) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 548916))))))
set_option maxRecDepth 524288 in
private def p23482 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xea61d48fd2865b0cb41f54007800e02c23a4c4071b750ce63b88748866b0cd41ed83389fef02c4333c76f0ccd1d4620e8f0a8d931e0c364822c8cf719ec3a8865c9feb03740dd4ff386ee0f027f8c41308753fbe0158fe99fd201aa7f6c47d09b6153c2844feb887a0b1a7f4c6610d9e1bcc1624e098bf2382278cc1331e310e2e2dd87650d4d0e1e1c383d107153f9e0738375020e0f0433e86cf0e2d0aee14d82ba8dc30f841ed83aa80e31b843b8805900e13f963b786789fc70f841d54fe1853600fc15c4fdf837e147a388c6e106ea1dc438883c49fbb13542784fdb81ce041a7ecc1d302d13f5e22c845b00493f56024806e9fa70e9c1f541ad835a01ba7e8c41707d53f3e24e82c69f9b16f42314fcb809a12827e4c30b09a51d96367876a8e671dc439984488dcf04cc0b54643805e0dcc7d885930c861b9a039c76f0ec901c63768612800301c400080729f8f17747044f6f9ede1b827e2c02f1f613f0e09584a3042e05827dfc12b094a0582250c29509420e4c1644e0399a238040628fbf02e6019c6f28dd51c0601846fc8497052a368c0228dfd072a0b2437887230e8612fa701c53f0a8207e40ea8e029f7f3efc7e0c3031bf93efe0228fbf00c2375424c8d89005601bc33086cf0e8a130a7dfc1ad1bf2125c0228fbd876601ba0d6c02b1b11069e0d681a704953eee22e853c9f73003400b84671c0202660d780989f6f119c2614fb589863ece7b0873e9f630a4c23a837305550ece33086cf0de60b1a162c29505890ec61d883d907653ebe1b283ae8b07160c24484629f5b0dd41554fab805e01ba7d4c2171f3d3e9e7c5804d1f4b1d0c0378fa38e46197a7d0c04f00ee002a7cfc12b1f3519ae3b4866a9f3b3dcc0374f9b893201540b046a38d463e663a8867a9f2f3bb408c4f95882e0b2c1d54f1980c23c627c9c41b075d3e4622485b70e661dc43b34f8f883a14b430a4f2184fe3c82514cf8d1452097c4ce4f8d84aa093c12889a88ef704c401e81428a1f09b42048f568a17143c226850a8d731dec3ac86b89f17125c261414b891a052a0b6c27d02d93e26225844d0a793e1e242850e9f0b1b3c3a24f838ede1bac163413b825200cc0cd813a80ff01fc04c4f81826612dc0b642bd85360fec15e476d843a1e1c363c76d0d8d3dfe03f80969efb043404b4f7b86ce16223adc7710eb53de609a819100493dde308853c9ed701347b54613894a0b1e14a82c683af075c309853c9eeb1a643afc7510ebd3dce34f86569ee301b434bc6971edf1dc432c4f6d8d3e1cfa7b5c295058e01b47b4c6eb0ede195a7b3c22d0da21e0c364477584d60a1a324c7750c921c9c2144f6584a60a227b1c29305513d863b786ea9ebf04a409d45f18bc6096c2f845858bd616127aec29308d60bcc15445858b0a0faa7adc46b05ee130a7acc41b0239027e21082810c35026e04d800f013d3d5e7a884289e8309ac7a0459d8b4a16742314f5584aa0fc42028f5388563d461458f4f8e561cb436c4f4d8bce0ffc2d086049e9710a41bb81109e930c7c2f6841d0a66186c11d84e28c07179c30086030b06120c2314f478cb218ee005863b0c713cfe2f485bd0c320f642c44dbb885618346d9ceeb0e49357e13f861c9abb11b409d4d5b8092356c026804b1b5236cc0238d5d03a603346dd80c51b7a15c40fc4d5b819a01240258047008a356c6da8dab1abe3c7a6adc0490096011c79f8d5a86ff0df41bf83ea9e8b108c0924169826612b40b444418b7611042614f43853a0c3425582d89e830954145461d8bd2187279fc0451e7b04cc78c4f3b85360af279cc29b026201040124f3788fe0ad25b5c48505691d8624282bc8ceb1dc433a474f8ede1d3a321c6430ec12da65b58b6907d53cd624680410571356e1938d5a9e6710e40924f318e221a763b886968c8f191c34e4081821a0202795c0c502491c563a887149abf357c0e98daa9e4b0c9c79546899e4a1a22797c51103c5194e34486531e5b1c942154f2b864a078a794c13302d93c9e06081e29e4b1e0c3924f2397ce0c9c5f14f0f9e1e10aa790c5e9083a14ec30d4f1f826612e40b646778ea219da3a5c7690e953c762f386029e371dc43704f19897205aa78bc74b0ed21b8a78ac7250e0f1e0c3834f138d021c9a35bc7770d6d3c3e77b87268e171cb43854ee987821b0e37087710e211a0e361876d0d05185e2f4861693e71b843b887408f0309bc13c89f28eab112477487468a931d542a447798d861db43bc41df831e077a146c28d0ef91d5e04184e51e1d1d563c087830ea9192e32587569e0f09747834f11826a04dc1254f0f831e06e277fc5e31dfd3c061348f009e1b1b4c340c7770d011ab678182868c6f18dc356818c8d831b4c3bb86c09e170a7c15083ea874b0d8c1d24f098b160e12783c3f909da17d2782c3f902213c0e77b86d29e0307f410e4eff87f217ca77ec6950d3f1dbc34f4efb9dca087a36dc2870c9f193c36d47318c6e1cc422446bf8eb21afa35dc7830d753be61b283849def1ddc3ba4ef584da0a2c779c11b1de31b44777c7830d113bb63c486918e5a1a42775c7830f013ba63b787309dcf0a2c772c7810f061b42342c26b0c9b094c145808b051f1b64089828d8c9a1a1210fc28f043e0a32771c3f304a60442217c40904da0462216c42f078e10b2770c31f0661) (q (ReplayFast.packedGroup 6 0x375471e816f1c32407e2408148a03b00a4063900ea03712740268029019a40341634ff99db634b48098e1902ea05bc0168ed51c7a39a46ea84ad1b06373437380611d4a3fe470286ed0dde3c6c38a900f01963adc7fc85db1d8e3b741ca8fb107823a341b8830f056d3fe669682db05c63fe2807c047201d40660fd90178ada3b7a80ac4ad0dce3754030833501c215bc0fd50139cd206a43bd500f9c0a40367b4806aa01718d4331808ea00b122c0a45003879e0eba7fec481028d3f461b28fd09ff70dd41554ff99aba3a327f9c4ad0dcd3fbe24681489fd708ec0dc4fe78ade134a7ecc1a9028d3f3e0738077006205ae14a816b0e013f2e20b83aa8d3319dc34c4fc1893205cc0af4fbf809605cc7ff4f3780723cda39cc4b9016e3ca20edc1db0e711c0602b8ffc806b00d4380477788521b34393470186921c0437f8f1b1ec21dda6f6c5451bd906560ca84629f6f0f641f0833682db05b47d345bb872e16ea7dac3df07d20cca7d6c4550a093e9e20f811c9f431b747cdc9f3097d131626283489f1f0dd41e04f7b878a1b0c1534f3786ea0a9a250c4a107263cda0b1c6a502c53d663408ee29e97119c2a384be9e6f1bbc38a83c29e6b085c1cb8fe68e231c4436e4f0787f60e0a309cf610c253bfe01a8f5c9c1311d41554e079bce0e5c6f844c7816219ac31e44c58e061b8a21ec4c7087a13126b2c73f097d357623f82b8974b108408e478397462e941f547779fd63d8a3b8c6d105111dbe23584c08ed3121415c475987b20f84199473d8aba07ca39dc1d50e7312cc794472b879e1caa39bc67700151cd625c82d88e5b12ac16c472b87a60cca391c3f31e95190e17c86428e430bbc7d342a985260aa22c1c29b0b05075e2ae81d68e3f04a46ae45f78bc617da09fc129027d04f6094813c854b0a4c15242a785260a9a156c2930559058e095816282bb04ac0ae42c9852a0b220afc12b02bd18262f286088c1f1794307460b8bca182a38ec5e31e0d17ce2f185f28beb178c2fa460d8bca183236ec2f71ac91a4e36e86928d0f1b7434346f78e5a1bda31fc72d0c7d1b3e396872a8ca31b3c32846458d9e1912337c6cf0cdd198636786608d631c8c35846418e461902378c7230de119b6391866c8deb1d6437a46ab8eb21aaa338c7590ce11b363bb86cc8d5f1ddc35746f98f061be202dc78300b51b163c186c4863b1da418e46558ed21952381c7690e051b2e3b886ca8ccb1dc433246b38ede1aca31ac76f0c6911ee39e847a88931cec224471b8e72112238cc73708911bf639a8448879b1c841e646fb8e3a0f3237cc71907991bde38f83cc8d9b1c6c1e6431d8df60c72365c6f906391ace37b831c8d631bf418e422d8d9a08b2357c6cb04590636358818c8cab1abc0c646518d66063202dc65100b518fe32a805a801718fc005463d8c7a002a31ac63500151906320800a8c8b19140054e0580a63f3a701c0591f7d38061768fca82db04cc0b6414b8262052a239c5eb1ef504ee239813a9bfb17a47c7461380b2184a6fcc1091eb12dae14d8b6a8ec30a6c3b04df585363cda075c10b01d516262f585888c2b17a430a46198bd2186230dc5e90c35059e0998166829304c40a44145826205120a3c131028d05960998164856f0a6c15b44e38bda138a300c5e70c0117fe2f385fe8bfb179c2fe42d9853a0b62102c13704090dbe150836e828704c40a1411d82120472302c5e70c0937961308efe85730a6c15c42b585360ad26afc41d1abd375602e8fd8813f17a404f4dbb80c23c7a3a2c29b1e690b0e24b82951f6a0b0a0dec2f70e89058624c812b0e0a05820dbc1b7046606f26d1c3d3066d36262a084be8d4701540958fdb0d463e6a375c2f70dd5359601c86ea9a7b136c2824cd1890a3f82353c6cf0d4d0aa601a82a88ecb136c770474580723d6c4f986ea8cfb16ec3b2867c8e0b3db4261416b8c761bb203accd11ff601d46688dbb02e6375478c816a8cf306fc058465f826612dc0b3416b9b4636246dd8cd11bf201d40b98dd5026637940b5805d0cbe381c25b900502cd197e6dd8cd100ea05cc6ea805d1aca0034177839f1fde031c7018d3c82d733446dd807502e637540998de5200605aa31cc1331ff101d66688dbb1f8201d20d6c7770e0901d66688fad1baa012c6c48da31bca33446fe900d035a3eb46ea8dbb0932402c6fa8fff0cc21b3c3a284c3098a14fc1c687171fe638147db8e011c1234f4095865f0e461a940af81bf0886195c3b786790cb21dc431c802b01ce002c0828fa100ea04546b2805f01ae030a7d6cf1903591bae149846b1f5906b6806838d19a236ec6fc8295092e013416486eb0ede195c0d64f87822a0492704ce091f0d40366d1900d1baa3344024900f035940467868284a01f36ec24c86610cbe1b3c39187450d4a130c7d484691c0e1744702500d9bfa36ec25d8f191bf20c641ca897c9ffb0a547fe500b805e3e947ad4f87835e3e1a804c12b038e057a155c2930555401e0958160a00b075419a500382ca12cc0e983349f73031c0364e03818a37946dd80171f7202647015001892e0b1a220c4990256058435386cf0e8a1dac2204fff805601ba05dc0bb00493ff61ca82c89ff701246d14ff9896e05aa7e9c4dd07d53e163308f8509813f1e7c286609abf14ec6af4dff9ede01ba6ddcfc71bfd) (ReplayFast.packedGroup 6 0x38660fe86c88e171c2c3c44da989160512670c485198706cc0c985049983117428240598902051202bcda91986016402b8cc0998736a46708055198536a6024804b009a36a2704c04b05da12940378f6905910aae1ba80391dd20aaa6cec47f1f911996332806e845b12640258fc1200e07f413881cf0d7e08b22abc55709a51bae0158fff1ede1baa0edc3791c11071602e81da834711b40168499008e196432b869d0d3e1c7c09e8fc1200e07f412b81c1038a1b2435a81a29a5b00ac17c8ffa82d3367476f8ed502d238f47638d2d06063efc01586591e361bac7468e191dbe3b540b48e3d1a5a3b1c1818fbf1f461d0c24c817309853866232846d1c3201040a442bb891a0aea75bcfa300d139a601f82b682d305a47344ea5891a010479d4dff80523daa0b4c169096607540b34dcd805a01ba0b4c1691b99355e01480471f7119e606b81f88ccb356c00041699f0634b46ff8d5700521994024806f1f7a38640b48ed50cb23c6c6ff8d570cf23adc77f8e8d008234b476d86651f0601247c284650291360e18487448577010415d46798cae199c7b0869f1a5a01247c18dff1aae199476d900f1b06381403b80c703ea3a9471e8ff7097219e4794500f8cae3d847c18edb02d23b542498327058e3a927decd2d00923e0c6ff8d571db605a476a84930cca11b47c28eb71f7a3a941d986651f0634b46ff8d57009200a40374f858052124c06685451f0a01b27decd2d1bfe355c7de81691daa11b469680491f0637fc6ab80291db6124c332806d0cb2195c7d1869d0cce1d0c38f84c1032e39a429f83271b0601dc05881bf01c607da7c1cd2d02d23e0c76a4ff782d23b5476d8d2d00c2017c71e8f3d1b053ef60638ff69bff05a476a8d2d1bfe3e0e1818ec68d331a6409e4dff9a5a37fc0248dcc9bff05a476a90131c3211b46ff8edb09261994696806f0cb23e8c34e87430e3e13040cb853f0a8a39a475b80e103f53cf60e38fc09dbb0c247f04dff9a5a00ac6ce416982d239a2353cf830d290cb623f902086570cac19644918e06196a0fac49f0052031c79e41698cca1a9c6ab8d2d02d23adc0fa8ec705fe124423f8edb20363a94255901709a5124675b8d2d1d1a0bd44bc416982d23b1a187c2e3058d05a66968edd1a5a1a9c6ab8029201e19940b48e8d08fe0c3c24884ab1f7a3a920b4cd2d0d4e355c014900f0cca37fc0b48e1908f21a9c1548d5683eb05a470c901503ea3ada80ac2db1a5a1a9c6ab8029201e199476d80cd00da196478d8f9d202a3a327cec4791ec507d616d8f9c82d334b43538d57005219940fa8169092212ac752900f1f7a34b20b4c48102d23adc2b784d302d23adc0fa8f9d9a5a1a9c6ab8029201e199476d830d1d4a12747de416982d23a340fa8d2d0d4e355c014900f0cca033403686591e363d8c23a8f9c82d307d40b484810d4e355c3328edb1a5a40641878eb7019a408c80ac30b1d4a127480a502389a607bc454430f8ade0c3c269501983ea1a9c6ab86651a5a12442558ea5202a3adc1878744a02b00a40668f6a83eb12048134169890234b43538d570052051c00681f51c7a409c0b441f58902051c0208edb093e3a343538d57201e199469690150cae1a7c0af81bf038e360c0fa8eb7019a22ae06b88aa83eb15bc06d81f4a02b34b4014806f00d20bd417180c71d6e3fdc752500f9a5a012c0238e3d1baa360a76ed02705f24052353cd9d0d4e15bc07081fb1b9a06a470c81971a5a00ac763866501ce176c76e847706ee08347af86998d3203da353ceb720463b6c69686a70352386401690191c7a12b46ea90251b063a94065900ea03334b475b90230d4e06a470c802d032e1994025806f1a5a00b432c869d1ebe11dc7cec5db1db91a9e3538f9d1a5a009c01681471c311a9e81186651db634b422584811c3200b43538ea5204a38f47fc8d8301aa4062812c0610dcd408e69682f5204e405623f8e8c9f3b3e7480a8e3c9f3b199476d8d2d0096127c7fc8d8301aa07c40df8f9d02bd3fe624f804b01963cf60e3806d1e3f3dcc0af46a78cca3b6c696804d093a3dac16380c501961bcc0f88d830d4e06fc6ea815f1c79199676d8d2d0cca003478f8ed51ff23cf46ab803d1c3205bc7f98e3c9ff339a48118ff91d19408e23f90269ff334b417c8ec69e7b39a478f8ed5004e003469681691c7a05bc24f8e1900823a346ce8f3d1d4a34b40b78e1900823a3401385db1d8e3b747d886df1ec21c046e64f3d9a5a3cf406680c71d6e3fde1938d829e7b34b4025806b0cb23c6c79b8ec682d334b46ea81691b0606fc0238077018e01ac7fb86569e3f0034696817302ea38f47348e19008200f47468d5705f63c7c7528d2d203a40946c14f1f9a5a05cc79e8e3c8ccb3b6c6968ff91aae199478f8ed502e60bbc8118e3c9e3f3c7c70c84811cd2409e76382db1a5a0bb417f8ea51d6e12ac7f34f1f9a5a05bc71e8f1f20473c647524f1f9a5a0bb476346659a5a00a48118ea51e3e360c02380c700d6196432b86650cce409c76a81731e3238f2813cd2d018e01dc02390271c3205bc71e80610cf205a2813cd2d005212040a38197011d408618582b89e3f34b478f90211da93b7e2ee8ede9e3f017c69681731c7a39a40e98f1ea04734b480e8d8320463b540b98e3d1cd20174812c1d302c9408e69690219cd2))) (q (ReplayFast.packedGroup 6 0x12c42ac8d9c9157042c086813300c2009239cc7390fa312941ef83e9067a0cca39cc14d175a305c23c803b094a2d9c39c80c516460bd402387c500da196478d8b7f1a5a317a3e2c4a5029a2eb419e83e907be05bc5f98bd100c21f1239cc33d07d2305c2528b67029a2eb40568b51048e08d41ef809b1efa065c0da800d1646032c17a80470e7205bc5e887c58e760cda39cc47900763dc47af44a5829a2eb40568b51021a04245f980d50136065c39c805f094a030c60b81bf03b2074c01d847919022f4424f8b2302de012c3e28f5e8e7302b45a88bf301aa05345d6833d0e722c8c02e8bd102de30cc591814d175a00b45c9905918bd1ce61f483df021a042406181d9066112960568b51007e0a6c5f980d5013605345d6810b021a042402f80c3004a3f5c0ec81d303d632045e88d9d18de05c42a287d085930284199414d815a2d440a681a917e5053601e810d013902b619e8083015a2d9c7b9814d17a201747cf8738829b2c8c0a682c920ea2fcc0568b67067a177483742c9964603340568b6701060b244558738859300a4025806d0cae3d8434f810900be30cc5c984a51c060b2408089069f3f074c02e873b20e13dce83d8b2282bb05bc03640ad9646028419e83e901060f7c056815d00660184199415d815a028419e83e907be0cdc050833d07d20f7c0ea8dbb066502b6056815d20e902b683d8d571ee601dc064804717a22e4c0148d570cb2195c7d18f1b015a1d0c83e90071f3e128c63785d702d141f60ac821702d2175c6378eff182e3fbc5d6846d09853fbe0208feea0f70bfc62f507985b601aa0aec5dd190d02b609586670d3e057c0ae80ad088a03e431a5077881e046a83acbd102e631ba839c46702e61302838c3e907be36ec198506f87be0f5c08480d708760492836c3f904c217d2639cef105112ebe5f782ef17c52d865d7817518e52d265b08b49018e032458a4b4995e6032c5a44b6195ee2ce40668b60a0d704240925069977e05cc5f7506796220bac58c506596663cce0848f328e6f1cdc07b42438966090a831c47d09a541862e183aaa0b30e547044b3d80562cf20b5c033168605ac5ad80c7161505ae022805f00ba2c2c5f18bbf171600a409584a517d60bb4042816b01ce2dd27dfc0f512c53e3e2cc8588848704cc23e824307ca136c23185db0bae16223e2cefd02bd19960168029167d117622e850c806700cc3ef8bef0e722fac7c790651716042c0868b0b16ea01240738665004a0a6c14e8be3062e0e54424466596862c2c0148bef048e08d40988127026606cc5ce8bbf02e23efc3e2878d20c100ce5a187df17de1ce45f58f8f20ca2e2c123810b046a0f7c0869059004a04c4093813303662e745df803302e201545858b750cca1f143c680e720c31964043863a9f1f2fac3ef8bef16860f7c1f29061177e18e45ff8b8b075e3e3c16d82eb0e6a2f8a7c7c39720c62c2c806810b021a05d45ce8f3917be2dd469686c31f1d418e806906320bd419616d82f70ed22f7a830d06106062c2a830d061093240345a184c320c7009c3a18fa30cca2c2a830c1731615417e24a84c2a01b11ac2368bdf00822e727f9c04917153f5e085810d1fad3ade8068e008c8711d4321445588aa14323efc5dd18051ce63ef8bf316861ce45ef8b0b00822e740138247047a2fac7f982ed05fe0c0c5f18be717de0c9c2558f2516b6011c0638eb702de3ca45df4ff3961601045ce802720be05d40b78bef1fe62efa82fd05f02751ce65a18bf30fbe009c1eb83e5054611c48308b0b16ea2fac1c182f91a5a0dd43748661011601ac476804d0096011c5f18bbf0e722d6a830c235048e06e45ba82a307ae0f948308bea80030b6c000506187060dd44e04eb782763adc34d505f8d363e8c332505d8812088a3efc235048e06e45f98b4320ba2e740cd87dea0bb08d412381b9021604340a3813108a2009282dc26d05111f7e085810d0fb61f7c012505985420a741d65057890a120c1c0505587e23e0a829c26904320a2436ac6c70da941462f684e189c20faa827c4070bca0fcc366504d89fa13dc231504b87e640f2824c3f3207a3c4c214504787e640f4789842a8d130f841ed83ae8447046c0d2c689085106860d28223034141167758eef04f63eec08d851101420cea821c3652083105c81fc2cb075940f612e808b022524d62038409126940ee22584550a1a15d26edccd71c2605cc6ed5039882e0b5c19d503784fe07962e184190c3107860f2823b03c140d620b83aea06718942e18dfca063170c6af502f80be0b62816c629205714bc13f861aa0530a1c813cee50c15408e1b680eaa0430f441d7501980ba059280bcf190669405628c8fbb84f6103c306445788ae3eea797c0a11e5d1ad636486b5033d1de66f98e6b0643121c0a240b38b221de2040c32101660202809c6410e35403e27f84f908c53ffe137860a9fef096c2c885f29f73024c7dc4fc9831e07a405b853b04fe078a7dec5190c193ee604880249f0b1ab42f94f83850e3dbe78185f49ed3098c31683fd0c011de612d87790be53ba6363868c9dbf12cc0b34edb9dd6183276ac36901d538960b78e249d8f0d941d64e8d829e086a2a4c5190a9133062278cc08efb140478e44258efa1b3c21245498a92183235cc4ed0e3a1ae40cf47798ef2084271ec5b30c15) (q (ReplayFast.packedGroup 6 0x152235cc2610d7100d616e80348e9317943a448ab882622aa0d7c303035d2d5e24c907296ab095482a471185ee1c425a9c2791f790e9620283a482d7124c0b54b5188d2417a0afc47702bd0c3e026830e969b0db481a4b4980963cf25a1c0391ff50636096818c8ca304b43284637825a18da32ac12d0ca90c7614b831c8d970a5c36546b1852e1ac2359c2970d652c0e2078b0295ff09d457f46eb84c21baa36ec41d0db92cfe01d8f9c967b0fd47fb4b3989563672597c2f91f89076e01c81da8be31ab42f8411d883e047239ac0610e69052e020814a964f3bac2078b03164716a41d74b118e8a33440d94b0b88720d7a581c27b0c152bfe2058e3c95f709441424af787ee40f208ec27d01820472579c40708512bc620283f3085123fe2978625013d22ae1aa87df866e0f4c21d473780ee00c439b47d18142046a3e2c4290f0736cc30543a5876e0e923b7c42105021862390cf4f08551c16296809e8dd70fe408946dd8a6e170430a46a786aa10ea34dc05d1f01199629984628ca7194c08d465984fe14bc30b46578b823f321f4c2810842027c30c85271f990ece1408ba4848709a414241f5805e11ac39041b180963f020d7c46b1f363f120b5c4671b11057e106813c821b108c319409d8e0a057a04cc5a10c01006600c8b0a808b01146148c2505e2301a022c045181e0b94605404585be0b7462140198fbe02b400c804505b633441f4404597de00640d78045013202b45ef8be7090a3b7204cc09d01322efc025810d16e902760d78045013a0c945f3409d848e08f404e81e31b75027615f8f22808b00640d7816b008a00fc04c8bdf16ea02745ad8047021b1bac5f5409d81a602641978bf7092615143b787410d3a06c404d4045835e0a74455816b00320264086809d1efa065c06280450e3e1a6c7d1806d0096011c0698b56808b02b4086804482d700640b580ac835f006404c80ad021a2f8c02681af02d601b432c8fa30d3a1d0c0d8809d201a3e2a0d8c099015a065c0d8871f173905ae086816a835f013408680c5035e009c04b41af818a043404b80c5092e026401e8b9d0136065c353871e82d7009c0168045973a06c404e40198066011402e8bbf00322ebc5f781af093205ac04c8f6b17c506be0148b42808b00645f18033008a05ac04c8bef05de125c6ff849705de026459c83b3035d006600c803300c207d402f800d013202b4192861104862efa308c3090ed1090e5fb8665006601140b582430d4a3e8c03683e997de0bec5ef4243893e057c0e38b5a83eb00cc02f8061008a026400c83251b062fdc5ef8bbf16b62fbc5a182fb03e906be0368d571679006611e803300be091c03081dd003202640568bbf16b62fbc5a18b8b17ce126401483011ff2355c5fb86590cae3e8c26d84b11e361a7c3a18eff1f522f7c5ff858317f611a4260853f0a7a184460140e19e1e17d204cc0ad01321f7c5859069035e036c019806101c106be5f781751739038658587df175e2f8c5f78ff302ea125c5ce82c701b61bcc0b58b430cc200a403540db807a1f1204cc0ad01321f4406d86dd0bba2c8a06dc3e907be036c57882430bae1e0c0d78243186e2bc40708c6307d2036c1eb83df07ca2da416d87d10dba199447f42438e76006c12148ff808e2d4c64780c71d6d1b7623e86dc835f0f7c2888af101b60fa40d78783861a0cda0d7c0db11fd038608681af0f060384189803f013923fe1f483df0a220cea3e8c5dd166502660568099090e1b760d5814481330fa41ef8b070dba2c0c58f81290fa2036c04c88ff0e76038c19b48ff960e1b7458f8b0302521f4404c80db00c2038c7da409995fe036c57b804f1632026458c8aff07be0f9431c873b165e0ebc59383971666159c79988ff0a8a2c5206dcf9f00ba036a3e8c0c515e62bdc02e87d095e7031457981af16ce2cca579c0a1018a41945a44099801a018404c8b1120ce2bcc24b8fcf15f51b765838b510dba2cfc006805d16c62d5406280c701322d325aacb0716a21b7462d8b3f00c230bc1ca82ed175200b40248fe8967f2c1c5a886dd175200b462d804907be0f9431c8c79075e2cfc5aa865700d60b6c1768735185d2d567b08e011e3230ba003c007020d2cfe5838b510dba03143e88b63018e2d343c1c1af01351b760ba8ba7160e1b7418183e907be0f943c1800d007e18e439d8b3f075e2d845aa8ba31b761cd40e98309066d2d5680d901d00ea2d5406dc0db0fa11e0e0248175174e2c1c36e8b7100560a6c181813307d2042c1ef83d707ca043445580250f06017424b8b630e021bcc330806b018a031c04c8b3e8dbb05d45d38b0717422dc4181817507d20f7c1eb83e50dba0dd436f86e51ec21c545bf8bb50c72197c030805d03aa1e0c5b18e0516c12dfe18183c1072e2e1a5b3c56703f50266086809896472ee40b78bda960f2c8c5838b1e96c72d8c0ba8b5496a32e3c0ba8b8696472c8c5e6816f17512c8e0b9817517312c1e583817116052bc62b184ad20c51f46086810903a6030a3e2c4870362051a34cc56308fa1422252c477041a1a62056cbf3015a313407184a48e7312047f344a59e66321a0d1cefd1ebd053602686df1ec20c3a056cb2320f61ce414d80ad16a200fc3e888ab17a22c8c3e28bf3094a2d9c02380cb029a2eb40168af100da3fe40d18c8118de) (ReplayFast.packedGroup 6 0x3dec76a8f391c9d018e4c380c503f233f4033806303a2285c73181811c4e197c6dd8e6f094239520c0cc3704b60604144908b029e27ea3bcc1711a2d089e13c8ba083a3089c0e88a47134e09440628125011641bc08e89e083a3089c127826f05161b4c34086d11dd603140fd8987024a1de44ea8f7d0272022c0e849d593aa29c462685a11df22bb23bcc0c503f604944c3824f04de0a2c369868117be1de47bed071023a266a3bcc1390ef207442768f7c97bf2f7c5754227944a03144c381fb136e4034113421183fa0842851c1c71c4d428620b8b26a13f085c08c422b8bca08aa84ec24f0515426e2df836b0755426667a8cf705d633c284bc5bf0b8a403a122c36d01d609141f545f78306095c357420984b617da0cfc6b70d5e08240cf50958b0a169a5e8cad317a22b4236ac1fd04d2090c36a821aa127098c2cc8600a1233bc412150359e22098c44d424b84c6092a782d0351e0906062f186d31dee1a0436886eb1e0a37940c08b66a11f121c282421184b2084480e508d8b863eba845c9ef1e82294a844c4e5036d38661388e18a10f09648084da3879e368a7ebc26f1fad414e0fe9052812f41fc306401d803a004404b4c259dde3bac612508585960c62360c6c11bc9083e0fe820ea10740741468b3ca0b31a0482c5081849e0a2c3698681203a2b0283fc2611dcd41f61948fa681330ffc04c421181ea0842576caed15fe2b9283dc26904de29d283bc1990d913f367e6828aa0eb167c2fe50738956118a838c9a704b2350c837c26b05161b443698eeb0d022d4c1e38112a0d316842fe50678c421c127cec6d315f5285e7ce89ef04ea285a0cec207033941967788b74a0c71b4457d46c18b163be22c3c5870d8141663698158a0ab09a457d476d84ea16cc3b68afe9a8f03b40788644844f04e40e8cd470ef637ca0e6c1d1044e073281ec4d90ca940d61068de4a03b09641fb80f5022102ce1fc80f50165406e369824296470d94591475784c20fe43408ef70ead309613d8c2496eb09cc5ba47578dd61d5c2fa41818416020c27286c9030206e200bc017001a025a774c09f03b20eca10ec101081a087477481188d830044102420f850a1b041074f9f84aa1a0e7cf828484231a0c10845a38b46118a802c03d2009405e00f8013012d14be310852ea01b022c4db4fbd9f7a1b427fdc251033d35e66bc8d4b018e34527fbc40f04f604627f9c27b20ed3fa61658dff882e37fa7f3c511014207827ecd01703c13f5e773860c9e7b0c7c7e84539890e141a29ac5350a72118a10ac275081e2c0c10a81189a87022c4e24d379e7a34dc06380cb1a853f3e431886700493f367728afe9f8316a41da4fbd9dd62c0a0acc26f0515055e0ac8157202508ae1388eeb0d8a08ac3644f9f9e0637927cec27104f229d27a3cf4700dd3e5e1a885209efb022c4eb4e2587c60f541c14dd39ba637a47128cf69ba73df40b981751ba53e2e20f8f0a9f0333f4713816f1be53df6667817119b93dd679d8ea5007e06ca259c4b30a793dce1308f04979b403c5e684628cab195431e4f718a76079a7b5c09f0baa10820eec27b03b93d7e19783b09adf053c66e44f389e633f269bccaf1a6e03346b74f3d995e32840648cf29e670f9c19d4f2f85963c9e20b83309e4709040d94d579aae33b25dcc4171771380e0338e029e2f0ddc39b4665883a1b74332861a9e1f103413d8aff02023e5a76ec2771db9362625d8d889d6f16a430741dd831e07740ef80a10a223adc83b4eed9c4e40646b94edf85b6130a76ec51917423ade7768fba9c7b0ddc2f94d8989ca1532304c1eb031e09f43044d659dbe36222d8c5ad0b621cc46b24e039b06339a6ffc7590759367632f8dbb076136266dd90190669360e67182fd19c9355e66d81711a51323e1408c878c4a301a640cf750b2d30de61b8a7298f31b4410f46098a623c9a27ac6d30d020442279cd47018e35ca21fc4f5087e13ca115c22b0c1131be30f8f208a43134418c43e9813e14841f44bb997720eb257bc2cb06252b762068ef48c073c2c30149d593aa2bdc56e4c4d87fe3132631ca0f029e29ba62fc23b0375301e2968c06989b2b0457b89c4986f26440a78a1498671d141c34c2f85960cd2614c269202114be297809e984b3eec7979076982f17b40c9824a84273bbc35d82130d912e862078ba096c709ac0e88b631e81301e20e861a97c702f45f14c03820210345ffc2851de204625f9c6c50d76053c5f9422b8456070c10d40bf84ee046a05dc0bf01752fde1fc826117ee04425fdc32f06520c425c7c0a704ee2e3a5fbc28d1bc92fce746822b03912fbe78b84f097d704740924be782960e1a48ac26b04da24525f1c0b900492f7e5b889d497b7107430c4195848208cc123819497a313b44e24bcd863e138a109c1c90426045a5dfc6810dd52ee61f08330976b00fc18d41959e2206541254baf84da09a44924ba384d62e8a5d6c05d0dcd2ea6786821e974f13443128578974709a44f74ba1814e046a5cec03f1e75108621082810c392e6613486ac972737942c58386971f103408d4b8b84da046a5c3c19309c52dfe01e8fd896eb0404206811896e30fe481e4b698e3a0fe4146903c96cf0fe42fa4b638d761b42291c5230a52118a5b0c3510af12d6e20b83368a570b2c1d845258a4a14ac231454984f2)))) (q (q (ReplayFast.packedGroup 6 0x175c19d80a103f203042f4849d009a0b1c37682bf052a0f741f183ab1556298449d8ba114f9298628985e70bd22c2c53084eb107a2a8c53b87330b56409a585cb0b19153cce2ee8c04894312042ab8bf9155a12042ab82ab009a43bc2b785d706be324421184a118c92ab606c8aac85570aac58ec53916190aae1558b24955b0f7415f84810aae3cca155cb0f08e20aac55690f716612ab65968b0f09020afc87785ed0bd60f741ea83e3026216a41c08b1d07560dcc1c98aad10fe132c23142ab961e43bc57e8b1d0b9e2cc41c982aaa1df0b6c878874521dd155e2538556a1fb43f48828c2d05ba311a882c2f105be309a87ecc09181a0b9460950f1a1fa43c487f82db220a1d1460a5105a1e20b6c18187451825440e26a854109e143f687882db0e8a2c3a878d0fd21e144062b88b36a1e343c487fc131090241ca878d0f1164143f617d82f716392db61938b6c9ebb00bc7ae50bd8bda17ac14e90bca1f72c5c17e8b1c9f5712640258be108d63eac26146138c262f920d5c1ab0a1943e621c8c46a1ef174c59b50738bda17ac14e907281ab00f40d4807f81aa01fa29cc5690a713eae3a18fa31f5543ae2ae8bdc8a7317b42f38538891b12c424690eaa1eb17b42f3853f0a822c9429cc1ab0a7143ce1928b2a9f570bec7d550f185f23172877d0ef163a30b41718c12a1df43bc58782ed181143be16f82f9162543b617e8beca1d70c94606448d8bda17ac098829b091a118a152c46f06e60a92874c49709322f1a60ec46b08d2307223ac37308ea165a873c4990985161e136824f03fa0a142c386d09ea309bc1f88f50a1cb14643a450e384da10247a950e18da61b643408ef70d9e1c8c6f2413f806e11dc09f50dfa1be438468950dda1ba3a6c73b82f11d41438673b82f91d41437e86f8d2305c63a1a86fc2df05da342286ed0dd1d0e0b7475850dd857e0b9486e415d805a05721e0c3950781437674082df1d35436e79081f8807700ec09f50d9876e2bc2813c26f0816409c83750d78d023dca6d9c409085636cc58150d588223b1a869c3d9087543464798341154d433e20390aea19b0cfc1a288e4884f3c4c21345f1849e13b42f850bb87f63be27e9d0570a0a17b47e94f5184aa3d445794f6f84aa13b47b78afaa08b18ac50b4edb84b204420a2d0bb0669050e0a18145001a112c37349e184c627820afc03702bd091e123801909ca08d40dc422d82e608b24f4c40f208903861f880e084eb09d44f44e31880e3b6c2144977882e38c24b3c97712ce3c3c48249f184de09ac13489f09c4741c477682f39a060bcc68f4d6f9ade388a865c25d022521168658849076e2112865c3bb077a21fa5d0cba11fe54326679816f1c41431e2038409080a254a862c3dd0665430e04d8d36817f029c05f50c187ba0f9c19b50bf882e0eb25b3c3d916cd42f625c8462956f09b457d4a61927a2adc55e8f0f14c142ee5ad82d89f6705d40b78e2c861f05ac7d9830e979b118c0c98bcca17341c4840cd032102347a85bc44b05b142d619b90b387c20f4c1c250b184a63d4a806c3f3201942be3c1842aa15b094c7acc28b1eb21b4a76dcedb0e4942ae2038ffea153101c853c26f1ea5429658681731785427e1378748a1330f741f38330a1170bec73c5071a0e23a0c1718e9ca11341c4681908185c23432838c2ef05f639ca837c25502b141a6243850ca06b09ac57d467b8cf60412390c21f080e1c8280cc26f18f140361298f569a870f3c6a147c5880e1f1222ecde71c4605bc67a444f889e11727f1c2b90026118a22ac44b08a93e9e129905a9f0b415c2864f7d801e00340614f7b94ae2dd454a4f3984a60a3e147828a9ddb3a5475582ef1a2938c67f18330973b12145ce41a58812069408c4e0b880a10a2669ce0b19a605c40ba8ce499a7334c0b98dd69c17382c68f816f1c613ba63408e8d84a6044a737c3651fa20c8c1d64e5f86822aa26b7c1c71cbd350e1e9833098f309547c24c639e062bea626c7610635305e2048ef497bf0d044ff4bad84e23a325d2c72f0c9e087a5d0ceef18f1088e204826d04452d9e1f0833a96c7019c6b745a3880a0e822c3c2770b0d166e2cd85a28a6b0cdc1f583670a692bb61ff841d1e9217f478e859d045e14dc30d4a1787fe41a24acc26f04da256235ac4ed0d691db609c8df28d7b0ffc2ce86008d7304e40c186b88c1f09843408ef70dd62d9c04190888b0f3bbc36286c9022e070410c421d8a32103c0fe82750bca17dc0c187850d160872226c365164d087635e860f213e072a0a4c1fd0bed018e062812500c6027c3b784af050204244c38aed043a17a43b6844d0bde098c4f090350292175c6e9444d80c6261c04f876f15da0ecc2eb80a10a22018c7908329065e0c642268abb14be29ec500814f16c505260a48a170cad08162278204889b019c84c4149889a305c2c3814895db018c06281f91dd2049250bc0150291278628189d58b3e17fa10ec0c5024a03140fd80630ede027c257876d130e175c10e476d85022eb45d2421d9ba61dec6a181d19a7e32840b98d44830307f4139821c817b0ffc1c040b984aa2cf4781877480cb04043b6406395aa28e40628125023a07440318263142e02648408a8480c703140fc898719fa01940338063046208bc7318fa7014202f405c90191dda3e0461b908318c6) (q (ReplayFast.packedGroup 6 0x3c6c0ed41af9642126478c8b08828f0c6c4bc407f80a643bc5908b0f09262c3403f8af51dfe043678d87411e9501fe0298511067a03548604071a1fe2c4a029c071006a014c61885dd1881014e03f805321fe01c463f80db8ae22c2a03fd0ff17e201c601a807100fe30242468c1a80ff01c4029807f21e600d4589407f80e2014c01a807f187200bc01a8be50abe2f1c8748173006a43bc0a68c3b021a30b203fc07100a605341928c8d00fe14fc5858c9280ff3c645ea8499035e3192038c053028e124c03f854109aa43bc0de87410e7e3c6c34f874f00e205340ea80db161e2cb40edc1db15f907567ef8dba81b7053478d90ef01b62d245e28bd703b62dca06dc07f029a43bc5b680db025605cc78d84930a8213542c581d50baa0b1a0eac58b08ce12ec0ea857d0e661f4c2b885de83ab0c9c5b74071a1de2c340388bc302e63eaa0dec07f08ce43bc25f41a996ae2f0a0a3c49300fe1504233803521de30247cd90ef05522d1c8028c3b03b62de206dc32716b101fe01a807f186a14e45f2407fa1fe155c192807f0a72320c24980db183231840de8b80821b3ec44f98f5a81b714e459281731e322f4a03fcbf5055615946024071849208fc7928dba80a7014c0d48c4e80a700d461390ff1896014c0cb8c0d21de01c45e4806100fe314439d8be880ff11ac0b587410672440a038c035184e05346298c0d21fe312c23590ef16f6076c78d874100fe439a029c035184e43fc62590ef0ef62d2c0388c4f00a636a462940718bda179c834405380a6162c60683d50bce0f8c623838106e62b12029cc0d08d60aa478d87410b160f541f18c590baa31546238381092a0dcc25f84ed138100d6086803500e22d2c5f482bf07ce0f740294071821a07d40a3803500e2312c15f81d50352036c627849721de11ac1548f1b0e82314c1ea85e707c62dec1c4837913822b1427684be835306ac5f440db832e051c086803500e2312c23590ef189e036c62884d50a8206a45a58bef055106a601a810d03522fa206dc035021a01c462581f5057e0f9c1ee80da83ab11ac87783e707ba122c5f481ab16fe313c5a582a90dc61d2c6d481972206314406dc3c1179201fe0b98b1680e3043415f9099006a043415f80710aaa3162038c5ed094e0f9c1ee85e90a7a0ccc0ec8be8806b043415f85ed07ce17ac1ee85e9026208dc01a8481094e118c00a8ffd00e214f419981c503b2030411f85e910f607743da40718ab215546024035846e051c086803500fe2fc41558c7108e243bc0ea8bcf094203540388b4e80ff00d408682bf21de01fc1888aa680ff08dc01a807f03aa0aac0fa854717a605cc592407f821a127411b4035846e043401a807f01b606ac5a782c9061e2cea03fc23700fe15745f8823700fe1574086849d857e0f9c1ee8333061f07145e1830f03e901fe01a823703ea043415f83e707ba15ec1e0807f0592127406a8b4102e62bd224ecb5902e62be2164c2bf07ce0f74164407f857e0f9c1ee8b4f00a700f40d4807f066500d629f8237028e07d408682bf21de0f9c1ee8053006a0f0424e8c71179e11c4038c071055112761ee83e7057e043411b83c1028e3bfc78d8741028e11ac24b90ef14c100d629f80350aba2fc45ae81c521490c3e0b98b0c80a708dc2a881ab180900d602980c900690aae2f685e7211d051e08682bf0bda179c24e8c150902051c1558c18828f127460a810d181a0afc2f683e707ba17a40a3853f0a86306c5f084a70a7a07641994147828e08de15f810d2131051e272849d182a12042f682490bd608dc09884a708c600540a3830f03721564436430f893a3054240830e89430afc1f390c4893b043460690ef092e12845af849d0de21d0c5f081ab1e9630620d5c5ed0bce121c0d544a183ea043415f8b0f02e62f140e29098893b014c80043c1838a0cca187cb7f17c10aae282854f213107d608682bf21de0c4c4bc410d821a053624585eb0bce0532086c3c1092e043458e90ef183a07d424e84c283eb2c741f183d507020f0408682ab057e43bc0fa830f06e62cb21e0c2ab182a043458e82bf21de38945be8375061f0c5c4bd410d8bd6179c18782ab021a30545908b1d21de31dc1b98b2f0dca1c541e08b90821b125c58e90ef021a2c3c0b98bc517c2157c29c8c1b183205ac24ec73f1ec21c045c6410d8bd6179c086830f8916053671285a6821b2c7424b814d09ca14e455685e70bd22ff45bb81af0a7e1c440868c04829b2c741f183d507020aac15f8317092e0a54877814d17fa2fd42f3837310862acc586846b035e2cbc60284e70dbe1754398857d1801053658e8497061e32140a68b24861f2c741f183d507020aac15f8317061e12742508b2c893b43bc1b98aa0861f2c741f183d507020aac15f831721de157c1878b2b165a43d41b9910115610c3e24b90ef093a0c3c646449d892e06bc29f854103aa324c2ea849c8abf157c0ea4a6194c2130258ecb1d17da15c46364b1d98da2c2e2f385e9096710e431941d58bda17a40ea84b2955b2c745924a61966e05cc5ee455798e214e45f844a182e62f5a0a6c14d165d12768778c1b18ca320c64884711c021bb478d8b4317050aae15584810bda17ac09884cb08c6005480f42c7984631b47e28c9685570aac24082bf21de0f9c1ee8557155a128479985390ade) (ReplayFast.packedGroup 6 0xfcc84f446b85522faa233c2a908a306f400a4431880e10243e14427808a07d44204381849e0d1e8488b7486630fcc198433b884e40720dec33b017a0fcc0de834710fe20cc2028ba5058d0d1e19d80bd07e601140de83471092101416387270d0240743fc4347837a0d1c41b8ba9203a20221a3c3b70702006c73190db053a0a6c1a343818046187c439433184a6438a0e9c3f104aa143a010d0cd21a1006e19d862103a60f3c815829d00360a7c010833083a7074c310843107023c72218c5e909ca15a400c87508677008c43943318a5a0cec19887050185107e14081e486630d640e9c29d053e10740e942a1853a0a8419843c184c614042ff439984c61df21c0c22f180d0d1e07183128673096c3568b3c8663106c1d6431589a215ea187c2791c610b1e02282c7053a0a6c164c42b067a0c4a163c849108a382a11bceeb080e3ffc2d48236855b14c43a482790fd10aae14e829b06ba0c4a154c291069e07d2152c3fd082a188c21d4291808a2102019c0e301be00ca059c1fd0165097e20883ac83bb1d4c33780b083b7104421d404585360a74022816b0bba437a0b5d07105da0c0c17c8e74808b05ac022825f0ad6076c0ee425f85360a7486f41db853a0a6c0ed81a985be0bac68240bd8b4202f20b5c16b0351077614e829b2101011602281dd04be0eec433425f85b606a4022835f01c633d205ec29b054202f20eec85f03ba0a6c14e90891a3e0a7415084170bae0eaa0eec45108b20b6c14e81dd05be0bdc2698d0e846f0a741508fca83bb0b6c22884590536340c14e8cff05d6134c68241bd883a06f20edccff035f0bdc68741a9853a0a6c0d48d031a1a0b7468a41a9853a0a6c0d7829d053639e41718e9480f70a7414d825e804701ec011804583520a7414d81dd03b6011419e843905520b7c61e41dd83520a7414d90fd067a10e415282df1881076e14e829f05360a840ee90dd086a10c41f541a9853a0a7c14d82a103520cf486e8437086643f402283ea8047008c0ed807b02d705ac14e829b046d076e0ed807b05220b7417a829d1a190a460ed802300f60a7474a82e31a29076e14d80231cf20a7414d8e7300f60ba40ed423783c633fc1728d0083c70bc416f8d0a83b70a6c68141af85ea0ba4739416b85f205aa011c86703c6215c19e83f9035e1c9c01141af8536076a0d5c12d025e1aba060c0a71aed01ee06081af00f6220c841880c80f706bc03d823705220aac0d58856855710d421b8eb0852301ec11b829103560a9415484131e150aa6621843918d10a9687c8c6c852306bc42b425f89a20c5a0dec29d054241820d7c1af002a030611b83f90182008e21584030045030603d829b0e4e06f412f407b846e210413083f90bc60a440d4807b06a20d4c00a87910f4221b41528403083a105c20f80c10856038443d885f0f6a1c9427584e71b6609ec1db83630b5616bc82e86f90dfa028c18e42a5846e06a400a83f90bde0a6c01187270d023bdc0ed8f731bca100442b83770549008e14e82a108561014203885f20c221ea00ac023003600540108fce854b304c6078f0a81830a6c201823707f20f3c060842b0e4e097e0ed8856818308dc0d4829b054220348418383110501ee11b81a910820a7414d82a11d0239c403d8e790622174c73f83931f2a223203dc29d046e0a6c7388c0b181a06a442083f90bde178c060842b0e4a1c9c7778eeb0d023bdc375906d03b61004785841d082e217c20f825f0df201ec26b86cb0f6a21ec3768ff31c0a3eea12fc36307321ee4581888a81830a7415084030812101420380c10f7a41843e140c1853a0a7c19980c1053a0a6c18884d10cf2391a0d4c25f087210d40d4425f85363a046068c0b03b908de420833d03eb0a7414d831283c7420c40041dd886610dc78541db9dee2e4a0e9c52d066106f63408ef71ee60de46f241af85360a8478341ab86e60dd45fb41a98536307c61184311e1505ae14e829b05fe0bb4738414d86f20ab20a3c49505ee11ac7d0414589b6137c0f14069818e01a2036c04701960c04036410d88da130203fc25f09da0fc42fa40718b8a0eaa01acfef0069014e13086ad20d900d601a8f19021a2f84029807f21de01c401a90ff021a2fc42a38f5d1e361d040d4410d80fe00d487f807100a643bc0868c15005e11c47b186e30e0605142f385e9068e0d24211853f0c6631fa0a2c03521fe01c402980cb019a2d9406a8b4e821b01c40868bc502e600d487f8053067a43bc0a3410d80a601fc2a3807121de3d7478d874116ae05345eb8145021a2f2a0a2c493035e2f5203fc03521fe014c19e831b006a43fc0388053067a43bc1f3897900fe06ac638817317a636ec25c80610e76074c0a2407f806a43fc038813117e22fd40b98487217a2f0a01ac03500fe06f461a407f806a302403f8c3100a60cf4038831521de0f9c1ee8f5d12f23c6c0b98741178e0f040b58c3880ff01c401a8c09005e014c19e90ef0bda17ac098848100fe30d42388f630dc61d2c02c819703aa30e42538463062621020eac5431fb901fe01a90ff05561584620407180fe00d4038407f806a01fc58941bd83562f9203fc07f164a06ac586410d821a0a920d7cbd707aa0f8c1c08bcb06e643ac561407f80fe0a7402990ef0bda17ac0988b2116562c3c258846309162cb40d78f4b0e82))) (q (q (ReplayFast.packedGroup 6 0x2ad2030c571096500ee03681bd0076018406d8bf080db018401d810d02ba2f0c58685d5013a01b40ba8c0107ba0f8c5f6830320be1cfc7b08e0117ca0ebc39a415d813a04a403685e9093205c458685d90baa2ff46008bed0afa0c0c3e3898109861d0439f87330d3e05740d8851b17f105761928612821b00ec06d8060813b00d406d8b9e80c300ec11b806100db17640ae4061854200ec03081bd013a089c11b82a9021a012c01a806d21ce1d0c7d185d51b9a2eda036c237007601840de809d044e0a84154810d00da1d04873406d853a058411b803b00c206f404e82270542043424c812b0d3a01b4399429d80c2089c11b82a105521f1a0b0c061044e08dc15082a902c217a42d68980845b3d9c143406d807601840de809d044e08dc15082a9021a17a44c08499006a1784261873f0e861a7c7d181b10a36062c6288bb1005a04f438f806d04ae08b2086c2a9006a179c5cd8bc917aa2f0c094846d005a15141638493021a00143a0869d0baa1c7c5ec819705861ccc26a829d17a50b0e2be85d917ad0aa601a817302ea2e6a0b0c2a1046e089c01d81bd00c2027401a82a917622f54236804b02c10aa61508237044e00ec01a82c900960b0c15485d5176d0b2611b82a1044e01845e482c700922e22163c035173600b424985451f4a0432161c493006a012c803869f0e7e2d4415485d917650aa62368160854308dc113803b037a018404e8b1716122cac2a28035160a05c424c810d0e7e1a7c2ea8b311f522c0214ec5670a1508de0de8b21037a2fc4625803b00c2027463a803517562f3c0b78227005a3fe45b280d70bce17a44b6897f130222a483780cd177e1b4a113c1bd044d07662fb86d2813b02745f88be921da02745f88035173e11b45e18171093217642618bfd0e821a740af8b76813b15742ec85d5013a076433c415d806a11b42348bb2813b0f9c1ee8333006a17b42f484b10a7a06fc113815d046e2cc45828af916121254236805102e2027211bc23708da00b40ba82a10e7e0a7434f81b117910a8687384c3092a2f6214ec73f0e861a7c7d181b100da2d6211bc03517362ecc5db817303623db45a8415d806a2eac6258bcf18f62d942518051164205bc065815c844f089c6258c5d05fe2c82113d0fb06020c0c6234061844e07141f383dd00c20cca113d09900c3018439a83dd07c618e41d741bd8bba00ea0aecf1f02b900ee01d8c41037a31fc6368b85006a2ef41138c2308f20b7c5a186df1ec22cdc70085d71935089e00a803b188206f463f822708fe175c64d8035177a17b42f583dd07c631b41d58393053a211c23184ad046e2f72113c227053b00ec6208c6d05da2cda113c1bd18fe00ec62082270bae326c1c98c6c844f00ec14e897c837b00ec6208035177a11b463682eb044e326c1c982c3006a06f45de4227806a2ef40de803b1882089c636429d87ba0f8c1d6422785d6125c01a8bbd08da17442618c970e821a740af8b84807700d45de8227007631fc0dec175166d00ee5c281bd193600d45de83d50bce0f8c25585db192e083414e8c2307120de4521880320e611f46458c6d0afa11dc23a8763099a191c52084ed00750a7600a8b85006a2ef464b820d0bda17ac1ea83e308fe118c636838506ee200a113c22718d90a6e06f809a844f06f464d83dd07c6089c6118b97075e0e5c39a8bdd042e297417c8b36844f06f411384b90956326c63f8bdd172e0e5c10b86a31709089e0de8c9b006a2ef41ee83e3044e31fc236829b20be1cfc34f8b97075e3ea439a8bdc8537089c63f8303166d089e00a85ed0bd6089a0dec1bd0bae31fa11bc16f166d089e23f8fe2837b2cdc6368b97006a2ef4016830302ea01240378fa30e8611b48738bdd00c218e20d0c26d04a60fcc14740bd9e823bc4113407b868a3d4a022c1390341008e4d989a11382006e5d4901c802b0aa400a81bd055200541508431053a0a6c03d872500360fcc164401b80f61c9402282a9002a0a8421883f3004610a4215884b017a006c422407b808a20bc189826f055200541508431053a3bbc77590ab0b5208dc21783b107e6094c03d8849072e3d5a03dc2a9002a20bc01183f3053a0c4c77590ab0b523bbc11b842f07620a84218807b08a202f4163445185520a743198895072e0e7c750423788a220bc1548015046e0c4a228c2a9002a0a8401187c1017a1ee441783130f7a0edc25f4313905e0aa400a83f304a611ac15087c305520054417829d05360c4c19e90e28543008c43982a10212179c1ff8f8a854320bc090801507e61144150847110f60b1e13782c709af1cbc3278f6488a3048422844c18da2416a25fc3f315e63d3c0ac44a7868a10b214fc4150c29006e00d829d053e0cf4793415984a60562250c40716a512761a2848d84f24392245cd73214639b2243cd5702de05d471d4471880e101444c4467984a3cb2213c0b703c10aae2688578852334740b78e2e83eb432403a401b80360aa400a401b8a22119c00d83f3213e20ba00dc29100360aac213401b88e2006c0fa44718f420d04420446788ce109a156cba50855006e213801b055a0d44235c045109d0ab621383f3067a144484f82ac88cf006c43d445f827234ea170cd091a260b84694445981060392213c51108be116402282a9002a109c19e84670a7a11ac1a9884f104e) (ReplayFast.packedGroup 6 0x25a21e7c24f0ee10d1e1a3898b1e1e26142e38989068e262c787898504a6416c1b286d10da62c9c1e784de868f25a41a3898904aa09b439d81010b8226121a3c61f0e0208bc12681e5130a0d1c4b444698c3e16b42d084688f5f3d3c57d46d5849e1b52235c27117e50aae31882aa829b18c42354039807205320d4c2ed0351076e1fd81da8f5b0fec25942338c4208ca2e3c3ff0b8d04fe106813e832b08ec0ca47a1806a2c1212bc0351755067e12b819e82af04ac0ab421384e2084a301c5e70c051e4636c8242849309647824015859200520cac24903290a8631282a08f1b106429c86188e03187c04c424b8bce092a32bc2530cad1ab6380905a84fb094c136840906620a2c0648ef2812b094c07a8f58803f083c06285e7003e098c04a906b1e21025604a801f04c604d409887a104fa1ab43c8878d0f5a06ec272886910ee1fac20385488f23007c13180c5026a04c43c847ad818a405a356c01f04c6031409a81310d5a1e46280901703751ab6107879100c519be127807a812b007c13186ad0f41007e0628013003e025433747a9826604c47c047a387ee03d427a47a1841e3caa337c66f041e031409280c5023a07c23a8c365207d19be3a8866f0f91124e16584928f2f09bc13587f28f2b205443b87b11e1e216a3c8c62d10c51e3e2ec86048f1b0d144344683845e04d40988ff5023e07a4341477d9df62d4a3bdc3b703491a0e23084530506187c28246558b1e163422444bf87e6094c37285e305123ce434180530da21b4c2c7858d0d023bdc7718f0501e203b410586c900f2136432a84bf06ca400c26f46558266049c09885d70baa38446d38e171bbe336c02a8654897f04cc098877b0bba387c6d384bf1bbd1dee372813302621dec39d8d9f1b4a32fc0b987a88ef704cc09381310ef637646eb8ddd199a12541cb80490f2e404a3bdc1270262015425f8e0f1c2a336432ac17306061e347a344bf80aa049c25182170f1e404a0bbc3bb15e10556129877d02aa2214407901d0d021b4c3bd828882ab055440182530fea09a47ac81770f5a1fd413482530d060a241bb90e1097e1014408880503830a040ccc5c31bf23d7c210417784a609b420490e105150556841817702aa206484187b704da178c1f98253026604c412181fd0e76014c79c86d10da603e43408ef71dc63c1407881991bbd0556098817721061e542f183f304a604cc093811f0f462064134824303fa014c79c864d0da21b4c04480850d921a0477b87cd09b23b8c78280ed02aa377a0ccceef0f2a049c3db826d08121cec08d86c900aa070403b8199207905de84187950bc60fcc1298133024e04c42ee87cd103209a412181fd00a61a0c79c86d10da61b5c364846f0b1a1a0477b86ab033201e426c8ee31e0a00c407681550daa414c0bb8dd9009212548094155829e055432a477d841e226c405908311011dee13488208ea7162c85d475181161f6a3a7c41520591c063688eef1dd61c023a0c17116111cfe12a8b990be51cee2048bfe8e6f0edc7ab47338c9e41ba356c1090d591c1612986ec8e033fcc7f38fba8de31ec47dd88768ddb10241f982891e721b4436c80831dde1b3c08d842b01420cf407246e584da09a43d746c187e210a235ec3f118f11ab62f482811e211a9e369868120951a8e7de81588cf719ec3ed469f8c1a150c215467b90de13b4434467988523c4c375466f826604c469f8ca102de34ea226c4110899191e208866e86b7104c323420f86b620ac10787fd04aa09b414286d30d021b447778413203a214c40a866f16ea216a337c3fb06ca3be42e883ae841f083c4374665a1ae1b4a32bc60f20350d6e09087b085570d6c155464988261a9a323c6310d4d184e1fd843a841f04843d8820f0ff917ae23084530132285c1318508841f20ac136862d07fa104c259843b06aa116c22984d3102a093c091862d07fa04cc09885eb1ed2162c2d08211041e121c3e645eb88c2114c28481fb142e17f42f5858b04221f322f5c1330262374a2f0c6810b931b4c7d345c78b423be22e0c419211916b62e085bd037a4112119c4f70b5a186c1e783db1e3a08cc27145ad845e08ec78e83d309c5130e2e484c283c70ae40b58e2303c616760d48cfe8b37178c1fa86cc8b0b09b463980be8ad709b41298ee68abf0eec1a0842c8aaf101422845398b92171c08645359dca0562293c41307620ebc19283d10875149612a8f828a47101c1f786491679147e2e18599092e130a0eec1dd0a3d13d612984f502b1137e77b86c08987106430a44b987fa12ce1a78ff08963168485d44ad9dee3c242f944978a6e14cc08641a3805a05bc02581a3200d124e3ac8f9488eb098c84989e11e3a13ec086447189b612c408640698b0a0dfc2d34029808e00a4034446b89a2177a234c099208a08c41178f3f0c2e149c0de446384aa416a228c3ef085110c67b987370dd50fa620e831f0a660cda00ac01517990f9e00a86bc87bb005429a43ab802a2bb21c4c0150b350c4e00a90968593005429142c7802a199205dc01501750b0e00a8be2832b00540ca42a1802a0fa214ec0150cad08de00a900e844f005429241bd802a41320d8c0151f71058600a8f7882bb00542ce410d802a118a012c0150049027602480e70cf6027206dc4190b86185204ec02d1fa901b655e8a332106)) (q (ReplayFast.packedGroup 6 0x21e42f282a487570a8418283a105260a6414b8623092e3084152c6f70db23e9a060c3a105260a542078879054a188c24b83570a1239dc3cf832701810a86182825307fa12e4201840f081a21e442e82a50c460d941ab82a10a12415c3cf86850fba3ebc27d83aa897309b414c829705161b4437c84b90bca153443c84e50c050c1612983a1107e09b41498295078e0fdc42a828b0da21b5c7778eeb0dea046425c854d09ca180c43c851f1f762c0c1cb85410609180e31182a089730e8441f8343097115361d0883f04da0a2c36b864b0a9a12f43e545078f660fe4301850710f1180e301826d0bc60a6414b8f4118f21b44369858b0df23bdc206885d2176215459e87fe8c07189c28445eb859613121d0c3a10aab04843d942b3859642fc5dc8dff06d60db42aa8bfb04ca0acc11b44b982461e7a1d0c3a10c5a12e41d045bb8dc23cba28fc87910ba1e747ff45099e421fb21d0c3a110e2147c28445838b863e5228fc3c7105a09b428f885504aa31e414583770cc9147e20684030a3d130677784c08abb1be4260453985320a5c1e686930d0e046c06481128a3f1d4442e43a187420a5442e82cb1d4217542954507881e141a284c82d04da09542f18299052e0fe436d83cc8a0f178c14c82970e660f3226cc4150c4e10ea1d0c40d02460e8426c868105260a6414a82970d9a178c1128c2b18221e9c0898309188a033458d43a18246103414c82950d161b4c3848b75074216a4411879b102602fc3f28d5f20de20921d1c299052a04041d1870d0d262dd226cc3f910e1131620d8ec68347085c0d1422d84de17940c18251045912fe25f8e8b05c63a8a25fc2fb05de39da252ce5f15a5017e02f872c892f0ff45b59075056911d6203840912a111ce280857683cf063c0f344718db21b3c3688eeb04de101c1f8869f16a90a7e313829e88d30cf48544461868a411a09ec20d0279116e2be85ba827b320409e4013802611ca229c01308d1091e009824687cf004c3c643df802611c21eec013092d0eae00985388713004c23a43138026147a164c01320e500560098014858f004c1f342c380260f72150c01307550a76009838884ff004c189426580260b22125c013058d02ee00980ba846f004c161422780260a82107c0130c05075e009829c837b004c11b41bb8026089a0d8c0130379057600981b082ab004c2c1413380260572086c01302190096009802480ab01547e1413184fe059a009c1550f9204c409980130bba374a0aac7c900261ea209bc377006e129209ac69702bd0376041828e8047376c0118e3702de3492011c17502e233a200fc23d07be186a009c7c9003e038c00f80d704ca004c00f846108b6114c01181f3041e037411781d71b46048c31985d90a12181206ec13502660994009801f004607cc0f38511041e037408f81230c66179c788824d10561b9414586d11dd61bc2011c013003e099406e8135026e1a0c0f4824b037618cc20e85d5023e008c7d78155105506ee091801e804720ac06e8135026e092c2ae802310c5037609981310bba2c1a011c25305161ff40aa86d11dde12fc3df889116ea2082009c01f00460374009402384ca007c22d8453026604c41a984d3090d004e132846108a6008c28285ef003e099422d8453002606ec26985eb1e76136406b85db026604c416d87c10a0e190c2628cdb1bee387c6d3804b1e69190e6768e291c8a390c2be8642898b05bc6848cb51a6a332c0288f34837704cc09884868047008c09a8131037608bc262801f004607a4132846108b604cc098848709b22ce406b833517b614f2262c265004604c409a81bb045e136400f811f08b6114c0988133090e134c57b84c489b304c409985d7090d13165ed8794804711840998131090e1a6426c801f142e037428387c10cf613143cb80228cf7004c2298f3b026237dc1ba8852898b05bc2624507826604c465e8d8d02de362a26cc45304ca1184283867b026604c471f8e1b02de34ba262c1330f69099613287c90f6e007c1ac81ed0266004c09884870ab20cd43d8832d09b213143e0455d84d609b43d54265803e0d643db855d0ada04c43e48133160e43043dc81ef03da18ac312828304ca3c4226cc133026235a46ef81c70fd5131600f81310266121c2ac87b10f2603740f781ed018a0a4426284d90f2e1f52262c16f05fe38fc2628e288f8304cc09887bd9c6a38440b78d228f73047c00f47b781ae007a3dace3f1a82066c3ed47b1826604c47208e1d02de34c23cbcca9033634ba3c9c1330262159c2b18487890e355c6ef81731c2d083e099813504fe3dc200fc01f041e2faa00fc01f03f1136609981311aae33b465a8559038e34c200fc01f041e049e6478124803f21dc415801f10de083c83786d31dee1a043688eeb04aa07c43cb85e50a7e065c7b98de520da11bc3fe858d04161b2426c84f10e8e049c43187932156025c24d8730884b0fc42128b3c8f3b1044591401f803e1e723aec7b103da1d723d8c531082e1ec405b875c8f6307843b8cf191d8d01c61b2841705aa01c23aec11d024a1cee1fd835a8c03039c0278634898f013c03b84c6898b2cfc2a184c48b5b1d2c3ae44a581ce1292239c3ff0b4218ac82284fd09ee18042ef8231099211cc0864247821606c4123409784de101c04b44df84a60fcc2874347868e) (ReplayFast.packedGroup 6 0x954145836f0da50fd654188ef07e209541fa82bb092b42a456743f591de181c12a82bb140a3d0413586d10da61b5c35e8b551eb221645658a370d8a1a04325846f09ce03c410580ed0b1a1bac04283f514ca086e0ab821a87eb0fd428b84950a9512e635884b88b5b039c2d2c47109710dbe340836e8b47022c4e145918b22164a2cac26f04da254a270c74b09c1000e0018600898f000c263459380061952218c003086116460018d4682af000c0ab455d80063c5a28fc0030b611426001863c8017000c00545078006191227ec0030c69138600186fc8973000c38d444980061122253c0030e31125e001873088e3000c3204447800618ea1fac0031f2108261fa8591041102ee7db83690175111621c8e868887189c790442184aa09ac14286d3033f178c2768183033e17c20eac00307e22814567885904d63d04203901916aa1b442378eeb0c1a182c28e851b03aa15f43aa43e784d227b21dcd0a915d10e8e54b89f9093a2a4a1c4c1fd17590dbe5b889c285770d14565427d9fba16b42cb42278c4a089a0d0c27d03410a66631871c8497107412542978c3e2784125401180220dba125c6190b7a092a14ac26f1dce2d4a149c26b1ea508a636e8388844f37f429685bd0dba06f400a84cd0ae5089602780a9042b1a04001826107f23dcc08980e70062402a0ccc27b0bca3bbc77582150d910306238906e813f020c79c40038c0a21e400181c1018216ec0cc85a9044e027c41882251069089e2dd881b044a207204fc253013e090a112c3b707710666060809f000616ec1f98299052e1dbc210861f0332178c13082250eee1be4253867f0e4a1dcc6f287230486206a112c5bb080a20d429d8508833320e4129853b0eea1fc2060c0c110e2027c380824d102e090c41640c18b82178c00185bb07e60a6414b885d080a1ddc37c83bb0e4a1dcc41f842b1bca162c1c382af044e21ac1a2811f0f3d027e36c86cf0da61a0436880030b760fcc14c8295052e030411281990c3e027c11484050df230fc19783b28453000c30f841f10fa4074403419980060a042dd888721b20664449422581821b4c77b86810da2000c14085bb07e60a6414b85e31bca3dcc37c8405191e066400185bb10fa20d44478377023e125c3d240c18da216ec1f98299052e17041bd88710bc61be4202885c8007000c3d9400988fe0f72001c0090bc6000c4384009800600241298261107100264168297053216ec1f984090ab9001620c836507fe179c2fe8f1d0b4a08bc11a83e709c2186a001c0030b8e0022001c0030182001412982288183000c1368228800b16ec20483f30012030408a8003000a08a4149822508560cf409286ed01ae3fa2149c2930c0a187c42642938c0a16ec1de861f111108a630284b8800b16ec20480030c3e0012112c72f0c9e3e9a002c5bb07e61814114883a800716ec1f9800318d6141a001c5bb08120fcc001829705320f3432780091f4e13f2001c5bb08120fcc1498295044a308461f80030856315c39383090d022dac15d811319122eec0cd800504c617fc0d6c489056900162dd87e1077a1f62001c0090746031414a8c3f0c0a16ec0d6838d0c0a111c0028003088a170c64c85b70ed6198459a82ff00d50e8e08a80c1024906b644483bd05962132004c009035a16ec28f8854835b16ec204860507e60a6414b81ad079a193c1bd8fa710750dee2d083ff0c3e1c0450b822f070e0e1424283d90c32186c26d81d6835b00242dd81ad077604541bd860510f10dee2d083710bde030422380050006110c30f8c95024a164c06287630cc201ac59a41ad8b42181414988970c3e1c0450b8c21046208bc2428f3f049500262dd860507e6141c332800906e216ec1f98507081210a439287070bde18142238299088a110c14a83a30b4616e43b3875b0b26168463340098b760fcc2838225081210a43938681022206b439287070bde18142238299088a0a5433d83a30b4616e43b386750eb6002480e881a801316ec1f98447052600240018299088603dc2ca837a8cf71814332c8970c3e31aa321cfbb1fe62c0c28880a10b521532302c82d0b760a6414b904f02b31b4c0ac44fd8b760fcc14b82990df219fc2e38831203a1fda27bc01309fa13dc301c5c50b7e04322f4c365214114d629a8ffe841f094c601401f8bd2186c00f822f041e0fac26e8f1c8b770304432455788163f5a2aac5a1142e36242ef454d8d122d6a29cc2cb0c1a182c28885a90b75147e1db885c894f20d41db8830892f125c3dd84a70e5e193c7a0811d0fdd14267a087ee8a0f0a6414b84090eed12e630f883a892f102414b82990bc60fc436687270d8108a614c8297085208a439282250df108a614c82971eae08a43bb44038c66018a1dcc299052a168c78a85568757188c79040c1818220b2183cef70ea63792060c12301820eac18343a1872e2c0a183c3a1107e1e7c42e835b07da0ff41fd887110aa0ee42aa82550bc60a4c14c8295052e09b420685390df61be436686f50cfe1a2c18386eb018e046a1d5c0c108060eac438841587fa0d6a201c0c1206621e21d5c12107f209542f18299052e1ecc207855c860b00ec1f540c1824221ac06087b2854b18a420a852d1bfa0d543ef843b1a8612d481742a1856e0ad400690b68183141c14c829710e20c1415080c10756))))) (q (q (q (ReplayFast.packedGroup 6 0x108c5f54275896a12a418c41a384de09a4493416d925a407448c40d195224074515406d94f2407450f40618c3e107a02bc05700c201b404ec501208901b603080570eba0d948198f450bd63e4c2d480d103462372030c423024a018402b806d082e0aca036c3f300ae18240309033013a01b40678a8113ea14bc162827908d229dc3a483bd0f8a3ac42d483b105ae0c9c6bf816d038e38d204ec057058a015c819809c80db015c03682c50ba501b68198a3f158e09d4393806d058b0b2c7cb406d80da152c25f42759dee2cf456d406180c23d12109c72f0c9e118a030c06106ca17547c941a38346101c29a41a391a2230446c8105115d03461f981a308d22a2c20380d083470fcc0d184071ffe1e243c586cf0c9e129421541a3947e2834536898b020b053c36a40618846018409240d1885609d43c140cf820a2a42030c0570b7a084c01d852f0c1218ac819842308020274067833d0ae215942ad80d105ae0c9c6fc816d0bb208bc11d81a300c20d7c734821f13ea29dc16283bd1cc235bc6ac83791ae90b164b88b6314a1068e0368ac7077a10b4397864f043e04165159083153d034629782130212105c84d83b1217e00542e68b670aaa05040db8e69091d027604e80d1020a230c46f844311c5041620383f30b5a10a4393872f0d02193c837831681a3041447e40cf80ae18ac21184010b7a084c01d852f0c1204241f9853f032e0e3416284070ba611a44fa842b04f21c9439487491dd619c4288851b0a3a182c5dc85a91f2615341b580a10aaa00540a0846500ea03440678dbb1ab611046df81a31c5511060948441034638b41818a76888337046d583030a3e05cc22045d386be087a2dec52f0ba613347c9836b0029129621184a51e822f7a1afc40707e6108c36c86cf085612941a0826121c22a82162c0570c56084c819806d0a962b1c1de842d0e5e193c16283b10ba63bb2162cdbf0c1240cc2ea821f1b76296475782171c5504ce1ff831f02660e1202bc0570846186c16285eb02490b16211812506ca108c20f802106be0b147c9811d0b5216f41f980210c3116f62eb8eb5060634722dcc26b21390c5e47d901d119d0b1621185f680af108c02b8124820b2344841890280af16e430d8423023a015a04ec8e7118a420c47440578a5e015c29585c305960c5a02bc11520820f941f183d10a560b2c16d8b670d3615542eb8057004e0e342de8ea5090e18a404e82c50dde1bcc7cc8661020a01bc0738cbc813b364c6fd809d1a2518a66e38dbd1b5e382466543179f1214f40c981f90bae0c6418b907d045e3dd2311c24f185240722dcc61b08460d7c0108125023a16e230dc4230c36049230cc6191555186e21181c10c66175413183b10b463e4c16a836b07ea1e3a30cc4070f0242ba302c40708561c94775860b1ffe09d2300c24f052500261658f2f15ee002418c45f786be008475845f18812194a2decbb9062e0d7a2ddc2cb177116e60fc8e5a8b6f0d1454345b1849e143a2d6c8ed077a23922d1c3d120051656271810c80c301842b281b88ad709bc13ac27904e9155611b836d065642fa2a5c3411555132e26584cf021914be16a85c50761148e1b583ae897f0ef421642e1897e0b82234c34114ed110e1de852287730fc456d439995122a0459e8a208367063c0f581b285670f041cc85d12041084e1a882b2817b00e405e841504262b2a114c2630131084e4778039017a2a0c10983fd0c5a110c2598253159e28dc551826f02420d0c14589430da21b4c36b840f1dd61a043258fff203a16a42aa8abe84272b2c47780bd0242152c01c80bd11de2a0c502812112860ee412983fd045229940fb809b0b46270c5a282128773188c090854a817b02f456442338a5a301c6fe86dd046608bc2de81d703622752140c9e103ad02f654188ef017a09bc14083f30c9a270a140c281150602f401c83f3077102f654180bd05010e8e2978124817b00e447783a308d2250c05e8a0488d30dbc56743b98a0218ac4f083c104a616641328015099211a42b943a3a0ce2b3a15dc59904c90a061408ac8833b1adc127826b030606742fb428191de0a041d18a9305760fcc12983b887470a0447783a3068a0fcc3908ace87470a041f988ef17d60e8a2a5cacf12863b74502428197d62a0c14088ef07e6270c3428a04850300e420e829705020492281c10709c33e6400544958c3e08a21fac50309f604321f3c40705290dbe3128f20854b11bc27041d584de1a9c57d411784b2044a05ec40904a6161201ccacd03aa00e42218a8304aa23bc1fc81210b2a149463c828b159e250c42c846f0da21b4c207856b1dde1a04581860d023604643758f730afa126c26a80a5014602242d6403983aa23bc01c8a83017a048431483550e760d6c29682a51b4613447be8c4d0ae5029e5da8f7e807300e405381d511de02f65678a05017a04844a140a7807207544778a97152627e476e8121125d00e60ea8a83159609541f3828b0da63bdc34086d11dde23bc3138121084629944a18a0510b21bac7b98de520da029c08b80850112039c27580ff09fa28dc36f870f2106092401c83bf157e384474387ad0e890756092811d03a9084e0c180a704d6084c83141d595922a0c1fa812511de07541b783e784d60f9a0eac197191e0fc412a81d5092913862708fdc86df) (q (ReplayFast.packedGroup 6 0x12742a4829507de139412682511e9a268a112c1971cd60c843b641e386ba0c6a0bec3f90bc6418c02990771e7105ce1ae831882cf05cc6b14165881a035e1368f410da21b4c777811b044a0462032c26d05310016002811f03da07bc06b801300ca15bc2b68a39130e2a144ac8f8d050e1b5c35580590976134426483c102ce05941488139133626c40a7817d05fe38d20b2c07519b60bfc708406583da01946dd81ef0026059c0b2844b001a078c1ae857107820ae417041e38632078c1e0422185e60882032c1ef01ae004c0328da914722f9c5698a850c6a0ce4560406583de07b44c380d706c215c41b0863d150a004c51c81a31f1a0a1c3688eeb00ca0f04189807505fe0de2032c1a30a7e004c16d83c90e261c0c1a689d7121e26c44ec833900ca273418889d2869b031409c834d00e90f261e283c306722bbc57f8a7280bb017419a437985fa33521b0c487130d075e31283e903ae37f2189c13913890bce17983790c950bce17882fd05fe341206bc0d7000908ee68b8eed05d6342a110c2f31a2904c66908ebf02e638ca06bc0d701c614b4098406980d2177a098c6250ae6176c2eb84c9099a185c30a823904760f641ed85890b29035e1b080130a1611542a981ed0ace035c098865f0c2d035e009850b0aa6159c2b1856903da035c1108fb707d2368c7c242218642142c4c38cd3180e0fa4133850d090a0c6c1e08a39130e14dc5428221050a04e436b80750d560bf418943c1957626ec5178a5f140229ec2f181d886c307bc002435f86a61102057c051088e02ba03ec1ef0a0201f2077c25d030640d4368819907ee097436886d31dde1a047f98ff71d1a0444027808d010e03ba00fc52d003d0b1e0f68531084d004e51c811f058e001400985a909ee2514564818114cd0b1e54282c7000a08cc56a431385fe05fa163c7a315810a260ec8a068443269c4cd89cd04d60792107c96503fa25aa0cec1490f0903ce07380f3098d043e34090cb021e0f240ce40ef81de140a07fc459022501f631589e107821664239401f8c420d6420e8dfd1f6e368c19a84b5003d0016002820f15a6088407f8ad51472299c207819700fa2a1207fca3915a6088453382891f92281a03ec1fd04da09542f18861018a087c2cf86d10da603fc77786c9042a01f408d4289950a065c2f1825503fa09b43ba86d10d9206243698861018a161c07f821484432a141368ad115a60a644e24005800a083e08f8944800b2a14568800515aa103c1298295140e083c4e281e914ce3c3c564840f052a0a24503420f881e094c14a826d156e1b447778eeb0232046c7dd804f0a263bac58185a9081e17940628a6715fe06645648185082e02c47d78b270cd22b041b086cb07ee1be2002c221150a3f245038a670c3e094c3ba820f0da62b24340835f000a2b0480e8a3884432a144e28ab70da23bbc30f8a6716ea036c56440b5816a0092032c065044209bc7e6428984de1ab414486190da1064e30f8192852f09842f181fd01da16342c786af0432062c0ab41e5a10e4072002c263000a13ec163419186a616ea040c1910101036e0f285c301b60c4c11785df1fda17fa140c5e12039064e4f082630dba0a5c24a823905023d240c985fe85030f4427d83f50bf60a042c4412f825a04bc364433780be0cda338c3fb070911ae23586d10ee912b613084ac808b011435b8f9c8ccb0d6411345ad8d2216b20ecc26b03fa076481a422d83fa08b232ac34f15ed194e19183a88c9739ec75582f91a2d19166d883971c99167685c816b0b3918ee6d1863a8863039c21846418c4e149e2e185270c81190e31390368c83170c14f447791a60d14534413d88ee04f215dc1ef057518f62ee8cd28c773edc1c24447888e19a231ac26f04d229b2314c33f0859186e134826d12450a7619f8a7680e301c414e46199e3214f2304c36b1f1d17de05b8fe88bd707b405b85ea8bdb08bc3ab45eb86b23f622e9c0b70a623f62212c3bd084911ce1ac82650aed0aee1e089e1057611ca0a4c2790bca05222e6c2cb0a7906e61a98fe883271664086416182ba0fd40dc81b7032605840a0810c8a7b3bac20b89e916060f847e0448f928e0cfc49b424584c6123a085c10b0489083e139820e88af115c29e42818c3e0a0214bc41d052d068e13681a28467188411945c580ae02f2034c48900d116f620b8e6e8b5b09443c8459f84da2ffa2bdc26121c10c4e30f83128acb2aac19f8ad88ab727fc19f8a088a5309ac1368910892714a42e282d512ed11066178441095e124a2aac26b04de09b448b454d80ae22ca2a5c7850d16190a1dac27b0596105c7778eeb0236028461787590a223adc1da431186ca105c165835109a23e5484d8311055e180c1328ee08627167c18944738c5611ca005c677001513de27b904486670b2c1a983328a7b3e241ef453784b228a229ac5d50761147e6dd90be8997105c3b8430f8a320c3a261c5ed1e7911061658fb5088112963a28b11036911061658417185e12943ac8440897f35c467b80c71a8912a605280a308e109062f383ff1fa103ae12080eb02c11296165872a8667105c19a83330dc20c7c2578f76891f16fc2e285d107ea17fa232c44b1f59118e66181b68887175c2bd4441a0a214f220fc4cb06310cee1f983bd06750de618182f71a010d7e29b84c2862f) (ReplayFast.packedGroup 6 0x2b120bec1070bca094c1f9826d081240d482c86d1215a044c7778eeb025e03c40768087085e046c3058397015613847ed4107845a03e207fc25304da10247778eeb085e182c1cb826d08123bbc08d842f037e14fc08340f984a6087c07c86d081df094c0fe817c800f28d426f83bd076e061424a80070ff603ba003c3f3081210ac29f89df03da0cf412983f3018a001c33f80fe830b28dc8198a3e800f094c77780f9000d041e775804f0bca1834305849b030a1b240838199040219f20c2c185030e0772003c26d081210bc003811a820f17940cc86c903fe041a120c01b07e609041878329812a2702187c01b07e60904129826d0812031455b86d10da60cc48568eef0d020cf407a80f101da10bc08d811310a2020c26381bf057707cc07242419342102415d8429085628ec19f8a35145a0edc0dc8a36812b09b404a4007809e0d2437f86671fca001a00dc0211236006c4a042378aaa42b407a894f069a244a101c1d5136a07de80e899c83ab0f2454080f51441067681a891082670c3c22040218266323c08f809b033a07dc0108133067a0ecc0ea82371daa080c7b58533065e107a0fbc19d023e04cc08e81f70b8202f41208e5b1cae36d41cb85d51cb1090609983b306523daa0eac2b1070e36a402141338266127408f819d017a106c7d7811d208609041dc834108d207544dc43b987e616a43024241833a127408f80bd08363ebc08e85a90266101c2b5860b0f16193c10f88dc8267272c084819d093a047c05e836508360eb47d784b502660ee4230413386ca04cc120449d893a272c4d982e11359127624e84a92096075433f8eeb07e912a624e811f11ba129e17088d2893b0fcc230c46115161a1408e8a0c88c3047c47b43ef83fa09a412a817d139506760ce811f07de10140e080bc87df0fbc24e89b5023e06741f7849d11be11846478a8e893b06740e0811d00c2093c1f7819d023e02f4202849d116a26641f9826b00f6323c4e7449d880a23b41f984610d0a323c50843ef87de07040ce43ef87de047c05e8405076e43643938681203a41244d043ef823e23bc86c87270d024074463419d87de0fcc0ce811d094e127420384a9136a27dc825904704f219fc19e83411dd614e453c44a983aa270224ec49d1521129e08e806107de047c45e88b511fa237c11688d4833b06741f78a80833b0fcc1f7811f017a04740ce849d03aa0b844d7449d93a21a14509419d823a01841f7811f117a067445a43ef823e0fbc24e8a8b080e129c80e867f0d023bac39390d908a210ac1de833d023a02f425484690ad614e2254c8b911b609e429c44a7823a018224ec11d0036018224ac26f0f5d0b8677d8afe833b23f446a819d05c106560ca84e2849b0404126447587ea2a0a148ceef0bc6046c097829088e72a540808a5684e709cc78781010ef62a4222cc40908560cf419f854d0bee26e20d0c727035603ca07cc3f3034209b407c812d033111560d083f304da102457d90ad0da21b4c7778681085e046c865804f01ce023404380f70162199c339444784c21a0477b8e3d0221110e165852082e713441658172839f073c54144419fee131c7f9443189520632213cb75120906a678c81a90dcd0fd65458aff149d0fa66e28ebd072e3ac21f3c5310bd506be19281e0835312dc1d8416ba17216740b581a9035d0f862ea844287b70ba474e43c984ba0fcc08843c18b5a2dd21d2c52f09a50de61f9849c862314b42bc421584a61024135903520c61b4c2bd8eef0d020c4421741c9880e252a074cef71bca41b423785e3006209dc0c180870d5e13a40e4857f01d100262c1835307c20022054c3f304ee10240d2905d0852013c05487271dee1c7410a436184a60f9a1a6c95108ea1df2079c3f304da102439280f30e4d0c4e268817281e73bbc34090ad085e046c0798e8c8623046c148c04f0862044207cc4091dde10bc08d8f3909ea03e414842bb9e9e2ada148c031098d07360ad81cc80c30184510427d89422bfc52a427584ea172a0e7c3b71501018608f8060839718ac15d4157877a18a2057c1cb039e04ac05740e981d2055a126c5b315fe1c2c1d24061849a22ec13e8061049a171420282530522233414a819311a10a4612983f304fa0184126826b0b8a101404e873711910936030827d13be1714202826b0622171451d809d04d6101480683b714690186463829104fa277c135824d07e60c4432684051356018405e4291918e0a444f1899503aa0c4a148c3f30d0a268213ec27d069a17144638345052227947aa826913b90d3613e834d1162233c45b807f1e0640d21a6c27d069a27945b48994869b0d14514826b0eea1b4477584a1069a0fc47aa8f6f017a07044d5434d94521dd43698681209626a2148c40505210c461f9825300f50a461a2825307e60a4a13ec29113ca278c1888313132a171413783f11ea20edc13e4311852227941f889e3116e0c44189cc8f13cd0c46137864c85230a442e28a3b191e10140cb826b147a0fc412a8f57076e28fc13ec255080a0a2c63c8b550da23bac23790270c1a16ac13e42918522233c46688b10622323c4684311a06a1b44775826b16aa13bc27483f118f21e64203860d215614742be84a70ebe15ec2cb42e191fa2bfc46a429194521dd4369868120962682128cf57076e2b1a126c345080e))) (q (ReplayFast.packedGroup 6 0x250a100c11f03da244413583f3000e3d0463c86d30b16183c0ffcfef070d07de488894b04a60a544a341ed823e2524003811f03da07dc0c981a5922208dc0d241f7800e047c1ac81cb129107b608f81ed1292094c003811f032616841ff855503ee40441a983f31d1a020c0728387070a0ac41b480b483ef001c08f81930aaa0fcc2e390c709ae123c21541ed800e02744a4419f800e3bdc0cf860e83c7098c2d084a5070d067e0cf8de483bb29f454d8425151d07662b589fd04e229620ebca7707762a0a04fc1e906a602dc07281a3013d075654090431505069608f891f12320d84490419f8b1630ca0cec26d0e0906662b28330830f101c1f98466816b020405a418586da4102099c13302c105f61fc8446827b175412240ef84da03ba099c5bf0c1102460cb800681030244040412d84e2086a074c62b056500de01b813c810f3bbc13d8ff308621b2203fc40907e610a43928eef0265013e50d891b146a28dc1268a3e806313440f1400988320b2c84d800880433c646e9401f83e22e9a003c087006214dc03f80070142013c01080b7003e10241f98625180e099c08d868b0d1e1a0435f81130222293c4d989f501d22a22018c07f000e02840278021016e007c229803080ff001c0278021016e061a018c409040619fc777811b04ce321c077401f809e007a010c04f150e001c010804f006202dc4958409014227d413b811b0d161a041018ef7025a26cc03f8184829310241f985f1085609dc3938681015d03be13d827713f902be4ef901d13ed021e0108f44809f0084211812504a6001c0508c17004224340108007009e02dc48d808704662444135892301de2522043c007016e008448d821f0da624444a581491245013e010890d0042001c48d80b7033a1b443698eeb0d024074488894712821284057837b129500c64d9892b081223742db904680171024129829504da0fcc856828b01e203b436886d3010e3ba2003c02108460494003800b02fa002c0278031030f007c54589b306b228844fa80f71506152c0a48a4e809f002c003804f02fb0d64083c52d1b463edc1c183850912075a027c0310016001c027818700421554129835909a2078c290814b059a0b3c7948347090e1bb42ec873d0c75013e0058031000e066412983f3020e143c0cf81a502fa26e41dd804f1385069655583bb159e13dc56d83ef14d9067e1f987fb134228b410a83bb147a13dc51b410793be265c506810713d5066601881878042244448d890d129617940ec8922811b1cbc327909c8063002c0f6803106ba174a018c00b000e0d641638531066a1d7439a400b80162a1c04680310016001c09689b3144227d40c38a890d7225ba0c3ca210c3e285c272896f03e608920c2c37b151104b64d98a2113ea2a2c10e8a4e821f3edc22b8758811b002c54380310016001c04680ff9abe1754790408d93660fcc0df8409018a2a2c046842b053a410c54180f79e1e293a06dcb75149d02363928eef1fee1c9c34083f304ba0f24865808d01ce021e77785e504f604bc22040318016007e010892a8017007c00589c6803f007c003800b1342021c1c089ac8017007c00583f3156e0cc4369833d0d023a3404182ba8017007c003800b0061013e7d385e90da100c6018804f00d71704565404f837e29a407c8ad8806328ec1c08a688017007c005800706e200c44d0804f2062357c4e185a9030226b2027c371006201ac1f980c5009e270c22c8725042617a44ed406b80d60dc40188087810e410c4e1408786620cfc4dc406b86e200c4637804f84a610244e5859f072e1a8a018c25307e606fc1368409018a115455b8331215a1b44369833f01e203b477786810d6e10bc08d8e8d009e021c26380b1025a04a40d5866b1ff6179432d854310ea01ac29d8b28803f001c010801f128e008448d8031121a02be0ce86d3122214a40cf89488063008448680211236093c1f980c5033a1b4436989110a523bac35d810f030642b4250808d010e03b44a580af083a1444018840505260cf42d090b4803f00844a3800b000e008448d83f3049e007c010890c803f008430d80211ede252400f80318b8e250a00fc3ff0bce10141dd8f53126e0cf42d0838521660e1c1ec83e5055e0b0a005c00707e6002c010821f0db21b3c578842d1286410c247400b86e21024214872f0c9e1c9c340826d034a088c55b85b1009e1f5c7718e8d0062039c07b80770015001e0038a81030e001c0c280db07e60ef41db80ff0d021a1c3bf839908121c9c215833d003e2a0c2a5817314fd05b650f8a23076a28aa06dc3f300422464496816d21061a0449987270c56436449780db0856114419e83bd1252134429081e305a20b4c0a589050dce121a06dc0db126906160038a810042001c0cc892b08120fcc0c280ff0d021a1c393877f08562a1c14e81cf07320ccc06d835e8333001c010818715020fcc1db80ff0cfe1a04393892b081210ac19e81991526152c8188a9c83330cf4204829d039e0ed48188a8a830f001c1f980211256102421487270d0206140ea89b4830b001c1f980211256102421487270d0203fe0ea81f680373bbc77583a11fed001e00d8241000e0ca412983f31346143c1de83b706b2267c22189a4800f001c04a84df030a05f450180c504da03fc1e7418594c609b40778ac7003e) (q (ReplayFast.packedGroup 6 0x2f486c8a8080ff00247a2405780ae001a03ec5c5000d01b6138829680d713442988b60809f07ac0ef400b849e090a004c007001207a41f380b71f92013c005809f08120fcc0368a8b00d60d4c0728fe901062a240e7867880d7001c04a806b151101b6003800903d202dc7e4804f0016027c20483f300da0b6c1a980e501063fa40e7842908120fcc39287270d02045c50c827302d901b604f840907e6002c003800903d20f9c04a842b0e4e1a0439282631f92013c0c7806d01a209ec86781870b5208e4540833b143209cc511852f169a14f416b813280d7063c20483f30856061c2f68726809f001c0048fc900162a2c027837101b9013e003800903d20f9c7e4818f0016027c20483f3012a07242158a8b0e4a1c9c0c38eef0bd208bc3ab8f7a8013002c04f840907e6013c035807d00fe033c00480c1000e013c035809f001601f403f80cf0012199406287250e4e03bc7778681203a3dec05785e304c205f413b812f0152289a03fc07d00d6013c005809f08120fcc06d807f08522a24046867f0ee63dcc6f283771501036e03e806b009e002c04f840907e6001c0f7803106263a9416580c10e4a1c9c777860f1ef501f6003800b03262a2c003807d00d6013c005809f08120fcc03f8429011a19fc540901d1441023677585cd00363eec549851913f101fe39287271dd617343408fbb015e146403f406b809e002c04f840907e6001c1b880e3011a01ac077842b1512098406d868b0d1e3bdc35585f513ea2a1c273854704ee20a477b8de50d023dcc1308a2102a625ba077c7251dde036e06d81d480d7064c03540e386e2013c06ec00b013e03dc0ea406b86a602740f1404f8016027c20483f3000e013c03580dd019e199404a842b01de1c9a06ec06b009e002c04f8409000e064c03e8a9114fe159419d8a2a80d7013c005809f00d60374071833d0a9603be77b839881c7105c13d840907e610ac0a487490e4a1c9c0508511164e1a047db80af06b212340ee8a2681bb181c027800b013e102406e8eeb08e903761f987250183073c214406b813e09ec027800b08120fcc003826300fa02542158149219e1d240358725014216a428884170a7a2c9c5a6852f05ae0dac7db80e302c1025614e8a8680d7001c03e804f0016027c20483f3018a10ac39287271dde3bac3408ff7015e01ac03fc27d1525013e005809f018a01fc14e8095009e1704545404f818a027c005807f053a10241f9842b0e4a3bbc0278f7b13ea20a40eb80a8812b10241f9842b0e4a3bbc2f4806b1fed01fe005807f150e023600580070cca2a2a03fc00b150e031404f800b009e10241f9835900fe17a433f86a90e4a1dcc215842914ee27d44b78a4f1512288417f82fd029e09240bd407f88120fcc03f81d7085101fe13d87250e4e3bbc775811b02323eec05084730a22368c7db84ac809f10241f980070326171c04e80ef009e0a7421587251dde04640358a9716ea2962035c40907e610ac39386810e4a3bac80a8db313be1f9c4fc83971db6045c07d80f100fd013e54e8a931e1e2952005c09f0016013c00381e9016e09b412983f300d6001c1f38fc90332030404a81bf018a1794046815701f2296a060c00707ce3f240cc809504a610241f98aa1067e429a04ac00707ce3f240df840907e6031456180950aca2274079842a812b0f9c0df840907e603142f28095011a10a41de8a30811b09b412981a0809f002c04f800703d202dc136825307e6013c035c35301ba0392027c00703d20f9c0e4804f033e1722027cad706620cfc554400b84a6027c2048091018a002c198804f00d6023426f810f02ee030408a800902f20edc8418a3682f3214406b8a0282ef282c5628295076e2b6c0048acc821f2b5c5619083147502362ad808d154e2b5c56183bd03a501ae04f804f0662002c136825308120fcc04880c506e201ac821810f05161b443698eef0d0210bc1488a3c821f09b4129810f0bc605dc06b8f4103561b4a0bbca05070227aa08ac87501ae2832087cacd070229aa035c091021e15942ad808d00d628ea046c409067e2aa441e80d680d709b4553808d02ee01aa087c25308120fcc0bf8aa715ae143c83783bb0da217a4565404f800e07bc0ce400b84da094c204811507e6001c062819306620cf40e5810f02f2143c856828b0da21b4c7778681023602840dc81a5009e002c80e8ac6834b069400d8aca834b2b8c07a8a4c82f3094c204856502f205fe19f829513fd05e612983f30a1e05e41de8ac282f32ac404a8a2c821f001c198833d0396064c131826d04a610247a685a107fe0a2c36883851dde1f44087409f823e24ac08f8007013e07a40f781a503260804003819304a60fcc2e081ed1222252413585e31e822d5463c90ad0da21b4c36b812f0d56251c483854709ce246c0a9c5e304160834357817902fe062402581530b2107b629483f3040642c20d2c11f000e027c0f481ef034a027c00381ef023e07b42479043013e001c0f781e9023e431c0fb41ed84a60fcc854894a83c7098c7a685a107fe0e1c1c282b106d202d4087409f823e027c49541c9831e078a04fc1ed013e0722100c2131291072600381ed1f92047c0e481ed07ce047c100409f87e6001c7e4811f013d08061f9848f055907b608f892b023e07b410082139282420c48d4203880a) (ReplayFast.packedGroup 6 0xebc66885d700fd010600980070066105c0cb80b701a606dc08b9023016a010c5b58faf0bae00d608f85c30996035a019c2cb06a63fa40c8831901a602bc0db4007800e00cc0c28353016a3fa2019c007006a105c04080130e8a0344020816b00fe0b5c1918033004a042c11085a2808312041d24007806a047c00980c5032e003401e81410082001c0728af7016e0e9403f80e10316030406d80cf02fa09dc03c4007848e047c20b801301b20d4c10e82d506460c9426982211f5e168c84a8223012e13940d481e1000e038c0bf818f050205da003c3f9000e01ba111c0130c3a18cc2ef4221875210042e88386843b105c1d88ec70bae05ac04ac0e1012a033a0dac15d004a06dc5b5804282b70c8c1f540eb86da408c07582310369045e1188f22800f001c29240d7802603143198487023605240ad811702a2045420780d6827f0ddc09f8f3103a9086e26a82a48433027c37c4007800e2452107c007041d001600380048027001c0094215800e100a031c00700c5084e0038bd08417001c83d4207800e2eba101c007186d08060038ba283ff001c38841f7800e207a0f7c00711ad07b600388be83d3001c4cd41e3800e28520efc00715a5077600388e083af001c47841d5800e0efa0e9c0070785073e003834a839b001c1e241cb800e27ba0e4c0071439070e0038a66837f001c52941b9800e29ca0d5c007155d069600388f88343001c560419f800e29ba0cec007151906660038a0e831f001c56f418b800e24e20c4c0071289061e00389248303001c498417f800e2a620bec00714f505ee00388ca82f3001c5124177800e29220b6c0071495059600389c482c3001c4db415b800e1f3a0abc007131d054e003896482a3001c4ae4149800e2422099c00712d5046e0038972822f001c4c84115800e264a087c007131903ee003898681f3001c45640f3800e27ea077c00715a1038e003895681c3001c55d40dd800e2b5206dc007157103460038aa4819f001c51740c1800e2802038c0711df102e618387850f3a2c0a057c47d1a7902ae1fe862d087502a6267862709660f44313824b0472175c2ed829f0b120f7204bc22f1fd502460038aef14ea292c0598ae0811f001c54280070246004c08f808f14922b9c4ab838114e5023e00381231472048c08f8091012e03140478fc9000e2ebc003829900f2243a047c11f0246025c06280a9000e065c5d78005018a02bc03cc3f904aa178c7d38f391f3e014c36886d30b1a163c27386bb025e1a047b980ed01e2082c3648079011e198c27e8637092e02ac28b81cc815f001c84183f9124a253432b873f0b1607fa054c007122a0fe47b7890f13a6266c3f18164812f001c09180130122025c5738aeb023e255c003826d0c4a004c5248a73030207f40808b750b521a3432c86c7186e086204bc0070246047c04b8ae5148e25541c08a70812f001c091811f0122025c522891d0cca269c1e08a1c812f024400386250246178c3328f21138a0a245334095800e420c5574091800e048c56a8123000e2b241708a66811b001c51c4071898601c2041c007134e275c19c89cc80ff0884179807f0c960bd4741407f8602422a02ecdbb00ba3ca203ec007119622fc4708901017223e203dcb87021901be0038a8480c3093c235405b800e281a02bc2db00dd00262068584800f002418b805b00ae001c4fa82e113d5016e004807c80af0234506800780b6031402b80070b8a01ec04b805b00ae01fc03080c5000e171404683f5149e1e1c2d986c7071225ba03dc0c5000e1714048805704f2101c2f2807f00c201ec12782950b721b4436986d90c9e3bac34086cf0c1a182c2af851d0a3616ac1f986011eae0e5c1c9838f215a045c827812f01e203b404280c9019a1ac418e850909721d343a186e30c7e10fc79b81c302a21abc21e820b040e11ea03dc00700ae0de4543807b013a2a2203dc07f00c2031404187270d024074540405b8012001c2e28057094e002446e405780fe0184057825b07e217bc2f1808d0012015c01c8091080a02a413580950eea180403d86d10da6193c29286bd1eae1a042c6858f10ea42b437580f101da082c04280cd01921b240c584f10e8e13f424b86b302b60b041e6839100b502be03f8061011a00241f980070b8a1014054826b015e02543378adb013a2b6204ac009012902be127826b080a0fcc046825081530234545409784f2178c2028f41204e403436985ab0b5e0e3c04b904f0a36027e77b868104c21bac6f2906d0356021423784b8812b23dc046c08d023a01fa046c009011a01847a2408d80fe323c03f809f049e002400385c5080a04741f9808d0bc602540578a091e8209ac36886d31eae1af485686c50d02163c2c6820b01e203b408b86af010a29a40c580a8815f00244794095811a178c1f98007023a093c00485c5080a025445d826b1e820a4c7ab86bd16aa42b436886d30b1e163410584e701e203b436286af08ee0624054c12d072e0a5a046c00703262b5c00480070b8a10141278193023a0fcc046826b1415027e03f8009000e171404f825907e604742028a8711ba0d144fa882908560384392872709d6139c36286811dee3b6c08b85f301e203b410580850b1a293c138812d052e16d408185a4813f001c0c98a88812b0fc41a282ac811b01ec47a408380ae)))) (q (q (ReplayFast.packedGroup 6 0x175c2d14117914e1a8c457411385b6074a088c2db039d043e16d82a682170b6c0e6410985b610f2004c2f90011041625e800881f30bec00440f585ee0022033c067001103ce1a1800881d70bd400440e985fe002206bc2ef001103461768008819f0bac00440bf85d20022057c2e500110296171800881470b7c004409d85ba002204cc3030011024e180800880fb0bf4004406189560182028c05100f902262a780ae810727c40ec402585e20022009c641001604948188007023e004c04980251f1a020c0f183f903d23e0c27680888107004c0128f8d023e024c20c85c3010602340c1811f01260a1c3688d9d0026001404c820303722f0470c408380263ebc04140998842022681980ee804b047c0498d9d002600140bf81bf023603cc0b08179004a07f471380d7013902060f9808103f1021e2df852280ff33cc67b854519f5019603f831b00110186186873880370c6404c800994ee0344091801b15560184032800901a10186068806504d6094c14586d11dde239405f806080cb27fc03280d1010e0eac554406587f20344043874f011209b40328f6f00f1022600d808901a2048449f408981a2048c03280d10e9e047449d88a101122da449e408987560342032c0cf126e021c03280c5011202f47d386d11dde2dd452d40898c860342043c01b1555019600d80d100ca048c475406581a20eac03288e91f9226fa032c0d10e9e23940328fc91379019647280cf1f920194485401b945a006c52d908301d60344170821f017a1b4c1838aa08037006c04380cf1279021e52d801b01d603441c0821f0f4602f4368844d1565006e00d8aa7082a034200dc26f0bca034406780f504a60a2c41e80e9126e1b44369840f1dba3bbc775801b1dee18343058ef5023219340308e8d0222145428980a501462aa404480e7010e41b4283858109d6112207ac8e501d7048c06840e98d020562067c12101a1006e0688eef07f22aa405f801b155502fe1fc8aa9078e034405f8121126d02fe06880bf075627fa030c6d30d02031474680cf0036064c555401b824209bc129862d003608a48088a2d203a2a8200dc26f04a618b41fe80610b420e141b280e5024602f414d80cf05163544368801b126d018613782530246033c1458f0d00c103961e890d281b717bc29f8415008901860308112819f033c4dc40098242048c313825311ca24dc00485270071019603289b881af096c2f1818302721ad205ad01d051a082204ec62501dd0166037824f0119011607780d703be01140e1806f011a09a40f2809d03410116062804501f6023404d80b502ca117c02c814303a1011607d80c503e20e8c04680b502ca01bc105804503ca139482281a0816b031405a40d783be02de00981d6816b036c0b24099813202dc05a80d71a19038e6f68de881c301e44c484ed12b5037e00580bc81b7022c0eb40cf81162392060c4ab2075025631888aa80fb127c804406987f63f42030c3f7154100ce08f81d6802b05e40ce908302fd002e005812108363ebc00a811b0266054c311810e802b002c090852b08363ebc08e8d9d023e00cc100801502f607940d240158016048408e811f1b3a106c7d7852b006608040308069002a277c0f2819880d3033c0f281aa80c307240f2819e802b019c0058f9306d60f8c34485a3023a3674297811f083604240a78b63196e339467581f103f20054074853f099a339c0a38d8319be15c4034403381e607740bc81bf02fa06740a7806701ea32da005c11d1b3a070408f85a90baa175c0908095001600cc842806101e606fc0be814f1c0501868428d9d01b6030403f8fef090d00ce08e811f0b52048404a85d70baa16fc20d810900660e9c03083231bf208fc03e83ea81b7421406d400b8b52046c0a88133041e054c08a8253001608ac36840db8386053c0828e03019d02560ee817b03da07bc08280f880fb0f4485f85a90b7e17542eb8061208217446ce807d027a100406d838680fb07c404d84f280c302842978327065e018403185730af206f40f8406183ba05ec0f681ef00c203e2019c5d5217e0f4409084c50ba2175c2df811d1b3a14bc08f807d027a17f40f881b10642374c019407d80fa018c1a8809502d6036e3a2848701f5036606c8cb31ada05bc6b340d981b232b40b88caa81b305d40b340d7816e0b9c68f40d380ea3ecc3bc8ce2816f026405a82fd05ca343a05ac30105fe0f6a04cc23b1dda0c0c1768e96812f08bc62f4093840e03cc13b81808103048c003407994762a1c5348079158603bc059901d04222b5c340858b0da63da482a89c680f32a1c51d8079128e02041c08aca810303bc2588ad70172170456c4079824203ba021c62d013101061379028806b25d44b0908312e100ce03180f8804b03cc0a781be800f023c0028417000e0d640198025006a0b5c020832f01ca05741b683e1075d01062ba85dd0aed00d61ac84171bfe0eb45dc836d06d602d40a08264804b13fc27c80250c060ec2012c41705aa0092019c00706b2105c297802507c206dc5a683b105ae0572012c27f0a4606f2003c4170102004c0cb800700660344020802501be06dc08b9023008601e423185051a7a08bc0a2831f207206d401a8fae80f302042418485070e05ac16b81b4808711f41d24025882e02040728dff01260b5c012836d01d6) (q (ReplayFast.packedGroup 6 0x2dc06e812700ca2dac1be80fb1fa5003e083809d0ace15440818089016e0374032874516d61da46688385025a003c0068fb70e6a0b64060804f01ea030a027c1b3045e013a04ec08901ba01945b58769025a003416c80f108c901be0378eae8113024406e847d0ac203c4282808909ba014c19b402582ca00940b281831a060274686418382ca02fc0758e72821b04340dd819482e30284329414f8ab2042208ec0d301b203240658ca7193a05c464f40b59af60264658405381ea139408d80ab002604cc0298a89144202d454040538346014c56d8a3d0f462b1208bc5a90bae175408b811d0035001600281fa800f053c0034181a1aa001a09cc139000d05fe338800681cb0394003406980d2001a04ac095000d05e630980068087010c00340a98152001a055c0ab000d02e605c800682ef195400341738c92001a0acc4d9000d055e39d8006829b0aac003414b83b6001a0a4c7ad000d04f61ad80068267191c003412f829a001a096d0bb000d048e7b4800682430af4003411b8822001a08ac413000d04461fd8006820f048c00341038c5e001a07dc631000d03d6090800681e70d5400340f18c5a001a077c627000d03b621d800681bb10e400340b7886e001a050c435000d02462198006811f0ff4003408d811a392407c8cf480c7018c003408d813203d4677408581d23afa037cdc31b2a056475c406d869e001a031c43902f1017607980de80b312cc00340338f421d0459040158236001e0038015011e075a003c013000d00c6396800d1ab900060888491000100ae75380d11d91001e02c801503ae0d6402e800507ce3594003803103ea374c2688063005500c60198149026604547878156800f00540eb8359000e00140a580310211017600a81d700b205cc1ac849307ce01b402e8dbb038a1d6428f406d802a075c1ac800501f604243a2802b03ea018e074845c80b300540eb8007000a02dc09e4033802a00ca022c351062900e604c8e52802b01bc0628f87002a037402c853f008a095403182850da63bdc34080db018a01b401c82e1204e155c2d785ab03ee2dc4836821b1bc901b60058188802b0164647805901b6031400980390a7e011412a8063050a1b44777801500da2dd40c4406d80b2036c06280130072061c048840d171602840834063841609b41358269039623fc0c3405980de02340e1805902ee031412982430da61a0477b86d10d8a03bc13481fd017a077c2f18de520da2da47b986eb025e1abc27380f101da0214031818d0ca211c42c981030b6a3c02031c6810dd602147b980ed01e23bdc6f2858f0b1a0fe42f186c503fa04b4036839d0b6a0e6c10c405980c6187c06280591e56082c14586d11dd6002c05e80dd15fe070a0bec4851a7905ee04c807d19e504f6319813c82f3038c0b6844501f23b020b6c09900123a2a071c0e31a45009607480af004a33fa0acc13700e9045e08b889e824f049c0ac8c4901322c520acc0e900fa2c7a093c1591631037e46388dd01be228c09388f7002605b2093c0df024e23d446e81d711461e8c47684b102db02f41c088d2824f037c45181d7024e23dc13d88dd210641fc4768b03017202f42d988d2824f037c451801311a623bc1c088dc824b36f41cb8ea881bf04840eb409186aa0d647c340418816010200ac53f008a0494093801502da05e40e4906f0da23bac0058aff0179005629f80450bde005429f80450bde049409380912106067c17080de824f049c3128dfd0bae00141ac831082ef004c10a402b9ba600ac67a40f381e601e20b5ce4f19fa002473141679a66002474840a3814603440048e768147344c0518d08814b02947504055894601520b2c1651cf234040688e7082cb059400480a51d29059668580a31a29058601280eb1a41057604981451bea3afa0accc430126316a0aacd21017e3a7a002c1230009054e00682d882a33694663816f1b59053e78c825e828f051c74280991d11051e07c80091d7d051607580e91d09050e76080931d6105060a08e871d6203ac691414182823a040748d08828300940048d1c821304247248e5701d633d209ec50b042639aa08dc01b0872016c08d80d101ae3b0208dcd131d46026475041139f8e015a03dc1bd00f5043e652807d194d042e6a58ca301323532071cd2901ea3422026c3270099016e6918d29019e344a026cf19035d00ae026802b0216038c2ee8009064a1cb40068735064e175c02d8357065a191405e410b809a00ac19382d7082e0c940718009021e042c2ee85db2176016e0f0848b00b5043e2ee8df51c9d042e31c8fae82130424074802519dd042667980091c8d00ae2ee802a809b013406880e38bba33f2026c5dd1ca900ae67e80e91cb500866678de7004202646f485dd1be500866c38ccf005601346f18de700420c2c6f08375021d00866678d87005601346f18da10092379c6f481ff1bc20c2403a81131c0e008402b865d1f461c543a1810b02120ddc2a380e31bde046c6f54113999e361c015804d1bc636840248de702261c5c330802100ad01360268cce821f042c361810e809b379c02680d08273039412f404d9be6175402682bf1bce37c41c98e010de6198409c80c520f200ac6c34139876202f208fc373165e1b0c085411b89b6046a02ac055042e0e2a08ecf19090d046e25781548233) (ReplayFast.packedGroup 6 0xafc0488107005e00f405e805300ad00f60c08df4805f003415f810700020e5401780bc801b041c006802f017a175c00e402f8bae0ec2006c02f001a0c8c7a18327007e041c01d80010142012c02a8059183e35dc03483a91d2600f425585db204a059c7148d9106ee085c46a403d8002019c0638d49007a37dc6c885db026e059a02cc1331be9015601d8b3301463422025c03f0546012a01fc02f001a00ec0008c691d423d0c19180691bea0152017c107000200fc6918ea1064e35fc6ae8e87005e016439a872d1c6a0c9476581c7093e01260958049017a005c6a880c700ee02c4263866d01fa058a02cc0011aba01562ed838d00aa015e2eb8ece80ab3b34255857d204a38d402a87bd00c205aa01fcd5d007e012e2ed8009009602441c6803b02ce0dcc0ea870f00e62ccc255800106460c9416b8d3101420ea469a849b0dce116c10b8cec8097000401383970bae34d201fc0011a12041c6c885db01be407c0b38067026e37da000c0011b8a01b46e3803f1b960264665403f800237140368ccb172a2e5c6e3800901a236e46de8df5006204442de4001809636e401f8dcb009636e402b8ccb0006052402c8ea5011e369c0ba805f1b9e2e742428d391a7a03346e885450001017e6e580030a8e01e202bc0571b9601f46e34057809600fc6dc404b820e332c01780eb05460cf402f8d3901be032c6db8d6101aa369c6c284791b8e01946968dd50dd236bc330804b02de015a02fc0cd01bd00fe19e811501da11fc0908ccb007e34e4066800680a70e7c1c98dc680a3346c662821719c500ce01982a904ae05bc5e7404f890a0f7a01cc11502f100de67081b6805303d449540258976041c0078037005201940128fef0042374c236802d01be00e402740259e320092027ce21019603346b580a71a7d00de00784bb00060094022803709760c24679807f0a8e33f467c80f102f901160018078805301b4007c02509760114192802919f6013c2a08cfd001e33e2027c04f0e8a0c9467d8327195e000c78c804d1ba633740e3895e8053000c083805d013200a2022c17b19ea024c72b40398932012c0898ede806f01b403240299cae03747314025897600e4036801a803f334c0a883971a4e38e40b78e14803b04947504003804a0d440148007018a03d407d84d1006e055c02c801f0a42019478c8fef000614c4197828300a2011400e811d010609840298f731f7e260a029c67f0d023bbc3698969050a109a00ec3d707aa00745da81a7040a0482022c02506a21484001832f09a201940ab80fb000e01145ce8d3680a303140f890c280070094268835100ca007c07d805902ae036c07a8007018a05342b98da3090a1d847be800303d6113a00fc007018a00941a8836f0a5a089c00f4003804a036c1a880030b4e09d40974037804a00a400380db00a22a2401b80fb0116094c4e48053171e282c0f5806a80a7130401b405181b62a24129803704da009407d805907da0a3a01bc0f501b62522014c003004f041c05e402581e6000c0148027004a055c6fa402781f6017c013814f012900a607d800300360194013c17302220a82003c10701bd000e0ab82c5020e000c00381ad0e8a37d407d85df002603cc0058116800f03cc07d811b01da04640324003858a03cc0298029027a0f440ab80fb01b6001c01b801b00ca15cc3a28e69056e0cbc013800300a203644b18969130602cc4c440518192032c087400380ea35e4069810b025204ec05a80c700ee1a5465c8003198900de09e82c501e6124c1e9805302ae046c08384cd1bea04240438036808f07ec0f38080805300a40158047017e03447564029805200ac0238e9901d20552023c0290056344468c80af02a900ae014804701ba00aa01bc559021a01ec0f84029806e00a4023c0dd1a5d00a601480dd006d00a601480091d9100de01482a302c202240048d18805300a401b8c71183211fc1644037806e00a40388085008e02b404d8745064e0c9439a803100460142023c0ad01361d14193832300d239a46fa8ebf1aa636647098d811da637240738129008e08342ae408580e203747474071806e01c40a28e7c80e300dc01480ad00e202140348df51d6603a40ae4071806e00a4038808580620212028ce131b023b4471b8ed31b32014477e815e80e30f4c01b8029015a01c4042c0851d6501c60388df4806f00a40568d071a4a11fc15a82b902220034038872c805302b40148d07164a348403e8d19006e34ac04dc1ad022a0c8c1bf40379a4201f468c8b25097602b401b816919921d1466b81710e6a008c09b8cba806f15f43a28cd71a4201f468c8cbb06ee00dc079810500f100a60608093013212ec0838ead01861cd40988e33064e0c946be87451d8638345a486a10d4a1a740168fa30e3e00a40cb809b1a9d030e04c80931d5a3184056811b0e8a38340ba80c302220d940ad40c38e8a38347348d4f064e35f40d68d97005204d476240c18976051a052c0a50182344c0578d1c818303a40688e9a814b3ac469180bf1d41028e0348df481133a140b08eac8073022405180d10071028e67880cf19ed0276071816d1d8203e4743409181463a1c0528d22811b045407640899cba33d406b8e50809f02347258e5d001233da007c00f01ba005423e8561012203c43b28504801f003c2fc80890122))) (q (q (ReplayFast.packedGroup 4 0x41c005802d0056001400b82d908963f840314005805a002c0158063020e0c941918115064e03cc39a8fef05420014007823d046a2c1c0238043006e038400c400f82220c12002c10705423fbc192832701e61cd41be800f009a00140238123012e18442328152801f0204010800f097d008608380811ba6008400788a51b1e0834732402d820e00ac005811500ca3fbc05e80030e6a0a8402e811102f2034c0ac85d50bb2262c4b485b300dd002e00680dd001a03ec2ea80f105aa0b5c3738107002600ac005805d00ca1d14069896902660144734803501be042c4c580c71742241a015c5dd001b00340528141005600b40178eb501d234a2017c09900fa3472016c0a5028200ac0a18d22805700c40a58df4801b0004006809d0056348c760802d1d82035c7508c690076026c2ef402d9a46035c7508c69020e00ec19384b502e235fc3a2873505b20c947088e351d9600b424c81c7009100ae0068001005600bc02d809901a23a8a017c02f013a00ec0b8809b0e8a1cd4243803d0132336c6998137197900f676b8e17026e366a017cb33013231f2015c00d013a041c000803d072e02f408d8faf1d4a2dac734802b035a00f41cb802e807b34d404c8ed8805f00bc04c8d3319b632f43cb813e805f3b5c70b8d551b36066c09f400d801a) (ReplayFast.packedGroup 3 0x16002800b00230454055400b80da002a002c029020e00145458013017a293c0778101000100160838a8901ea24ac00280b901ee02f2002ca891502420c5104003822a03d408380030022005405e8005002d004607780ff010200947334005820e01947f7801b1e32005405e84870baa007c0018033160e034c00280ab01be02dc03c854700462e742428cc1023a3cec008832a800b041c00d8f1900ca3fbc00a80bd000a000c08881790562056407a85d50bb205fc00b801f00f2034c1b385471ba6008c040804f0175005e4b48967043e41944834015800a0b2c007c5350271001601580050029002e06e800c800b)) (q (ReplayFast.packedGroup 2 0x2475d400787da068c12990410516009c3698681000e2b7400b8e8c800f068c129828b0da6252c4a48941081601042d585af0a4a139c1b180070b350006006800300020c2c0074001804e00542eb8000800f004c00340178192001a004c11f00110056185803080270f2c04f4001800200741ca80531d9d) (ReplayFast.packedGroup 1 0xf50002177400580028003002c006800106360014022800b0002003404680e50072004405480071d0200240bb802680133ac41f48d1d0b9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23482 : (runProg 6 (evenMask 217) (s23482,get4 s23482 0) p23482).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h38 h64 h76 h80 h92 h102 h103 h108 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u76 Z1449 76) 92) 124)
  have u90 := (R u124 (R u92 (R u76 Z1455 76) 92) 124)
  have u96 := (R u124 (R u92 (R u76 Z1458 76) 92) 124)
  have u84 := (R u124 (R u92 (R u76 Z1459 76) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s23482 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4436 u38 38) u90 90) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1261 29),Z5546,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6488 u24 24),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3207,Z7541,Z3207,Z3207⟩⟩,⟨⟨Z244,Z4654,Z244,Z244⟩,⟨(R u93 Z1595 93),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2552 113),Z6674,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3452,(R Z7747 u64 64),Z3452,Z3452⟩⟩,⟨⟨Z531,Z4896,Z531,Z531⟩,⟨Z1837,(R (R Z5968 u68 68) u75 75),Z1837,Z1837⟩,⟨Z2775,(R Z6840 u68 68),Z2775,Z2775⟩,Z3690⟩,⟨⟨Z1042,(R Z5381 u84 84),Z1042,Z1042⟩,⟨(R Z2183 u108 108),(R Z6216 u74 74),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2908 49),Z7158,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4506 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1469 29),(R (R (R (R Z5599 u38 38) u90 90) u96 96) u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2424 109),(R Z6567 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3292,(R Z7570 u24 24),Z3292,Z3292⟩⟩,⟨⟨Z300,Z4774,Z300,Z300⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5754 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R (R Z6719 u24 24) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3500,(R (R Z7781 u64 64) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5246 u90 90),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6008 u68 68),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2815,(R (R Z6864 u68 68) u108 108),Z2815,Z2815⟩,Z3741⟩,⟨⟨(R Z1118 u24 24),(R (R (R Z5434 u38 38) u90 90) u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2210,Z6362,Z2210,Z2210⟩,⟨(R u124 Z2984 124),(R (R Z7308 u24 24) u75 75),(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4556 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1493 93),(R Z5634 u90 90),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),(R Z6600 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,(R Z7629 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u103 Z346 103),Z4825,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1785,(R (R Z5797 u38 38) u102 102),Z1785,Z1785⟩,⟨Z2651,(R (R Z6766 u68 68) u75 75),Z2651,Z2651⟩,⟨Z3564,(R (R Z7822 u64 64) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z928,(R (R Z5278 u38 38) u102 102),Z928,Z928⟩,⟨Z2048,Z6052,Z2048,Z2048⟩,⟨Z2841,(R Z6970 u64 64),Z2841,Z2841⟩,Z3794⟩,⟨⟨Z1160,(R (R Z5474 u38 38) u102 102),Z1160,Z1160⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6403 u24 24),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z3030 124),(R Z7371 u75 75),(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4601 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5670 u91 91),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2517 113),(R Z6636 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3359,(R (R Z7670 u24 24) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z395,(R Z4854 u96 96),Z395,Z395⟩,⟨Z1821,Z5846,Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R Z6809 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3633⟩,⟨⟨Z960,(R (R (R Z5341 u84 84) u90 90) u96 96),Z960,Z960⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨Z2877,(R (R Z7067 u64 64) u75 75),Z2877,Z2877⟩,Z3848⟩,⟨⟨Z1197,(R Z5516 u90 90),Z1197,Z1197⟩,⟨(R u109 Z2322 109),(R Z6456 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R Z7502 u24 24),Z3105,Z3105⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4448 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1316,(R (R Z5555 u38 38) u102 102),Z1316,Z1316⟩,⟨(R u45 Z2386 45),Z6536,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3233 u64 64),(R Z7545 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z258 14),Z4671,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z5723 u38 38) u96 96) u102 102),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),(R Z6687 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3460,Z7754,Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5203 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1845,(R Z5980 u68 68),Z1845,Z1845⟩,⟨(R Z2783 u102 102),(R (R Z6847 u64 64) u68 68),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3718⟩,⟨⟨(R u29 Z1056 29),(R (R (R Z5388 u38 38) u84 84) u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z2187 u74 74),(R Z6244 u75 75),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2942,(R Z7207 u74 74),Z2942,Z2942⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1476 29),(R (R Z5606 u90 90) u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6574 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3298,(R Z7596 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z314,(R Z4789 u84 84),Z314,Z314⟩,⟨(R Z1735 u38 38),(R (R Z5759 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2603 113),(R (R Z6730 u64 64) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3508,(R Z7796 u64 64),Z3508,Z3508⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5258 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z2013 103),(R Z6015 u68 68),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2819 103),(R (R Z6873 u64 64) u68 68),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3761⟩,⟨⟨Z1133,(R Z5441 u90 90),Z1133,Z1133⟩,⟨Z2232,Z6378,Z2232,Z2232⟩,⟨Z2999,(R Z7323 u75 75),Z2999,Z2999⟩,(R Z4190 u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4568,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1497 93),(R Z5645 u90 90),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),Z6606,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3331,(R (R Z7645 u24 24) u108 108),Z3331,Z3331⟩⟩,⟨⟨Z357,(R Z4831 u90 90),Z357,Z357⟩,⟨Z1789,(R (R Z5802 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u124 Z2659 124),(R (R Z6774 u68 68) u75 75),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3589,(R (R Z7826 u64 64) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z5283 u38 38) u102 102),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6070,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7000 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3811⟩,⟨⟨(R Z1169 u24 24),(R (R Z5479 u38 38) u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u45 Z2300 45),Z6420,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3042,(R Z7383 u75 75),Z3042,Z3042⟩,(R (R (R Z4278 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4606 u38 38) u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u29 Z1554 29),(R (R (R Z5676 u38 38) u91 91) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),(R (R Z6650 u64 64) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3384,(R Z7680 u24 24),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z414 1),Z4866,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1825,Z5859,Z1825,Z1825⟩,⟨Z2743,(R Z6813 u68 68),Z2743,Z2743⟩,Z3641⟩,⟨⟨(R Z985 u84 84),(R (R (R (R Z5354 u38 38) u84 84) u91 91) u102 102),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 Z2116 109),Z6154,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2882,(R Z7094 u64 64),Z2882,Z2882⟩,Z3854⟩,⟨⟨Z1230,(R (R Z5521 u91 91) u96 96),Z1230,Z1230⟩,⟨(R u109 Z2326 109),(R Z6464 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7506 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,(R Z4380 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4466 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1330 u28 28),Z5568,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2409 109),(R Z6543 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3242,(R (R Z7551 u64 64) u108 108),Z3242,Z3242⟩⟩,⟨⟨Z276,Z4686,Z276,Z276⟩,⟨Z1659,(R Z5737 u96 96),Z1659,Z1659⟩,⟨Z2575,Z6696,Z2575,Z2575⟩,⟨Z3465,(R Z7767 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5226 u38 38) u102 102),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1865 u108 108),(R Z5994 u68 68),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2787,(R Z6851 u68 68),Z2787,Z2787⟩,Z3726⟩,⟨⟨(R u93 Z1076 93),(R Z5410 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2193,(R Z6272 u75 75),Z2193,Z2193⟩,⟨Z2965,(R (R Z7256 u64 64) u74 74),Z2965,Z2965⟩,(R (R Z3938 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4527 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1485 93),(R Z5613 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2470 80),Z6580,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u124 Z3307 124),(R Z7612 u108 108),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4800 u90 90),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1753,Z5770,Z1753,Z1753⟩,⟨(R u113 Z2613 113),(R Z6740 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3524,(R (R Z7802 u64 64) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5263 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z2024 103),(R Z6024 u68 68),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2823 103),(R (R Z6880 u64 64) u68 68),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3765⟩,⟨⟨Z1140,(R Z5449 u91 91),Z1140,Z1140⟩,⟨(R (R Z2239 u75 75) u108 108),Z6388,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3017,(R (R Z7333 u24 24) u75 75),Z3017,Z3017⟩,(R (R Z4218 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4593 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1502 29),(R (R Z5656 u91 91) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),Z6616,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3340,(R (R Z7653 u24 24) u108 108),Z3340,Z3340⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4837 u90 90),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1799,(R (R Z5807 u38 38) u102 102),Z1799,Z1799⟩,⟨(R u124 Z2671 124),(R Z6798 u68 68),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3614,Z7833,Z3614,Z3614⟩⟩,⟨⟨Z942,Z5297,Z942,Z942⟩,⟨(R u103 Z2062 103),Z6082,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2868,(R (R Z7021 u64 64) u108 108),Z2868,Z2868⟩,Z3823⟩,⟨⟨(R Z1173 u24 24),Z5493,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2314 109),Z6430,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R Z7394 u64 64) u75 75),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩,(R Z4298 u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4615 u38 38) u102 102),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1564 29),(R Z5698 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),Z6656,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3395,Z7733,Z3395,Z3395⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z4871 u38 38) u102 102),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1829,Z5935,Z1829,Z1829⟩,⟨(R Z2757 u38 38),(R (R Z6820 u24 24) u68 68),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3649⟩,⟨⟨Z993,(R (R Z5366 u84 84) u96 96),Z993,Z993⟩,⟨Z2136,(R Z6178 u74 74),Z2136,Z2136⟩,⟨Z2886,(R Z7112 u24 24),Z2886,Z2886⟩,Z3868⟩,⟨⟨(R (R Z1248 u84 84) u96 96),(R Z5531 u91 91),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R u45 Z2332 45),(R Z6472 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3180 u64 64),(R Z7510 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4486 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1381 u28 28),(R (R (R Z5587 u90 90) u91 91) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2420 109),Z6552,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,Z7559,Z3260,Z3260⟩⟩,⟨⟨(R Z296 u102 102),Z4692,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5745 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6711 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3493,Z7771,Z3493,Z3493⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5236 u90 90) u96 96),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z6002 u68 68) u108 108),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2796,(R Z6858 u68 68),Z2796,Z2796⟩,Z3733⟩,⟨⟨Z1105,Z5424,Z1105,Z1105⟩,⟨Z2203,Z6350,Z2203,Z2203⟩,⟨(R u124 Z2973 124),(R Z7278 u74 74),(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R Z3997 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4547 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1489 93),(R (R (R Z5620 u38 38) u90 90) u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2481 80),Z6588,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3319,Z7621,Z3319,Z3319⟩⟩,⟨⟨(R u103 Z341 103),(R Z4815 u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1761 u102 102),Z5779,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z6756 u68 68) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3531,Z7815,Z3531,Z3531⟩⟩,⟨⟨Z894,Z5272,Z894,Z894⟩,⟨(R u103 Z2028 103),Z6030,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2832 103),(R (R Z6931 u64 64) u75 75),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3773⟩,⟨⟨Z1145,(R (R Z5464 u38 38) u102 102),Z1145,Z1145⟩,⟨Z2244,(R Z6398 u64 64),Z2244,Z2244⟩,⟨(R Z3021 u60 60),(R (R Z7361 u64 64) u75 75),(R Z3021 u60 60),(R Z3021 u60 60)⟩,Z4228⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4597 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5662 u91 91) u96 96),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2513 113),(R Z6628 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3352,(R Z7665 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z388 80),(R Z4848 u91 91),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1815,(R (R Z5813 u38 38) u102 102),Z1815,Z1815⟩,⟨(R u49 Z2688 49),(R Z6804 u68 68),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3618,(R Z7842 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z954,Z5306,Z954,Z954⟩,⟨(R u103 Z2066 103),Z6120,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2873,(R (R Z7046 u74 74) u108 108),Z2873,Z2873⟩,Z3830⟩,⟨⟨Z1184,Z5502,Z1184,Z1184⟩,⟨(R u109 Z2318 109),Z6444,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7495,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩,Z4331⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4619 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1568 29),(R Z5710 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),Z6666,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3422,(R Z7741 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z524,Z4884,Z524,Z524⟩,⟨Z1833,(R Z5960 u68 68),Z1833,Z1833⟩,⟨Z2764,(R (R Z6824 u24 24) u68 68),Z2764,Z2764⟩,Z3663⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R (R (R Z5373 u38 38) u84 84) u102 102),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z2156,(R Z6200 u74 74),Z2156,Z2156⟩,⟨Z2891,(R Z7145 u108 108),Z2891,Z2891⟩,Z3876⟩,⟨⟨(R (R Z1252 u84 84) u96 96),(R Z5536 u96 96),(R (R Z1252 u84 84) u96 96),(R (R Z1252 u84 84) u96 96)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6480 u24 24),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3195,Z7531,Z3195,Z3195⟩,(R Z4432 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4442 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1299 93),(R (R Z5552 u38 38) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2382,(R (R Z6490 u24 24) u64 64),Z2382,Z2382⟩,⟨Z3208,Z7542,Z3208,Z3208⟩⟩,⟨⟨Z247,Z4656,Z247,Z247⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5719 u38 38) u96 96) u102 102),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u113 Z2553 113),Z6676,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3454,(R Z7748 u108 108),Z3454,Z3454⟩⟩,⟨⟨Z532,Z4903,Z532,Z532⟩,⟨Z1838,(R Z5974 u68 68),Z1838,Z1838⟩,⟨Z2778,(R (R Z6841 u68 68) u108 108),Z2778,Z2778⟩,Z3691⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5383 u38 38) u84 84) u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6220 u74 74),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u113 Z2921 113),Z7165,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4507 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1470 29),(R (R Z5602 u90 90) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2435,(R Z6568 u64 64),Z2435,Z2435⟩,⟨Z3293,(R (R Z7571 u24 24) u108 108),Z3293,Z3293⟩⟩,⟨⟨Z302,(R (R Z4775 u38 38) u102 102),Z302,Z302⟩,⟨Z1712,(R (R Z5755 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2590 49),(R Z6723 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3503,(R Z7786 u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R (R Z5249 u38 38) u91 91) u102 102),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u103 Z2004 103),(R Z6010 u68 68),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2816 103),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3756⟩,⟨⟨(R Z1119 u24 24),(R Z5436 u90 90),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2211,Z6366,Z2211,Z2211⟩,⟨(R u124 Z2986 124),(R Z7312 u75 75),(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4022⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4561,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1494 93),(R Z5636 u90 90),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2493 49),(R Z6602 u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3326,(R Z7631 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z347,(R (R Z4827 u90 90) u96 96),Z347,Z347⟩,⟨(R Z1786 u39 39),(R (R Z5798 u38 38) u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2652 u60 60),(R (R Z6770 u68 68) u75 75),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3566,(R Z7823 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z5279 u38 38) u102 102),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z2049,(R Z6054 u24 24),Z2049,Z2049⟩,⟨Z2843,(R Z6974 u24 24),Z2843,Z2843⟩,Z3799⟩,⟨⟨Z1161,(R (R Z5475 u38 38) u102 102),Z1161,Z1161⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6404 u24 24),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 Z3031 124),(R Z7375 u75 75),(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4252⟩⟩,⟨⟨⟨Z147,(R (R Z4602 u38 38) u102 102),Z147,Z147⟩,⟨(R u93 Z1535 93),(R (R (R Z5673 u38 38) u91 91) u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),(R Z6638 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3372,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z399 80),(R Z4857 u96 96),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1822,Z5849,Z1822,Z1822⟩,⟨Z2731,(R Z6810 u68 68),Z2731,Z2731⟩,Z3635⟩,⟨⟨Z962,(R (R (R (R Z5343 u38 38) u84 84) u90 90) u102 102),Z962,Z962⟩,⟨(R u45 Z2084 45),Z6146,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2879,Z7082,Z2879,Z2879⟩,Z3849⟩,⟨⟨Z1198,(R Z5517 u90 90),Z1198,Z1198⟩,⟨(R u109 Z2323 109),(R Z6458 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7503 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4349⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4450 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1317,(R (R Z5557 u38 38) u102 102),Z1317,Z1317⟩,⟨(R u45 Z2394 45),Z6538,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3234 u64 64),(R Z7546 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z261 14),Z4672,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5724 u38 38) u96 96) u102 102),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R Z6688 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3462,(R Z7758 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5212,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1847,(R (R Z5982 u24 24) u68 68),Z1847,Z1847⟩,⟨(R Z2784 u102 102),(R Z6848 u68 68),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3722⟩,⟨⟨(R u29 Z1057 29),(R (R (R Z5389 u38 38) u84 84) u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z6246 u24 24) u75 75),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2946,(R (R Z7214 u64 64) u74 74),Z2946,Z2946⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1477 29),(R (R Z5607 u90 90) u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6575 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u124 Z3301 124),(R Z7605 u108 108),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z317,(R (R (R Z4790 u38 38) u84 84) u102 102),Z317,Z317⟩,⟨Z1736,(R (R Z5760 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2604 113),(R Z6734 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3512,(R Z7797 u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z2016 103),(R Z6016 u68 68),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2820,(R Z6875 u68 68),Z2820,Z2820⟩,Z3762⟩,⟨⟨Z1134,(R Z5442 u90 90),Z1134,Z1134⟩,⟨(R Z2236 u108 108),Z6380,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3011,(R Z7324 u75 75),Z3011,Z3011⟩,Z4198⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4584,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1499 93),(R Z5646 u90 90),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),Z6608,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3335,(R Z7646 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z360,(R Z4833 u90 90),Z360,Z360⟩,⟨(R u103 Z1796 103),(R (R Z5803 u38 38) u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2662 124),(R (R (R Z6778 u64 64) u68 68) u75 75),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3591,(R (R Z7829 u64 64) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5284 u38 38) u102 102),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z2055 u39 39),Z6072,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7009 u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3813⟩,⟨⟨(R Z1170 u24 24),(R (R Z5480 u38 38) u102 102),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2309 45),(R Z6424 u108 108),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3051 u91 91),(R (R Z7387 u64 64) u75 75),(R Z3051 u91 91),(R Z3051 u91 91)⟩,(R (R (R Z4279 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4607 u38 38) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u29 Z1555 29),(R (R (R Z5678 u38 38) u91 91) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),(R (R Z6651 u64 64) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3385,(R (R Z7681 u24 24) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4867,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1826,Z5864,Z1826,Z1826⟩,⟨Z2745,(R Z6816 u68 68),Z2745,Z2745⟩,Z3642⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z5358 u84 84) u91 91),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u109 Z2121 109),Z6156,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2883,(R Z7095 u24 24),Z2883,Z2883⟩,Z3857⟩,⟨⟨Z1231,(R (R (R Z5523 u38 38) u91 91) u102 102),Z1231,Z1231⟩,⟨(R u109 Z2328 109),(R (R Z6466 u24 24) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7507 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R Z4386 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4471 u91 91) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1374,Z5571,Z1374,Z1374⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6544 u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3246,Z7552,Z3246,Z3246⟩⟩,⟨⟨Z285,Z4687,Z285,Z285⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5739 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6700 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,(R Z7768 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5228,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5996 u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2789,(R (R Z6855 u64 64) u68 68),Z2789,Z2789⟩,Z3727⟩,⟨⟨(R u93 Z1077 93),(R Z5411 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2197,(R Z6274 u75 75),Z2197,Z2197⟩,⟨(R Z2967 u60 60),(R (R Z7264 u64 64) u74 74),(R Z2967 u60 60),(R Z2967 u60 60)⟩,(R (R Z3939 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4528 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1486 93),(R Z5616 u90 90),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2471 80),Z6582,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3314 u96 96),(R Z7613 u108 108),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4804 u38 38) u102 102),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1754,Z5772,Z1754,Z1754⟩,⟨(R u113 Z2614 113),(R Z6742 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3525,Z7803,Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5266 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z2025 103),(R (R Z6026 u64 64) u68 68),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2827 103),(R (R Z6882 u64 64) u68 68),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3767⟩,⟨⟨Z1142,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1142,Z1142⟩,⟨(R (R Z2240 u75 75) u108 108),Z6392,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3018,(R (R Z7334 u24 24) u75 75),Z3018,Z3018⟩,(R (R Z4219 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4594 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5658 u91 91) u96 96),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2510 113),Z6620,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3341,(R Z7654 u24 24),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z381 80),(R (R (R Z4840 u38 38) u91 91) u102 102),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1800,(R (R Z5809 u38 38) u102 102),Z1800,Z1800⟩,⟨(R Z2677 u84 84),(R (R Z6799 u68 68) u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3615,Z7834,Z3615,Z3615⟩⟩,⟨⟨Z943,Z5302,Z943,Z943⟩,⟨(R u103 Z2063 103),Z6086,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2870,Z7022,Z2870,Z2870⟩,Z3825⟩,⟨⟨Z1180,Z5494,Z1180,Z1180⟩,⟨(R u109 Z2315 109),Z6432,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3083 124),(R Z7489 u24 24),(R u124 Z3083 124),(R u124 Z3083 124)⟩,(R Z4299 u84 84)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4616 u38 38) u102 102),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u29 Z1565 29),(R Z5700 u91 91),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),Z6658,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3412,(R Z7734 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4872 u38 38) u102 102),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1830,(R Z5954 u68 68),Z1830,Z1830⟩,⟨(R Z2758 u38 38),(R (R Z6821 u24 24) u68 68),(R Z2758 u38 38),(R Z2758 u38 38)⟩,Z3651⟩,⟨⟨Z999,(R (R Z5368 u84 84) u96 96),Z999,Z999⟩,⟨Z2150,(R Z6184 u74 74),Z2150,Z2150⟩,⟨Z2887,(R (R Z7117 u24 24) u64 64),Z2887,Z2887⟩,Z3873⟩,⟨⟨(R (R Z1249 u84 84) u96 96),(R Z5532 u96 96),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6474 u24 24),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3181 u64 64),(R (R Z7511 u24 24) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4487 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1382 u28 28),(R (R (R (R Z5589 u38 38) u90 90) u91 91) u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2421 109),Z6556,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3261,(R Z7560 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4702,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5748 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6712 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3495,(R Z7775 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R (R Z5238 u38 38) u90 90) u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z6003 u68 68) u108 108),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2802,(R Z6861 u68 68),Z2802,Z2802⟩,Z3735⟩,⟨⟨Z1114,Z5426,Z1114,Z1114⟩,⟨Z2205,Z6352,Z2205,Z2205⟩,⟨(R u124 Z2975 124),(R (R Z7282 u64 64) u74 74),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4003 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4551 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1490 93),(R (R (R Z5621 u38 38) u90 90) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2482 u108 108),Z6592,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3320,(R Z7622 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4817 u38 38) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1762,Z5781,Z1762,Z1762⟩,⟨Z2628,(R (R Z6759 u68 68) u74 74),Z2628,Z2628⟩,⟨Z3536,(R Z7816 u64 64),Z3536,Z3536⟩⟩,⟨⟨Z906,Z5273,Z906,Z906⟩,⟨(R u103 Z2029 103),Z6032,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2833 103),(R Z6947 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3774⟩,⟨⟨Z1146,Z5468,Z1146,Z1146⟩,⟨Z2247,(R Z6399 u64 64),Z2247,Z2247⟩,⟨(R Z3023 u60 60),(R Z7362 u75 75),(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4231⟩⟩,⟨⟨⟨Z113,(R (R Z4598 u38 38) u102 102),Z113,Z113⟩,⟨(R u29 Z1507 29),(R (R (R Z5663 u38 38) u91 91) u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),(R Z6630 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3353,(R (R Z7666 u24 24) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z389,(R Z4849 u96 96),Z389,Z389⟩,⟨Z1818,(R (R Z5816 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R (R Z6805 u64 64) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3619,Z7844,Z3619,Z3619⟩⟩,⟨⟨Z955,(R (R (R Z5318 u38 38) u84 84) u102 102),Z955,Z955⟩,⟨Z2073,(R Z6122 u24 24),Z2073,Z2073⟩,⟨Z2874,(R Z7055 u75 75),Z2874,Z2874⟩,Z3843⟩,⟨⟨Z1193,Z5508,Z1193,Z1193⟩,⟨(R u109 Z2319 109),(R Z6446 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7496,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩,(R (R Z4334 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4620 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1569 29),(R Z5712 u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2548,Z6668,Z2548,Z2548⟩,⟨Z3427,Z7742,Z3427,Z3427⟩⟩,⟨⟨Z525,Z4887,Z525,Z525⟩,⟨Z1834,(R (R Z5962 u68 68) u74 74),Z1834,Z1834⟩,⟨Z2769,(R (R Z6825 u24 24) u68 68),Z2769,Z2769⟩,Z3665⟩,⟨⟨(R Z1013 u28 28),(R Z5375 u84 84),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z2157,(R Z6204 u74 74),Z2157,Z2157⟩,⟨Z2892,Z7146,Z2892,Z2892⟩,Z3877⟩,⟨⟨(R (R Z1253 u84 84) u96 96),(R Z5537 u96 96),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R u109 Z2356 109),(R Z6482 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3201,(R Z7538 u64 64),Z3201,Z3201⟩,(R (R (R Z4433 u38 38) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4446 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1304 u90 90) u91 91),(R (R Z5553 u38 38) u102 102),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 Z2383 45),(R (R Z6492 u24 24) u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3209,Z7543,Z3209,Z3209⟩⟩,⟨⟨(R u14 Z249 14),Z4666,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z5720 u38 38) u96 96) u102 102),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2554 113),Z6680,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3456,(R Z7749 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z5197 u84 84) u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1839,(R Z5976 u68 68),Z1839,Z1839⟩,⟨(R Z2781 u102 102),(R Z6842 u68 68),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3708⟩,⟨⟨(R u29 Z1050 29),(R (R (R Z5384 u38 38) u84 84) u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z6232 u64 64) u74 74),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u113 Z2927 113),(R (R (R Z7187 u64 64) u74 74) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4511 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1472 29),(R (R Z5603 u90 90) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2456 u64 64),Z6570,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u124 Z3295 124),(R Z7572 u24 24),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z305,(R (R Z4786 u84 84) u90 90),Z305,Z305⟩,⟨(R Z1733 u38 38),(R (R Z5756 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2591 49),(R (R Z6724 u68 68) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3505,Z7789,Z3505,Z3505⟩⟩,⟨⟨(R (R u80 (R Z827 u78 78) 80) u96 96),(R Z5253 u91 91),(R (R u80 (R Z827 u78 78) 80) u96 96),(R (R u80 (R Z827 u78 78) 80) u96 96)⟩,⟨(R u103 Z2009 103),(R Z6012 u68 68),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2817,(R Z6869 u68 68),Z2817,Z2817⟩,Z3758⟩,⟨⟨(R Z1121 u24 24),(R Z5437 u90 90),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2212,Z6368,Z2212,Z2212⟩,⟨Z2989,(R Z7314 u75 75),Z2989,Z2989⟩,Z4027⟩⟩,⟨⟨⟨Z88,Z4564,Z88,Z88⟩,⟨(R u93 Z1495 93),(R Z5638 u90 90),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),(R Z6603 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3327,(R Z7632 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z353,(R Z4828 u90 90),Z353,Z353⟩,⟨(R Z1787 u39 39),(R (R Z5800 u38 38) u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2653 u60 60),(R (R Z6771 u68 68) u75 75),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3572,(R Z7824 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z5280 u38 38) u102 102),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z2050,(R Z6055 u24 24),Z2050,Z2050⟩,⟨Z2846,(R Z6976 u24 24),Z2846,Z2846⟩,Z3800⟩,⟨⟨Z1165,(R (R Z5476 u38 38) u102 102),Z1165,Z1165⟩,⟨(R (R Z2268 u12 12) u60 60),Z6412,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z3033 124),(R (R Z7376 u64 64) u75 75),(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨Z153,(R (R Z4603 u38 38) u102 102),Z153,Z153⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z5674 u38 38) u91 91) u102 102),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨Z2522,(R Z6640 u108 108),Z2522,Z2522⟩,⟨Z3373,(R Z7675 u24 24),Z3373,Z3373⟩⟩,⟨⟨(R Z402 u68 68),(R (R Z4859 u38 38) u102 102),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1823,Z5853,Z1823,Z1823⟩,⟨Z2734,(R (R Z6811 u68 68) u108 108),Z2734,Z2734⟩,Z3637⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R (R Z5347 u84 84) u90 90),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R u109 Z2110 109),Z6148,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2880,Z7087,Z2880,Z2880⟩,Z3850⟩,⟨⟨Z1199,(R Z5519 u90 90),Z1199,Z1199⟩,⟨(R u109 Z2324 109),(R Z6460 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7504 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4375 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4452 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1327,(R (R Z5558 u38 38) u102 102),Z1327,Z1327⟩,⟨(R u45 Z2395 45),Z6540,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3235 u64 64),(R Z7547 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z264 14),Z4676,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5733 u96 96),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2558 113),Z6692,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3463,Z7761,Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5213 u38 38) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1850,(R (R Z5984 u24 24) u68 68),Z1850,Z1850⟩,⟨(R Z2785 u102 102),(R (R Z6849 u68 68) u108 108),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3724⟩,⟨⟨Z1065,(R Z5398 u84 84),Z1065,Z1065⟩,⟨Z2189,(R Z6256 u75 75),Z2189,Z2189⟩,⟨Z2953,(R (R Z7226 u64 64) u74 74),Z2953,Z2953⟩,(R Z3911 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z5608 u38 38) u90 90) u102 102),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6576 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u124 Z3302 124),Z7606,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z321,(R Z4794 u84 84),Z321,Z321⟩,⟨(R Z1737 u38 38),Z5768,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2605 113),(R Z6735 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3517,(R Z7798 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5261 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z2021 103),(R Z6020 u68 68),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2821 103),(R Z6876 u68 68),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3763⟩,⟨⟨Z1135,(R (R (R Z5445 u38 38) u91 91) u102 102),Z1135,Z1135⟩,⟨(R (R Z2237 u75 75) u108 108),Z6382,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3012,(R Z7326 u75 75),Z3012,Z3012⟩,(R Z4202 u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4587,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1500,(R Z5649 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2507 113),Z6610,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3337,(R Z7650 u24 24),Z3337,Z3337⟩⟩,⟨⟨Z366,(R Z4834 u90 90),Z366,Z366⟩,⟨(R u103 Z1797 103),(R (R Z5805 u38 38) u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2665 124),(R Z6793 u68 68),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3594,(R (R Z7831 u64 64) u108 108),Z3594,Z3594⟩⟩,⟨⟨Z936,Z5293,Z936,Z936⟩,⟨(R Z2056 u38 38),Z6078,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7010,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3816⟩,⟨⟨(R Z1171 u24 24),Z5489,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6426,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u124 Z3079 124),(R Z7390 u75 75),(R u124 Z3079 124),(R u124 Z3079 124)⟩,(R Z4286 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4608 u38 38) u102 102),Z164,Z164⟩,⟨(R u29 Z1556 29),(R (R (R Z5679 u38 38) u91 91) u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3388,(R (R Z7684 u24 24) u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4869 u38 38) u102 102),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1827,Z5865,Z1827,Z1827⟩,⟨Z2749,(R (R Z6817 u64 64) u68 68),Z2749,Z2749⟩,Z3644⟩,⟨⟨(R Z988 u91 91),(R (R Z5363 u84 84) u96 96),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u109 Z2122 109),Z6160,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2884,Z7101,Z2884,Z2884⟩,Z3861⟩,⟨⟨Z1237,(R Z5526 u91 91),Z1237,Z1237⟩,⟨Z2329,(R (R Z6468 u24 24) u108 108),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7508 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R (R Z4387 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4478 u38 38) u91 91) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1376,Z5579,Z1376,Z1376⟩,⟨(R u109 Z2411 109),Z6548,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3258,Z7555,Z3258,Z3258⟩⟩,⟨⟨(R Z294 u78 78),Z4688,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5741 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R Z6707 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3488,(R Z7769 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z724,Z5230,Z724,Z724⟩,⟨(R Z1867 u68 68),(R Z5998 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2792,(R (R Z6856 u68 68) u108 108),Z2792,Z2792⟩,Z3729⟩,⟨⟨(R u93 Z1083 93),(R Z5418 u90 90),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2198,(R (R Z6290 u64 64) u75 75),Z2198,Z2198⟩,⟨(R Z2968 u60 60),(R Z7270 u74 74),(R Z2968 u60 60),(R Z2968 u60 60)⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4531 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1487 93),(R (R (R Z5618 u38 38) u90 90) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2476 80),Z6584,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3317,(R (R Z7617 u64 64) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u103 Z333 103),Z4806,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1759 u102 102),Z5773,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2615 113),(R (R Z6747 u64 64) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3527,(R Z7807 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5267 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z2026 103),(R (R Z6027 u64 64) u68 68),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2829 103),(R (R Z6883 u64 64) u68 68),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3769⟩,⟨⟨Z1143,(R Z5457 u96 96),Z1143,Z1143⟩,⟨(R Z2241 u75 75),Z6394,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3019,(R (R Z7335 u24 24) u75 75),Z3019,Z3019⟩,(R (R Z4220 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4595 u38 38) u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1504 29),(R (R Z5659 u91 91) u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),Z6624,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3347,(R (R Z7659 u24 24) u64 64),Z3347,Z3347⟩⟩,⟨⟨Z382,(R Z4842 u91 91),Z382,Z382⟩,⟨(R u103 Z1808 103),(R (R Z5810 u38 38) u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2682 49),(R Z6800 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3616,Z7835,Z3616,Z3616⟩⟩,⟨⟨Z944,Z5303,Z944,Z944⟩,⟨(R u103 Z2064 103),Z6114,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2871,(R Z7026 u64 64),Z2871,Z2871⟩,Z3826⟩,⟨⟨Z1181,Z5499,Z1181,Z1181⟩,⟨(R u109 Z2316 109),Z6436,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7493,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩,Z4314⟩⟩,⟨⟨⟨Z194,(R (R Z4617 u38 38) u102 102),Z194,Z194⟩,⟨(R u29 Z1566 29),(R Z5701 u91 91),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z6660,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3413,Z7735,Z3413,Z3413⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4874 u38 38) u102 102),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1831,(R Z5956 u68 68),Z1831,Z1831⟩,⟨(R Z2760 u38 38),(R (R (R Z6822 u24 24) u68 68) u108 108),(R Z2760 u38 38),(R Z2760 u38 38)⟩,Z3656⟩,⟨⟨Z1005,(R (R Z5371 u84 84) u96 96),Z1005,Z1005⟩,⟨Z2151,(R (R Z6186 u24 24) u74 74),Z2151,Z2151⟩,⟨Z2889,(R Z7130 u108 108),Z2889,Z2889⟩,Z3874⟩,⟨⟨(R Z1250 u84 84),(R (R (R Z5533 u38 38) u96 96) u102 102),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u45 Z2335 45),(R Z6476 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3182 u64 64),Z7523,(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (R Z4422 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4491 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1383 u28 28),(R (R Z5593 u90 90) u91 91),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6560,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3263,(R Z7563 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4717,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5749 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6717 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3496,(R Z7776 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R Z776 u75 75),(R Z5242 u90 90),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z6004 u68 68) u108 108),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2805,(R (R Z6862 u64 64) u68 68),Z2805,Z2805⟩,Z3738⟩,⟨⟨(R Z1116 u24 24),(R (R Z5432 u90 90) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2208,(R Z6354 u24 24),Z2208,Z2208⟩,⟨Z2978,(R Z7285 u74 74),Z2978,Z2978⟩,(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4553 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1491 93),(R (R (R Z5623 u38 38) u90 90) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),(R Z6598 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3321,Z7625,Z3321,Z3321⟩⟩,⟨⟨(R u103 Z344 103),Z4819,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1763 u102 102),Z5788,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2647,(R (R (R Z6763 u64 64) u68 68) u74 74),Z2647,Z2647⟩,⟨Z3538,(R Z7817 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z907,Z5275,Z907,Z907⟩,⟨Z2030,(R Z6034 u74 74),Z2030,Z2030⟩,⟨Z2835,Z6951,Z2835,Z2835⟩,Z3783⟩,⟨⟨Z1147,Z5469,Z1147,Z1147⟩,⟨Z2253,(R Z6400 u64 64),Z2253,Z2253⟩,⟨(R u124 Z3026 124),(R (R Z7369 u64 64) u75 75),(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4599 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5666 u91 91),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2515 113),(R Z6632 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3355,(R (R Z7667 u24 24) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z393 80),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1819,Z5843,Z1819,Z1819⟩,⟨(R u113 Z2713 113),(R (R Z6806 u24 24) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3620,Z7846,Z3620,Z3620⟩⟩,⟨⟨Z957,(R Z5335 u84 84),Z957,Z957⟩,⟨Z2075,(R Z6124 u24 24),Z2075,Z2075⟩,⟨Z2875,(R Z7059 u75 75),Z2875,Z2875⟩,Z3845⟩,⟨⟨Z1195,(R (R Z5509 u90 90) u91 91),Z1195,Z1195⟩,⟨(R u109 Z2320 109),(R Z6448 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7499,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩,(R (R Z4335 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4651,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1593 93),(R Z5713 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),(R Z6670 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3430,Z7743,Z3430,Z3430⟩⟩,⟨⟨Z528,Z4888,Z528,Z528⟩,⟨Z1835,(R (R Z5964 u68 68) u74 74),Z1835,Z1835⟩,⟨Z2771,(R (R (R Z6828 u24 24) u64 64) u68 68),Z2771,Z2771⟩,Z3668⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z5376 u84 84),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z2170,(R Z6212 u74 74),Z2170,Z2170⟩,⟨(R u49 Z2895 49),(R Z7153 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3878⟩,⟨⟨(R u29 Z1255 29),(R Z5541 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2358 109),(R Z6484 u24 24),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3205,(R Z7539 u108 108),Z3205,Z3205⟩,(R (R (R Z4434 u38 38) u90 90) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4447 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1315,(R (R Z5554 u38 38) u102 102),Z1315,Z1315⟩,⟨(R u45 Z2385 45),Z6534,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,Z7544,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z255 14),Z4667,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z5721 u38 38) u96 96) u102 102),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6686 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3458,(R (R Z7753 u64 64) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z5199 u38 38) u84 84) u102 102),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1840,(R Z5978 u68 68),Z1840,Z1840⟩,⟨Z2782,(R Z6843 u68 68),Z2782,Z2782⟩,Z3716⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z5385 u38 38) u84 84) u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6238 u75 75),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z7203 u24 24) u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3883⟩⟩,⟨⟨⟨Z35,(R Z4516 u96 96),Z35,Z35⟩,⟨(R u29 Z1474 29),(R (R Z5604 u90 90) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2457 u16 16),Z6572,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u124 Z3296 124),(R (R Z7577 u24 24) u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z308,(R (R Z4788 u84 84) u96 96),Z308,Z308⟩,⟨(R Z1734 u38 38),(R (R Z5757 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2602 113),(R Z6725 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3506,(R Z7790 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z830,(R Z5257 u91 91),Z830,Z830⟩,⟨(R u103 Z2010 103),(R Z6014 u68 68),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2818,(R Z6872 u68 68),Z2818,Z2818⟩,Z3759⟩,⟨⟨Z1124,(R Z5438 u90 90),Z1124,Z1124⟩,⟨Z2229,(R Z6374 u108 108),Z2229,Z2229⟩,⟨(R Z2997 u90 90),(R (R Z7319 u64 64) u75 75),(R Z2997 u90 90),(R Z2997 u90 90)⟩,Z4043⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4566,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1496 93),(R Z5643 u90 90),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2502 49),(R Z6604 u108 108),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3328,(R Z7644 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z354,(R (R (R Z4829 u38 38) u90 90) u102 102),Z354,Z354⟩,⟨(R Z1788 u39 39),(R (R Z5801 u38 38) u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2654 u60 60),(R (R Z6773 u68 68) u75 75),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3575,(R Z7825 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5281 u38 38) u102 102),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z2052 u38 38) u39 39),Z6068,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2852,(R (R Z6981 u24 24) u64 64),Z2852,Z2852⟩,Z3810⟩,⟨⟨Z1167,(R (R Z5477 u38 38) u102 102),Z1167,Z1167⟩,⟨(R u45 Z2297 45),Z6416,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3037,(R (R (R Z7382 u64 64) u75 75) u108 108),Z3037,Z3037⟩,(R Z4275 u84 84)⟩⟩,⟨⟨⟨Z160,(R (R Z4604 u38 38) u102 102),Z160,Z160⟩,⟨Z1553,(R (R (R Z5675 u38 38) u91 91) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2523 49),(R Z6643 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3382,(R (R Z7677 u24 24) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z408 1),Z4861,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1824,Z5855,Z1824,Z1824⟩,⟨Z2736,(R Z6812 u68 68),Z2736,Z2736⟩,Z3639⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R (R Z5352 u84 84) u91 91) u96 96),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R u109 Z2115 109),Z6150,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2881,Z7089,Z2881,Z2881⟩,Z3852⟩,⟨⟨Z1200,(R Z5520 u90 90),Z1200,Z1200⟩,⟨(R u109 Z2325 109),(R Z6462 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7505 u24 24) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4377 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4462 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1329 u28 28),Z5567,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2398 45),(R Z6542 u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,(R Z7550 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R Z270 u38 38),Z4679,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5734 u96 96),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2574,Z6694,Z2574,Z2574⟩,⟨Z3464,(R Z7762 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5217,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1856,(R Z5992 u68 68),Z1856,Z1856⟩,⟨(R Z2786 u102 102),(R Z6850 u68 68),(R Z2786 u102 102),(R Z2786 u102 102)⟩,Z3725⟩,⟨⟨(R u93 Z1070 93),(R Z5403 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2192,(R Z6270 u75 75),Z2192,Z2192⟩,⟨Z2964,(R (R Z7232 u24 24) u74 74),Z2964,Z2964⟩,(R Z3927 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1484 93),(R Z5612 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6578,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3304,(R Z7611 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R Z322 u39 39),(R Z4798 u84 84),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1752,Z5769,Z1752,Z1752⟩,⟨(R u113 Z2612 113),(R (R Z6736 u24 24) u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3521,(R Z7801 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5262 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z2022 103),(R Z6022 u68 68),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2822,(R (R Z6877 u64 64) u68 68),Z2822,Z2822⟩,Z3764⟩,⟨⟨Z1137,(R Z5447 u91 91),Z1137,Z1137⟩,⟨(R (R Z2238 u75 75) u108 108),Z6386,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3016,(R (R Z7331 u64 64) u75 75),Z3016,Z3016⟩,(R Z4206 u91 91)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4588,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1501 29),(R (R (R (R Z5654 u38 38) u91 91) u96 96) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),Z6612,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,(R (R Z7651 u24 24) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4836 u90 90),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u103 Z1798 103),(R (R Z5806 u38 38) u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u124 Z2668 124),(R (R Z6794 u24 24) u68 68),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3613,(R (R Z7832 u64 64) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z941,Z5294,Z941,Z941⟩,⟨(R u103 Z2061 103),Z6080,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2867,(R Z7017 u108 108),Z2867,Z2867⟩,Z3818⟩,⟨⟨(R Z1172 u24 24),Z5490,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2313 109),Z6428,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3080 124),(R (R Z7391 u64 64) u75 75),(R u124 Z3080 124),(R u124 Z3080 124)⟩,(R Z4293 u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4614 u38 38) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u29 Z1557 29),(R Z5688 u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),Z6654,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3390,(R (R Z7687 u24 24) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4870 u38 38) u102 102),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1828,Z5868,Z1828,Z1828⟩,⟨Z2752,(R (R Z6819 u24 24) u68 68),Z2752,Z2752⟩,Z3647⟩,⟨⟨Z992,(R (R (R (R Z5364 u38 38) u84 84) u96 96) u102 102),Z992,Z992⟩,⟨Z2133,Z6164,Z2133,Z2133⟩,⟨Z2885,(R Z7110 u24 24),Z2885,Z2885⟩,Z3866⟩,⟨⟨Z1243,(R Z5527 u91 91),Z1243,Z1243⟩,⟨(R u45 Z2330 45),(R Z6470 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,(R Z7509 u24 24),Z3158,Z3158⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4479 u38 38) u91 91) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1380,Z5580,Z1380,Z1380⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6550,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3259,(R Z7556 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4691,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5742 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),(R Z6708 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3489,Z7770,Z3489,Z3489⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5234,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6000 u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2794,(R Z6857 u68 68),Z2794,Z2794⟩,Z3732⟩,⟨⟨Z1095,(R (R Z5422 u38 38) u102 102),Z1095,Z1095⟩,⟨Z2199,(R (R Z6292 u64 64) u75 75),Z2199,Z2199⟩,⟨(R Z2970 u60 60),(R (R Z7273 u74 74) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z3951⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4532 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1488 93),(R (R (R Z5619 u38 38) u90 90) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2477 80),Z6586,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3318,Z7618,Z3318,Z3318⟩⟩,⟨⟨(R u103 Z336 103),(R Z4813 u90 90),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1760 u102 102),Z5777,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2616 113),(R (R Z6751 u68 68) u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3528,Z7810,Z3528,Z3528⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5268 u38 38) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z2027 103),(R (R Z6028 u64 64) u68 68),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2830 103),(R Z6889 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3771⟩,⟨⟨Z1144,(R Z5459 u96 96),Z1144,Z1144⟩,⟨Z2243,Z6396,Z2243,Z2243⟩,⟨(R Z3020 u60 60),(R (R (R Z7342 u24 24) u64 64) u75 75),(R Z3020 u60 60),(R Z3020 u60 60)⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4596 u38 38) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1505 29),(R (R Z5661 u91 91) u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),(R Z6627 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3351,(R (R Z7660 u24 24) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z387 80),(R Z4844 u91 91),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u103 Z1809 103),(R (R Z5812 u38 38) u102 102),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2687 49),(R Z6801 u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3617,(R Z7841 u64 64),Z3617,Z3617⟩⟩,⟨⟨Z953,Z5305,Z953,Z953⟩,⟨(R u103 Z2065 103),Z6118,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2872,Z7029,Z2872,Z2872⟩,Z3829⟩,⟨⟨Z1183,Z5501,Z1183,Z1183⟩,⟨(R u109 Z2317 109),Z6440,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7494 u108 108),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩,(R Z4317 u90 90)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4618 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1567 29),(R (R (R Z5708 u38 38) u96 96) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),Z6664,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3417,(R Z7740 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4875 u38 38) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1832,(R Z5958 u68 68),Z1832,Z1832⟩,⟨Z2762,(R (R Z6823 u24 24) u68 68),Z2762,Z2762⟩,Z3661⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R (R Z5372 u84 84) u96 96),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z2152,(R (R Z6188 u24 24) u74 74),Z2152,Z2152⟩,⟨Z2890,(R Z7136 u64 64),Z2890,Z2890⟩,Z3875⟩,⟨⟨(R Z1251 u96 96),(R Z5535 u96 96),(R Z1251 u96 96),(R Z1251 u96 96)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6478 u24 24),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3183,(R Z7530 u64 64),Z3183,Z3183⟩,(R (R Z4427 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4493 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1468 29),(R (R Z5598 u90 90) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6566 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u124 Z3291 124),(R Z7566 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4768 u84 84),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5752 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6718 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3498,(R Z7777 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z5243 u90 90),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6006 u68 68),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2810 u39 39),(R (R Z6863 u68 68) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3739⟩,⟨⟨(R Z1117 u24 24),(R Z5433 u90 90),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2209,(R Z6356 u24 24),Z2209,Z2209⟩,⟨(R u124 Z2983 124),(R Z7307 u75 75),(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R (R Z4015 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4555 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1492 93),(R (R (R Z5624 u38 38) u90 90) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2491 49),(R Z6599 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3323,(R Z7626 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u103 Z345 103),Z4821,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1765,(R (R Z5796 u38 38) u102 102),Z1765,Z1765⟩,⟨(R Z2649 u60 60),(R (R Z6765 u68 68) u75 75),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3540,(R Z7818 u108 108),Z3540,Z3540⟩⟩,⟨⟨Z908,Z5276,Z908,Z908⟩,⟨Z2047,Z6046,Z2047,Z2047⟩,⟨Z2840,(R Z6959 u24 24),Z2840,Z2840⟩,Z3793⟩,⟨⟨Z1148,Z5471,Z1148,Z1148⟩,⟨(R (R Z2265 u12 12) u60 60),(R Z6402 u24 24),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 Z3028 124),(R (R Z7370 u75 75) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4600 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1509 29),(R Z5667 u91 91),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),(R Z6634 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,(R (R Z7669 u24 24) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u80 Z394 80),(R Z4852 u96 96),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1820,Z5845,Z1820,Z1820⟩,⟨(R u113 Z2714 113),(R Z6808 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3632,(R Z7848 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z959,(R Z5336 u84 84),Z959,Z959⟩,⟨(R Z2082 u102 102),Z6132,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2876,(R Z7060 u75 75),Z2876,Z2876⟩,Z3847⟩,⟨⟨Z1196,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1196,Z1196⟩,⟨(R u109 Z2321 109),(R Z6454 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7500 u64 64),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩,(R (R Z4336 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4652,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1594 93),(R Z5716 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),(R Z6672 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3451,Z7746,Z3451,Z3451⟩⟩,⟨⟨Z529,Z4890,Z529,Z529⟩,⟨Z1836,(R (R Z5966 u68 68) u75 75),Z1836,Z1836⟩,⟨Z2773,(R Z6839 u68 68),Z2773,Z2773⟩,Z3689⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z5380 u84 84),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z2179,(R Z6214 u74 74),Z2179,Z2179⟩,⟨(R u49 Z2902 49),(R (R Z7157 u64 64) u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3879⟩,⟨⟨(R u29 Z1260 29),(R (R Z5542 u38 38) u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2361 109),(R Z6486 u24 24),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3206,Z7540,Z3206,Z3206⟩,(R (R (R Z4435 u38 38) u90 90) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23482 ok23482)
