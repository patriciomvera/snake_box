import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s16061 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144024264971190324) (lf 57349) (lf 57349)) (lf 131403384971431) (lf 12986944728738600452128) (lf 1144009971319988270)) (node (node (lf 25840603766799) (lf 7674521149379438624776) (lf 25840603766799) (lf 25840603766799)) (lf 35737953542185) (lf 2089087) (lf 7084333429808762830864)) (node (node (lf 7896026202252887867526) (lf 91263223513120) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 98531217821732469624815622) (lf 3522869) (lf 7896071238244798824472)) (node (lf 8486285992611741450374) (lf 123709085556881) (lf 3449251) (lf 9371810772940340330536))) (node (node (node (lf 4630814725) (lf 1144014369366638646) (lf 4630814725) (lf 4630814725)) (lf 35737416605713) (lf 7047258149) (lf 963877535526600768)) (node (node (lf 783713206245908614) (lf 7674593206973476683784) (lf 783713206245908614) (lf 783713206245908614)) (lf 4362575925) (lf 3514795) (lf 7896071233846752313360)) (node (node (lf 18144022421519) (lf 108858631045152) (lf 18144022421519) (lf 18144022421519)) (lf 12101424440460528091144) (lf 3195205) (lf 7084324430306089467934)) (node (lf 57728186064937) (lf 65426780905495) (lf 864770297789153296) (lf 1008900880973856812))) (node (node (node (lf 13355835527) (lf 9371909865326282195008) (lf 13355835527) (lf 13355835527)) (lf 864788446912544912) (lf 1925323) (lf 117653516222531)) (node (node (lf 114910844559497) (lf 78073244680206) (lf 114910844559497) (lf 114910844559497)) (lf 12953575583) (lf 3522841) (lf 7526983234382605828120)) (node (node (lf 53330676293663) (lf 7674728330355460833316) (lf 53330676293663) (lf 53330676293663)) (lf 12249052440094493458500) (lf 3375445) (lf 7896026205547059920926)) (node (lf 11745452171) (lf 761931) (lf 918817891968114712) (lf 8265105209906579554348))) (node (node (node (lf 900803498022609030) (lf 107756703186971) (lf 900803498022609030) (lf 900803498022609030)) (lf 34638307581975) (lf 139654017663150) (lf 7084261372214724771856)) (node (node (lf 84022336846697872777953286) (lf 8781442895090918227990) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 565315) (lf 3391789) (lf 7379481339386699038744)) (node (node (lf 11544076450) (lf 891820483057057848) (lf 11544076450) (lf 11544076450)) (lf 6510223437) (lf 3375457) (lf 1008893184392724510)) (node (lf 1433647) (lf 778327) (lf 1144003926154002462) (lf 7896071250339426730030)))) (node (node (node (node (lf 1138823) (lf 1144031961552699444) (lf 1138823) (lf 1138823)) (lf 8781505959783715651726) (lf 942181) (lf 864791188510081078)) (node (node (lf 3154239495) (lf 74770549047304) (lf 3154239495) (lf 3154239495)) (lf 499755) (lf 17114710206) (lf 9371729694952907980816)) (node (node (lf 31338296188951) (lf 882802288551657504) (lf 31338296188951) (lf 31338296188951)) (lf 8486466154191170060422) (lf 3473719) (lf 900803493995544600)) (node (lf 22542605918217) (lf 123159329702032) (lf 3359103) (lf 8265060171711282511912))) (node (node (node (lf 2617319431) (lf 7527172407557188288576) (lf 2617319431) (lf 2617319431)) (lf 4362477585) (lf 7047274535) (lf 1144019869408149568)) (node (node (lf 44531361898505) (lf 8781442887394336833544) (lf 44531361898505) (lf 44531361898505)) (lf 4362592311) (lf 3293449) (lf 7896107262643771342864)) (node (node (lf 86441664369572614550798350) (lf 114357128790048) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 114912455614601) (lf 3457353) (lf 7084333437505344225310)) (node (lf 92919941079177) (lf 14967038151) (lf 79170474893328) (lf 7379562415175108132908))) (node (node (node (lf 1122313) (lf 9371954905720602493000) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 1925293) (lf 1144031961552699459)) (node (node (lf 1466515) (lf 7674638246268285353998) (lf 1466515) (lf 1466515)) (lf 17114325175) (lf 3473695) (lf 7084306412609045069848)) (node (node (lf 53330676293649) (lf 936838890366042148) (lf 53330676293649) (lf 53330676293649)) (lf 1495245659191222340) (lf 3490133) (lf 7527136360068471586846)) (node (lf 26941055131685) (lf 778267) (lf 819741998096760862) (lf 900815587817979950))) (node (node (node (lf 9814001136677396004875) (lf 8255356960) (lf 9814001136677396004875) (lf 9814001136677396004875)) (lf 93696104730989123407855638) (lf 7449944113) (lf 8264852992934283558928)) (node (node (lf 87421443301511) (lf 882787997316579350) (lf 87421443301511) (lf 87421443301511)) (lf 1614019) (lf 3522861) (lf 9371729699350954491928)) (node (node (lf 88859811120682653817520134) (lf 108858631045176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5436416017) (lf 3514795) (lf 9371954882630858309662)) (node (lf 91276186993368266130636814) (lf 778271) (lf 1008898681950724136) (lf 9371846805035894243374)))) (node (node (node (node (lf 1204363) (lf 8265006136212335362102) (lf 1204363) (lf 1204363)) (lf 26941189365777) (lf 106994141370981130044981282) (lf 1008913531129298998)) (node (node (lf 96216999387271) (lf 74773770272776) (lf 96216999387271) (lf 96216999387271)) (lf 417819) (lf 1040449) (lf 1143993478645448720)) (node (node (lf 1261038684137005078) (lf 6979780640) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 57729259987013) (lf 3473723) (lf 7896125281440327368728)) (node (lf 57727649128487) (lf 117661905731730) (lf 3473791) (lf 9371909852132142661672))) (node (node (node (lf 4764917767) (lf 9371846814931498893376) (lf 4764917767) (lf 4764917767)) (lf 106114751783081) (lf 6912794663) (lf 963880284506996808)) (node (node (lf 10035389090458612408334) (lf 74773770469384) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 4228309039) (lf 3457297) (lf 8265060158517142978576)) (node (node (lf 122056462221454) (lf 7674593222366639472676) (lf 122056462221454) (lf 122056462221454)) (lf 14027399305) (lf 3457357) (lf 9371729702649489375262)) (node (lf 96768366002340) (lf 1761433) (lf 1008885487811190800) (lf 9371810775139363586092))) (node (node (node (lf 79791760605864921497911300) (lf 9371954907919625748556) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11363464596172608782372) (lf 1040495) (lf 5829855753602429288464)) (node (node (lf 1253523) (lf 8781587005880947834894) (lf 1253523) (lf 1253523)) (lf 9371810785588483047582) (lf 3195173) (lf 8264898033328603856920)) (node (node (lf 1368227) (lf 91266444886054) (lf 1368227) (lf 1368227)) (lf 1679557) (lf 3424599) (lf 9371810767442782191646)) (node (lf 1351112876781576234) (lf 6510321749) (lf 900806791725080606) (lf 7084369475098456277038))) (node (node (node (lf 1187979) (lf 1071953475719790619) (lf 1187979) (lf 1187979)) (lf 104465886920854) (lf 663601) (lf 8264898028930557345808)) (node (node (lf 100615985488019) (lf 747687700647411744) (lf 100615985488019) (lf 100615985488019)) (lf 46734412161093) (lf 3457327) (lf 1143997876691959832)) (node (node (lf 100616656707719) (lf 891820486278299716) (lf 100616656707719) (lf 100616656707719)) (lf 53331750395977) (lf 3211625) (lf 8264925063722461151272)) (node (lf 97318524510375) (lf 15101321375) (lf 1144008871808360492) (lf 9371909855430677545006)))) (node (node (node (node (lf 1597587) (lf 8265042165009354391606) (lf 1597587) (lf 1597587)) (lf 4362477615) (lf 1925315) (lf 900827140743299136)) (node (node (lf 6420178585566483398790) (lf 7674584199774221926408) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1564851) (lf 3219847) (lf 9371765723749927010320)) (node (node (lf 10268893321) (lf 107759119400992) (lf 10268893321) (lf 10268893321)) (lf 57729796874309) (lf 3440961) (lf 9371909843336049639448)) (node (lf 31338833158153) (lf 186922681647172) (lf 711647910458277904) (lf 7379481350381815316524))) (node (node (node (lf 11208302727) (lf 9371864829330008408128) (lf 11208302727) (lf 11208302727)) (lf 106114751766673) (lf 7047028777) (lf 112155823800387)) (node (node (lf 14026940559) (lf 747675606019473422) (lf 14026940559) (lf 14026940559)) (lf 8523341871) (lf 3326231) (lf 9371909838938003128336)) (node (node (lf 35736342749209) (lf 8781442902787499622436) (lf 35736342749209) (lf 35736342749209)) (lf 614411) (lf 3408207) (lf 1008893184392462366)) (node (lf 96768365985928) (lf 1646745) (lf 1144021517400522768) (lf 9371846803936382615596))) (node (node (node (lf 84122371432583) (lf 936826796073680910) (lf 84122371432583) (lf 84122371432583)) (lf 31339772698647) (lf 140203773485231) (lf 7895891089861657165840)) (node (node (lf 47830836387863) (lf 738672806019235862) (lf 47830836387863) (lf 47830836387863)) (lf 12953567408) (lf 3309863) (lf 7527046284777389129752)) (node (node (lf 29140078370853) (lf 96764003024944) (lf 29140078370853) (lf 29140078370853)) (lf 12322848423588385046542) (lf 3391835) (lf 8265042151815214858270)) (node (lf 11879686309) (lf 6510338135) (lf 963877533244899358) (lf 9371765740242601426990))) (node (node (node (lf 1679505) (lf 936856480001851419) (lf 1679505) (lf 1679505)) (lf 31339772813337) (lf 13798732086116386390070) (lf 7379472327789397770256)) (node (node (lf 118208171532423) (lf 90166933094432) (lf 118208171532423) (lf 118208171532423)) (lf 112163609419970) (lf 3391797) (lf 9371765728147973521432)) (node (node (lf 127005875364007) (lf 8781587036667273412678) (lf 127005875364007) (lf 127005875364007)) (lf 5436448785) (lf 3285391) (lf 8264961092519480180776)) (node (lf 131403519221927) (lf 1144037465621446814) (lf 1008901984982138926) (lf 900825483422728244))))) (node (node (node (node (node (lf 155653) (lf 1008918473160097844) (lf 155653) (lf 155653)) (lf 131403384938639) (lf 15101321425) (lf 123156241842228)) (node (node (lf 2080514063) (lf 675614717875765256) (lf 2080514063) (lf 2080514063)) (lf 35737953542169) (lf 8523800687) (lf 7379481334988652527632)) (node (node (lf 7896026205551489900678) (lf 91266444738592) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1035945575462789314) (lf 3359031) (lf 8265006119719660945432)) (node (lf 8486322024707295297670) (lf 123159329734856) (lf 3187075) (lf 7896107275837910876200))) (node (node (node (lf 1105927) (lf 8265105215404137693238) (lf 1105927) (lf 1105927)) (lf 4362477613) (lf 6778560549) (lf 1008911880586788928)) (node (node (lf 1187857) (lf 747672311913824264) (lf 1187857) (lf 1187857)) (lf 4362575917) (lf 3547567) (lf 8265006115321614434320)) (node (node (lf 86440483642843358226989070) (lf 108859570569248) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 114912455614661) (lf 3162439) (lf 7379472335485979164702)) (node (lf 57727649128457) (lf 12618104422856248672326) (lf 878307490117713936) (lf 7084369473998944649260))) (node (node (node (lf 11208417415) (lf 9371954901322555981888) (lf 11208417415) (lf 11208417415)) (lf 864788446912512144) (lf 1925291) (lf 123151745450051)) (node (node (lf 936845489248256136) (lf 6493992582353198022670) (lf 936845489248256136) (lf 936845489248256136)) (lf 17114341567) (lf 3359007) (lf 7895918115857467949080)) (node (node (lf 35736342700049) (lf 7674737337554715590692) (lf 35736342700049) (lf 35736342700049)) (lf 1495239061920104516) (lf 3391829) (lf 8264961087021922041886)) (node (lf 15772016811) (lf 761883) (lf 83568521404440) (lf 9371909854331165917228))) (node (node (node (lf 900812294115631238) (lf 107760394469408) (lf 900812294115631238) (lf 900812294115631238)) (lf 65424633159703) (lf 139654017630382) (lf 7379409277394614468624)) (node (node (lf 84023517546404981246148614) (lf 936831191234314262) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 581699) (lf 3440941) (lf 7527055291976643887128)) (node (node (lf 1368103) (lf 936856480001851448) (lf 1368103) (lf 1368103)) (lf 663629) (lf 3408225) (lf 1144001175227105310)) (node (lf 26941189316623) (lf 8523604055) (lf 1144001175226966046) (lf 8265006131814288850990)))) (node (node (node (node (lf 1204359) (lf 1144037459110920244) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 827459) (lf 918834384642531382)) (node (node (lf 3154370575) (lf 882780298318970888) (lf 3154370575) (lf 3154370575)) (lf 499739) (lf 17114579134) (lf 900799095143563280)) (node (node (lf 31337759301641) (lf 936845484885409824) (lf 31337759301641) (lf 31337759301641)) (lf 1035945575395639430) (lf 3359035) (lf 7896107267041817853976)) (node (lf 57727112241189) (lf 1008921229187940496) (lf 3383707) (lf 9371864816135868874792))) (node (node (node (lf 4764803079) (lf 900825484228100160) (lf 4764803079) (lf 4764803079)) (lf 97318524526761) (lf 7449927719) (lf 1144019866924638272)) (node (node (lf 26940249612297) (lf 882780298319167496) (lf 26940249612297) (lf 26940249612297)) (lf 4362592303) (lf 3326217) (lf 8265042144118633463824)) (node (node (lf 86441664369572064459407374) (lf 7919697952) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 13490512009) (lf 3375437) (lf 7379481342685233922078)) (node (lf 97318121824393) (lf 14430036119) (lf 963849490866397200) (lf 7527136367765052981292))) (node (node (node (lf 22541666230281) (lf 1144026463994544204) (lf 22541666230281) (lf 22541666230281)) (lf 12282388627) (lf 1679533) (lf 1144037461594194016)) (node (node (lf 1728659) (lf 792711606722494478) (lf 1728659) (lf 1728659)) (lf 12819226783) (lf 3490079) (lf 7379454317788934766616)) (node (node (lf 303139) (lf 792724797640802342) (lf 303139) (lf 303139)) (lf 1679563) (lf 3539285) (lf 864777995511398430)) (node (lf 33538393350181) (lf 614427) (lf 864780749256523806) (lf 963865983540690990))) (node (node (node (lf 1171595) (lf 1071946879522947108) (lf 1171595) (lf 1171595)) (lf 855784546461073558) (lf 860241) (lf 9371657637358869921808)) (node (node (lf 100615985504407) (lf 7674737329858134196246) (lf 100615985504407) (lf 100615985504407)) (lf 1630403) (lf 3359023) (lf 900803493190074392)) (node (node (lf 100617059377319) (lf 114356189265976) (lf 100617059377319) (lf 100617059377319)) (lf 794705) (lf 3539297) (lf 8264916056523206393896)) (node (lf 91277957943850287122169894) (lf 8523603999) (lf 1008913530189774888) (lf 8265060175009817395246)))) (node (node (node (node (lf 1335435) (lf 9371810780636921724982) (lf 1335435) (lf 1335435)) (lf 3288719405) (lf 1925351) (lf 1144014369366499382)) (node (node (lf 96217938927759) (lf 74774709796872) (lf 96217938927759) (lf 96217938927759)) (lf 1007667) (lf 8523620417) (lf 7379517363785671557136)) (node (node (lf 1261038684137005064) (lf 7919304736) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 40136939708425) (lf 3350935) (lf 8265060162915189489688)) (node (lf 31338833174537) (lf 1531274456545771588) (lf 3506559) (lf 9371954888128416448552))) (node (node (node (lf 4765048839) (lf 918839882737614912) (lf 4765048839) (lf 4765048839)) (lf 97318524493969) (lf 16040911047) (lf 1008916278633300040)) (node (node (lf 82209907429036952849072136) (lf 7674728314962298044424) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228309023) (lf 3490065) (lf 9371864802941729341456)) (node (node (lf 122058542669974) (lf 747687705076613156) (lf 122058542669974) (lf 122058542669974)) (lf 936859236700815496) (lf 3490125) (lf 864777994169122846)) (node (lf 792726454291169416) (lf 1843401) (lf 1008913528579162128) (lf 7527172396562072010796))) (node (node (node (lf 79791760605869319544422404) (lf 1144037459110920276) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1387141674337476658) (lf 8523735087) (lf 7084234350616960499728)) (node (node (lf 1245330) (lf 82467130441750) (lf 1245330) (lf 1245330)) (lf 1581121) (lf 3162407) (lf 9371702677753190219800)) (node (node (lf 1400995) (lf 1071947978161717286) (lf 1400995) (lf 1400995)) (lf 5436399631) (lf 3473751) (lf 7527172388865490616350)) (node (lf 1351112876580225060) (lf 6510321741) (lf 918821190502998046) (lf 7379517380278345973806))) (node (node (node (lf 1417355) (lf 8255242296) (lf 1417355) (lf 1417355)) (lf 855784546461073558) (lf 7986896979) (lf 9371702673355143708688)) (node (node (lf 118208171532435) (lf 792723697592205344) (lf 118208171532435) (lf 118208171532435)) (lf 97926681079912863791333380) (lf 3506479) (lf 7379517368183718068248)) (node (node (lf 127005875314855) (lf 936856481612562500) (lf 127005875314855) (lf 127005875314855)) (lf 5436448841) (lf 3309929) (lf 9371729708147047514152)) (node (lf 131403519221931) (lf 17114587351) (lf 864786796906020910) (lf 9371954891426951331886)))) (node (node (node (node (lf 873787397950750854) (lf 9371846809433940754486) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288719377) (lf 1925283) (lf 918839882200670272)) (node (node (lf 711647915559436422) (lf 738665112659066888) (lf 711647915559436422) (lf 711647915559436422)) (lf 1564843) (lf 3293443) (lf 7379562399781945344016)) (node (node (lf 1253513) (lf 1071964470836232224) (lf 1253513) (lf 1253513)) (lf 44535120437257) (lf 3473729) (lf 9371954879332323426328)) (node (lf 57728185999397) (lf 1531274456545771588) (lf 783705504496336912) (lf 7895990184446622285868))) (node (node (node (lf 13355786375) (lf 1008911876090396736) (lf 13355786375) (lf 13355786375)) (lf 106114751733905) (lf 13282128667113555558440) (lf 963882476215304259)) (node (node (lf 97316511015049) (lf 792711602964267022) (lf 97316511015049) (lf 97316511015049)) (lf 8523341855) (lf 3408153) (lf 9371954874934276915216)) (node (node (lf 53328528793625) (lf 936838887815708708) (lf 53328528793625) (lf 53328528793625)) (lf 1053954476615417994) (lf 3457359) (lf 1144001175226843166)) (node (lf 3154485291) (lf 123159665246360) (lf 711652308504789016) (lf 8265060173910305767468))) (node (node (node (lf 92919001325703) (lf 1071934784895041550) (lf 92919001325703) (lf 92919001325703)) (lf 65424767508519) (lf 140203773452463) (lf 8264825971336519286800)) (node (node (lf 47832447000599) (lf 7674584207470803320854) (lf 47832447000599) (lf 47832447000599)) (lf 1581246) (lf 3326247) (lf 8264916047727113371672)) (node (node (lf 29140078338053) (lf 1071953475719856176) (lf 29140078338053) (lf 29140078338053)) (lf 12322920488879407054862) (lf 3440987) (lf 9371846796239801221150)) (node (lf 11879686309) (lf 794719) (lf 1008895937332641822) (lf 7379562416274619760686))) (node (node (node (lf 1679533) (lf 936856482887630916) (lf 1679533) (lf 1679533)) (lf 35737953558569) (lf 13798700558169410289718) (lf 7895981161854204739600)) (node (node (lf 118209782210711) (lf 1071946878649925664) (lf 118209782210711) (lf 118209782210711)) (lf 13423386818) (lf 3424565) (lf 7379562404179991855128)) (node (node (lf 127005875298439) (lf 1071965570348154950) (lf 127005875298439) (lf 127005875298439)) (lf 6510223433) (lf 3482023) (lf 9371765736944066543656)) (node (lf 105015240155279) (lf 1843297) (lf 1008901980485607470) (lf 1008911876090232884))))) (node (node (node (node (node (lf 548871) (lf 1144026463994478644) (lf 548871) (lf 548871)) (lf 7010555477762724118670) (lf 15101313232) (lf 123151745310772)) (node (node (lf 3154255887) (lf 738665108095631368) (lf 3154255887) (lf 3154255887)) (lf 31339638497305) (lf 115457101795695841518534718) (lf 7895990169053459496976)) (node (node (lf 1253401) (lf 91267384262688) (lf 1253401) (lf 1253401)) (lf 963880284776317062) (lf 3408183) (lf 9371810764144247308312)) (node (lf 26940786663461) (lf 114912656949392) (lf 3219847) (lf 8265042157312772997160))) (node (node (node (lf 1006706695) (lf 9371909859828724056118) (lf 1006706695) (lf 1006706695)) (lf 3288702993) (lf 7986815079) (lf 1008911876090257472)) (node (node (lf 18143082831881) (lf 792708304966385672) (lf 18143082831881) (lf 18143082831881)) (lf 4094074925) (lf 3178761) (lf 9371810759746200797200)) (node (node (lf 86441664234464075638292494) (lf 114356189265952) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 13490512069) (lf 3293511) (lf 8264916051025648255006)) (node (lf 57728185999369) (lf 12617996332616565440534) (lf 900799095143686160) (lf 7379517379178834346028))) (node (node (node (lf 13355901063) (lf 8265060189303468556360) (lf 13355901063) (lf 13355901063)) (lf 864788446778294416) (lf 16040943819) (lf 139646433132611)) (node (node (lf 1204243) (lf 7674584203072756809742) (lf 1204243) (lf 1204243)) (lf 12819292335) (lf 3408159) (lf 8264852997332330070040)) (node (node (lf 53328528744465) (lf 936838889426518052) (lf 53328528744465) (lf 53328528744465)) (lf 1495245659191222346) (lf 3424597) (lf 9371765731446508404766)) (node (lf 8633859947400709554314) (lf 778323) (lf 1008889885857701912) (lf 9371954890327439704108))) (node (node (node (lf 900812294652502150) (lf 108856349032475) (lf 900812294652502150) (lf 900812294652502150)) (lf 93694038668630720082395158) (lf 909417) (lf 7526983229984559317008)) (node (node (lf 87421443301523) (lf 7305793441184017317910) (lf 87421443301523) (lf 87421443301523)) (lf 614467) (lf 3457325) (lf 7895990173451506008088)) (node (node (lf 30239724216359) (lf 107759119401016) (lf 30239724216359) (lf 30239724216359)) (lf 5436448785) (lf 3440993) (lf 8265105202209998159902)) (node (lf 61026184060967) (lf 6376054815) (lf 1144021518340046878) (lf 9371810776238875213870)))) (node (node (node (node (lf 1335431) (lf 7379562420672666271798) (lf 1335431) (lf 1335431)) (lf 26941189365801) (lf 843843) (lf 100061195821110)) (node (node (lf 87420906365067) (lf 891787497707929608) (lf 87420906365067) (lf 87420906365067)) (lf 1007679) (lf 140203706269886) (lf 963849490866274320)) (node (node (lf 31338296188937) (lf 1071953475719790624) (lf 31338296188937) (lf 31338296188937)) (lf 1646665) (lf 3391803) (lf 8265042148516679974936)) (node (lf 31339370061863) (lf 5839167571) (lf 3408255) (lf 1144006672785244200))) (node (node (node (lf 2617368583) (lf 7896107289032050409536) (lf 2617368583) (lf 2617368583)) (lf 106114751783085) (lf 7986798663) (lf 1144021520621748288)) (node (node (lf 44532435656713) (lf 891787497708126216) (lf 44532435656713) (lf 44532435656713)) (lf 4362592287) (lf 3457291) (lf 9371846788543219826704)) (node (node (lf 105014031999119) (lf 130849803452448) (lf 105014031999119) (lf 105014031999119)) (lf 14027399365) (lf 3391821) (lf 7895990176750040891422)) (node (lf 97318121808009) (lf 1843415) (lf 963877532305375248) (lf 7896071249239915102252))) (node (node (node (lf 40133852274697) (lf 8265105227498765598796) (lf 40133852274697) (lf 40133852274697)) (lf 100067571941522) (lf 15705145516) (lf 1144037459110920259)) (node (node (lf 12013723795) (lf 8781442890692871716878) (lf 12013723795) (lf 12013723795)) (lf 17114325167) (lf 3522847) (lf 7527028270378879615000)) (node (node (lf 319523) (lf 792724800862027814) (lf 319523) (lf 319523)) (lf 14027432133) (lf 3359063) (lf 7896071241543333707806)) (node (lf 11068316686594672508964) (lf 104576584825608356753915930) (lf 864777994370547742) (lf 1008901980485484590))) (node (node (node (lf 1400971) (lf 96760781733915) (lf 1400971) (lf 1400971)) (lf 104465887019174) (lf 860209) (lf 7379454313390888255504)) (node (node (lf 118208171548823) (lf 936831192845123606) (lf 118208171548823) (lf 118208171548823)) (lf 1663171) (lf 3408175) (lf 918817891967991832)) (node (node (lf 96218610196615) (lf 7674737355146901635140) (lf 96218610196615) (lf 96218610196615)) (lf 6510223377) (lf 3309923) (lf 9371720700947792756776)) (node (lf 91277957943850287122169870) (lf 15101321431) (lf 1008900885470511148) (lf 1008901980485746734)))) (node (node (node (node (lf 1597579) (lf 7527172402059630149686) (lf 1597579) (lf 1597579)) (lf 3288719401) (lf 1892547) (lf 900825489529700416)) (node (node (lf 96217938911371) (lf 6125057697579801018376) (lf 96217938911371) (lf 96217938911371)) (lf 1007659) (lf 794689) (lf 7896026197850478526480)) (node (node (lf 10268893321) (lf 891820483057057824) (lf 10268893321) (lf 10268893321)) (lf 57729796874311) (lf 3375425) (lf 9371864807339775852568)) (node (lf 57728185999399) (lf 1531274456545771588) (lf 684626312694005776) (lf 6715398563727063498796))) (node (node (node (lf 9597689991) (lf 7896125303430559924288) (lf 9597689991) (lf 9597689991)) (lf 106114751783057) (lf 16040911015) (lf 1008916280780783688)) (node (node (lf 10035389090458612408328) (lf 7674737322161552801800) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 8523341879) (lf 3522833) (lf 1143993478645710864)) (node (node (lf 122058542669966) (lf 792723698129174564) (lf 122058542669966) (lf 122058542669966)) (lf 630859) (lf 3539277) (lf 900806791724957726)) (node (lf 92919873962120) (lf 15101141145) (lf 1144003925214478352) (lf 7896107278036934131756))) (node (node (node (lf 79791760605869320014209030) (lf 882780298318929928) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 1387141674337476644) (lf 909359) (lf 7379382255796850196496)) (node (node (lf 1237015) (lf 1071939182068498454) (lf 1237015) (lf 1237015)) (lf 4362543137) (lf 3211559) (lf 7084324427007554584600)) (node (node (lf 1466531) (lf 7305793449980110340134) (lf 1466531) (lf 1466531)) (lf 7449665551) (lf 3539287) (lf 900806792530427934)) (node (lf 1351112876781576228) (lf 6241820749) (lf 86867056287774) (lf 7896026214343152943150))) (node (node (node (lf 1679499) (lf 891820483057057819) (lf 1679499) (lf 1679499)) (lf 35737953558581) (lf 69826975031351) (lf 6420241635954756255760)) (node (node (lf 118209782145171) (lf 90163711868960) (lf 118209782145171) (lf 118209782145171)) (lf 97926681115941660810297348) (lf 3522863) (lf 7527091320773662916632)) (node (node (lf 127004935774343) (lf 8781587035567761784900) (lf 127004935774343) (lf 127004935774343)) (lf 6510223437) (lf 3342697) (lf 1008898681950601256)) (node (lf 105015240155303) (lf 14967038111) (lf 900815587818102830) (lf 963870381587218484)))) (node (node (node (node (lf 2483101701) (lf 8265060179407863906358) (lf 2483101701) (lf 2483101701)) (lf 26941055115281) (lf 128658297077922) (lf 105558753960000)) (node (node (lf 783705509597364358) (lf 6494001586253917896712) (lf 783705509597364358) (lf 783705509597364358)) (lf 1466539) (lf 3449251) (lf 7527136352371890192400)) (node (node (lf 253979) (lf 107760058925088) (lf 253979) (lf 253979)) (lf 57729259970569) (lf 3547567) (lf 8264898036627138740254)) (node (lf 57727112224777) (lf 186923151433796) (lf 819734301515366416) (lf 8264925065921484406828))) (node (node (node (lf 10134610055) (lf 1144019866924777536) (lf 10134610055) (lf 10134610055)) (lf 864788446912544936) (lf 13355992209000575352874) (lf 1008918473160097859)) (node (node (lf 11879456905) (lf 936826793187606542) (lf 11879456905) (lf 11879456905)) (lf 12953575607) (lf 3424537) (lf 7084261376612771282968)) (node (node (lf 35736342749201) (lf 90166933258276) (lf 35736342749201) (lf 35736342749201)) (lf 1679437) (lf 3490127) (lf 7084369466302363254814)) (node (lf 3020251147) (lf 778333) (lf 819738699561877528) (lf 1008900880974118956))) (node (node (node (lf 110512261243017) (lf 96760244731931) (lf 110512261243017) (lf 110512261243017)) (lf 65424767508503) (lf 1144045712696983726) (lf 9371630615761105649680)) (node (node (lf 47832446984211) (lf 792716001547780118) (lf 47832446984211) (lf 47832446984211)) (lf 12953567408) (lf 3424553) (lf 9371720692151699734552)) (node (node (lf 88255274378863047984037892) (lf 8781587024572645507120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12322920488879407022094) (lf 3473755) (lf 8265060166213724373022)) (node (lf 1450157) (lf 8523620447) (lf 1008893184392585246) (lf 7527136368864564609070))) (node (node (node (lf 112161729937546) (lf 8781289765007005958152) (lf 112161729937546) (lf 112161729937546)) (lf 35737953558553) (lf 1040507) (lf 8264916043329066860560)) (node (node (lf 7895918115861830975622) (lf 90167872618528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 13691822274) (lf 3473717) (lf 7527136356769936703512)) (node (node (lf 6715398561535624495238) (lf 1071971067906293840) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5436416017) (lf 3309943) (lf 7379562412976084877352)) (node (lf 131403519221903) (lf 6510321697) (lf 1008913530592428078) (lf 1144019866924613684))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139646433132596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8781505959783715651750) (lf 843877) (lf 123158389325876)) (node (node (lf 3154239499) (lf 747672307484590088) (lf 3154239499) (lf 3154239499)) (lf 499763) (lf 17114710238) (lf 8264925050528321617936)) (node (node (lf 18143619768329) (lf 96760781733920) (lf 18143619768329) (lf 18143619768329)) (lf 1035937878814244998) (lf 3424567) (lf 7527172385566955733016)) (node (lf 31338833174565) (lf 123159329734800) (lf 3416479) (lf 9371846801737359360040))) (node (node (node (lf 1543577607) (lf 9371954895824997842998) (lf 1543577607) (lf 1543577607)) (lf 3288670225) (lf 7047274567) (lf 1008913531800387648)) (node (node (lf 26939175854089) (lf 792708308187611144) (lf 26939175854089) (lf 26939175854089)) (lf 1564735) (lf 3211529) (lf 7527172381168909221904)) (node (node (lf 86441664369572614550798358) (lf 1071971067906097184) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 14027399367) (lf 3342663) (lf 9371720695450234617886)) (node (lf 89464347826477860678565896) (lf 14430134471) (lf 918813493921603600) (lf 8264961094718503436332))) (node (node (node (lf 13356032135) (lf 9371909869724328706120) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 1925325) (lf 1008923970718318659)) (node (node (lf 1237139) (lf 792711603501269006) (lf 1237139) (lf 1237139)) (lf 12819292319) (lf 3440927) (lf 9371657641756916432920)) (node (node (lf 53330676293657) (lf 8781587017975575740452) (lf 53330676293657) (lf 53330676293657)) (lf 1495245658989871172) (lf 3473749) (lf 7379562407478526738462)) (node (lf 1417261) (lf 1007711) (lf 1143997876692082712) (lf 864786790262145070))) (node (node (node (lf 900812294652559497) (lf 7919108123) (lf 900812294652559497) (lf 900812294652559497)) (lf 93696104730989123407855654) (lf 7449944145) (lf 7895918111459421437968)) (node (node (lf 100615582834835) (lf 7674728322658879438870) (lf 100615582834835) (lf 100615582834835)) (lf 680003) (lf 3506477) (lf 8264925054926368129048)) (node (node (lf 88859811084653856798556166) (lf 936857579513495608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 663625) (lf 3473761) (lf 9371909846634584522782)) (node (lf 61026049777679) (lf 1040479) (lf 900827139132686376) (lf 8265042160611307880494)))) (node (node (node (node (lf 1597575) (lf 7527136373262611120182) (lf 1597575) (lf 1597575)) (lf 35737416622125) (lf 942147) (lf 1008906378532118582)) (node (node (lf 87420906365063) (lf 936823494652723208) (lf 87420906365063) (lf 87420906365063)) (lf 417835) (lf 1040481) (lf 1008885487811067920)) (node (node (lf 1261025489527685128) (lf 96764942483488) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 44535120453701) (lf 3440955) (lf 9371846792941266337816)) (node (lf 26940786663433) (lf 14430134419) (lf 3441023) (lf 8265105207707556298792))) (node (node (node (lf 2617434119) (lf 8265042170506912530496) (lf 2617434119) (lf 2617434119)) (lf 97318524526737) (lf 7986798631) (lf 963880277192015939)) (node (node (lf 10035244966473436872712) (lf 936823494652919816) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 8523358271) (lf 3408145) (lf 7896125277042280857616)) (node (node (lf 104464276177038) (lf 747687701855387684) (lf 104464276177038) (lf 104464276177038)) (lf 13490495625) (lf 3440973) (lf 8264925058224903012382)) (node (lf 792726454291169416) (lf 1761481) (lf 1008895936393117712) (lf 8265006130714777223212))) (node (node (node (lf 40134926082057) (lf 9371909871923351961676) (lf 40134926082057) (lf 40134926082057)) (lf 11363464596172608782372) (lf 1957999) (lf 1144037463741677664)) (node (node (lf 14161207443) (lf 1071934784022183950) (lf 14161207443) (lf 14161207443)) (lf 17114325151) (lf 3178789) (lf 7895963151853741735960)) (node (node (lf 1351843) (lf 936839987327336486) (lf 1351843) (lf 1351843)) (lf 1712333) (lf 3408215) (lf 8265006123018195828766)) (node (lf 1351106279510458404) (lf 14899888330) (lf 878307491057238046) (lf 1144009971319865390))) (node (node (node (lf 1663115) (lf 96765278093360) (lf 1663115) (lf 1663115)) (lf 100617260679318) (lf 7047094321) (lf 7895963147455695224848)) (node (node (lf 100615582834823) (lf 936831193784647702) (lf 100615582834823) (lf 100615582834823)) (lf 1728707) (lf 3440943) (lf 1008889885857579032)) (node (node (lf 127005338443943) (lf 891820485338775620) (lf 127005338443943) (lf 127005338443943)) (lf 663569) (lf 3178857) (lf 7379481348182792060968)) (node (lf 91277957943850287122137102) (lf 17114603743) (lf 1008913530458210348) (lf 1144009971320127534)))) (node (node (node (node (lf 1335443) (lf 7896107283534492270646) (lf 1335443) (lf 1335443)) (lf 35737416622097) (lf 1892515) (lf 900825483422752832)) (node (node (lf 96217938911367) (lf 738665109437841416) (lf 96217938911367) (lf 96217938911367)) (lf 94905178124558540946620442) (lf 3195139) (lf 8264961079325340647440)) (node (node (lf 1253527) (lf 936856480001851424) (lf 1253527) (lf 1253527)) (lf 57729259986953) (lf 3408193) (lf 1143997876692221976)) (node (lf 57727112241161) (lf 186923151433810) (lf 734173610343907344) (lf 7084333445201925619756))) (node (node (node (lf 10134560903) (lf 8265060184905422045248) (lf 10134560903) (lf 10134560903)) (lf 106114751766697) (lf 15503777959) (lf 1144024264971190339)) (node (node (lf 9731956873) (lf 936823496263729160) (lf 9731956873) (lf 9731956873)) (lf 4228243487) (lf 3277079) (lf 8265105194513416765456)) (node (node (lf 18144022437905) (lf 7674638258362913259556) (lf 18144022437905) (lf 18144022437905)) (lf 7181279307) (lf 3359055) (lf 963857187447668766)) (node (lf 96768366002312) (lf 1843353) (lf 1143993478645571600) (lf 8265042159511796252716))) (node (node (node (lf 79791760605869320014209028) (lf 882783600545136654) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 1499191) (lf 8523735087) (lf 7526956208386795044880)) (node (node (lf 30238650343447) (lf 82471291191318) (lf 30238650343447) (lf 30238650343447)) (lf 96716463925156082222497824) (lf 3260711) (lf 7379472332187444281368)) (node (node (lf 1351717) (lf 936845484885475376) (lf 1351717) (lf 1351717)) (lf 12322920488879407054918) (lf 3359067) (lf 7896107270340352737310)) (node (lf 1417387) (lf 1826911) (lf 963857187447791646) (lf 8264961095818015064110))) (node (node (node (lf 1417361) (lf 891820486613844036) (lf 1417361) (lf 1417361)) (lf 31339772813353) (lf 13798732086116386390102) (lf 7084324422609508073488)) (node (node (lf 100615985488007) (lf 936838887815544864) (lf 100615985488007) (lf 100615985488007)) (lf 112163609419970) (lf 3375413) (lf 8264961083723387158552)) (node (node (lf 100617059360903) (lf 936857581124190278) (lf 100617059360903) (lf 100617059360903)) (lf 53331750395921) (lf 3506539) (lf 7379517376979811090472)) (node (lf 97318524477583) (lf 17114587295) (lf 95663149309998) (lf 1008906378532012084)))) (node (node (node (node (lf 4630585349) (lf 9371864823832450269238) (lf 4630585349) (lf 4630585349)) (lf 3288703017) (lf 7047258181) (lf 963875879145463872)) (node (node (lf 783713206245908618) (lf 747672308692598792) (lf 783713206245908618) (lf 783713206245908618)) (lf 12752142506) (lf 3482023) (lf 864770298930003984)) (node (node (lf 1302559) (lf 936857579513495584) (lf 1302559) (lf 1302559)) (lf 57729796874249) (lf 3178821) (lf 9371702681051725103134)) (node (lf 31339370061833) (lf 1761367) (lf 864780748316999696) (lf 9371729710346070769708))) (node (node (node (lf 11208351879) (lf 8265105220901695832128) (lf 11208351879) (lf 11208351879)) (lf 797232803100295312) (lf 1958123) (lf 1144026463994478659)) (node (node (lf 14027202705) (lf 1071934784021987342) (lf 14027202705) (lf 14027202705)) (lf 12953575599) (lf 3490073) (lf 7379409281792660979736)) (node (node (lf 53328528793617) (lf 1071946878650089508) (lf 53328528793617) (lf 53328528793617)) (lf 12249052440094493458500) (lf 3539279) (lf 7379517371482252951582)) (node (lf 11745468587) (lf 761939) (lf 864774695835664408) (lf 1144008871808499756))) (node (node (node (lf 756688309946753158) (lf 3758358555) (lf 756688309946753158) (lf 756688309946753158)) (lf 30239992635415) (lf 131407344877742) (lf 6420178585559972954128)) (node (node (lf 47832447049751) (lf 792716004769005590) (lf 47832447049751) (lf 47832447049751)) (lf 1581232) (lf 3375405) (lf 7084333434206809341976)) (node (node (lf 94569275629730) (lf 1071953475720249392) (lf 94569275629730) (lf 94569275629730)) (lf 1712209) (lf 3318163) (lf 9371864810638310735902)) (node (lf 1417381) (lf 6510338079) (lf 1008913529518686238) (lf 864786791604420654))) (node (node (node (lf 1171471) (lf 7231799291609604079624) (lf 1171471) (lf 1171471)) (lf 31339772715033) (lf 1007723) (lf 9371720687753653223440)) (node (node (lf 7896026205551489900690) (lf 792724797103849504) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 5839069255) (lf 3506485) (lf 864774696976515096)) (node (lf 8486322024707362447522) (lf 6510223377) (lf 3342711) (lf 8265006128515753967656)) (node (lf 96218744414351) (lf 6510223393) (lf 1144009973803499566) (lf 1008916274136809524))))))
set_option maxRecDepth 524288 in
private def p16061 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9b2000c00100bd04b600880d2821b039400d4057835602ec0314001821a0bac0008057006e0eac182410d8656000202bc00100ae00e402f84370656267a02bc8db126200bc02b830d0002017c01d810d0156251a086c4651289038601d80ab8866267a02bc9450002017c4a48425065602ac01d893b00ae266c49840a58a26136a001c1950005017e4a1894500be0c44096405f80be24c449d80ab128a109c0ca843b0ade160c269847a80bf000401c811b141e24dc0d5805f01760292055c001128a107c1974057832a015c4e2843a814b23140a880ab06aa060421a89468003251444c8001034a24ea000c899128a000418e894100870ba418682fa804f158c004c5870a85000644c8945000200241cf83ab1292236c49d825d0216010c28980268087109425c402385c20bd2004c00105d622642a8893b00122264086800105d62264029801f12820c9417c400980020bac44c89450956010c2898023005215d40048930808700041758945095612a4289855f0aea136402180451292109402b89f9126210dc1844047829a05a2021c4a90abe136425585130aea0004175894511b6000c4988047001310dc1848a0d1291000e0a68429085d00064a18043126224ec44c802b000212a42af894909b2015a000c93b1132043449d80431262000c46d88990056251421380a50002002401e851f118a160c0fd400991320b8c05280090001000e44c802b128a109c171810b138e23dc12c8a070006028c26a84d70b0a15e429084b70012038408f808313f9010e49d88990056251421382e300860e7c18085250a46157c2c18573094a25244fa840703ed010e0c1893b1132283c49b852711b6010c4a489a702a2251421385750afe02ac4fa818102fa102421a8257053211e2293c18312762264085894907421e0c1dc86ce83ef236c0218526830706d449d8899141e24dc0fb80430306269e28984ab0a4f0434052c02b0149060e0218151128a109c2ba857f015625244fa84090a4e060c21a8465128d149e12b817308f2117c14cc451128d07de49d88990056236c085829900a6007c096c40b128102ae0fb81f9140500260518a0f126e22644a28009015604b2205c2e908150a6644c88db00560b8c25585130a4e0a644a444b98aea15fc4d34027895612e401340a58002029402949ff829a27fa2a8c023005215444984a0f88da2512506c42513f1282e08d806488f700cc23d4a0987de1012285c58b0a160a5a197c32f128127be0a6818f13dd271e085819300a6271c503c2591401273e08d806088f7015c4a4442f84b205a2205c35105f9101e2058409080e0e8414c825d0a4a10bc23d4057829a015a2bec1e101390be61a882f8885f157c2be4057885e273a02ac43f0899000602a800100ad117e21f845e940b070c14f4a03928e0d544624a01829a10c40b449c987ee122a47bc14d021609644e48054821b043447b49ef83c6059a179c2cf07ee04ca0fdc14d13dd04b60ee807d067a0d444a0801f05e502ae004841f03ba25041a8807c814b23dc05180c7003e250417480ab014a24dc462806b003605540a9829f025a07ec4ef49ff83ca059a4fec9d1118927ee023899a81c70ba417d4027804e038c001805293f30c34192843b083e250214cc42d07420c02138c55f095109be137829904e127de05b89dc86070bac181430780820c1a081c2c9091503fe081800b01fd24464fb89f911f2066448849f9833a069447a49f7912222240cd888482bf053c0af44e58af61392274c51d09d127d6213843a93e706ec0f649f1887e1172135c2c504d527be269808502cd27b613a870293d7115c1ad89e98a5a161c29c49e7891e1b1a4f2c2c105b5278e06380d293c301ac04e49df80d602624eec06b00f9276e247870493b31b6c09b8724819f033c1e74237846e0b7a4ebc26913ab163c283c5810a0d274e4e989d5029204fc35e49d593a61b1409e870293a704dc0a281430e9d2746035809a939f096c0b449cd801a10724e5c151086a10724e4c169138f118425249c588c215ba2a2c5810a890cbe174832f05f5270e17082f29383160c291415d829605724dfc2e1083e0c6417949bd866a0f4c1a049bb87ee0b3c2464463858e118a4dcc3f3091526de08e82b301ae049a4dac11d056e022c09449b3858626c61f7848a86930fbc4d8434386860f041a449b18586123224cc49d098d125e0038499092d1116222833a935f08b416c49ad8aca12f62c084bc935710840ae49a9859212224d3c47b081210ea268c58509a107d6064829e83e307d40f8829e934b0bac182499f85d60c1a4cdc2eb133d130e4cd84c293470d644d0c49f0991267e21b8306933b05440c145378a6e266e2c5856086170bac1854551886e0c2a280c58b0a6d128e25185008a9b1614290453b8b16153224fc49f0a7513862c384e0893b12742a84999887614842c28570932f08a410c8682932b08c416c4993837e081a4c8c2bb0e7d263e0a98155053d12ce24f84b10161128625084b2819f033c099498d84a6262e28b84f98b0e13e24c4c24904a5261e1c68396930b022c331446381d604ca230c58309a50286230841308c5027e04f8009014113d625184f48b2307b42c884f18af613c2275c58b09d5260e063801a930314544bfc58b0985164e2c984cb8ad2132a2c4c58b0b11) (q (ReplayFast.packedGroup 6 0x5ac137475787aa143a246c2cd09191d56248881a8b1f163c22884848d07115c0f6466d881213222c8c4570b2212122bac20d0b0109a625183c50cda09a42ba813f0f6e08943ff82a50e6a1c8c2bc87e710920adc0dd808108a61a0a39ac2db05be0afc11f45758d5615e424785748e470afc4ca46a981021a0e33181ed09d6137a143c3eb057611d41434679807e05f2336c4a3078a09a42bc82df046a082c253866d039619e440c848f103519e633c87b7091e1ee233cc2b7023a06ec33c82a50492160428e847d0f0d19e63ff848f100119b63cc876f03961f4c2c087c884d30edc134459382b209dc49f450781160ce60f6833906b5125e0dd851c850f037c2428593025509a625183c5039609a409b813b092e0a1c283866d0d561a4c1d682b305be0b6c354823105860f9434186ad08a611d4242858d09c2198c152868a8a0f072c29e84a70eee1dbc3c282b301ae06ec10983ad0f060f9404584550e4513be26581ec850f0f142518269026e04ec24b821f050d125e0e587a50f6e19e415980d7075a14f403c87b50f32125c3d94287894609a409d813703960a1c34988190a7a01e41d687d3102a136440b82b7092f0f940458455066a0d8c24b428784fe035c2c082870d1614f43e44287856606ec0b28287011607a2143c4ed09de13842838663050e0992134c4a3078a1b5c134870d027e195425386cb0a7a1b8410981cb0de61bac2c0c2a50b0109a60e586f305661b5c1d6870b07ca037c13486cb05be0b6c105823b04620b0c32a86e10e1e02040dd84530e471c8c0f642698dae0eb438581cb0de6087c1344581849209dc0ac824f0b160752134c9b30e1e11d4375824904ee0a942c082688e4704ac265c4cb09e51546272866289470f1439184a3054a1cd2251c4a30e8e15e43ad8551091e1d622a8c4a30e8e0f1439189b30eb61d5439581cb075a1cfc3ab83e308ea15442c684e10cc51d563a386cf857e0b6a2a8c72b0aa2115c24246638376084c0e844a38946155c3318149076e1d6235fc2530b170e44271458189c213e42c544a3894612543ac4511866a0d12251c3b7078a1c8c15186bf028e1d6403c87530a22160425143ed87da1012251c3ad0eae1cd43aa838d07aa0e5c2a3854b09ca128c2c5c1d1051e094a2c0c2830e6914461e282230e450f162c585110b010c1e1e28396800f001c18345118b1614441db8759029201dc331463584720b722c5c5110abe1d1a2c2c3970b0a15022c3c3ef0205161619a82fa8b07094c2b6c4a30a9514462888141027a15b428883b70b0301dc2ab45118abe144437d83b7105e01dc09f869a8afb10d40bf457b8c32050431a455d87d215722bcc2c305b515de16181dd05b915d6424813f0d59099e0b282668adb01dc3554569866a0d6a2afc1dd05bd144603b85108abb022c0954511826e04ec355810500f604e434d8511070a10122acc9a106b514461f783ed0a2215642ad80ff0d521ab434984750d4e0e141b188ee8ab70af416c45598d5a1a9c11680a1070a114404f868306c6261446845578aae04f409c86548aaf1afc0a1866285ef09240b282f709e207aa2a8c2b905761caa27ac2cb09e915261f480df05fe268c0954497892e0d6a2a1c2c305b914f611a82bf05b914ce1c8825289eb024c25844a784760b7a24bc9a102550ce627a853e85df09341e7426182d60812022c0451349072e15e82da83930f3426440dd818e045c069406982960b8c25384a509a211844e0815d05de0c040e581c904c2097c06e82f7092e0ce40344531818e045c080452d807a260a0b3c43102cd14a614f8527819206aa292c1ed09e20bda291c2cf139102ae02080aa8a43127c17e44f789ee094a28fc4290875147628584df03a10ea61fa8134853301bc14c43a787520e9c1e74513871a143e1a2840905f910ae21589fe816f108c4e14035806a02dc035850e860b151418245118d52195406c86628a0b10a40cb816684d31414134450f886200cc230857d02cd14362b8854d06ca26fa036c1d7088601b20e2c1c3083901b603681c4805f0b0416e4003805e000a281c2cf09f70fdc09a44dd883e10ea26dc56f13e9136626c875701ae205a26cc0db01b21cfa26bc0db0601134e165812e899b0d8c4df44c1858204ba25fc03b1349078e00384d8805b00b40f1842902cd12e613e87f6896f01c400d44b5858e12c61f88134895b00dc08c806080af00fc02b44ab805227ba254c14b1355126e1b089bc824704740914129823a04a2095c11d0255049e08e8126824b0474092430185c60c020b3c14d02cd121623e848488f7147426644798a3a1302222c51d096910f62b48548885f15a429e44258ad214ca208c569097d001e2af800680d315ec03444098af614c2203c57b0a510f362bd84b08723160427d43558b02137217cc58705f10bd62c382f48677161c29642fb8b160bea197c58b0a050c262bb843c860f15b420843058ab60f3217ec55d07990bee2ab83cc85f315641e642978a1e0a5a17bc511052d0bd6286829680d312b403440078936001a177c03314010bb6175830685330bb4222425d87d226d212bc2bf135d07160a981c482ff05440bf424d85da0cea0b0c14f02c105f60a8817c83f70ba417e41f785d60c220d5c1550499060e177839083030ba417b4169859226e202fc29d0536) (ReplayFast.packedGroup 6 0x114c485841d087e110c4388247053d242e0b98a12916f06ec50d481781460e1c48540f9902e004e13a88b6801b004c00680f882ab08ac16681bf02d609844c9826d04de055401e89430ffd289e50f829e86fb08a410d87e28167004c006809880bb012402e837d016527b64ff89ec944b08a43a74a238e9e0a1c41f4993845605ac162899293af0ad44e4847501b6275a510c2cb053d287e00c81aa8f33086c3cc4a1d8716255a50dc21b09dd27261f189c884a3092413a825094330cd41b2835a942f114422a87f282cf0b8c0b34a1585520abc413437d86fa20ba509c16103612846041874e941f210c141871a83fb26ec0fe8502888f111c20e44ef856e13ba506c17304dd281e3fd8a038922202a500c49110a1256e15582b910850a5e1c8829683c7256c3eb82b50fe5059e01981e302cd1ece13a87b293ff09e4141881093fb092440849f9809a043a4c5c2bb102d231e05188c5013e231a3e4c2b30f91094616b898b04a127be1c884c684f709ec3fb8281102109ee13b827b0ff52786248871a938f1d3c38180d7102127163a789c510211ffe22c87fe840f028c04d801b118e020c2ef403f8412081c01f89d08f671ecc4e38514939b0aa416b49cb845208943d740f9813603e24e4c47509092716041836f096627124e3c97f138903de07b80f1003527161598816910f089c112876a910b2244443818b1109091e123851c937f0e3c1e749bd898e12f408849b58e5e1fcc37389910fad26be05188da934f0ae4042845707ce0d9419a8338926f06ec49b44ef810213bc47743cb83a2147427383cb133710941a2495f93361c0a4adc2b10572209a49bc455126d097e4bf825f11de209a44ac89f112a066c451494980e607744a4801a81630d9404280b091ff08a4113877e91530ec441f457d9022269c381417d8afa05f4454895b034a257a0d1c16503dd067e03d8836831f067c0d1818f12a122d618888b483cf23fc45d81e7121926ae4f0812e934f059413f894a933f267c0cc819311e1267e44381871109266e026882e820300dc08041ef810223bc22981ef09912656039801a93230fac4db44ef88a613ba4c2c28905ad260e1b78982909b0de44264983902e020c259425f92fe020412f83c702511e3e3c7877093030dbc058493f927e0b5a485c36f1215097e08e897f09d6097c2854973884a0d0a477c3eb11dd0436074810c83df13c40f747db85fe247a27dc2cf00fe13ea259c4b309911e3e38e87db0f1d025e15b8128812b025c04a4949836200e40dc47db81020adc3ed494787ee118a4a2c3e9136d250e00a809a928303cc099493f8a2a25fc12e429d853a071204ac095003524ee0418724926f097415b84ee84bf07a412f8122895f0cec25741c5931e071414f4931855a0aa43a148f7810622f2477c0810251236e04f88bb118b0214041872e8f131dc43c4878f066a02141b283e106b522de4c082d691330d3c1c3417d807205f240bc08307d204a23ffc45b08391fe61b285108fb70f9409447c981be0f9409340b5809202d23dcc345084a139a2a4c2b30a9115ae160863488ff0d842b5415387ca054a184c47f061102de01080b682cf00cc0b3402d832200b23dbc2c109611ed616080ec84d705ac13547b38546088416b47a987ca03640934785856a2642130c2c504c118ce1618785105e0fbc202835f059e1d1c16687db0122097426483cd0d36020431980b08f330de40584785859e02441618747059a1f6c34d808107f6027c1b6838911791dde1f4848b090e0a9c2278559025118ce319821904361a6a319c9970fb506b60d6863283bf077c0b043c587c20e341e283a48a0b00a4282470d8042108c011470b806e031c08a81008e130084211815c8e0f003c4e640a7814e014233ac41f138512ae21884aa886b10d40fc845e8c67076c0af46158866117a2c2c5850432084c33b45858cea088c34044dd84e215cc26e457b887e272a209c41308990d361a6818082a7036409240f982a6054410240f381e603e400d456b87a6144210ec21d009602d22abc2c707ea03ec09944a3858e03ac09743c586b2127c2a940ed87ea03b40994383858e03dc09741d5888a15aa0e7c1d50512073a134c3dd07be1d42119c973116e0c4c4bb41af89221c3a048c4a3070604e404887090aae01e42518383027202441348233035e1c1c19a83d507d204741d6870b071a15ec1af83c48af70f5420283ef0e1e11f417d8541072d0e0e13484a301221bec09b869b046606bc1c1882b0af60eb4416457b870220a419a835f071a0f541e2c3970a8e10241a2438384d2128c04886fb026e1a6c11981af023a0fb441683e5141201e4415883110520e3423e83d50b0908ce09d81410df506be41781390e19024613484a3078a0edc2bd8091028204f4355807900e21ffc3db82a30c66034400d81af09222124226843f088626a440c81ab04920a7c12982cd09fa15443f341af850209d43c2881901de05c60b8826e818708cc061416d8546083c3bb4091812220a4417813f00f21a6a048c7a901220a943fc409181221ea2061c16d035d0246417813f0d3618542bd807101a2006c4158335105e0dd402c83d3067a0f7c08e83450a5614d427486630fb602443cc82fb052a0744105838301851e661c6882d091e20c43c1c2cd13711dde0dd81d08edf))) (q (q (ReplayFast.packedGroup 6 0x6c606787c5044a202c15281cb13ca209c3b482490b0204740d887930e461fcc0dd86630102147426f84e3078e25fc2758391025607a412c825282fb050c09b884313ca1da202ec3e7010a0172067c491019d058e10e82cb012a149c097829f03820432067c0cf03ae05f4293829f03c620440b181c30596114450883b11445070e0f180cf03ae05f4293829f02c61fec40882490fc60b4422988710efe09ec45482b508ea27244ea826682fb033c03981e30c46189c0b180d1003611240bdc0ef083a05ec137416383c6016c4e980cf03ae058c293829f05961f8c229821b03ba21c40be4163858e0a7c075c24b01a5033e0f187af139603ac40880cf0ff616043bf80d102c61f8c29381610c46189c051824713ba11340e1843f1442114441b8379014628441aa40cf80b6078c4e587af01d620440b1852713a61c0c14b82cb140a1144226834b01a61fec06789ed04920fd44eb883e82c70ad411387fa81d705840f187af0c46189c0ff87fb054a03ac10e87af1396028c0b182450efe056450888c306de2774128c34f000108760688095094503ae3d789cb01461f8c120895b0376198c07584df0e9e13ac040868283ff016c0f180a313a60b1c069800b01e2092c4d5812f053e07fc13940eb8fc6114c4ad80eb0946155c231807f107e0f5c34180a109e623841b78591085e0e841ae41e38abe1b3c10e81cb014627940f182df0416094411f80d102c20f2425082270376181c3018247134e200a250c45301a2058405185ef0bda1c94123808113ba11343dd843f06f20d521e4c21d0146279416f823f01a205842fe85f9048e1fac4ee844d06f210fc22880a3118a0d561c388d0844f0a94124847d08a606ec331822709be138c1e4858909d60e4424281eb04b6094a128c7a70fae1fdc3a1845303760a94354422783760bd210ec05b08fa0b7c16d820b054e0b0415e82bf044e08740ee89d904a206ec12482a50a3a198c08e84e30d8a0e444af42f5854a092428e42978fc6050c37342518e7204dc37742278e5e04dc373421d8e8604dc37b415787ea250202dc15700b61e4c113825102ae202c02d87930f8a0564051836f02be226400041a382b2089c02582850345072615d88ef01020722017c1dd005d055e0ab805b043a23fc128c44b03ba205a0bec7e30efe05f42be421d85be07740ab41c983921e620f7c2b911dd06ce4d08a1882af124402d8157140e221c4f28739034f0aec4c1415780b6221c05181570efe09143d7815902be23ca0abc6cf02ad068e0e784e309ce0d5425081a708d608720abc05b110e028c11f802f0ab6078c0af81570ed61e743d381a30e49055e0ab816f82b223ca0abc7710e3a06ec27740dd870e000205ac2a104a5016e02d82d305ea202c327864b016a283c13a882701ba112420e8173022e09ba06ec2290c96193c16980a302c609044858447102d02d602d82f50452202c150864b0c9e028c06e84e10fe60a5c225844910a210741bc816f03de285441382d704a2146c0ab83cd016a06ca14bc22910160a8427b829689c30374114880b0542192c32782d30146256c16b851709c213e442e844b0892214420e837903de217e4c4882683df05cc0db81ef12ad217633187c481bb08a440582a101ba0a5e50a8297104d037605180dd05a6097a27bc16b14250bd6248805a852f0924147c98d05ad0a263e682750fad07be198838a83630acc15d8826821f06ec15282f480bb115c50c405b821e016c3a786230c4e210c144805d03de1124115841d02de077c0d841ef90861d3c144805d02c6272c4e24163822e1dba02ec2bb0fc6086c0408a1b11de07bc0dd84c902c61ebc1e6805d10b90a263fd870301a6002c06380c9051209ac4e389ff11a50a263a780a30fc6277c10d80811176097e0ee824080b708dc39181cb03c60a2416f820b00b61f1440587f30ed20a940dd866304be137a02dc1e3116e0a3c02d89830e5d091e03a829680b722dc23e80d10146114c02d844d124e277421f8379117e0204123405b83be01d427b8a1b03de06ec0b185ef0bda006c02d81b489ef176c2ef8297888e006c0bac05b02ea06d2144c1e305121f1440587f30ed2209c38d8225054a06ec124827904be13da144c8b7051e0a243eb879d0dce26d41528279098a13e41294289916e0a3c23e81e305121c943628743054a06ec13c825310be0a5a144ca1b11de0a240dd84c50db61e9c27c895f84f2094a147c28f04921d0c50d87d692930fe41e748b78f421ce445b87cc848f1c941238760924f1eec45b875c848f0a940dd83d50795043e123810f10e327943118627124e21c41658943837e14a2493c1df01a22522438c8430fc6114c10d87fb10220924225883706f2028c38189ed13ae20fc0ee83af1439043e4f28247089620dc22486230c4e20ec20e83d502e609bc06a80eb01f61c0c41f89870a9611e4087804910bb06dc0ed81b4848f279431186271086091c42e82cb08a2249c068809510e204bc03a80e90035249e4f284510ff6204412487af054a1c0c4f689d704a620fc27f84110e060ebc4af811290bb1fec408824910860ad43d782a5139611f405187e3048206ec42e851c848f279416380dd048d21c61b780a3089a0e1c21f892681bb03743b742478ff61ebc15289cb108611f4311862701461f8c12081bb12b6) (ReplayFast.packedGroup 6 0x12dc007c019001d001e0a584230042001a101c5450a5d00661db8018801f003c19b413587ea04d200ac3ef090d003e00a800f04d907f611c82de82372794048400f86121b3c16f81dd047e058400782db057a10544ce81b5023600620f5c2c7026504d604981348257024c2814015803204ac1a98014825701e400a409b86ea07aa00ac09b050200540078503013a0b3c1fb83b907f60e240998119025506de18b88b282570dac14b89bb03fa080c09581b70bcd0a5e17f83aa8503026c16783f707720fec1c483b10b5a18c41b5813302320a040a482db0c410a0617582e9123e245c189888e81370ee41fd83890762003c00a809b050216b42ec836b027e23da140c49507720fec1c4828109020f1c09f82970b450f1e1b583b9078e186431982da878f0bac3ed4281892a120414085ce87570bac174896d04ce25da1d4c27d11a50e86204856686fb113c1ab437b859e26e21aec25d06ab130c20040198032034a1a9c07708321132027c04f02250cde20c800d05ee16ca184c41905ef01e403b844c85a30d8c28840ed859e03b20cfc19f062e0c744b042b586262242013c36b004d0a5e2bc85b8850315e42f2427b85820ea2136c495091e18b209ac2cb0269099e18e88b484c7102419f4261887e110c10440a9804a02a418f805084b311844e084d7008d091e1a988c084870794282422781460ecc19e838682cf045c4e9865b0d4604e4334414d829a059a110c33713360c22103c4510fd101161d5804480c700e40d48062833b107c18889f4832f22140ce819711e107fe045893683f30fc4160813283e7035c4db82791379061e0c388a083d70dec1bf86a683d30f441ec8987004f009c20041578582055a0f1c2cd091106c609c81b0819f0acc0674069806601a20ecc2b105ed075e1ee83df07b21d9a0e1c3dd07be19aa0d8c2ad0f51025e0408096833f22ac18888ac832725941898968832308443d8418f842e08843cf417b802201f2095c17b025506361e983d1106505f6335813b0cb905ee0c7817b0322068444f417b831e228c0c688b082d7130c093416382c605ec0b5818b033a22520bdc163034a065444a416b912e065c497416382c605ac0c38199112905ae4a881891161058e49e89330326226a095c12b129625340d2889c825704ac4538195114904ae0cb819312b1045e1fd89d3022e04ec0a38660822f19440a0865281f30f641d140cf87ca037c09540cd855e0ab43b4405b858618d201fc45307d6047412482b508fa084c08781bb0b1a13142768485024e098c0f5400d801a070c47f81b100b6028c01f82c9059a090c0be88c680bf1154466403f801a070c0d8805b0146017c067816b01f209ec08b803f0199045e0ee805e81f305ec0d881c3019e045c4e9805f131e03e4068816282f7028c02f80cf0362070c4e9800d022e263c12181bf053e092c0b1c1771329033e00681c311fe033c0bd805e819f070c00680cf00be028c4a18242819f017c00681c311fe033c0bd40f9801a070c47f81b103d1033e0e180a3001a090c02d89a903f2017c0b1805f001a070c47f81b100b61dfc38e877505420ab406780f90ef1033e0b480cf0f1e132424f844b1352113c3c440cf8bd6263c3ff89a880bf00340e188ff019e057c05182450362067c0b581d702b2017c13d893483af1ebc09e8724833f1fec09e8738819b00340e188ff0362231a02fc1b1001a070c067816b13a6045c4c7800d02be070c051824511fe06c402f80d1033e05dc4e8801b00ea03320bbc0ef02ee09ba0cfc00d038623fc0d880a3013e075a0b5c77f027a1c72067c0a3036200340e188ff048a033c0b5827b120d05ae3bf871d0eea1dac3bc89310f65033e0b5800d0386028c12288ff0362016c4d4819f02be017c4d788bb13a2080c077826e80bf284402f893b0502033a0cfc77f0e3a0ab44c1416b931e028c00681c311fe06c412288db00b626a422d816a82ab162c127400d80b600340e1837d059a272c0d88a2502aa122c24483d707e6113c1148811142220fc15980df0256132424f8a19033d0556006820b0362016c05182c905b20df40aa89ca819b0dbc1c388c880bf020c39c400d8362016c05180cd0a86078c166800d0912116422d87ff0e0e005400c86270c0e081c04d827500be18420b5c1b113a6028c0bd81d880bf05ac02f826083c706c402d80cd0a86078c4e981e98146027c46281d683c703340d889ae83af232c23583b907122322066c05b03ae0b34066848903e60b344c7829f143e1ffa0ecc0d300220064223807c822f177c09e8626819b016c0eb876f135206c40b482c903f209b4066811708b6116438380fc83af028c12f81c38af2016a0d8c52300b505f613d87790eea09d43bf417b8896205a01fc00d037e112401f845b144e107204cc011001602620b1c05b0a4626e4136826f0496058c0ec899f120223d40c4888902c700dc08c80fc819f056449a405b80b6033c327864b02c6112c224807310a205f438d80d11016214c00d83d50362210c15087f905aa14bc0bd839110bd06c62af816282fb050c09b8843005e1da20b1c05b019e192c32780a302fa1c6c06881b1108604f43b4816310861f1440582a50fe6198c271839105aa070c12a81590f25070e42187c510160a9406881610c96193c16a824704a6277412484a3104d)) (q (ReplayFast.packedGroup 6 0xd8c08a81290c8904560c2836302ae0b8417382e50b0e038408a82e50c1a17dc045854903170eb4320418586c6055c156811f076618dc04880e101e617d20aec3e500d612640d8415782ae079416582cf067a0ecc0ae8077070a02da0aec2e1092218dc30085f106e60a8c331897309cd055e2ea83b30ba20dcc094c2e105ce0b9408ac3d5068204362978545073503de1d98385141103ce04580a881c7127c1be848c81c30b344d840c180ae153c1d240bb8a9e00241ca40b98072178a05bc3f1080902ae19f89e906ad02a617182e507d2268c09440a785c60b941b28358813b0b8c172835706b2113c041834908a216da04ac57907ca01ac2aa847b03620b8417389b1054e0e4c3d483d5026e01be30d80790b4101ae17382e301b20e92034c04b050a044a031c399077e0e7202bc2e505ce0be2029c0d10031014606583ce803f01dc03c8412802f110400f400f802e003a021c017062500ee00b80a68073005c0fc4019802e006201ac01702ad00ce00b80f68063005c086402d802e0ba2015c017043900a600b82bc804b005c04a4021802e03ca00fc0170501006e00b801a803b04e44db40138542004a001c003061a01ac48e892b063224a41888923063a224c01d8029121e03044e740039256014c035891d003a24ac20f80251246109c4cc802111260094491802b003a01ac48e801f005a01444958003044e19d2016c92b004a248c213806b123a007426e4025864e000a011c17b01a50086001802108d624aa00ec023003a243a011c02d125500861988928803b24ac489824d04cd000e0018893003a24ac0d28912803b0074011892300d624740018893003e24ac2b98271004a00844944025925601ac48e80031126007c2b8854d0cea0cf4012890f017e0e12012c57304e215bc2308023124601ac48e80031126007c4958025118202ac176892d086e090c482402380d624740018893003e24ac015819d0ae215cc2a682710cea014419e80a30a1a0272010c0a9118202ac034401d80d62474495841f13ea10ec491892b085200ca001c003120a00e4505801d006a248c0018905022a06a447e88d7006224ac213806b123a008420f886710d206742b8856f0a9a13444e080b70e1a1c24180833d066a0e340e383e113ee091c011401d9256007447e819b1225007601a892300062414495801d005a243a00ec06300ae007201ac003006500760608034800724ac00188fd035a11b448740039256062c00185710085000e001892300760074487806b123a0084495818b0a9a134433a84a9067a071c20981f7017a01f403783a6808701ac48e841f0a3d000e00e890f000603040214003925601ac48e89130042000c26a854d0cea133419e809d870a24a2001c92b000612b446b406b9256038c196805280d3119c496405388d624a2021c0bb006b091c494403393f62412016c1a1122500a6236892a803b0a6c49480291126007449180e1125a11a44954029925600a448e801d124600cc23481e10c2a24b2014c029003a248c0c2892b006a10ac016892d118202ac191846f125100d6230804302b900ce0148185063a1414230815c803b11c4494892b003a0c34188834d123900762108431006606144338869006a224c00e815d08c212ac28288c103c202e4035809d007a235c12c806900a5057600e8421094a133c028822502b900d6210818509b6118401a802d11810a6e237892a84cf0694449424d9226066c0d688fc83ff0c6413341e7842607fa0f2c98f066d054614d829c829f0d2c12640e186520382034c18500d102ce247878c815f0b0c4dc4013855a004c3e44017802e106c17b4017815e02cc0a780170b5d053e057898f0586123c2da40b3815e167c00b84950b5d02be00b80af131e02cc16784b08167028c00b8353131e02bc24580b3059a0dfc25940b584ea092405a40b3816602bc25040b38146005c1a940af802e263c26382bf015e0b0c25b40af89ae005c217898f098e028c15f80b30836105c161845d02a2053c26184470102132445c88bf079a079405781e7009207740da873489870b0c26144d7802e10bc4c784c7058604fc26144c781460d4a261c48f0bc112de24785fe896712542f985cb0436118a258c00d0943125424786288917122c2e585970292176a245c48b028204fc2cf448b8c4604f42d74463888e0204259445b88aa0ce222cc20f05ad0a1e22b808b050d111e1ef813f012d10be160898e88470ecc1c24197832e2214481818911f1107616582408833020c4c043c987ca03641e44017876e005c06943f7823a0fa41fb42938a5e0a4c2994415809a044a1fbc3350a1d08261b18568840b082414b820481270b2c049812e83f307e400787b68757261c1d587a8814f029c22643c982720ab41e3c9bd024d0eae2a284c687130fbc0504353801a16ba19bc3f1096204cc007c06b001d029e2248280804b00940534313887e10cc1404309827e05aa175c381080905ae1ef816b08010936220806f0499003e007852c82af003c0ab40f7801e03da086c00f02190ba60078446843b003c10e42bd801e1ffa04ac00f0129071600781c4853b003c14e4297801e15ea079c00f01e50a06007841c8037003c00d426d87e6121a011c9c30eae008a08ac0c7022a034a103c45508a21fc20e7c455040d052e0ac81ce8033) (ReplayFast.packedGroup 6 0xe417082e707261504280808f04da02bc227862507b60132047c2e705c202741c980090ac6148c01c864706d6023a04ec641015e1872047c63b0bae01e41ef85ab008f04fc200404380720b8417382e5067a102c0468047000a191c021864080af12543234047867a023401c82e105ce0b94326864500870e4c1ba82630a8d001620782e1000a1034171826d00860a5c4b8895512de11dc2bf8961014a096c0ca8046809b0b8c172836b06ad009e01c804d004e015c2d8808d007218f417382e3011e140429d83e1014e0e9403f8083010a03542ee84d30bf5023e2a0803905c20b9c1ca864280af0134013808f00ae0f6417082e705c6023431c83950a82002429d8563074a03541b68401029204fc30d85d3005e2774260408f809a009c02b83d905c20b941bb83d3068204a419d85630802052409f809d0c39015e2d38361025216a2020c0e701de0062013c027009a010403880d1011a023c02b85d50a4601bc01886450982124c30e405785c20b9c17183950a82151c29d840901f2015c24d85d280af0344170852300ae02a423a849b0c1502a6170849b0c7d023e068803905c20b9c17186430bba0e5429180570a821934307853b07c611d41d1408d8072023c32183d50c7901060268027011a0104047c3d107a618e2020c027009a01042958541011d02561b08400811f0b8417382e5072a0d1c31c404187ca047417382e305ca14ec17d83a500a6102c17082e3008102361f2811d00720b8417382e305ca190c31e840b07aa014c1ca85410a760bec1d2804190c621dc090804110ad013603c804c80df023c03740578946015c037c08d003500961658025025d01ae01c800c809b00e402682e105ce0f64035806f07a20e4c0048563092a1684247837f0c561004291813f0b9901ae170834f06a20254054806b091e0682054c86307fe21ea04ac86107fe21e2035c2e105ce0b941e88156804f00e401385c500d60f442e1406b80721714035848f0b8d01ae01c85c507b20b9c17185230b7601ac16182c90b7e16f40a0810280d7148c2dd80390b8a0b8417182e50912113c04a835700d614e409f833b0b2a0cfc071409580720dac2e2406b85c60b941ab85370801015e0478382804f015c035802700de036404e406b80ae009c0358095013b27942ea4095804e015c037c4950c3901ae17182e707b20e942aa847b023a04ec093828d01820f4c09d81250c7201e404185a880af009c01c8642806712443124027881600e402b809d0bba009c0358033073e02a417088ab0212278c43f4033873e00e41dd809505c20b8c195806f07aa18f405588e500ea00cc38540ab873e00e417083bb05c60cac054810912c1025601c82e105c621d404a8854815300e417082e3122a222c04ac32b077501ae01c809d004e02541f1839f00de01ac17082e705c6041c05d83a480df0b84173806e80d700e417082e310ca01ac430409d891e009e02b803905c20b94013809d0bba05141e8859900f2174c054834100720d842ee40a985c20b9c086409d804e00e417082e305ca148c326814507b2051c1e885b70c5601e431f853d06c2180422a80aa804f015c013406b864a0eea013c2e105ce01ac1ec83d1004e0e52035c0390c9a148c2ee405787ca01ac2a7800900ad02561ea863d00f2013600685b0807301341d68039012a26cc324409580720254026818b07660b940798637017204a431f80790b6e020c2a481cb0c2501be0378541072900e601c83e3012a0b8c172809d0a8214040ce409d8316015e1708062807311f404a804d03160eb4170819b0072175c02b83d50c7601e404e85390012018a02bc3ad009a00e42eb811d012a0b8417382e500ae0bf429c8409068218ec03c809c812b0d7c054840507e2062c1ea83bd075a0ecc17080630a8214ec08a863b0ba601ac04a411580f20dbc1b385a481530d7c1d683b306ce18bc07980a90c6d03ce2bc804c815310141f883d7009a062c17082e705c6072c1ca85410a7601bc1d1811d08ea172204ac3b70b810136054804d076e16fa037c2e705ca11f41f182fa809b062c05483b30c2e0b8417380950a9e154c0048407072a0f540378115009902561d680a90c3e025431583e305ce0b8c03583a50b9a035406d83f102b90256054809501e6173204ac18b075a02a430f83e500d6153c0048094831702a430e818b034315e4322418b8152187401c85d5076e062a0cec45106ad062e0c585c30576066c0e5806b0c1a127423a858e83370eb41f183eb0072175a0aec1eb0c1102761f4809c822b02a41d983690c2d030617382e3018102de1a78a0881530edc05b80a88207037c3e48499074902de08a80b701c701e42e040b781c6040c1f68115016e01e431d815d0ba502de07180b7020704541c084910c7d038e08a82e305ca0fbc2c3840505d60eb4305835f0c7218ec06d815d078a13ec2e940a9876e02a42ca84910b6e161c2ce80e30b3203ce16789b081c70aa41d985a506ce0b8c172813901e60fa4248801d0b6e13241f780e2815312441b783b7030a06741f78103075a066c07f80a9027a050c2dd40a9855202a42dd85d704fa036c469419b8b9204f40cd419d833a04f42f140f381e6166a0cec5e303370ab4054c0830151013617082e3009a0c820c2c3f1076e034c0a7805082af0c141ca41158922)))) (q (q (ReplayFast.packedGroup 6 0x1ca43a487510e421ccc3a5833508fe115c0dd82a50a5614bc29a82210b1214042a284e9090a05d41ab8397073a074c239842d010e0224002419f84d21bf436f86bd0e0a11fc19a808b13d50676010819b8022008a028c3f304da0a644df80d280430fd40a78051004106662478838832b086c1128796832306443f2419392f225f4188897483171a24045866a830f003c0c34189897612f40048565060e10020c3c189091e061a0c4c48f0d11061e33580710d6505e6247808482eb0f6c2b4415d82f209ba042c083010a1cc20abc157115e06244a741578332061a008c55f002104de247877282670f7c1aa84468263067c0c941298436232204cc48f0da5017602e8400802300442258099092a1a7424786a506f61e0c33080710d01049e19a808b0eed0046225849506da0fec1c3812701320044247875101060ec445e80a713a1004622483f507620042093c09906f61e0c092c09f117a048e04180850e51048624786b4822b0454090831105690486490831d1119045648a8919062e222a008c01101a5041e11981ff036e25b2008c011071e0bba077c3d107a6212a05dc48f0cd502e60b282648133157c04c40ad8cae04ec33240a586c21aca04cc0990762045a04cc00f07620264052814709260dec32e40a5891e0dec3524099876205240a2848f06f61c12035c48f0cb9015e03583b7000e01ac0ef82df03ba1cd400d857900ae00fc0068099027e013200dc0d1005a05d400d4099807e015c003857905b60afc006804d05be082c05c811480d7001c0838735000e034c065810702f60d2c1e7834f014e015c01f872301de02642bc806b001a0e241d980bb040e273c05288bf015a21f2035c06b06fe013408ac463012d041e2af800681cf053c4a440a78016034a052c2070142234204bc48f0fe101764d6806880af2794003c00700ba015c01f8097027a050c1db86c2812f001c02b805d007e1d3409b83b70e0101760c28056800f029c01f822900ba025c24880070452029202ec05d00ae01ec0f280e3059e081c05082411219029e02e8057007e025c420818508961d3407381a6812f017405b805680bb017402b8185012e0384003803f04521244052c9830ecd025e02b818500ba00fc11480a50922213c1db80970e21029601f8057030a017405384910149029e11483b7012e1b9403886c2814b1fc40388766812f029c05d83ef0b0e041c05282a105ae145428b897f09f2025c05a8740814b041c3e58737014a1fd2083c27d05061fd2052c2ab01ae048c264897f09e21454052848680bb015c01f883500ba041c3a6810d01c22102086c08307d2262c22881b2820f017402b80e38596079202ec7e100ba20d4038874c80bb1f8401f80e3106a148c420805d0a7e1114058410387a60bc420083a10685015e01f800d007e015c09f81490e9a148c04e4057813a1254291874d07be015c3d681e70205015e225883500ae040e01a87e081f311544f9409d892a0272079c4550411039e11280e681df086c112879a80e7034401280730061039e11487ac81c7086c11487e081830ed41c240bb8106021439640b986fe2132055c48f0f2102a609184c912fe00542788515014b113c0524007855e0ab43b34005800a001a053c2ad05561cb204bc3e9012e26dc3ea40a5930a07b204ec48f1081023e24787c2811b123c38c406b827e0514361404d891e1d9a023c0d702d500fe01f80470a461ae2023c04703ba0132023c047007e2794026841d03c900fe333803f011a1a840a0806b0d6d023602681dd011901ae1db806a811b19ec333811d009a082c16d81cb0af20a9c15f86950d721a1423e81bb05ea1a32035c667023a013401f8659027204ec35086b713661ae423e82bb03ba19ec026820b03961a3434a8249054a160428e866f037608c4342404d80d60edc026406b8cb20b7c350803f0272199c0c2804d807e1adc026806b0d420504291866680d7150c026c0470d7100fe026868500d619ec0268685007e148c22586670d5e01c61f48056809b0134070803e80d701ac350804d007e161c34a868d04ea092415082a9041e0a3a035c579007f1ae401f84910abe1a8201fc6b90cf600fc24886a0807f1ae434689e50cce072c34a803f0d0a0afc39182dd0cde082c2c0405788aa022c12e89a10411013635b804d092a1a82026c0470af21ae2023c48f0d6d010e1ee8361066a097404584570ab100e62b680b4806b00a40f1403384da10cc013c26d005a10fc01d401b80ea006a010c3f500de00840984005804e123c0024027800a00e40198039000a009c3238035008e171423e87b50bba04741f5806b0085011e01c803308fa00e400785dd023a0fac09b80438b6201e401c82e105ce0b94321808d02ad00d601c8647006a0ec42e280390c0a00e414182850c4a17a416f800d047616c201ac039006600e401a83b10b8900d601c80350bba190c170806307d6047423e803905ce0b942a0854b12fe0bec23c808d022601e42d881ef009617ec39185e8806b00e42488625001f0fd413d82c1001e04ca010c07100410016013804300720b8417380050c9a18fc324864507a20e4c0048563009a18ac03c85b706fe00d42f183df008d00d603a8034809b00e424a864c800b00e4026805708160012026c0430072027402683d10c8e02bc312404d813a) (q (ReplayFast.packedGroup 6 0x136032807700ca02e429e804c81731b6c373871301721c6c02680e313ca1b12071c71301930fac1b1818a817302e429186c481731b9c36d806786c60fa40c5404d80ca01dc38189e100ca009c38189e10db61c0c37382a30dde034c036866303ea138c1648391016a1bda009c0130e260134006865b00ce14f43734067801a196c03382c10ad602e40e582dd0db61bbc368815f08aa1bdc0ac816511e210d447d406780e21b12026c013009a0196006865a809b004c381804d0922148c38d404d80261c0c00986c50e2601c424886e70e36009e166801f0076034c0648a048027004c2af80270826058420580a703960eb4011899d0616129c1d98065032e0452013c53d0045004e0338013004e1bf436f818501dd009e00980e30db21b8c37684910e2a161c37a8275009a14544bf85870dea06143608413004e1f2438840e380260614226843f002a054c038816a8027004c0d286530dfa038c07086bd021a1c120d2c0130dfa054627a86bd023a038437f83ad0e0a0f54380833506c60f9c23e85128027104c0a880e101c60eb406981f5058a12440b586dd0de21c6437c82230025019e0d280670dfa1b8c10c817d030a1b0437682a10556161c37a8275127d069607080670dfa05f6248871482d71af424886c680cf045c03383b3030205ac0d282f10142054c22a891a80cf045c1d981a90302069c0ed822b00ce24440be41a9845e07ec1d981a782d60694178890908da24620d2c6ff09221c5a0bec6d309221b220b5c1af0df5054e36f84910dd1045e50480770845045608a86ca81df01c435e40dd892a20d205cc23b05b10026004848f0172125441c40b98012123c05c813b01b902e60028009091e213c0e5881f017203764f2875e817303bc06d82b306d605aa056c9e30125002624a8008812f0a0c15082d6809b0a8c155845880130f4c0028009009a148c04e8097028a278c24787fd107a1a941c6839700ee024c2a387b10fca13941528662814b0e340528396812f0dd424781b2809b2794004c3d3000a01342bc80090276045c3a680770e42113421f89a90e661d2c39e82a5130e09e41248582801301342bc83d3000a00243a6837507b210042b181b70e9500261ef804d0af20f4c0028375006a05f420080d90ac605ac00482b7130e1f7a026c005034e01342478097009204ec1ba81b2812f025c09d80b90a7a1c9c39881cb094e084c39d81a50b021c7a04bc375000a013422681d707a610042b0856312fe00240d883d30f52054c15382b700fe06a41308723046a261c056404d83ae027402b804d027614f40e584a7012e067406e80ab0572035c13f83c6834f00140eb83d3034e0dd40d641b78012261a0d6c48f035a012409d81b383d220f20d6c48f00ee02e420085610ac625fc00481ad0363261c3b141ad8f52054c15382b700fe06a411681bf040906a64c387ee834f01dc02b41a5891e1d120cec48f10490256124809482fb0f6c1e9874d0fc20d841ae40ad900e1ad4056878c814b02942a340dd83ae1d9c41281f3101102e60a2817c808f011c2c240af81b6037204ac2b1012902b61bb814507a6017204ac27f0171022610f814a800b1254002809501121e0c0cc4089812a02bc044800f015902be04a819d015e123c38a419d801e123c0578089000a0254359875f06fe0f7c39180ef100a01743c5416f843e05ba0cdc49513b5044624786dc812b067404a40dd84f2044204ac0050f06025400283fb03360044247865d0dba0ddc24a87050e46057c37886d302b203720cdc095000a123c24a853d0e09025604a819a8343123c24a87b081d7123c33f4095800a1e0c04480eb00920f7c09d83d30129067e21284fe81d702242b0897f0092125409d83df136e03ac0c3c48f102503ae00282c500ee104c058c0eb0389012624a8048811314f4002404382760222002c005015e010a056c0ad027e0514360404380860014058848f0dd204ec0078730816300140078187000a010c24780b10396129c03b86f9032b1b4c37885750db9062e10981bb056e0cd422a8506830f00140078043028a04ec002848f031605f2058c17d027e1b1a052c40908fd010e00280af0086001424786e9001e1cc43e781cb0fb202261ef81f2808700140578043091e03ba021c005015e123c05880890d660014021808703410226002848f0162061c0448011014a021c0078726830f02c40c3800481130ddc1ed8088816302c40ca848f000a1c540cf81a1801e1d7a0cfc2b706d605ac06b81cb103d065600280af091e0014038818b80ee003c25381cb0e761d1439385750e3d05d61b68086828f120c00141338472156a052c377014904c62288730816302bc0024085810a062a043c13f0265011e114819480870db4052403386da195a002c36b092a00cc0ce80050fba1b7c39483d3010e05a43e882b3008d00ce24a80b10332001401980b1008601c441c40b180660adc002819d016205a40c68131008e203a098c3f3024d00ce0ce80330093123c3a84033833a1d241e98005016205a439e874b0066102c39982790312044c1d7804902621d1a058c6bd0dfa02c4021870481630fcc09386bc811310040ea82110161021e24787e480a3123c41e4005800a06740a0814700a2124c363400580a2067408b807704d201b4069818d03ea0314153819f0276) (ReplayFast.packedGroup 6 0xd406c80930a7a0e7c1fd819b003e005c068802a81b301e400440938a7a024c09580cf80f20322061c161018503360c78190806700cc0094009820a0022051c0a3024901761e8805c80eb0f440c44031891e1d6a011c47f0cda008a015c1831291009e22a8130804b009c0128075006100960688024804f0b2c015807d038214a200cc0d1003201bc0134093812603a40728018809b084c02640c98012066a019c3750065031624786f8816301e402b407f80fe1ab2056c48f0d65025e22a895c811312543e3848f0af21f3a03fc3710205016e24786e880b3084c07c403b892a00ea029c523092a279401dc48f0ff9009e07484c080470adc2ae401d80ee0072010c99113de02d200ec01d0a7a007416f801d0af2008401189e503960b6c0af82a70142285c01387a10f3a1dac3d3872504ee059404588cf0cf2254a013ca170142009c3e687710b261f5a013ca1708fa082c013801f017a05fc0b1402783761c743ba8027023a022c1528524804f1dd412487788047082c00e857900421f1440587f30f260a940dd815913ca072c3b4815f104e04740508a1710d60762010c4a7003b008c00e87fb003a014c408803b1086009c38182790492016c00e80531022092438182790076210c01387e308a6275c010883e80a7007401d8843004e016402980ad0fc5014e1b183350f5e11441f382c7042606ec15c833900fe04bc07880d28077148c013c01d0f5e1d3c013803b0e06204406b884307d60aec03c811d0e061fec41b847d054a092402082791076034c1ea80c5066a0d8c22882d10a5614bc29a8501065e142c1c884e906ae09940de8089049e056c0a640418426125a01dc097003a009c42187af02c202c422887fb058a034c4f18053049609cc3bf803b03e2087c02040b1803a1c0c0b080970f5e1d3c41f80d90ff61c0c06989e3049609ac3bf828502b22362013c079004e025e00e87af00f220dc071874e80b704d441f845113ad016603c88368047041401140538ede03d4069404d811611540678039899627ca00ec01d007201e43dd403980f200e400e8a00807301e4291804d1262088c1518039003a1d7440e813904fa0b5c28a897f1289013603c805880770a7c100827280730b4c011c0790045007600e803909221f1201cc2d3067a008c29180550e4a1ef41368139055a0f541d587c0803b014c01c82d3067a008c00e8491020a209c01d80ad0fe500ee151803b016a202a00ec03905a60cf4011804d0072014c169833d0046124450a82230ed2209c40580970a2a25fc1f4801c80a70b4c19e8023020a014c16380ad01a601b40fa405380720b4c19e8023009a00e4066822305a60cf401184130162016c02940b1820a0b1405840b98506263404b405b85a60cf40118a03012e14544bf849104ba1fca026c13900a500e611182a300b60b4c19e80230a460154498826d009a1d943a187390ec20f5401c8986809b04e4026897f0a2a0b5c04b84b8809b1ea4026405b867a016602a89a880a712443b4404d928a208a01dc1bb041e13f427281d0804700ec41b8a0100ee004c011803b0f7620dc3f5804d103a016c401403b80b2004c05c803b00ee03243bf87af043e014c40885810ff5032624087e308a608f43bf87af043e007c0af87fb13e201060ac8938807702e402c801300ee010401d87e280831ebc10981bb057211f4020828b07860a441b183ca80831ebc10981bb057211f406880190ff60a9402089fd0a39014e0688177003100ee0b0803b00a502e62488058808301040b840598026016403b88430046210c3d787e30376084c0648811056203bc3a780ed0a0602e441f40ef8f5e038e03387e281931ebc3f1894700ce1d3a061c0bf0001016603b805880cb022c07940598026016403280230f89019602c8363066a088c01180531016058442983d5068a14d401d84e902961e4a011c2cd004501661b1833500b21fcc3e282a310a6198c1ea87b880b3148c1b1833500b21c943ce83e9023a0ab422a821901161ef4079833907aa127c14a82fd071a0ec43e0405985460164033804d0e721d0c0b6827504921afa02cc04d0f9a1fb43eb828907aa0924129819f05a100ee02c80c280470344011801f007606ac502405b82da162c05a404d803e00a622f89a8804700a44d4401380ca004c2af8022802701341d6806503fa016c032804d0026279425383b30902024406487110d9a0bfc22884390a7a0284209830312f503261d984810a7a02842098181060611441b98193017e0b7a02dc065009a004c064805b04721c641d981330ad6095c253809101fe1be436386e90da6037c21c821511bd032603289e500ca03242bc8714819315e436387190dba0f9429e836303161ba2031c20300c50196009804d00ca061403b80c90dfa1af432981170e0a0fac0418451041214e437f833b07aa0b42064c077019203dc0b540c9827a01dc08b84910cb90196026818500c902e603f83e1066a0d8c22d4065809a019437e801502f90196011804d0026019405c81510dbd02e624880b9002a1b1a05cc0b9002a1c1205cc0b9002a1b7205cc2a305aa00541d683630de21c6438b838d07aa0fdc14982d0802b038400a406583c2019437e801502f9019603280b90192124436a40b989221af2032c0650dba019c363406583c20056209845f0029))) (q (q (ReplayFast.packedGroup 6 0x20ba014c0010d1d009e000867c804b000433840238002196a00fc0010d750076000884880370004422401980021aaa00bc0010fcd004613e80d7055a085c04080a8801b0d9c083400980020072002c0050762015a002c3b7000a1b3c0044005800a124400840058012000401a800480130edc00783b70002002429186bb13ca1244351400980120edc000800d0d0d00261db80010012005c0068668802f0864169825f013e226404588c9117611ac16a8958801f00040064009876e003c0048001001a0004343866903960a1c34b400f876e0042004c00f0012005c03d86a5019a1d443f280810482027c050805e802f02dc0084009801e0022008c001001a1a8a004c09f07c2002400887510fca20f441c80850142047422a838d07aa0cd4079885b0a4100460608a088013000404f83e10e9e20dc35187e310760e1c08e808306ca0cd41c683d5001203ca007c579076e0004002c00d0d7500060008005005600ea004c8590a410016002857913ca0004247873a800b1b3c0028001011215e4247837f100e0f440434005802e000424785790d21000600b83fb0056000400281a10022112c04e80c9092a123c0cc818d0d4a0ddc004813f03ba01240398387016a028410d8096801300ac0008495091e005c00281a1002202743528051089606641bb81e8800b00ac0008017000a03240cd8495091e1a940a2837f005a01440f4800700ea01a43c08009001e061c13c8415075e20c2007c0fb141900260158001019200b40cd80490086278c5068186800b071c015800107f6005c0028049092a123c352837f044a009412087e50142226404b4005838e00ac0008017092a123c352837f02c20024002806703310016015800100a20f4400b86a5005a00140c382b3005600041d8830901be0272004c0170056000424a848f0d4a071c0b08781048a04fc0b7400582e609bc08c81b4800300ac00080050012112c4f280a5000a000401580090896028c1e8808f0086003c39181cb02ea1e52007c3df000a000401580090896023c0a280a306fe123c02e876c800b000400d802700a601ac225802f000a095c02d40018056005c0078001028a27940e5801906fe123c3a2876304f207a403a8057082a0ebc01840198056000400c81cb0e46003c1bf848f003e0f4402180870fb1007e112848f023a00ac0318821088e0adc01c824904f213142328873021d0066015800113ca003c0a2837f091e0064011876300960a1403a81128033123c007837f00560004004802d028a005c1ef801907a2010c02e81e900ea021c3bd8057026e0ebc0ae878701aa27e200cc00f000205140d180aa800b0f4401580170066021c0264001801e006c000872300b608444f2802b091e1b1c22a80388003071c0b0801b002e01540ac800507fe034c000834f02f5001600d80530056005c00c8005006607a40464019803601540ac800f038e05841bf8250801f071c0b0801b0056005c03f8027001200b4007804713ca1c8c05d80430276123c34c868902e60adc00c81b5005200dc01f83af00c1003e015801b004e01fc1e88017003e0a1427f843d0822261c01f800f017604ec027848f075e1ab202dc02b00b501ae015811080a7006c015805280ab00ac04c40478056005c2478672804f00ac00b806a803700ac00b83fb008e077c4f282db05be0afc0ee823f0772006c04d838b00aa277405688d1117a04fc01340ad805605e2055c02b016502962478726814700ac24787be80c700ac24787ee808f00ac00b89e500fe011c1ff82df05b6077415f8161047e0ee400d8091015a0bc403140478056005c03f89e503860b6c16f82bf03ba058411f83b90036123c023408f8056005c075407f8056005c090405984ea0162023c07f0d6500ae01a808f008e05241ff8579002e0fec291802b013e048c12f88990251011e24a808f0af2005c34083ff07fa0fec02380110896001c34f83870d3a0e34291809f0cc2022c42c83f6808f005c34083ff07f6148c04f86611132022c023408f806a12542bc808f0a46005c1fd837f0145011e12080471191028e04f812301460e1c2258241008e22ea047c579002e1a0404785230cc1023e03881e70d3a112c33b4039888e020415b803880db00dc07e4067844a04fc1e987f9095e106202cc2a1139900ae0158141027e1a02015c65f02921ca200bc01700560162029c48f0e2d00ae1d88016803f0a940ac828504a9005e00f802b002e014c25382df039602ac11c815f011e019c0ac88f504ee0672033c48f1011007e00b802b00a60ffc25380ab039614f416f8239003e030c0bf80bf017a055a029c579005700ac029805980f20012029c3b10057125403c8017013a0374291803500ee1d343f080670f59006613781730059005e015801700f215e403b80090032129c0e580c5091e0654374404d8012279a00cc0170af20e7c1fd801901a2060c0734023891e1c7a00bc0170046033a014c3d10755008e03c802b00ee007c011401780ee00ac03c801f0046068400b80d1073e060c1e783fb07f2125402982a500a206341c68397091e151c2a887e4804701b429180290a4e0a7c1538495031a029401187dd0f5601344074023816a022c23f80230a56037c27580590f4502960c68749014a1d2a05ac0a50fbd018e0318342812702d44f787c88057) (ReplayFast.packedGroup 5 0xbc264849f0106024400286fb00660d6c1e083ab105500ce008836f0d3500be0088017106202440a3401b802202444c58746803300441d6802a802f0044019802a802b005400d8019002200ac4f2802f012200d40388016806b004429e802a8067004401a4015802a00ca01ac633136100ce0088185076e04b40ef80a7012201f403081dd12220b7c0dc877c802b00cc00a8077089a110c0488011075a0edc00080d3006a07d43a38829105620b41538048806b024429e81cb0142073c07f84d911a9005603b80148023013c008804d07de01dc175801480231244027804b009e161c01880110d1601444cb803d00b2146425e804f05a60eb41db8007015e1952008c04f0b0e00c4023803d05a60eb41db800700a6004413e80db006a148c3a980ff070a0de44714035809e161c0188047076e00d4029c2ab00a2265c01e82d300021bac225805904ea092412086d70a2e21b4437810e808f01440278047076e1b82023c051008e148c3954047809e047c2c383ad008d014602682cd1362013a026c04d009d011e082803d006203fc26c83a8807b013c1d68047009e0244179803d0b0e14c2027c0090033003c00c404d8922012e1d6801c808f124400ec847008e1c3c025801d030a1d6c40083e5004e07cc41881cb0061012e04880470e1e012c4f28830809702440a180330d59011e1db801c806b06142c38031075a015c06d827d076e0b4c07f80350896265c12088dc80630134023804d00661cfc018804b07de0bac40a807101c21f4a025c04b0eaa2032025c04f102a013429e87d300660244025404f806201341c089e501220edc3798a090a7a0eb417580ff09b20e240e788d4809b0134406811b009a20342bc881b0d26279439f8785009e1e941128982809f013440689e50e7e15e440d86930896095c40a81c90fa501363aa804d006a1f4a026c0510f4a013c39f804d03cd0146027873f00620134349844b102a0de4248881b07de038409387d2809f0614018404d8d26050c00286f2809701c439f403d85e600f428140258012009201dc0090076086401c404987aa0eaa023c0330121010619584be804304e40104033830a0022013c283079100960078491003d004e0148043002600ec15f872305ba095c012820b0b02009a009c043005209244f2802d056604740098025046e009c1528579008211f400f4013808600a412489e5005a09dc0098027000a01ec2bb80230066007c06b809507d6142424f806480270a940dd820d02b205540e640018002004a021c0010d2d00ee000868680730004351403380021ac2018c001103100be0008758805b0004334402b8002)) (q (ReplayFast.packedGroup 4 0x24256801b0016007420580410002002406380048003006c000840b003a002c020800f0212007a006c01702160424013802880130064008400380120094001800d11cd003e0108013001e00544b4401392ca004c4b0402b8056053c1e780cb0016060a002c00500de01b2004c88110fe0054441400580120012015c4030009004647388eb002223b2014c88f021222ba013c88b002a224200bc029004e005c00a88b08053258c457800312d5009e455800d12c90096476801711d1008e00283b70001007e00f80231232003c4904023802a004c48a402192d6258c0088966803f247c48b8011124900060008004803b0ecc002401b876e0012001c31d000500661b38002802f0c6c00140158632000a009c315000500461888002801f0c3c001400d863e000a005c3ad000900060008079075a034c1a7835100160ecc03089a5000d002601b8101096a03f2002c00f00120012003c333001a000a002c029002200e400282a10046004c0168167055a005402182490126008405c8007003e1e0c01d4015802600b40088039000a008c014802502d2009c01f4013802200e429180248023072c0094003809e00444f28091002a26cc0e58031075a02c400e84750005004600a8079002200ac0c28011002e20c400c80570e8e0aec34d801b07ce) (ReplayFast.packedGroup 0 0x15840b003a000400380450006003401140018002102c00e800b0082)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16061 : (runProg 6 (evenMask 217) (s16061,get4 s16061 0) p16061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h39 h56 h64 h78 h80 h103 h108 h120 h124 h126
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u122 := (R (R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126) u128 128)
  have u118 := (R (R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126) u128 128)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u106 := (R u122 (R u108 (R u74 Z2178 74) 108) 122)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u121 := (R u126 (R u124 (R u122 Z2973 122) 124) 126)
  have u90 := (R u126 (R u124 (R u122 Z2985 122) 124) 126)
  have u123 := (R u124 (R u122 (R u108 Z3081 108) 122) 124)
  have u116 := (R u124 (R u122 (R u108 Z3092 108) 122) 124)
  have u92 := (R u124 (R u122 (R u108 Z3094 108) 122) 124)
  have good : Claims4 f s16061 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5616 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1187,(R Z2457 u44 44),Z4419⟩,⟨⟨Z308,Z6771,Z308,Z308⟩,Z1424,Z3211,Z4815⟩,⟨⟨Z562,(R (R Z7412 u80 80) u92 92),Z562,Z562⟩,Z1789,Z3570,Z5006⟩,⟨Z985,Z2071,Z3861,Z5372⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5692 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1215,(R u49 Z2526 49),Z4532⟩,⟨⟨(R Z351 u103 103),Z6810,(R Z351 u103 103),(R Z351 u103 103)⟩,(R u29 Z1501 29),Z3337,Z4853⟩,⟨⟨Z729,(R (R Z7455 u80 80) u116 116),Z729,Z729⟩,(R Z1840 u44 44),Z3633,Z5211⟩,⟨Z1007,Z2209,Z4007,(R Z5438 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5742,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1251 u120 120),(R u118 (R u113 Z2713 113) 118),(R Z4651 u106 106)⟩,⟨⟨Z398,(R (R Z7080 u80 80) u123 123),Z398,Z398⟩,(R u93 Z1582 93),Z3439,Z4928⟩,⟨⟨Z787,Z7523,Z787,Z787⟩,(R Z1946 u6 6),Z3707,Z5252⟩,⟨(R u93 Z1082 93),(R u45 Z2299 45),Z4087,Z5494⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z6309 u80 80),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1377,(R (R Z2837 u103 103) u120 120),Z4773⟩,⟨⟨Z533,Z7339,Z533,Z533⟩,(R u49 (R u1 Z1669 1) 49),Z3528,Z4969⟩,⟨⟨(R (R (R Z934 u66 66) u90 90) u114 114),(R Z7688 u92 92),(R (R (R Z934 u66 66) u90 90) u114 114),(R (R (R Z934 u66 66) u90 90) u114 114)⟩,(R u39 Z2032 39),Z3758,(R Z5293 u106 106)⟩,⟨Z1148,(R u45 (R u39 Z2393 39) 45),Z4250,Z5536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5642 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1198,(R u49 Z2492 49),Z4471⟩,⟨⟨(R u39 Z319 39),(R (R Z6782 u80 80) u92 92),(R u39 Z319 39),(R u39 Z319 39)⟩,(R u29 Z1470 29),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4825⟩,⟨⟨Z571,(R Z7424 u80 80),Z571,Z571⟩,Z1815,Z3577,(R Z5014 u106 106)⟩,⟨Z992,(R (R Z2081 u103 103) u120 120),Z3880,Z5385⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5708,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u56 Z1221 56),(R u49 Z2579 49),Z4550⟩,⟨⟨Z360,Z6825,Z360,Z360⟩,(R u29 Z1554 29),Z3357,Z4862⟩,⟨⟨Z748,(R (R Z7466 u80 80) u123 123),Z748,Z748⟩,Z1851,Z3656,Z5224⟩,⟨Z1018,(R u108 Z2220 108),(R Z4023 u106 106),Z5454⟩⟩,⟨⟨⟨Z141,Z5782,Z141,Z141⟩,(R u29 Z1255 29),(R u126 (R u118 Z2769 118) 126),Z4691⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z7110,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u93 Z1592 93),Z3464,Z4941⟩,⟨⟨Z797,(R Z7544 u123 123),Z797,Z797⟩,(R (R Z1950 u6 6) u54 54),Z3713,Z5259⟩,⟨Z1096,(R u45 Z2305 45),Z4207,(R Z5511 u90 90)⟩⟩,⟨⟨⟨(R Z218 u6 6),(R (R Z6343 u80 80) u123 123),(R Z218 u6 6),(R Z218 u6 6)⟩,Z1383,(R u56 Z2847 56),Z4779⟩,⟨⟨Z543,(R Z7356 u116 116),Z543,Z543⟩,(R u113 (R u65 Z1695 65) 113),Z3534,Z4978⟩,⟨⟨Z960,(R (R Z7699 u92 92) u116 116),Z960,Z960⟩,(R u39 Z2037 39),Z3763,Z5306⟩,⟨Z1169,(R u45 (R u39 Z2397 39) 45),Z4295,Z5550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5658,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1204,(R u49 Z2505 49),Z4496⟩,⟨⟨Z332,(R (R Z6787 u80 80) u116 116),Z332,Z332⟩,(R u29 Z1478 29),(R u64 (R u56 Z3273 56) 64),(R Z4837 u90 90)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R (R Z7438 u80 80) u92 92) u116 116),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,Z1821,Z3594,Z5023⟩,⟨Z996,(R (R Z2133 u106 106) u121 121),Z3884,Z5407⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5716,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1232,(R u49 Z2591 49),Z4568⟩,⟨⟨(R Z377 u6 6),(R (R Z6833 u92 92) u116 116),(R Z377 u6 6),(R Z377 u6 6)⟩,(R u29 Z1564 29),Z3395,Z4871⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z7493,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u108 Z1862 108),Z3675,Z5234⟩,⟨(R (R Z1037 u92 92) u116 116),(R u124 (R u108 Z2278 108) 124),Z4031,Z5463⟩⟩,⟨⟨⟨Z164,Z5810,Z164,Z164⟩,(R Z1329 u58 58),(R u56 (R u39 Z2795 39) 56),Z4734⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z7148,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,Z1604,Z3489,Z4947⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7582 u92 92) u116 116),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u118 (R u70 Z1969 70) 118),Z3719,Z5267⟩,⟨(R (R Z1119 u6 6) u54 54),(R u45 Z2330 45),Z4215,Z5521⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z6477,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,(R (R Z1411 u92 92) u123 123),(R u64 (R u56 Z2860 56) 64),Z4794⟩,⟨⟨Z550,(R Z7398 u80 80),Z550,Z550⟩,Z1723,Z3540,(R Z4990 u90 90)⟩,⟨⟨Z970,(R Z7739 u123 123),Z970,Z970⟩,Z2041,Z3794,Z5335⟩,⟨Z1175,(R u109 Z2412 109),Z4367,Z5576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5667,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u56 Z1210 56),(R u113 Z2516 113),Z4516⟩,⟨⟨Z347,Z6798,Z347,Z347⟩,(R u93 Z1489 93),Z3320,Z4848⟩,⟨⟨(R u108 Z600 108),(R (R Z7447 u80 80) u116 116),(R u108 Z600 108),(R u108 Z600 108)⟩,Z1830,Z3616,Z5046⟩,⟨Z1003,(R (R (R Z2160 u10 10) u44 44) u58 58),Z3983,Z5421⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5724,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1241,(R u56 Z2647 56),(R Z4595 u106 106)⟩,⟨⟨(R u70 Z383 70),(R Z7069 u80 80),(R u70 Z383 70),(R u70 Z383 70)⟩,(R u29 Z1568 29),Z3430,Z4893⟩,⟨⟨Z783,Z7508,Z783,Z783⟩,(R u45 (R u39 Z1886 39) 45),Z3682,(R Z5242 u90 90)⟩,⟨(R (R Z1041 u92 92) u116 116),(R u124 (R u108 Z2288 108) 124),Z4048,Z5472⟩⟩,⟨⟨⟨Z172,Z6139,Z172,Z172⟩,Z1368,Z2828,Z4745⟩,⟨⟨Z519,(R Z7309 u92 92),Z519,Z519⟩,(R (R (R Z1653 u80 80) u92 92) u94 94),Z3505,Z4957⟩,⟨⟨Z894,(R (R Z7637 u92 92) u116 116),Z894,Z894⟩,(R u39 Z1999 39),Z3735,Z5272⟩,⟨(R u70 Z1133 70),(R u45 Z2383 45),Z4232,Z5531⟩⟩,⟨⟨⟨(R u78 (R u70 Z288 70) 78),Z6537,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,Z1416,(R Z3021 u60 60),Z4803⟩,⟨⟨Z556,(R (R Z7405 u80 80) u116 116),Z556,Z556⟩,(R (R Z1761 u66 66) u114 114),Z3564,Z5001⟩,⟨⟨Z980,Z7772,Z980,Z980⟩,(R u56 Z2046 56),Z3823,Z5358⟩,⟨Z1181,(R Z2433 u103 103),Z4402,(R Z5598 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5620 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1193,(R u108 Z2466 108),(R Z4450 u90 90)⟩,⟨⟨(R u39 Z309 39),(R Z6773 u116 116),(R u39 Z309 39),(R u39 Z309 39)⟩,Z1425,(R u64 Z3216 64),Z4816⟩,⟨⟨Z563,(R (R Z7417 u80 80) u116 116),Z563,Z563⟩,(R Z1812 u103 103),Z3572,Z5007⟩,⟨Z988,(R (R Z2077 u103 103) u120 120),Z3866,Z5376⟩⟩,⟨⟨⟨Z88,Z5693,Z88,Z88⟩,(R u56 Z1216 56),(R u49 Z2532 49),Z4534⟩,⟨⟨Z353,(R Z6812 u116 116),Z353,Z353⟩,(R u29 Z1502 29),Z3339,Z4854⟩,⟨⟨Z745,(R (R Z7459 u80 80) u123 123),Z745,Z745⟩,Z1845,Z3642,Z5212⟩,⟨Z1008,(R Z2210 u44 44),Z4008,Z5443⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5746,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1252 u120 120),(R u118 (R u113 Z2714 113) 118),(R Z4655 u106 106)⟩,⟨⟨(R Z404 u80 80),Z7083,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u93 Z1583 93),Z3460,Z4931⟩,⟨⟨Z794,Z7531,Z794,Z794⟩,(R (R Z1947 u6 6) u54 54),Z3708,Z5253⟩,⟨(R u93 Z1083 93),(R u45 Z2301 45),(R Z4095 u106 106),Z5498⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z6311 u80 80),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1380,(R (R Z2838 u103 103) u120 120),Z4774⟩,⟨⟨Z536,(R Z7345 u92 92),Z536,Z536⟩,(R u49 (R u1 Z1675 1) 49),Z3530,Z4970⟩,⟨⟨Z936,(R Z7689 u92 92),Z936,Z936⟩,(R u56 (R u39 Z2033 39) 56),Z3759,(R Z5297 u106 106)⟩,⟨Z1154,(R u45 Z2394 45),Z4251,Z5537⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5646 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1201,(R u49 Z2493 49),Z4479⟩,⟨⟨(R u39 Z320 39),(R Z6783 u80 80),(R u39 Z320 39),(R u39 Z320 39)⟩,(R u29 Z1471 29),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4828 u90 90)⟩,⟨⟨Z573,(R Z7426 u80 80),Z573,Z573⟩,(R Z1817 u103 103),Z3589,Z5015⟩,⟨Z993,(R Z2082 u120 120),Z3881,Z5389⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5710 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1228,(R u49 Z2588 49),Z4551⟩,⟨⟨Z370,(R Z6829 u92 92),Z370,Z370⟩,(R u29 Z1555 29),Z3359,Z4863⟩,⟨⟨Z750,(R (R (R Z7477 u80 80) u116 116) u123 123),Z750,Z750⟩,(R u108 Z1853 108),Z3671,Z5225⟩,⟨Z1021,(R u108 Z2224 108),Z4027,Z5455⟩⟩,⟨⟨⟨Z158,(R Z5801 u106 106),Z158,Z158⟩,(R u93 Z1292 93),(R u126 (R u118 Z2780 118) 126),Z4706⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z7112 u116 116),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u93 Z1593 93),Z3465,Z4942⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7567 u92 92),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u118 (R u70 Z1960 70) 118),Z3715,(R Z5261 u106 106)⟩,⟨Z1106,(R u45 Z2310 45),Z4210,(R Z5515 u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z6387,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,(R Z1407 u92 92),(R u64 (R u56 Z2857 56) 64),Z4783⟩,⟨⟨Z544,Z7362,Z544,Z544⟩,(R u113 (R u65 Z1701 65) 113),Z3536,(R Z4981 u90 90)⟩,⟨⟨Z967,(R (R Z7706 u92 92) u116 116),Z967,Z967⟩,(R u56 (R u39 Z2038 39) 56),Z3764,Z5322⟩,⟨Z1170,(R u45 Z2398 45),Z4296,Z5554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5662,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u56 Z1205 56),(R u113 Z2511 113),Z4511⟩,⟨⟨Z334,(R (R Z6791 u80 80) u123 123),Z334,Z334⟩,(R u29 Z1479 29),(R u64 Z3274 64),Z4839⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R (R (R Z7442 u80 80) u92 92) u123 123),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,Z1822,Z3613,Z5024⟩,⟨Z997,(R (R Z2157 u44 44) u58 58),Z3885,Z5411⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5718 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1233,(R u113 Z2613 113),Z4570⟩,⟨⟨Z378,Z6840,Z378,Z378⟩,(R u29 Z1565 29),Z3397,Z4875⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z7495 u116 116),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R Z1867 u116 116),Z3677,(R Z5236 u90 90)⟩,⟨(R Z1038 u116 116),(R u124 (R u108 Z2285 108) 124),Z4032,Z5464⟩⟩,⟨⟨⟨Z165,(R Z5846 u106 106),Z165,Z165⟩,(R (R Z1330 u10 10) u58 58),(R u56 Z2796 56),Z4740⟩,⟨⟨(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),(R (R Z7296 u80 80) u92 92),(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106),(R (R (R u74 (R Z509 u66 66) 74) u90 90) u106 106)⟩,Z1606,Z3498,Z4951⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7584 u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u39 Z1984 39),Z3721,Z5268⟩,⟨(R (R Z1120 u6 6) u54 54),(R u45 Z2331 45),Z4219,Z5522⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z6511 u92 92) u116 116),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,(R Z1412 u123 123),(R u49 Z2907 49),Z4798⟩,⟨⟨Z551,(R Z7399 u80 80),Z551,Z551⟩,Z1735,Z3542,Z4992⟩,⟨⟨Z971,(R Z7742 u116 116),Z971,Z971⟩,(R u56 Z2042 56),Z3799,Z5339⟩,⟨Z1178,(R u109 Z2420 109),Z4378,Z5580⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z5671,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u56 Z1211 56),(R u113 Z2517 113),Z4519⟩,⟨⟨(R Z348 u103 103),(R Z6800 u116 116),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u93 Z1490 93),Z3325,Z4849⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z7449 u80 80),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,Z1831,Z3617,Z5050⟩,⟨Z1004,(R (R Z2161 u10 10) u58 58),Z3995,Z5425⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5733 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1244,(R Z2652 u60 60),Z4599⟩,⟨⟨Z385,(R Z7070 u80 80),Z385,Z385⟩,(R u29 Z1569 29),Z3433,Z4897⟩,⟨⟨Z784,(R Z7514 u92 92),Z784,Z784⟩,(R Z1920 u103 103),Z3684,(R Z5246 u90 90)⟩,⟨(R u29 Z1044 29),(R u108 (R Z2290 u106 106) 108),Z4055,Z5476⟩⟩,⟨⟨⟨Z175,Z6155,Z175,Z175⟩,Z1369,Z2831,Z4746⟩,⟨⟨Z522,Z7312,Z522,Z522⟩,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z3506,Z4961⟩,⟨⟨Z900,(R Z7639 u92 92),Z900,Z900⟩,(R u39 Z2001 39),Z3737,Z5276⟩,⟨(R u118 Z1134 118),(R u45 (R u39 Z2384 39) 45),Z4234,Z5532⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),Z6539,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,Z1418,(R Z3023 u60 60),Z4807⟩,⟨⟨Z557,(R Z7407 u80 80),Z557,Z557⟩,(R (R (R Z1762 u66 66) u106 106) u114 114),Z3566,Z5002⟩,⟨⟨Z982,(R Z7783 u116 116),Z982,Z982⟩,(R u56 Z2047 56),Z3830,Z5362⟩,⟨Z1182,Z2435,Z4403,(R Z5603 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5624 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1195,(R (R (R Z2485 u80 80) u110 110) u128 128),(R Z4451 u90 90)⟩,⟨⟨(R u39 Z310 39),(R Z6779 u80 80),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1427,Z3237,Z4820⟩,⟨⟨Z565,(R (R Z7421 u80 80) u123 123),Z565,Z565⟩,(R Z1813 u103 103),Z3574,Z5011⟩,⟨Z990,(R (R Z2079 u103 103) u120 120),Z3868,Z5377⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5697,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u56 Z1217 56),(R u49 Z2577 49),Z4535⟩,⟨⟨Z358,(R Z6818 u92 92),Z358,Z358⟩,(R u29 Z1505 29),Z3351,Z4858⟩,⟨⟨Z746,(R (R Z7462 u80 80) u116 116),Z746,Z746⟩,(R u108 Z1846 108),Z3649,Z5217⟩,⟨Z1009,(R Z2211 u44 44),Z4011,Z5444⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5756,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1253 u120 120),(R u113 Z2719 113),(R Z4671 u106 106)⟩,⟨⟨Z406,Z7087,Z406,Z406⟩,(R u93 Z1590 93),Z3462,Z4932⟩,⟨⟨Z795,(R Z7540 u116 116),Z795,Z795⟩,(R (R Z1948 u6 6) u54 54),Z3710,Z5257⟩,⟨Z1091,(R u45 Z2302 45),Z4103,Z5502⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z6313 u80 80),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1381,(R u64 (R u56 Z2845 56) 64),Z4775⟩,⟨⟨Z539,Z7353,Z539,Z539⟩,(R u49 (R u1 Z1678 1) 49),Z3531,Z4973⟩,⟨⟨Z941,(R (R Z7691 u92 92) u116 116),Z941,Z941⟩,(R u39 Z2034 39),Z3760,Z5298⟩,⟨Z1155,(R u45 Z2395 45),Z4252,Z5541⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5653,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1202,(R u49 Z2497 49),(R Z4487 u106 106)⟩,⟨⟨Z328,(R Z6784 u80 80),Z328,Z328⟩,(R u29 Z1476 29),(R (R Z3261 u125 125) u128 128),(R Z4832 u90 90)⟩,⟨⟨Z582,(R Z7430 u80 80),Z582,Z582⟩,Z1818,Z3591,Z5016⟩,⟨Z994,(R u45 Z2084 45),Z3882,(R Z5402 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5711,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1229,(R u49 Z2589 49),Z4552⟩,⟨⟨Z371,(R Z6830 u92 92),Z371,Z371⟩,(R u29 Z1556 29),Z3366,Z4867⟩,⟨⟨Z767,(R (R Z7484 u80 80) u123 123),Z767,Z767⟩,(R u108 Z1855 108),Z3672,Z5229⟩,⟨Z1027,(R u124 (R u108 Z2274 108) 124),Z4028,Z5458⟩⟩,⟨⟨⟨Z159,Z5802,Z159,Z159⟩,(R (R Z1304 u90 90) u121 121),(R (R u118 (R Z2783 u114 114) 118) u120 120),Z4707⟩,⟨⟨(R u65 Z446 65),Z7114,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1594 93),Z3467,Z4943⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7572 u116 116),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u118 Z1962 118),Z3716,Z5262⟩,⟨(R Z1116 u6 6),(R u45 Z2312 45),Z4211,(R Z5516 u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z6449 u92 92),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,(R (R Z1408 u92 92) u123 123),(R u64 (R u56 Z2858 56) 64),Z4789⟩,⟨⟨Z545,(R Z7371 u116 116),Z545,Z545⟩,(R u113 (R u65 Z1704 65) 113),Z3538,(R Z4982 u90 90)⟩,⟨⟨Z968,Z7733,Z968,Z968⟩,(R u39 Z2039 39),Z3773,Z5326⟩,⟨Z1172,(R u109 Z2409 109),Z4350,(R Z5567 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5663,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u56 Z1208 56),(R u113 Z2513 113),Z4514⟩,⟨⟨Z340,Z6793,Z340,Z340⟩,(R u29 Z1481 29),(R u64 (R u56 Z3284 56) 64),Z4843⟩,⟨⟨(R u74 Z593 74),(R Z7444 u80 80),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1824,Z3614,Z5028⟩,⟨Z998,(R (R Z2158 u10 10) u44 44),Z3975,Z5419⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5719,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1235,(R u113 Z2614 113),Z4572⟩,⟨⟨(R Z379 u6 6),Z6848,(R Z379 u6 6),(R Z379 u6 6)⟩,(R u29 Z1566 29),Z3399,(R Z4888 u106 106)⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z7501 u92 92),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R u45 (R u39 Z1873 39) 45),Z3679,(R Z5237 u90 90)⟩,⟨(R (R Z1039 u92 92) u116 116),(R u108 Z2286 108),Z4046,Z5467⟩⟩,⟨⟨⟨Z166,Z5989,Z166,Z166⟩,(R (R Z1333 u10 10) u58 58),(R u56 (R u39 Z2797 39) 56),Z4741⟩,⟨⟨Z512,(R Z7303 u80 80),Z512,Z512⟩,(R u64 Z1625 64),Z3500,Z4955⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7588,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u39 Z1996 39),Z3724,(R Z5270 u106 106)⟩,⟨(R (R Z1121 u6 6) u54 54),(R u45 Z2334 45),(R Z4227 u106 106),Z5526⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),Z6533,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,Z1414,Z3018,Z4799⟩,⟨⟨Z554,(R (R Z7400 u80 80) u92 92),Z554,Z554⟩,Z1736,Z3543,Z4993⟩,⟨⟨Z972,Z7744,Z972,Z972⟩,(R u56 Z2044 56),Z3800,(R Z5347 u90 90)⟩,⟨Z1179,(R u109 Z2421 109),Z4383,(R Z5592 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5675,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1213,(R (R (R u113 Z2521 113) u114 114) u121 121),(R Z4527 u106 106)⟩,⟨⟨(R Z349 u103 103),Z6806,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u93 Z1493 93),Z3333,Z4850⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z7451 u80 80) u123 123),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1834,Z3620,Z5203⟩,⟨Z1005,(R (R (R Z2162 u10 10) u44 44) u58 58),Z4003,Z5426⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5737 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1249 u120 120),(R Z2705 u54 54),Z4603⟩,⟨⟨(R u70 Z391 70),(R Z7074 u80 80),(R u70 Z391 70),(R u70 Z391 70)⟩,(R u93 Z1580 93),Z3434,Z4926⟩,⟨⟨Z785,(R (R Z7516 u92 92) u116 116),Z785,Z785⟩,Z1924,Z3686,Z5247⟩,⟨(R u29 Z1050 29),(R u45 Z2297 45),Z4075,(R Z5489 u106 106)⟩⟩,⟨⟨⟨Z187,(R Z6301 u80 80),Z187,Z187⟩,Z1370,(R Z2835 u120 120),Z4750⟩,⟨⟨Z528,(R Z7332 u92 92),Z528,Z528⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),Z3510,Z4965⟩,⟨⟨Z906,Z7663,Z906,Z906⟩,(R u39 Z2002 39),Z3738,Z5280⟩,⟨(R u118 (R u70 Z1137 70) 118),(R u45 Z2385 45),Z4235,Z5533⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z6744,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,Z1419,(R u45 (R u29 Z3121 29) 45),Z4808⟩,⟨⟨Z560,(R (R Z7409 u80 80) u123 123),Z560,Z560⟩,(R (R (R Z1763 u66 66) u106 106) u114 114),Z3568,Z5003⟩,⟨⟨Z983,(R Z7804 u116 116),Z983,Z983⟩,(R u56 Z2049 56),Z3856,Z5363⟩,⟨Z1184,(R u64 Z2451 64),Z4404,(R Z5607 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5637 u90 90) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1196,(R u49 Z2490 49),(R Z4452 u90 90)⟩,⟨⟨(R u39 Z316 39),(R Z6780 u80 80),(R u39 Z316 39),(R u39 Z316 39)⟩,(R u29 Z1469 29),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4821⟩,⟨⟨Z570,(R (R Z7423 u80 80) u92 92),Z570,Z570⟩,(R Z1814 u103 103),Z3575,Z5012⟩,⟨Z991,(R (R Z2080 u103 103) u120 120),Z3875,Z5381⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5701,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 Z1220 56),(R u49 Z2578 49),Z4536⟩,⟨⟨Z359,(R Z6823 u116 116),Z359,Z359⟩,Z1553,Z3352,Z4859⟩,⟨⟨Z747,(R Z7464 u80 80),Z747,Z747⟩,(R u108 Z1849 108),Z3651,Z5221⟩,⟨Z1015,(R u108 Z2217 108),Z4015,Z5449⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5778,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1254,(R u126 (R u118 Z2768 118) 126),Z4675⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z7107 u92 92),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u93 Z1591 93),Z3463,Z4936⟩,⟨⟨Z796,Z7542,Z796,Z796⟩,(R (R Z1949 u6 6) u54 54),Z3712,Z5258⟩,⟨Z1095,(R u45 Z2304 45),Z4119,(R Z5510 u90 90)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z6341 u80 80) u123 123),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1382,(R u56 Z2846 56),Z4778⟩,⟨⟨Z541,Z7354,Z541,Z541⟩,(R u49 (R u1 Z1679 1) 49),Z3533,Z4974⟩,⟨⟨Z959,(R Z7697 u92 92),Z959,Z959⟩,(R u56 (R u39 Z2036 39) 56),Z3761,Z5302⟩,⟨Z1167,(R u45 (R u39 Z2396 39) 45),Z4276,Z5546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5654,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1203,(R u49 Z2502 49),Z4495⟩,⟨⟨Z331,(R Z6785 u80 80),Z331,Z331⟩,(R u29 Z1477 29),(R u64 (R u56 Z3272 56) 64),(R Z4833 u90 90)⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R (R Z7432 u80 80) u123 123),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,Z1819,Z3593,Z5020⟩,⟨Z995,(R u109 Z2122 109),Z3883,Z5403⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5712,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1230,(R u49 Z2590 49),Z4567⟩,⟨⟨(R Z374 u6 6),(R Z6831 u92 92),(R Z374 u6 6),(R Z374 u6 6)⟩,(R u29 Z1557 29),Z3393,Z4870⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z7490 u92 92),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R u108 Z1859 108),Z3674,Z5230⟩,⟨(R Z1036 u92 92),(R u124 (R u108 Z2276 108) 124),Z4030,Z5459⟩⟩,⟨⟨⟨Z161,Z5806,Z161,Z161⟩,(R Z1328 u10 10),Z2787,Z4708⟩,⟨⟨(R u65 Z447 65),(R Z7124 u92 92),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1595 93),Z3488,Z4946⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7580 u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u118 (R u70 Z1966 70) 118),Z3718,Z5263⟩,⟨(R (R Z1118 u6 6) u54 54),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z4212,(R Z5520 u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z6451 u92 92),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,(R (R Z1410 u92 92) u123 123),(R u56 Z2859 56),Z4793⟩,⟨⟨Z546,(R Z7375 u123 123),Z546,Z546⟩,(R u113 (R u65 Z1705 65) 113),Z3539,(R Z4986 u90 90)⟩,⟨⟨Z969,(R Z7735 u116 116),Z969,Z969⟩,(R u56 (R u39 Z2040 39) 56),Z3793,Z5330⟩,⟨Z1173,(R u109 Z2411 109),Z4352,(R Z5571 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5666,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1209,(R u113 Z2514 113),Z4515⟩,⟨⟨Z343,(R Z6795 u92 92),Z343,Z343⟩,(R u29 Z1483 29),Z3319,Z4844⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z7445 u80 80),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,Z1828,Z3615,(R Z5041 u106 106)⟩,⟨Z999,(R (R (R Z2159 u10 10) u44 44) u58 58),Z3982,Z5420⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5720,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1238,(R u113 Z2617 113),Z4587⟩,⟨⟨(R u70 Z380 70),(R Z6857 u116 116),(R u70 Z380 70),(R u70 Z380 70)⟩,(R u29 Z1567 29),Z3427,Z4889⟩,⟨⟨Z782,Z7504,Z782,Z782⟩,(R u45 Z1879 45),Z3680,(R Z5241 u90 90)⟩,⟨(R (R Z1040 u92 92) u116 116),(R u124 (R u108 Z2287 108) 124),Z4047,Z5468⟩⟩,⟨⟨⟨Z167,Z6131,Z167,Z167⟩,Z1360,(R u39 Z2807 39),Z4742⟩,⟨⟨Z518,(R (R Z7305 u80 80) u123 123),Z518,Z518⟩,Z1627,Z3503,Z4956⟩,⟨⟨Z883,(R Z7635 u92 92),Z883,Z883⟩,(R u39 Z1998 39),Z3733,Z5271⟩,⟨(R u118 (R u70 Z1131 70) 118),Z2382,Z4231,Z5527⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),Z6535,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,Z1415,(R Z3020 u60 60),Z4802⟩,⟨⟨Z555,(R Z7403 u80 80),Z555,Z555⟩,(R (R Z1759 u106 106) u114 114),Z3563,Z4997⟩,⟨⟨Z979,(R Z7770 u116 116),Z979,Z979⟩,Z2045,Z3808,Z5353⟩,⟨Z1180,(R u109 Z2424 109),(R Z4395 u106 106),(R Z5593 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5679,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u56 Z1214 56),(R u49 Z2525 49),Z4531⟩,⟨⟨(R Z350 u103 103),(R Z6807 u92 92),(R Z350 u103 103),(R Z350 u103 103)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z3335,(R Z4852 u106 106)⟩,⟨⟨Z724,(R Z7453 u80 80),Z724,Z724⟩,Z1837,Z3632,Z5207⟩,⟨Z1006,Z2189,Z4006,Z5430⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5738,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1250 u120 120),(R u118 (R u113 Z2708 113) 118),Z4619⟩,⟨⟨(R u70 Z395 70),(R Z7078 u80 80),(R u70 Z395 70),(R u70 Z395 70)⟩,(R u93 Z1581 93),Z3437,Z4927⟩,⟨⟨Z786,(R Z7518 u92 92),Z786,Z786⟩,(R Z1945 u54 54),Z3688,Z5248⟩,⟨(R u93 Z1070 93),(R u45 Z2298 45),Z4079,(R Z5493 u106 106)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z6305 u80 80) u92 92),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1374,(R (R Z2836 u103 103) u120 120),Z4770⟩,⟨⟨Z531,(R Z7337 u116 116),Z531,Z531⟩,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z3527,Z4968⟩,⟨⟨(R (R Z930 u66 66) u90 90),(R Z7674 u116 116),(R (R Z930 u66 66) u90 90),(R (R Z930 u66 66) u90 90)⟩,Z2030,Z3756,Z5284⟩,⟨(R u118 (R u70 Z1140 70) 118),(R u45 Z2386 45),Z4236,(R Z5535 u106 106)⟩⟩,⟨⟨⟨Z300,Z6769,Z300,Z300⟩,Z1421,(R u45 (R u29 Z3125 29) 45),Z4812⟩,⟨⟨Z561,(R Z7411 u80 80),Z561,Z561⟩,(R u39 Z1770 39),Z3569,(R Z5005 u106 106)⟩,⟨Z984,(R u56 Z2050 56),Z3857,Z5368⟩,⟨Z1186,(R u64 Z2455 64),Z4418,(R Z5612 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16061 ok16061)
