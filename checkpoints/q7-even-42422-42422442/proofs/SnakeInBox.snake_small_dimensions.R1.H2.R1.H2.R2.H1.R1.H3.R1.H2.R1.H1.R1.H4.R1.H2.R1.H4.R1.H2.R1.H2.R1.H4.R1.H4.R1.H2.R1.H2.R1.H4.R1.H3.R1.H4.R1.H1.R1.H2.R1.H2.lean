import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s28343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162487) (lf 9002902921859335503928) (lf 57349)) (node (lf 15772000427) (lf 139646433361987) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 7379508371979579588652) (lf 15503909063) (lf 15503909063)) (node (lf 110016382146554406048989228) (lf 792723704772952100) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 4899020807) (lf 864776894858919964) (lf 4899020807) (lf 4899020807)) (node (lf 35737416605713) (lf 105560632983568) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 7527172400960118521908) (lf 14295916691) (lf 14295916691)) (node (lf 139104664461525) (lf 1044943975603830854) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013723795) (lf 17046986878) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 9298059818845317169180) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 9372081006510169096264) (lf 1728667) (lf 1728667)) (node (lf 8389533793) (lf 8707655911099364409352) (lf 8389533793) (lf 8389533793))) (node (node (lf 10478164998020038606860) (lf 918839888039215168) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 11543642156) (lf 16980091061) (lf 16980091061)) (node (lf 7047258181) (lf 882790748511567884) (lf 7047258181) (lf 7047258181)) (node (lf 3424565) (lf 6493992585651732906004) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3211649) (lf 8781713156148537688168) (lf 1597579)) (node (lf 130304007577771) (lf 918821190502694928) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 9298077842039919706156) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826572574767) (lf 1044926383417786406) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 24740152582155) (lf 774708756708950046) (lf 24740152582155) (lf 24740152582155)) (node (lf 12282405043) (lf 1135023662652096528) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 9372080995515052818484) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 1071986464089030764) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283269) (lf 1144008874291871788) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655861) (lf 94568603549726) (lf 3825655861) (lf 3825655861)) (node (lf 14832804045) (lf 1008923971792142422) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 8560181037701221892104) (lf 3211529) (lf 3211529))) (node (node (lf 12953313437) (lf 954873083104755784) (lf 12953313437) (lf 12953313437)) (node (lf 12953575599) (lf 139650057355316) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 828747553117241358) (lf 16443547813) (lf 16443547813)) (node (lf 3260741) (lf 6789194535126662774806) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000343173) (lf 100066497314832) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060967) (lf 819749693805658128) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 7896026214343152943150) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913457) (lf 1130531061630828592) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 774704907278172292) (lf 963857187447791646) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593222676) (lf 123155772080156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553951382) (lf 900825486107148352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16510681272) (lf 5460875831733246869512) (lf 16510681272) (lf 16510681272))) (node (node (lf 100615985488019) (lf 1144009973803499566) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 7379508364282998194206) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 738675560167014408) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 6493920523659648335884) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 1144026468625399884) (lf 1351717) (lf 1351717)) (node (lf 12953526449) (lf 112163608428616) (lf 12953526449) (lf 12953526449)) (node (lf 15638257863) (lf 1130500273425743892) (lf 15638257863) (lf 15638257863)) (node (lf 3424599) (lf 8781442902787499622436) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764852231) (lf 138546787147792) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 819754091852234768) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827015) (lf 9298113871936450363438) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 1130533261190987832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 13087801408) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 7527082315773431414812) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007709) (lf 9298167925027583557696) (lf 1007709) (lf 1007709)) (node (lf 1139548160517701820) (lf 6124994647185017716744) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3825377289) (lf 864791188510081078) (lf 3825377289) (lf 3825377289)) (node (lf 4362575925) (lf 7896125284738862252062) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 1130534357481406472) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 9076689873965052117004) (lf 3309861) (lf 3309861))) (node (node (lf 10847144912192639614982) (lf 117660831318102) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840344261) (lf 138552693194836) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241481) (lf 738675561106538518) (lf 15638241481) (lf 15638241481)) (node (lf 3309929) (lf 8707755012281399296048) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342711) (lf 8560181070686570725444) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 711654505045000208) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528773) (lf 9371756731943835041836) (lf 4899528773) (lf 4899528773)) (node (lf 139104127590605) (lf 891802896575283236) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 109960357789828) (lf 918841536836894748) (lf 109960357789828) (lf 109960357789828)) (node (lf 11216124835161333678124) (lf 954873077803057168) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1744981) (lf 9298059832039456702516) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1071965573368102982) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 878297596391964716) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 9298077833243826683932) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 9371900864724097204300) (lf 1810525) (lf 1810525)) (node (lf 1729451534465237088) (lf 7231952413996934955016) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 12684861581) (lf 963875884313002048) (lf 12684861581) (lf 12684861581)) (node (lf 1564735) (lf 105564793733166) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1130531059214909452) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 8560081965106489327636) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 85766403489808) (lf 9076897092324469669996) (lf 1089541)) (node (lf 103915728511117) (lf 11543085072) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147913) (lf 963864885774172204) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718443) (lf 1071947981182058534) (lf 17114718443) (lf 17114718443))) (node (node (lf 24740957921293) (lf 810734798842003486) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308953267) (lf 138546787516432) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 9371846809433940754486) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 1108015261108060268) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 954862087049461892) (lf 864786790463569966) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 117658348077086) (lf 12416639157) (lf 12416639157)) (node (lf 14832738461) (lf 1135030259722092640) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 9076689871766028861448) (lf 3178765) (lf 3178765))) (node (node (lf 12886196380) (lf 109958679560259) (lf 12886196380) (lf 12886196380)) (node (lf 12819292319) (lf 123157516910646) (lf 12819292319) (lf 12819292319)) (node (lf 7449944167) (lf 1044920335231418382) (lf 7449944167) (lf 7449944167)) (node (lf 3211591) (lf 7305739397988488773654) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 109955994902544) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 963864884028997648) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153036) (lf 7822284274044454305838) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194609) (lf 1130534360165761072) (lf 7584194609) (lf 7584194609))) (node (node (lf 7527046286980775231620) (lf 1134996726899245086) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 7379472334386467536924) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510272597) (lf 9298077853035035983936) (lf 6510272597) (lf 6510272597)) (node (lf 2072827) (lf 9076437670186895654920) (lf 2072827) (lf 2072827))) (node (node (lf 118208171532423) (lf 900818892459933748) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 7379517371482252951582) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 1130500272620437512) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 8781316788803793485836) (lf 3490077) (lf 3490077))) (node (node (lf 10773348927598900822020) (lf 116559172206676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 13422690376) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 882790749048438804) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 8707908128071660404772) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597689991) (lf 711654507528044572) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715651750) (lf 954862082686615568) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040681671) (lf 9298122879135705120814) (lf 16040681671) (lf 16040681671)) (node (lf 13724936101521842143284) (lf 1130538758749208632) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 26939175854093) (lf 13691805772) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508519) (lf 810733702350274588) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 9372081002112122585152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 9076473698983914684424) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1261038683465875464) (lf 918834384642531382) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4094074925) (lf 9371900839435329765406) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 1130538755527983112) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 6789068429939049660430) (lf 3227943) (lf 3227943))) (node (node (lf 127005338427527) (lf 1144031961552699459) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412670172896167502018) (lf 138552827412566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960235) (lf 1130504671606538262) (lf 16040960235) (lf 16040960235)) (node (lf 3244397) (lf 8707908134668730171440) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 8707908145663846449220) (lf 1335429)) (node (lf 59926672416781) (lf 900805692213133328) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899528713) (lf 7896071249239915102252) (lf 4899528713) (lf 4899528713)) (node (lf 1135037413930598604) (lf 1071946881670430756) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13422895236) (lf 963856087936163868) (lf 13422895236) (lf 13422895236)) (node (lf 105564995961004) (lf 1144024264971190288) (lf 105564995961004) (lf 105564995961004)) (node (lf 64327135043605) (lf 7896161325630509187124) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 1130538759688732742) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5704491029) (lf 900814494413422636) (lf 5704491029) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 954848890426392604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 1144026463994773580) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 9002839845076273135624) (lf 3195139) (lf 3195139))) (node (node (lf 10551816850382935736334) (lf 107215269527616) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523358271) (lf 100067638165556) (lf 8523358271) (lf 8523358271)) (node (lf 15906709733) (lf 1107970729880502284) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 8560181044298291658772) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 1597456) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 12885426192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012041) (lf 1144008871808729132) (lf 15638012041) (lf 15638012041)) (node (lf 140203773452463) (lf 1130538757541249062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 80999653353768227677749252) (lf 864777994370547742) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 64324987412517) (lf 711654510547943452) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 9371909859828724056118) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896681) (lf 5460866824533992112136) (lf 16577896681) (lf 16577896681))) (node (node (lf 2080563219) (lf 918829992434565166) (lf 2080563219) (lf 2080563219)) (node (lf 499763) (lf 139648580960286) (lf 499763) (lf 499763)) (node (lf 6510338079) (lf 698134917183275016) (lf 6510338079) (lf 6510338079)) (node (lf 3211535) (lf 9076842994153359736840) (lf 3211535) (lf 3211535))) (node (node (lf 15033958558) (lf 954875276826345539) (lf 15033958558) (lf 15033958558)) (node (lf 17114325151) (lf 109964048269376) (lf 17114325151) (lf 17114325151)) (node (lf 7986864231) (lf 1130537656418992142) (lf 7986864231) (lf 7986864231)) (node (lf 3342663) (lf 8560181045397803286550) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 112163272884240) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122137102) (lf 1144008871808172048) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906480325) (lf 900815590502498350) (lf 15906480325) (lf 15906480325)) (node (lf 16577896691) (lf 1130538758212337712) (lf 16577896691) (lf 16577896691))) (node (node (lf 25840603766799) (lf 11544059948) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025301) (lf 9371720694350722990108) (lf 134702591025301) (lf 134702591025301)) (node (lf 794711) (lf 954868681635692608) (lf 794711) (lf 794711)) (node (lf 2072701) (lf 6789068426640514777096) (lf 2072701) (lf 2072701))) (node (node (lf 963870386419851410) (lf 954862087988478004) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1466539) (lf 864777997390446622) (lf 1466539) (lf 1466539)) (node (lf 843877) (lf 1130511267736879112) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 6493992581253686394892) (lf 3440927) (lf 3440927))) (node (node (lf 1026919682631049378) (lf 1135023662652096579) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663171) (lf 117661435084876) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1044920335634071572) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 9076861025044543668262) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 878296495806578716) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 900819985864507408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770662473870) (lf 1135002771931398190) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104664576213) (lf 1130531062973005892) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1225005488064806920) (lf 15033172003) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 93696104730989123407855654) (lf 7896026204447548293148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 954873079682203720) (lf 2056413) (lf 2056413)) (node (lf 1148555359906676926) (lf 8560027915313891016712) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1286299) (lf 1008906383028650038) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 1134993975838375966) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 698140415009931276) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 7231916388498450808846) (lf 3457325) (lf 3457325))) (node (node (lf 1035927981061849222) (lf 1135030262339436640) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670172895966150788) (lf 139653010145376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943787) (lf 1130512368188047382) (lf 16040943787) (lf 16040943787)) (node (lf 3309935) (lf 9076861030542101807152) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 8781695123058330501190) (lf 1335431)) (node (lf 90673421238059478307651596) (lf 1144000075715018768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 900814490990870572) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298226494919463764140) (lf 882796796832153638) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476770955) (lf 1134992876326379548) (lf 11476770955) (lf 11476770955)) (node (lf 12886352044) (lf 1135019264605519888) (lf 12886352044) (lf 12886352044)) (node (lf 121510330671253) (lf 9371909858729212428340) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 1130534363923857512) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136283283) (lf 1008900885470511148) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 9371909845535072895004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 9371909876321398472788) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 8707745983091911983112) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 1144019869408149568) (lf 12819095703) (lf 12819095703)) (node (lf 4228243487) (lf 116560312827956) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 747682759824424974) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 8781695095570539806740) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 95668450738192) (lf 2483200005) (lf 2483200005)) (node (lf 8707709976289488437388) (lf 917520) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925323) (lf 810743597954924590) (lf 1925323) (lf 1925323)) (node (lf 62129856946281) (lf 1130511270421233712) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 95118293049477) (lf 918821190502998046) (lf 95118293049477) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 98966515908636) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804653068487) (lf 1135007169977909302) (lf 135804653068487) (lf 135804653068487)) (node (lf 16510779624) (lf 6789032397843495747592) (lf 16510779624) (lf 16510779624))) (node (node (lf 5838921751) (lf 95668451278894) (lf 5838921751) (lf 5838921751)) (node (lf 516139) (lf 9297933719155262193694) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 698139315229851656) (lf 15101321431) (lf 15101321431)) (node (lf 3457297) (lf 9003083039456151584776) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 112157702848579) (lf 1351843) (lf 1351843)) (node (lf 12953575609) (lf 123158187999296) (lf 12953575609) (lf 12953575609)) (node (lf 7986798631) (lf 738675560972320788) (lf 7986798631) (lf 7986798631)) (node (lf 3440973) (lf 7231916400593078714404) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2617319431) (lf 123151745310736) (lf 2617319431) (lf 2617319431)) (node (lf 105015240155303) (lf 918829986595848208) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 9298077843139431333934) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1130512370469748792) (lf 16577880243) (lf 16577880243))) (node (node (lf 9961448981879698046982) (lf 12080930868) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9002857885867424759972) (lf 9297942725255005323292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 696393) (lf 963875880890449984) (lf 696393) (lf 696393)) (node (lf 139104664527037) (lf 8707529810309797806088) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 188437) (lf 1135006073083625524) (lf 188437) (lf 188437)) (node (lf 2056363) (lf 7896107270340352737310) (lf 2056363) (lf 2056363)) (node (lf 843811) (lf 1130531058946473992) (lf 843811) (lf 843811)) (node (lf 3178789) (lf 8707655913298387664908) (lf 3178789) (lf 3178789))) (node (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 139651667968076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621353597059760200) (lf 1071941933398343700) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3309923) (lf 8781532981377116962864) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355901063) (lf 810733699330375708) (lf 13355901063) (lf 13355901063)) (node (lf 62125695688749) (lf 1144014369366392848) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101173961) (lf 7822284277342989189172) (lf 15101173961) (lf 15101173961)) (node (lf 16980549813) (lf 1130534361507938372) (lf 16980549813) (lf 16980549813))) (node (node (lf 82814444134824463330082835) (lf 1335408) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730988573316399126) (lf 9298023790048298139676) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056415) (lf 9298167929425630068808) (lf 2056415) (lf 2056415)) (node (lf 8523849793) (lf 8707610875103090622472) (lf 8523849793) (lf 8523849793))) (node (node (lf 1286173) (lf 1135007169977540662) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 105564659515436) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 792718755963994124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211569) (lf 6493929535256949604372) (lf 3211569) (lf 3211569))) (node (node (lf 3020251147) (lf 138549404860528) (lf 3020251147) (lf 3020251147)) (node (lf 12027736542807803314182) (lf 7379481350381815316524) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68727060930605) (lf 1071941933532561430) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178869) (lf 8781532985775163473976) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 90119) (lf 3211639) (lf 9076689898154307928120) (lf 90119)) (node (lf 15772016811) (lf 1144052854756982908) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 7822230229749414133804) (lf 14430036103) (lf 14430036103)) (node (lf 139104127639757) (lf 1130500274499485732) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 4899086345) (lf 900809546141335580) (lf 4899086345) (lf 4899086345)) (node (lf 62126769446957) (lf 1135012667535654928) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309215443) (lf 7822320306140008218676) (lf 16309215443) (lf 16309215443)) (node (lf 139104664461493) (lf 1130531063107223622) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161207443) (lf 17046683715) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 7822338307344378200092) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 7896161338824648720460) (lf 2056395) (lf 2056395)) (node (lf 8389533761) (lf 8781442887394336833544) (lf 8389533761) (lf 8389533761))) (node (node (lf 85837127663780156267462668) (lf 918839882200670272) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 138550008840236) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 891797947766325260) (lf 7047258149) (lf 7047258149)) (node (lf 3506485) (lf 6789140490831622602772) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3244417) (lf 9003074085033454960744) (lf 1335443)) (node (lf 103915728511141) (lf 963857187447488528) (lf 103915728511141) (lf 103915728511141)) (node (lf 110514274869385) (lf 9371864818334892130348) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584177088541573222) (lf 1130531060959739942) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 42332338626571) (lf 783715955963707422) (lf 42332338626571) (lf 42332338626571)) (node (lf 12148170899) (lf 1144030862041055248) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 8265006136212335362102) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 1130534364192292972) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 810743601377476654) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543159) (lf 109961766567966) (lf 4362543159) (lf 4362543159)) (node (lf 16980353237) (lf 9298167937122211463254) (lf 16980353237) (lf 16980353237)) (node (lf 3227913) (lf 8707754990291166740488) (lf 3227913) (lf 3227913))) (node (node (lf 15100797085) (lf 954873077803057219) (lf 15100797085) (lf 15100797085)) (node (lf 12953575583) (lf 105565330604086) (lf 12953575583) (lf 12953575583)) (node (lf 15369543845) (lf 882790748645785614) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 7231916392896497319958) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074084997) (lf 100060054863888) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060943) (lf 900814488306286608) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285601153092) (lf 8264961095818015064110) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584210993) (lf 1062946279485440048) (lf 7584210993) (lf 7584210993))) (node (node (lf 918820095354028164) (lf 1008895937332641822) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740181) (lf 10469900316) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108003719927611542) (lf 9371846814931498893376) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16376463544) (lf 6493893499862860808200) (lf 16376463544) (lf 16376463544))) (node (node (lf 118208171532435) (lf 819754099167117364) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 7822230222052832739358) (lf 1548459) (lf 1548459)) (node (lf 2089183) (lf 747682759421771784) (lf 2089183) (lf 2089183)) (node (lf 3391773) (lf 6789068428839538032652) (lf 3391773) (lf 3391773))) (node (node (lf 29140078338053) (lf 963886874261880899) (lf 29140078338053) (lf 29140078338053)) (node (lf 869299194305118384) (lf 116561655005256) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257831) (lf 828747553519894548) (lf 15638257831) (lf 15638257831)) (node (lf 3539287) (lf 9002803831672416895012) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2617434119) (lf 139648916504592) (lf 2617434119) (lf 2617434119)) (node (lf 131404458746023) (lf 864790088797028368) (lf 131404458746023) (lf 131404458746023)) (node (lf 1958087) (lf 9371900848231422787630) (lf 1958087) (lf 1958087)) (node (lf 13724936101522781798484) (lf 1071957876786708536) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 11745353871) (lf 13423108168) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 7822230220953321111580) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 9371954901322555981888) (lf 778315) (lf 778315)) (node (lf 9335178535360133824700) (lf 6493929528659879837704) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 172041) (lf 900819991971561526) (lf 172041) (lf 172041)) (node (lf 4362575917) (lf 918821192918990878) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 1098963530357309448) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 9076861010750892507148) (lf 3326245) (lf 3326245))) (node (node (lf 88859811120685952352403462) (lf 1135024764781297750) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111478853765) (lf 139652204838996) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108541542600) (lf 747682760361295894) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342697) (lf 8781541988576371720240) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 8707755023276515573828) (lf 1106053)) (node (lf 24741897609229) (lf 10469212176) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 7896026213243641315372) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127590573) (lf 1130512369127571492) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 109960357789828) (lf 954852741669879836) (lf 109960357789828) (lf 109960357789828)) (node (lf 11216124826914795126800) (lf 963880277192015888) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7852433477) (lf 9371846808334429126708) (lf 7852433477) (lf 7852433477)) (node (lf 13798732086116386390102) (lf 1130534361642156102) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 29139004465171) (lf 810742501865848876) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015642742935) (lf 9371864809538799108124) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389402717) (lf 963882477960216652) (lf 8389402717) (lf 8389402717)) (node (lf 1729451534465105984) (lf 7305739390291907379208) (lf 1729451534465105984) (lf 1729451534465105984))) (node (node (lf 121506572181645) (lf 963875879145463872) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592311) (lf 109962840309806) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 1062934733606715404) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 8781478922788425629716) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 89620801110032) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 11677319184) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012101) (lf 9371909854331165917228) (lf 15638012101) (lf 15638012101)) (node (lf 140203773485231) (lf 1130534359494672422) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42333143965709) (lf 819744752982736926) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929043885775664726162) (lf 139646433361936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7986667591) (lf 7896125297933001785398) (lf 7986667591) (lf 7986667591)) (node (lf 135805995245751) (lf 1130538762238869612) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7822230220957683957892) (lf 900815587817930787) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 123155906297886) (lf 12953526455) (lf 12953526455)) (node (lf 16980353181) (lf 1144037459111051360) (lf 16980353181) (lf 16980353181)) (node (lf 3195149) (lf 8707908112678497615880) (lf 3195149) (lf 3195149))) (node (node (lf 15033680028) (lf 1135017065582231619) (lf 15033680028) (lf 15033680028)) (node (lf 17114325175) (lf 12214730806) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 1062934733740933134) (lf 7986815079) (lf 7986815079)) (node (lf 3227975) (lf 9076626829067826954262) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 109962102112272) (lf 13221601413) (lf 13221601413)) (node (lf 91276186993368266130636814) (lf 1008900880973791248) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124504285601103884) (lf 7896071250339426730030) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584161841) (lf 1098975076504469552) (lf 7584161841) (lf 7584161841))) (node (node (lf 918828892453707908) (lf 1134993975838007326) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103916265447573) (lf 7527046286976412385308) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167561) (lf 9371864829330008408128) (lf 5839167561) (lf 5839167561)) (node (lf 2089211) (lf 5534689829625983565832) (lf 2089211) (lf 2089211))) (node (node (lf 118209782210711) (lf 900818886352986164) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 7527091324072197799966) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 828747552714588168) (lf 794717) (lf 794717)) (node (lf 3522845) (lf 6789077436038792790028) (lf 3522845) (lf 3522845))) (node (node (lf 99517413499013) (lf 116555749425219) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 138551887888456) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 1130511268542185492) (lf 16577781959) (lf 16577781959)) (node (lf 3440987) (lf 9076861023945032040484) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (node (lf 8781442908838841073806) (lf 98963563118608) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13624729743) (lf 9371909855430677545006) (lf 13624729743) (lf 13624729743)) (node (lf 16980549875) (lf 891820488761327684) (lf 16980549875) (lf 16980549875))) (node (node (lf 26939175854089) (lf 14228414548) (lf 26939175854089) (lf 26939175854089)) (node (lf 30239992635415) (lf 9297969746852769595420) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827037) (lf 7822338331533634011208) (lf 1827037) (lf 1827037)) (node (lf 1148555360443678942) (lf 6493992579054663139336) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 237595) (lf 954863187500105782) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 8265105202209998159902) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 698136016963354636) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 6493929531958414721038) (lf 3309863) (lf 3309863))) (node (node (lf 819750800901554310) (lf 1144031966183538774) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7822338331541218279556) (lf 139652339056726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726091) (lf 882790749182656534) (lf 15906726091) (lf 15906726091)) (node (lf 3309933) (lf 8781695110963702595632) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 9076843027138708570180) (lf 1597573)) (node (lf 59926403915789) (lf 918820090991050768) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 864785693971841068) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135037413930598572) (lf 792724804284579878) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1138699) (lf 89620667564060) (lf 1138699) (lf 1138699)) (node (lf 11879694508) (lf 954875276826345488) (lf 11879694508) (lf 11879694508)) (node (lf 134704470319301) (lf 8265096207105371308084) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086115580952630) (lf 1062977065811017832) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 5704687637) (lf 918828892922937388) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925158) (lf 9298113862040845713436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 9372081008709192351820) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 9076626821371245559816) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399830) (lf 1135012670153392192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309039) (lf 105565196386356) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 698139315632504846) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 8707754996888236507156) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 94568939094032) (lf 1409392645) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 13422362640) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044945627757707400) (lf 9372080991117006307372) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911023) (lf 828759098861748272) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 900809546275553310) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 9297870667660967264284) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 1008906379606097974) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896633) (lf 5534653800828964536328) (lf 16577896633) (lf 16577896633))) (node (node (lf 5838659603) (lf 918829986596020270) (lf 5838659603) (lf 5838659603)) (node (lf 499755) (lf 7527046288075924013086) (lf 499755) (lf 499755)) (node (lf 8523604055) (lf 1130480481410842632) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 8781713103371979554824) (lf 3244303) (lf 3244303))) (node (node (lf 15033958556) (lf 963882476215304259) (lf 15033958556) (lf 15033958556)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 698140415546802196) (lf 7449927751) (lf 7449927751)) (node (lf 3424585) (lf 9076861016248450646038) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1105927) (lf 116559171977232) (lf 1105927) (lf 1105927)) (node (lf 97318524510375) (lf 810743593928343568) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758931085) (lf 9298059828740921819182) (lf 13758931085) (lf 13758931085)) (node (lf 16443662547) (lf 882806692436803640) (lf 16443662547) (lf 16443662547))) (node (node (lf 81604190059559036492267526) (lf 11677319203) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915996881045) (lf 7822203199355556839452) (lf 103915996881045) (lf 103915996881045)) (node (lf 712777) (lf 9298113881832055013440) (lf 712777) (lf 712777)) (node (lf 8389566573) (lf 7231790284410349322248) (lf 8389566573) (lf 8389566573))) (node (node (lf 963870385950048390) (lf 963869287243235380) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466523) (lf 9298023791147809767454) (lf 1466523) (lf 1466523)) (node (lf 942181) (lf 891797947497889800) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 7231916387398939181068) (lf 3473695) (lf 3473695))) (node (node (lf 1026915284114751620) (lf 1135023667417153620) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 123158993305676) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 1130531059751780372) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3514795) (lf 7305793455477668479024) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 783715955829489692) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 918834384642424848) (lf 1450033) (lf 1450033)) (node (lf 1679561) (lf 1144009971320356910) (lf 1679561) (lf 1679561)) (node (lf 139104664576181) (lf 1062957274601717828) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1225005488064790536) (lf 15033720928) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 93696104730989123407855638) (lf 7822284264148849655836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 9371900862525073948744) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 8707601867903835865096) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302683) (lf 100066497790006) (lf 1302683) (lf 1302683)) (node (lf 8389107741) (lf 1144001175227334686) (lf 8389107741) (lf 8389107741)) (node (lf 1925283) (lf 738675560435449868) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 8707908115977032499214) (lf 3359023) (lf 3359023))) (node (node (lf 8486322024707295297670) (lf 1135030264486920288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 16912449648) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 1044920335768289302) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342703) (lf 9003083061446384140336) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 9076843028238220197958) (lf 1597575)) (node (lf 90673421238059478307602444) (lf 10603446288) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047028745) (lf 7822338316140471222316) (lf 7047028745) (lf 7047028745)) (node (lf 1135037413527748780) (lf 1130511269750145062) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11476787339) (lf 1144003926019784732) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1144026463994478608) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 1008905280094470196) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 1130537662458789992) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516339626117) (lf 94565516730412) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1134992876326748188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1135023662652325972) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 8781532959386884407304) (lf 3482023) (lf 3482023))) (node (node (lf 14966579351) (lf 1144019866924638272) (lf 14966579351) (lf 14966579351)) (node (lf 8523341871) (lf 123157382692916) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 1130494775464869902) (lf 15906676933) (lf 15906676933)) (node (lf 3178821) (lf 9076843000750429503508) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 95662008287248) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 16912449552) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 9297969756748374245422) (lf 1663115) (lf 1663115)) (node (lf 7584211053) (lf 891809493645049904) (lf 7584211053) (lf 7584211053))) (node (node (lf 112710479093893) (lf 954852741804097566) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025198314593337380) (lf 109961632350236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116066455) (lf 7527172407557188288576) (lf 135804116066455) (lf 135804116066455)) (node (lf 135256306679992) (lf 7231754255613330292744) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 30238650327059) (lf 95665028358190) (lf 30238650327059) (lf 30238650327059)) (node (lf 417835) (lf 7379481342685233922078) (lf 417835) (lf 417835)) (node (lf 17114603743) (lf 1130484879457419272) (lf 17114603743) (lf 17114603743)) (node (lf 3522833) (lf 7305550241306580729868) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 1135019264605519939) (lf 1368227) (lf 1368227)) (node (lf 12953575601) (lf 12885819456) (lf 12953575601) (lf 12953575601)) (node (lf 6912794663) (lf 747682760227078164) (lf 6912794663) (lf 6912794663)) (node (lf 3457357) (lf 7305703376888051138596) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764803079) (lf 10939662352) (lf 4764803079) (lf 4764803079)) (node (lf 97318524477583) (lf 954858784151683088) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663175) (lf 9371864819434403758126) (lf 1663175) (lf 1663175)) (node (lf 16309182643) (lf 1044936279022436408) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671480971) (lf 12214255651) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759956) (lf 9371729701549977747484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794697) (lf 9298122889031309770816) (lf 794697) (lf 794697)) (node (lf 1139548161054703836) (lf 8781316786604770230280) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825393673) (lf 1144013272338382900) (lf 3825393673) (lf 3825393673)) (node (lf 2056347) (lf 900806794409476126) (lf 2056347) (lf 2056347)) (node (lf 942187) (lf 1062934733338279944) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 8707691942095406694412) (lf 3195173) (lf 3195173))) (node (node (lf 10846928735012479320070) (lf 1008923977362178134) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115941660810297348) (lf 117661971955796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621357445551800392) (lf 1130534358286712852) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3178857) (lf 9002893910262034235440) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 819744752848519196) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622097) (lf 900825483422728208) (lf 35737416622097) (lf 35737416622097)) (node (lf 15034056904) (lf 864790092018352180) (lf 15034056904) (lf 15034056904)) (node (lf 16443547861) (lf 1130537660042870852) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 1597552) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 9371810766343270563868) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 9371954905720602493000) (lf 1826971) (lf 1826971)) (node (lf 8523751521) (lf 7231916385199915925512) (lf 8523751521) (lf 8523751521))) (node (node (lf 10478020865789331144716) (lf 1144014371850010678) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980123837) (lf 109962706092076) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 792710508485935116) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 6789077440436839301140) (lf 3244337) (lf 3244337))) (node (node (lf 7181033515) (lf 138546787516483) (lf 7181033515) (lf 7181033515)) (node (lf 98531217821732469624815622) (lf 7527055302971760164908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722466349) (lf 1098963531296833558) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195253) (lf 9002893914660080746552) (lf 3195253) (lf 3195253)))))) (node (node (node (node (node (lf 548871) (lf 3228023) (lf 9003074058645175894072) (lf 548871)) (node (lf 8633859947400709554314) (lf 1144052852273938499) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 7896017206044386557996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639725) (lf 828752501791981604) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9740205138888510980100) (lf 900805692213452828) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62125695672337) (lf 1144019866924613648) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 7896107282434980642868) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 1062958374113345606) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161436819) (lf 17047249022) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 7896125283639350624284) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 954875278705459276) (lf 1663131) (lf 1663131)) (node (lf 8389402689) (lf 9002803816279254106120) (lf 8389402689) (lf 8389402689))) (node (node (lf 10537312397) (lf 954868685058244672) (lf 10537312397) (lf 10537312397)) (node (lf 16980091053) (lf 139649520484396) (lf 16980091053) (lf 16980091053)) (node (lf 7852630117) (lf 1130512367516958732) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 6789149498030877360148) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 109962102112323) (lf 9076861061328427384936) (lf 1597587)) (node (lf 97318390243469) (lf 1134993975837704208) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 954857686519414828) (lf 15638012103) (lf 15638012103)) (node (lf 13503521126143666995246) (lf 1062940781927301158) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 24740957888523) (lf 783713201077731358) (lf 24740957888523) (lf 24740957888523)) (node (lf 16308936883) (lf 117655261069328) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 864791191529979958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 1099008061853302892) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 819750800632234030) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362543157) (lf 112160789856286) (lf 4362543157) (lf 4362543157)) (node (lf 14832803997) (lf 1135024762163953750) (lf 14832803997) (lf 14832803997)) (node (lf 3293449) (lf 8781541966586139164680) (lf 3293449) (lf 3293449))) (node (node (lf 15101075615) (lf 963880277192015939) (lf 15101075615) (lf 15101075615)) (node (lf 17114341567) (lf 109963377180726) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041038983332) (lf 891797947900542990) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 7305703369191469744150) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 105564055535632) (lf 13221568645) (lf 13221568645)) (node (lf 25841409253391) (lf 918828887084204048) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249052438445024641036) (lf 819750797209681966) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584194665) (lf 1130533260654116912) (lf 7584194665) (lf 7584194665))) (node (node (lf 918828891447050372) (lf 89620801781790) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025331) (lf 138548935098396) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553853078) (lf 7896125303430559924288) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1024123) (lf 7231763262812585050120) (lf 1024123) (lf 1024123))) (node (node (lf 118209782145171) (lf 864790095440904244) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548443) (lf 7896017198347805163550) (lf 1548443) (lf 1548443)) (node (lf 1826975) (lf 1130494775062216712) (lf 1826975) (lf 1826975)) (node (lf 3440925) (lf 7231790286609372577804) (lf 3440925) (lf 3440925))) (node (node (lf 10773348927599370608674) (lf 963886881576763476) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 565315) (lf 117661166649416) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 828743703551475732) (lf 16577847527) (lf 16577847527)) (node (lf 3277145) (lf 9076590807967389319204) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4764917767) (lf 139646432993296) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 900818886352863248) (lf 131403384938639) (lf 131403384938639)) (node (lf 1630351) (lf 8265105211006091182126) (lf 1630351) (lf 1630351)) (node (lf 13724936101522781667380) (lf 1130534360702631992) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 783713206178758790) (lf 13423370312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796967) (lf 7896017197248293535772) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007711) (lf 1135012667536048192) (lf 1007711) (lf 1007711)) (node (lf 2089087) (lf 6789077433839769534472) (lf 2089087) (lf 2089087))) (node (node (lf 466965) (lf 900819985864613942) (lf 466965) (lf 466965)) (node (lf 4362575901) (lf 9298077834343338311710) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 1130537656016338952) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 5534689832924518449166) (lf 3162407) (lf 3162407))) (node (node (lf 100617059360903) (lf 1135024762163740739) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 123159664394326) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925227) (lf 792718756635082774) (lf 1925227) (lf 1925227)) (node (lf 3178861) (lf 9002902917461288992816) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 8781541999571487998020) (lf 1138821)) (node (lf 26941055082509) (lf 810733698323546128) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 7379562415175108132908) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307497500845) (lf 1044925283906158628) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 109960357789828) (lf 954848888547205148) (lf 109960357789828) (lf 109960357789828)) (node (lf 11216124835161333661712) (lf 109958679560208) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704818709) (lf 7896125296833490157620) (lf 5704818709) (lf 5704818709)) (node (lf 13798732086116386390070) (lf 1130537660177088582) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 46731190509587) (lf 819749701120606252) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322663) (lf 7896161312436369653788) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321693) (lf 9371909871923351961676) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 8707691939896383438856) (lf 3162371) (lf 3162371))) (node (node (lf 8117414155484147122316) (lf 105564055928896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 123156980039726) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 1071941932861472780) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 9002839851673342902292) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 86865915133968) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 12080021520) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490495625) (lf 1008900882047959084) (lf 13490495625) (lf 13490495625)) (node (lf 16040943791) (lf 1098969578946330662) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217707533) (lf 819741998096760862) (lf 42334217707533) (lf 42334217707533)) (node (lf 1482805) (lf 1144052852273938448) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 8265105215404137693238) (lf 5839052823) (lf 5839052823)) (node (lf 140204310192311) (lf 1130537662861443182) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 954862087519248516) (lf 900815593925050414) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953526453) (lf 10604118046) (lf 12953526453) (lf 12953526453)) (node (lf 6510338135) (lf 9372081019704308629600) (lf 6510338135) (lf 6510338135)) (node (lf 3244301) (lf 8781695088973470040072) (lf 3244301) (lf 3244301))) (node (node (lf 123158188507292) (lf 1144024264971190339) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819226783) (lf 138550679928886) (lf 12819226783) (lf 12819226783)) (node (lf 7047274567) (lf 1071941932995690510) (lf 7047274567) (lf 7047274567)) (node (lf 3260743) (lf 8707745990788493377558) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 109955995164688) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169894) (lf 94565516541968) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758980293) (lf 7822320302841473335342) (lf 13758980293) (lf 13758980293)) (node (lf 13577312605488510992432) (lf 1130537658700693552) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1171471) (lf 1144003926154002462) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 7895981168451274506268) (lf 101716973625493) (lf 101716973625493)) (node (lf 712789) (lf 7896161332227578953792) (lf 712789) (lf 712789)) (node (lf 2056435) (lf 6124985639985762959368) (lf 2056435) (lf 2056435))) (node (node (lf 819742003734659206) (lf 918833290969448500) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564827) (lf 8264961087021922041886) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 1130504670667014152) (lf 1843423) (lf 1843423)) (node (lf 3359007) (lf 7231799293808627335180) (lf 3359007) (lf 3359007))) (node (node (lf 125906229502117) (lf 116561319690324) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 139651399532616) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 891797948303196180) (lf 16577781927) (lf 16577781927)) (node (lf 3473755) (lf 7231916401692590342182) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208302727) (lf 774708756574732316) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651726) (lf 1135006070465789968) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966907023) (lf 9298167915131978907694) (lf 14966907023) (lf 14966907023)) (node (lf 16443662549) (lf 1130512371275055172) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175837705) (lf 14228676692) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424633159703) (lf 9371756723147742019612) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 9298077857433082495048) (lf 1810643) (lf 1810643)) (node (lf 1148555360443678910) (lf 7231862342004387381256) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 253979) (lf 954863182198366262) (lf 253979) (lf 253979)) (node (lf 8389107765) (lf 963857189192777758) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 698139315498287116) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 6789077437138304417806) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981531652258) (lf 123156241973344) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412634141899923931268) (lf 15033303136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726059) (lf 1130511268676403222) (lf 15906726059) (lf 15906726059)) (node (lf 3162479) (lf 9003056039848619868208) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 9076861041537218084932) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 954848888546885648) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 7527172396562072010796) (lf 7047028805) (lf 7047028805)) (node (lf 1067481769849749676) (lf 1130500274633703462) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1006739467) (lf 85769423708188) (lf 1006739467) (lf 1006739467)) (node (lf 105564995961004) (lf 1008918473160097808) (lf 105564995961004) (lf 105564995961004)) (node (lf 117112149942421) (lf 9298113875234985246772) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783987) (lf 1130533264412213352) (lf 17114783987) (lf 17114783987))) (node (node (lf 46732801187861) (lf 918841537910636588) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 9371900838335818137628) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 963886876006727764) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 7305793433487435923464) (lf 3293443) (lf 3293443))) (node (node (lf 10551960982613777399822) (lf 1135012667535679552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 109963242962996) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 698140415144149006) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 9076689878363098628116) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 94562496643088) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 14362001424) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679563) (lf 7379508373079091216430) (lf 1679563) (lf 1679563)) (node (lf 17114718383) (lf 1130504673351368752) (lf 17114718383) (lf 17114718383))) (node (node (lf 95118293049483) (lf 900806791725080606) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864357) (lf 9371657643955939688476) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 9298167919530025418806) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577798329) (lf 6051162634893771505672) (lf 16577798329) (lf 16577798329))) (node (node (lf 3691241495) (lf 954858789453594670) (lf 3691241495) (lf 3691241495)) (node (lf 1007677) (lf 7895981169550786134046) (lf 1007677) (lf 1007677)) (node (lf 6376054815) (lf 698136016694919176) (lf 6376054815) (lf 6376054815)) (node (lf 3375377) (lf 9003074032256896827400) (lf 3375377) (lf 3375377))) (node (node (lf 303139) (lf 963882483530252364) (lf 303139) (lf 303139)) (node (lf 4362543153) (lf 116561118134336) (lf 4362543153) (lf 4362543153)) (node (lf 7449927719) (lf 675621316220600340) (lf 7449927719) (lf 7449927719)) (node (lf 3375437) (lf 6494001601647080685604) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1006706695) (lf 117653516083216) (lf 1006706695) (lf 1006706695)) (node (lf 97318524510351) (lf 819750793317302288) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906480269) (lf 9371846805035894243374) (lf 15906480269) (lf 15906480269)) (node (lf 16443662515) (lf 1130511270958104632) (lf 16443662515) (lf 16443662515))) (node (node (lf 9961376916589078724614) (lf 11678277678) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702322458773) (lf 7895990175650529263644) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510256201) (lf 9371900858127027437632) (lf 6510256201) (lf 6510256201)) (node (lf 114852565098911132447113276) (lf 7305577260705321746440) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 963870386419851398) (lf 1008905283517022260) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056371) (lf 7527172388865490616350) (lf 2056371) (lf 2056371)) (node (lf 827459) (lf 1130512367248523272) (lf 827459) (lf 827459)) (node (lf 3490079) (lf 7305703363693911605260) (lf 3490079) (lf 3490079))) (node (node (lf 1026919682161262724) (lf 1144030864524427348) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 13691125836) (lf 1613893) (lf 1613893)) (node (lf 1621357445551800420) (lf 1062934734143586324) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3162467) (lf 8560172052492199690288) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 783712101566103580) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 954863182198259728) (lf 35737416622125) (lf 35737416622125)) (node (lf 1843405) (lf 9372080992216517935150) (lf 1843405) (lf 1843405)) (node (lf 16980549861) (lf 1130533261996294212) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 15033172035) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 7896071240443822080028) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827027) (lf 963880278936961096) (lf 1827027) (lf 1827027)) (node (lf 8523849841) (lf 8781388844198808289288) (lf 8523849841) (lf 8523849841))) (node (node (lf 1269907) (lf 100063074869302) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 9372080983420424912926) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 747682759690207244) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 9076861011850404134926) (lf 3457327) (lf 3457327))) (node (node (lf 1400875) (lf 1144037461594194016) (lf 1400875) (lf 1400875)) (node (lf 12027736550504451858498) (lf 17046683760) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1941613) (lf 1130531059885998102) (lf 1941613) (lf 1941613)) (node (lf 3457393) (lf 7305793459875714990136) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 9076861042636729712710) (lf 1204363)) (node (lf 97318390292645) (lf 819741997224149008) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532526851584983048) (lf 7896125292435443646508) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1957999) (lf 891803996086911014) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 1144000075715338268) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 1008922871206674448) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 1135006070466281524) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783959) (lf 1108013062084804712) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108525670533) (lf 107213927350316) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 1144000075715706908) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 1144030862041284692) (lf 16980386013) (lf 16980386013)) (node (lf 3514795) (lf 9002893888271801679880) (lf 3514795) (lf 3514795))) (node (node (lf 12819095695) (lf 918844286085726280) (lf 12819095695) (lf 12819095695)) (node (lf 8523341855) (lf 12080513076) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 792718756098211854) (lf 15906676901) (lf 15906676901)) (node (lf 3195205) (lf 9076861015148939018260) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 98966985670672) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349415) (lf 17046683664) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772246155) (lf 9371756733043346669614) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946225) (lf 1130512369932877872) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112711552835717) (lf 954849988058832926) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 116558702215196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 7822320312737077985344) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16510779576) (lf 7305541231908302716936) (lf 16510779576) (lf 16510779576))) (node (node (lf 47830836371475) (lf 1135002774548742190) (lf 47830836371475) (lf 47830836371475)) (node (lf 94905178124558540946620442) (lf 7895990176750040891422) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827031) (lf 698140414741495816) (lf 1827031) (lf 1827031)) (node (lf 3358995) (lf 5534689831825006821388) (lf 3358995) (lf 3358995))) (node (node (lf 1400995) (lf 1144026466477916236) (lf 1400995) (lf 1400995)) (node (lf 12953559225) (lf 138551351017536) (lf 12953559225) (lf 12953559225)) (node (lf 16040927463) (lf 1130494775867523092) (lf 16040927463) (lf 16040927463)) (node (lf 3539277) (lf 8560081973902582349860) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1543626759) (lf 7516741648) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221927) (lf 963865983540641808) (lf 131403519221927) (lf 131403519221927)) (node (lf 1958091) (lf 8265096203806836424750) (lf 1958091) (lf 1958091)) (node (lf 9224480056519836713138) (lf 1130531062167699512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 12215148598) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 7084360458003596869660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549291054145634376) (lf 9371909865326282195008) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1139548161054703804) (lf 9002677715489687502856) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 188425) (lf 1144013269854871604) (lf 188425) (lf 188425)) (node (lf 9224227824150015983770) (lf 9298059819944828796958) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 1130533257969762312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 9002839847275296391180) (lf 3227941) (lf 3227941))) (node (node (lf 10847144912193109418018) (lf 117658683834454) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943859833552900) (lf 123159530176596) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621357445551784008) (lf 1107970730417373204) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3211625) (lf 9076680886557006659632) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7305658333200028598407) (lf 819740898585133084) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446959) (lf 918839882200645648) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 9298023803242437673012) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 1107993270875504708) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013707411) (lf 16912769148) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 7527172387765978988572) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 1135017065582559304) (lf 1728715) (lf 1728715)) (node (lf 8523751489) (lf 7305703361494888349704) (lf 8523751489) (lf 8523751489))) (node (node (lf 10478164980977407000588) (lf 900825489529700416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 112161729380396) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 1130500272888872972) (lf 7315726437) (lf 7315726437)) (node (lf 3375413) (lf 8559964871516177481748) (lf 3375413) (lf 3375413))) (node (node (lf 11745468587) (lf 138551552344176) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 7822203208151649861676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792233005) (lf 1130537656955863062) (lf 68726792233005) (lf 68726792233005)) (node (lf 3228021) (lf 8560181064089500958776) (lf 3228021) (lf 3228021)))))) (node (node (node (node (node (lf 548875) (lf 3252619) (lf 9076861034940148318264) (lf 548875)) (node (lf 1417261) (lf 1144052856904466556) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 810742498443296812) (lf 1646665) (lf 1646665)) (node (lf 130307900154029) (lf 882795697320525860) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9195012228) (lf 918820090991370268) (lf 9195012228) (lf 9195012228)) (node (lf 62126769446929) (lf 918844280247222288) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929188018558074372242) (lf 900818889037381684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298262528114529304756) (lf 1130533262130511942) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7748434236364146507923) (lf 783720904101576748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 918820093407363100) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 9298113888429124780108) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7584096321) (lf 9076590792574226530312) (lf 7584096321) (lf 7584096321))) (node (node (lf 12684861589) (lf 954868679756505152) (lf 12684861589) (lf 12684861589)) (node (lf 16980091037) (lf 100067235512366) (lf 16980091037) (lf 16980091037)) (node (lf 7315693637) (lf 1044920335097200652) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 7305703368091958116372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 89620666875920) (lf 9076870070726705397868) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 1144001175226662928) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 9371900847131911159852) (lf 13490512009) (lf 13490512009)) (node (lf 13503584176538450182190) (lf 1130533259983028262) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 15944059559941) (lf 810737553727979550) (lf 15944059559941) (lf 15944059559941)) (node (lf 12282388627) (lf 123152819290128) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 7896107283534492270646) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310421719) (lf 1130537662727225452) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 954862087519248530) (lf 864786796906020910) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719541) (lf 116558836432926) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353229) (lf 1144031961552912470) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 9002902895471056437256) (lf 3326217) (lf 3326217))) (node (node (lf 15101075613) (lf 109962102440008) (lf 15101075613) (lf 15101075613)) (node (lf 12819292335) (lf 112162400469046) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 1130512367651176462) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 8560081966206000955414) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 105557613084688) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810471) (lf 954857684640038928) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124496039062568972) (lf 7379562416274619760686) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722695729) (lf 1071953478740197424) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 918828892453707914) (lf 86868935335966) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 99517816152213) (lf 139648446742556) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 918839884616663104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 7305550239107557474312) (lf 1040507) (lf 1040507))) (node (node (lf 100615985488007) (lf 864790088998453300) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056381) (lf 810734801861902366) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 792718755695558664) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 8559955859918876213260) (lf 3473693) (lf 3473693))) (node (node (lf 10773348923200854310916) (lf 1008922877850550356) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 123158724870216) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1130504671472320532) (lf 16040911047) (lf 16040911047)) (node (lf 3359067) (lf 9076689887159191650340) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4765048839) (lf 734173611149213724) (lf 4765048839) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 918833285130780688) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1958031) (lf 963865985285799982) (lf 1958031) (lf 1958031)) (node (lf 13724904574675183108148) (lf 1130537659237564472) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9346855575561) (lf 13691543628) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772698647) (lf 8264952078723155656732) (lf 31339772698647) (lf 31339772698647)) (node (lf 680011) (lf 1144019866925006912) (lf 680011) (lf 680011)) (node (lf 8523800687) (lf 8707538817509052563464) (lf 8523800687) (lf 8523800687))) (node (node (lf 466953) (lf 918834390481076278) (lf 466953) (lf 466953)) (node (lf 8389140541) (lf 9371864810638310735902) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 1107970729612066824) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 6493920524759159963662) (lf 3211559) (lf 3211559))) (node (node (lf 127005875364007) (lf 1135024766928781398) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 14362214486) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449976939) (lf 828747553654112278) (lf 7449976939) (lf 7449976939)) (node (lf 3195245) (lf 9076689893756261417008) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 9076689904751377694788) (lf 1204357)) (node (lf 59926672416805) (lf 819740897712504848) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028807) (lf 7822284272944942678060) (lf 7047028807) (lf 7047028807)) (node (lf 139104127393965) (lf 1062939682415673380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13422895238) (lf 963859940924637212) (lf 13422895238) (lf 13422895238)) (node (lf 106114751783085) (lf 1135017065582231568) (lf 106114751783085) (lf 106114751783085)) (node (lf 7852433429) (lf 9371864822732938641460) (lf 7852433429) (lf 7852433429)) (node (lf 13798732086116386258998) (lf 1107994370387132486) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 3557007381) (lf 864785690951942188) (lf 3557007381) (lf 3557007381)) (node (lf 135801968320663) (lf 8265096193911231774748) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 1135019264605814860) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 8781478916191355863048) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 105560633008192) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 11677859886) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 1098963530625744908) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 9076626827968315326484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 1335312) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 12214255632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595131529) (lf 1135001672419770412) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718439) (lf 1130537658029604902) (lf 17114718439) (lf 17114718439))) (node (node (lf 42334217805837) (lf 864780749256523806) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 7895918118056491204636) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667543) (lf 963870383332311094) (lf 7986667543) (lf 7986667543)) (node (lf 9372058511608756486326) (lf 1130538762373087342) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1237015) (lf 900815587818102830) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 138549069316126) (lf 105565532897460) (lf 105565532897460)) (node (lf 8523620447) (lf 1144052852273938544) (lf 8523620447) (lf 8523620447)) (node (lf 3162383) (lf 9003056017858387312648) (lf 3162383) (lf 3162383))) (node (node (lf 123158188507292) (lf 954875282128011340) (lf 123158188507292) (lf 123158188507292)) (node (lf 17114325167) (lf 139650191573046) (lf 17114325167) (lf 17114325167)) (node (lf 7047274535) (lf 1130534357884059662) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 9076680872263355498518) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 109964249595920) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 1135001672419213328) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832738501) (lf 7896107279136445759534) (lf 14832738501) (lf 14832738501)) (node (lf 7986913395) (lf 1107982275759226928) (lf 7986913395) (lf 7986913395))) (node (node (lf 25839664226315) (lf 1144001175226966046) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702591025317) (lf 774704905331245084) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510272585) (lf 8265096213702441074752) (lf 6510272585) (lf 6510272585)) (node (lf 2056427) (lf 6493920521460625080328) (lf 2056427) (lf 2056427))) (node (node (lf 963857191810515078) (lf 918833285130903604) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056383) (lf 7379562407478526738462) (lf 2056383) (lf 2056383)) (node (lf 1843421) (lf 882790748243132424) (lf 1843421) (lf 1843421)) (node (lf 3408159) (lf 8707538819708075819020) (lf 3408159) (lf 3408159))) (node (node (lf 810742502000967812) (lf 1135023665269669972) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630403) (lf 116561923440716) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1130512368053829652) (lf 15503777959) (lf 15503777959)) (node (lf 3539291) (lf 8707908129171172032550) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355786375) (lf 774704902311346204) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 1144013269854748688) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040648847) (lf 9371954891426951331886) (lf 16040648847) (lf 16040648847)) (node (lf 16443662517) (lf 1044942876092203076) (lf 16443662517) (lf 16443662517))) (node (node (lf 1225005488064806924) (lf 14362894422) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 93694038668630720082395158) (lf 7822239228152575868956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 9371864833728054919240) (lf 1810635) (lf 1810635)) (node (lf 1148555360443547838) (lf 7305649318299359805448) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 221203) (lf 963870386754863158) (lf 221203) (lf 221203)) (node (lf 4094009373) (lf 9371909846634584522782) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 666609718919331852) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 6493992582353198022670) (lf 3391789) (lf 3391789))) (node (node (lf 1035923583015338118) (lf 123158389456992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670170696942895236) (lf 138553498501216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040943819) (lf 891797948437413910) (lf 16040943819) (lf 16040943819)) (node (lf 3285391) (lf 8781713125362212110384) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 8707908146763358076998) (lf 1204359)) (node (lf 90673421184014633310388236) (lf 1134992876326060048) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 4899512329) (lf 7822320301741961707564) (lf 4899512329) (lf 4899512329)) (node (lf 1135037413930401964) (lf 1130504672680280102) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9597722763) (lf 1134996726765027356) (lf 9597722763) (lf 9597722763)) (node (lf 12886352046) (lf 112157702848528) (lf 12886352046) (lf 12886352046)) (node (lf 134705007206597) (lf 963869283820683316) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 1071984265065775208) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 954857689941966892) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 963856089681149980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 9298122900026426048596) (lf 6241755165) (lf 6241755165)) (node (lf 3326211) (lf 8560172030501967134728) (lf 3326211) (lf 3326211))) (node (node (lf 10671546511) (lf 1135014321366990912) (lf 10671546511) (lf 10671546511)) (node (lf 8523341879) (lf 112162266251316) (lf 8523341879) (lf 8523341879)) (node (lf 15638241445) (lf 738675560569667598) (lf 15638241445) (lf 15638241445)) (node (lf 3473729) (lf 8707908119275567382548) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 107213926793232) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 15033171984) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 7896017207143898185774) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712696983726) (lf 882802294390292528) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835723) (lf 918823944785068062) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987297813) (lf 94568469331996) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 9371954895824997842998) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443580601) (lf 6493884492663606050824) (lf 16443580601) (lf 16443580601))) (node (node (lf 5838725143) (lf 1008901984982138926) (lf 5838725143) (lf 5838725143)) (node (lf 516147) (lf 774706004842872862) (lf 516147) (lf 516147)) (node (lf 8523603999) (lf 1130481580922486792) (lf 8523603999) (lf 8523603999)) (node (lf 3408145) (lf 9076861008551869251592) (lf 3408145) (lf 3408145))) (node (node (lf 319523) (lf 1008918479804039244) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 117660629778496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 1130485979774369812) (lf 7986798663) (lf 7986798663)) (node (lf 3391821) (lf 6789194542823244169252) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543577607) (lf 123156241842192) (lf 1543577607) (lf 1543577607)) (node (lf 131403519221931) (lf 900815587817930768) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886822541) (lf 7896125293534955274286) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 891813891691561016) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961448974183116652550) (lf 13087653934) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 783712104586002460) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 794709) (lf 8265105220901695832128) (lf 794709) (lf 794709)) (node (lf 139104664527069) (lf 8559955857719852957704) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1543675913) (lf 98966986162228) (lf 1543675913) (lf 1543675913)) (node (lf 1400987) (lf 7822320294045380313118) (lf 1400987) (lf 1400987)) (node (lf 942183) (lf 1044920334828765192) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 8560081960708442816524) (lf 3522847) (lf 3522847))) (node (node (lf 8412526040113556504708) (lf 1144030862041055299) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 138552156323916) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960349040712) (lf 1130533258775068692) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195235) (lf 8707746005082144538672) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208417415) (lf 810737553593761820) (lf 11208417415) (lf 11208417415)) (node (lf 26941189365777) (lf 1135007169977434128) (lf 26941189365777) (lf 26941189365777)) (node (lf 1843401) (lf 7379562419573154644020) (lf 1843401) (lf 1843401)) (node (lf 16980549845) (lf 1071964473856475204) (lf 16980549845) (lf 16980549845))) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 864776897878818844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827019) (lf 9371909869724328706120) (lf 1827019) (lf 1827019)) (node (lf 8523849825) (lf 6494001586253917896712) (lf 8523849825) (lf 8523849825))) (node (node (lf 1269899) (lf 1135007172595253302) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 95669054717996) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 1130494775330652172) (lf 1990819) (lf 1990819)) (node (lf 3506479) (lf 6124994653782087483412) (lf 3506479) (lf 3506479))) (node (node (lf 3154485291) (lf 1144037463741677664) (lf 3154485291) (lf 3154485291)) (node (lf 12027664485213765386246) (lf 139654889193596) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68727060930637) (lf 1062934734277804054) (lf 68727060930637) (lf 68727060930637)) (node (lf 3482023) (lf 8707746009480191049784) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3178881) (lf 9076870049835984470086) (lf 1335435)) (node (lf 97318390292621) (lf 900806791724777488) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 918828889500385324) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929839) (lf 1130512369261789222) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155085) (lf 10940039198) (lf 1155085) (lf 1155085)) (node (lf 7717953587) (lf 116555749425168) (lf 7717953587) (lf 7717953587)) (node (lf 990909030104334484) (lf 1144013269855240244) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783927) (lf 1130538761970434152) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136348821) (lf 1135001675037114412) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 9372080982320913285148) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101304989) (lf 9372081013107238862932) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 9076680864566774104072) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140077751713934) (lf 918844280247222339) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 138550545711156) (lf 12953575607) (lf 12953575607)) (node (lf 16443547845) (lf 1130500273023090702) (lf 16443547845) (lf 16443547845)) (node (lf 3227973) (lf 6493992586751244533782) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 98960543219728) (lf 9463472261) (lf 9463472261)) (node (lf 26941189316623) (lf 810742494416699408) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 7379517380278345973806) (lf 1679437) (lf 1679437)) (node (lf 7584211049) (lf 1044931880975925296) (lf 7584211049) (lf 7584211049))) (node (node (lf 112711552966797) (lf 963859941058854942) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025196665124454420) (lf 117658213859356) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 999917328870719638) (lf 7896107289032050409536) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135256306679992) (lf 9076428662987640897544) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 47832447049751) (lf 1135002771931029550) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564861) (lf 8264925058224903012382) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 1130485978969063432) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 6051198665889813790732) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 1144026463994478659) (lf 1466531) (lf 1466531)) (node (lf 12953559217) (lf 139650862661696) (lf 12953559217) (lf 12953559217)) (node (lf 16577798375) (lf 792718756500865044) (lf 16577798375) (lf 16577798375)) (node (lf 3408215) (lf 8707655926492527198244) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617368583) (lf 138549404860432) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 1135002771930857488) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663119) (lf 954858786031042606) (lf 1663119) (lf 1663119)) (node (lf 2007157) (lf 1062950677531951160) (lf 2007157) (lf 2007157))) (node (node (lf 10671480967) (lf 12886237248) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 7379508363183486566428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761931) (lf 1008911877164236864) (lf 761931) (lf 761931)) (node (lf 1139548161054572732) (lf 9076464691784659927048) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 466967) (lf 864791194952532022) (lf 466967) (lf 466967)) (node (lf 1548349) (lf 9371846796239801221150) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 1071941932593037320) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 7305793435686459179020) (lf 3260709) (lf 3260709))) (node (node (lf 10847144907794593103878) (lf 117655261069379) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747322053) (lf 14227996756) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257865) (lf 1130538756333289492) (lf 15638257865) (lf 15638257865)) (node (lf 3228009) (lf 8560181059691454447664) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 864780749122306076) (lf 1122313) (lf 1122313)) (node (lf 62125695688721) (lf 954868679756480528) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309199059) (lf 9371810779537410097204) (lf 16309199059) (lf 16309199059)) (node (lf 16443416757) (lf 1130538759554515012) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 7822320292945868685340) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 1144024264971518024) (lf 2056403) (lf 2056403)) (node (lf 8523620417) (lf 8560081958509419560968) (lf 8523620417) (lf 8523620417))) (node (node (lf 10478164998020038606868) (lf 900825483422752832) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 123156845821996) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 828747552983023628) (lf 7852597349) (lf 7852597349)) (node (lf 3391797) (lf 9002686729286012026900) (lf 3391797) (lf 3391797))) (node (node (lf 11611234443) (lf 139648916504688) (lf 11611234443) (lf 11611234443)) (node (lf 14430052551) (lf 7895990184446622285868) (lf 14430052551) (lf 14430052551)) (node (lf 110016824881924623630630956) (lf 747687708499165220) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277173) (lf 8707755016679445807160) (lf 3277173) (lf 3277173)))))))
set_option maxRecDepth 524288 in
private def p28343 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87e3ce880f00ce087a8bec03f010d45ee1a18266a2f300fc044517785ce07828bac4fd097945861e6804b22c145ce11d86248b7306dc2dc46018bce18028b8c2d1024d45be0c280c2a2db0b2c1ae516b830a06a28b4c25b2151459e2b5856d004d45961e382ed223a451c899d1330f5d458e1e78591009610848b0c45707d9457e25a8506a2bb14f4283515b8b6618928acc5b307f1455e0c280470185455634a8578a2a7016c89d430d8caa0d72183c307061a0d72877c55121b11f5e21085e28db3203c3eb855c8443184430a86d9044120064068800843f1ea48754099808e061404c821f018116e62dc90eea2a317a430a41f1860207c28a7c3c500620f6a8a6c4a905c6054a8a5c5bb21b143863a1874e8d27080c1ae468fa1c21e722abc6930aae1a3a8a4c0312251451e0db85bb03c145162e190aaa28706ec0f85141847e077a89fc7af2266077a89ec185008e430289dc3c70b6e12ac1fd513984ba42a289bd12d0ba508a6114821f06b944d683187a8a2671f443b551318ade18da897c5d9225b0fe486887daa25709040ef5129878a162c24583da898b1c9c3c787b107f10fde1e383f68987130c27a84c4a24f11f426051258ca2167c2bc5123891a0f6a890c06d011140ee1e6903aa23f011c0c290f8a23b16dc25883faa237011c00e809905860d72392c7d10e490c662e5806f08090c5e18b83490631446602e80950011431e0da90c6a22f010c046c06f011944563b49113900e1cca888c00f00160532887c00b029d0b8634e869f02a10b76170834105b9418629e83ff0979200e03d90608d17157434587d7101e200a834c3af20d134ae69581558e0a1bfc5fb415182aa005c0a8510d837201240e7461b81f6048a30bc61b0ac2185a378c347067e1bc23b8c7f70ee1442e2d685d8a21307dc12751078b46075a24ac4950a0d441607d814ea2071cec22387990f7944063c787e2a1ff20343d383f8838f06d401a8213038d43f604b80e4a1f7025c06241f38b9a07ca225c3a108951e1e4058786a1f3025c06150f782ee05c406150f588fe1972879c7a90ff7203c3fd42c38586048a864d0c90c6d43c60de81ff004d436602d90d8a1df0ba40f050ed803215e2875c5bb07f30f1c1fc47ff8ebe1fbe3f787fea1d30d141ab822ea1cf013c09250e5837617242bc50e38faa1c7a3adc0850eb6438640787208ef7201c3bd50df8bae43760ef90db8faa1f6a86cc3c707f2435e04287a7101a1c7a86ac5790d9a195c28350d3878a0f621fac3c707e9434640687a6a19f0ba45d250cd836a071a865c06b0111194e3668652a19307f41ae422184420d72329c6530a0d431e159858300720722862c581082a1762861c6850dbd430607d81248197151c1d886f0818f031c00680ca8d5b1b2c29f86ad0ddd42fe0b68395026a064a340c3a50d961a5437746718d0219c42bc46e18d960e9429d86ef0b8a0dec28e86e10bd204b226fc53b19c5112e0fe828f04d9111e22384df089534b636485230cee1b8a671c6cb074a1bc2670cd2b19c6337c37a8ce09a5734b469586f91a5134b637e87031a5942f629386e0a17710e436785430c521bc41a585f2825b1b2436f86e10ca216642bc4127824e003c09640918372010c2d082cf03a9023e048800b011d42e602783ea8e2700243898710a16f1b2c34a86ef09ea197239fc80b0e7d42d61d786f2a16716541f450b18b2e178a857c6410b52176a856c583038d42ae0dd82ff03e1125e24984970a0d42a60dd85c303dd41ee2d4863f0bb51a4634885530bb100160d8851f03510006002800120f5429e154835ca14b19fc35f50a3879e10942e08404a1430a84189509f809e04a284ec04f2137126c0945099901a1f6a84bc0fb02a51bce36586f2a11f0f348475095877e0d72849c3cd03720144013509188fa141a847c3f108e60fba846c5210a0d422e84185d88fdb20343f6508988b6118425b8506a10f36bc6d68506a10b153c227847aa10741f43ee50818b4601441f647a38fa21e8a83fc197029a0074072507d901e1d6a3b1c0fd06b91c6638c8762813b05dc04e425384b2094c1ae507b8b02176482c83da8f8b1fbc3e250798b8e173c13450778df61bdc617507388ca41ca83ac6cb0de141ce231826ca0e317340f8506f837607ca836c101029941ae07d814c822f047408b8026a0d31b2c2a186350de1419e3cf872d900e1cb23f4c8070fd1208e4038822a0cb1b243705063901e1e72830c5cf03e11dbe409876ea0bf1e8c3e88760a0bb0ddc826505b8f02202c3a246ed8d961bb282cc79d101e1f7282bc27f188d4156143827d14ad414e0fe82688feb1c7440a471b8e361fd2828c31b06a209c2827c1bd037e0d72826c1fd046940fe0668270983340fc54682811831412e36483850c1e1b8a81ec38b207941263c9874390261d0a823c2bd0f261dfe409877ea08b0f441e98506909f213c4258026a0870a848214b0186ce0d94580504383fa0df41ae504182d614640bf503f85060a1c5214c3f871a0e2c61f503d853a0bca81dc59f07dd40e63ac87d5901a1d92387c70f0faa15723bac7f70ee91dce40d8772a06f11f425048119026204281ac7910e9b206c3a647558fa61d5240cc81b103140ce1be82308e3b1c743a4503182d602a40c0902f81de40b63a188130e6d40ae2f983570a0d) (q (ReplayFast.packedGroup 6 0x169c2d782391fa1488e01f880ca44318fc813521f9f96160c2ec521da2fa3d8a8dac03d07b6072424491b4a43716ec03392198482462a90bc2650b9241ba90ac2652239484e1d48314a257019489552118cd615e2907c045010d48361cf83c2a2ff01848ac824322fd482e15082d6a41317340f75207840615e2902c435087645ba901d0590bb548063ee85d2a3ff126c1f8512f8b5a160489751fd8ace18428fdc545033d47e682c85d2a3ef19fc24e51f582621c4a833c587012a00dc10880b320ce434a8f9c5af2229078e09a81e2a3e315240d551ef8a3a1b6a8f6c2d1093947ae0c28126a3d3434487551e78232041a8f2c57f0bb1162e2c583da96932d245ac8135194d2d2609c81371691478e2578fc4a3c32f1409b8b22a3bf15141d4819ea3bb01148edc59507d947662c286d30cd1445611f911494e329c409f8a8aa3af12348e55177854e041a3b3d13507f5177603691248bb717742a885da8aab06dc173917703c21d9c2aa8712a3ab126c81d51d380de437a8e8c547033d10de21b809c9c1738247058506a0a30e9c82851cfa33a1c543b551cd80121e6a8e5d1c30b0200ec3ee906307b5466e02f919aa39316bc0ef51c38b02175a899d0eb2266451a8cbc6c30ca21b028c5d13f21d546162bf85dca2cb166c1f6515f8d5e1944361511581ae44540ef514da1d616ec11f913f8f621db40ef512584ba44762e481eea237173c20250df8b821012110c5990441126682284988e2303a438850dd82ee446a818c36f2061430e023914ca15b16bc86f507f8afa457a1ecc3c507b140f62d790dca05716cc89f481b80e241fa409c6cf2055203e1e691c2901b01a4043480b881e465a3fbc63d23151f6602c91408fa30f3489247cf80ce45923e6c3c722390b0e07e82c28f9306d485647c78d92430a370c6e109bd05fe0b5817e832305b40c8419582da065236ac6c50da907160da81c4839306d40e4418182d606020c1c16b030505ee0b5817a82fb05ac0be43dd878a0f723ccc31f2079064e0b6819283c706dc0f141db836e076a1fdc3c707f5077e0db81de83bb06dc0ee46e98d8e1ba21fec3c707f91e3e20a91848eaf1e643ab474b8f321d2a39dc7990e751c9e3c787268e2b1f4438a47af8fa21eba3ddc7f70f751ce63fb87388f67202c3d9478190161e0239ec8130e791c36409870c8f6f204c3db478b90361e2a07cc81b01f11e1640d87848e57203c3954009901a00222aec7d90ab913a63e784e88f1b1f34274478b8f8e13a239ec7c909d10cf63c6833c8e1b1e2c19e40f98e7a03e2004c70d00111c5638a8008a2b301848ac514780ce451a18cc3cf0631454e2089152a20f06e488350f58d9a43d20e3c589038d43ae03390ea8de314ec37850bd8d9242f285cc3cd217142ce1e690b2a15701dc85551c78b8642c2083c175020d1976366865c840b06f410246eb8d961baa377c6cb0ddd07be0dd81ee83db06ec0f6418d82e206320ebc1b903ad07560dc81d483a306e40e841d38372074a0f5c1bb03d50fae1e683ea87e30f341f845f38d9e17ca36fc6c90dbd1b7636486dc8db71b2436d4405879e1012155c1bf0555121e1e98486839f06e40e7419f82e6067a371c6c90dc50fb61e683ec87d30f341f4430f80ee0c3a8e2c5432169463e2e5918ea28b01dc8a2516980e645a2356c3ab0d59032e36580caa1030f34840504b8a4e412a8e1c45307d9470623e84bca3530ab430d5071882a46a20f0c5af036e41c40f051ad80d646b211cc06d0376096c0f7423384660d0c11c51bf8dfe327a8dec6390ba5448e20a9122a377025406b51858076448a8a6c1850246007406050998b5a453484c910aa2c3101c04747a78b3645823b2c1b70b5a0f1c88587db101a1d943d3918503c1410e03580868fa70e9c82147498e920cf43e9878ca37301048dbc06d010d46d615681288edb1e3c3b6514d836e0f1c3b287a703c245341fd51b385f60d721ecc037015a0f6286ec1b7215e090486e51b180d2022286fc1b70482190486f51af8c96175a8d6c153001e021a8d5c5c50bd215e28d4c03b218a41648915071a1b61762187c1bb061e41c28d3c4fd098d07c60dd81f0a2470f142c09122a34b063c0d751a389562f12824d049076d44ae1e3912a8933194c2838103090d125624c84948d2316ac34851a1836e09240ef43db878a0f6a8cfc63f0bad46760db81e0a2ef06dc2d79176a27f06dc8ac8249227d2026073808483e701dc0dd830f03e51f8e2d683f88d231f8c4048690900706ec401512b895a0fea3e5c1b722551f0627487c110161f2a401c2ff1005466e2d79140a33316042d486410bad465e2bf910aa32b16b489641f18b9a07c28c9c5eb0a0d464682c910aa203440439350b58c6a42d28afc6470bad201e0378806897312e48af446d88da141a8c7c3cf00f212ec202518d876606a23f3c80f0fcd1cbe406872ea31708442c384410c011fce312876d0f1e1fca8c4c197029d1e2640d87890679461e1e08298a28306dc8a0518582720fea8c1c59122a146060dd8802894f1a9418b44a3894613b425351198082021a403c04101111cce35284c28e2f1eac403873301a51c462dd8067036e0f1c04a823f22321c5c38a87110f1e1f4440787b10ed61cc41fd81e3027e034a1f7c3cd07dd45fe06b91130f551e7627e84f70979) (ReplayFast.packedGroup 6 0x407491990270b66016c2ee92191fa117760198f3724364054232901d2466016c7558ea900e617747e5805d244743fc3ac405d8b1e00cc79b803103924334156820721863e740ab922300ba3eca90dc5950856203a236c0331e6e11b480e8411204e11b480e83d91fe2491490d8fd0a48b491480a902708da40742d980331e6e024c7558ea900e649247e5925b805e4362924c0510bb9475602791d4901f012c4075245a04e11b480e85b300663cdc3e5c03121b11e3622487298f761e32236c465012510862ca842088d711ac236421f8b6a1f2a049c3d91fe2409c0198f371eea015412180eb24aa401c10f87d521a21cbc92d8fd10b86035c04980951ec6497480e807b230207bc17e826d03fa1ca40c2804701811ca67ba9255200e00cc79b902707b23fc410f87d524b63f448a2922e843f4954803926700663cdc1ec8ff101d6015438f87290eb2021410f8f63012a497c10f8f63080e00cc79b924924ce1654027926507da3f2c21f820d0165087e2039267248a3e7402392651f96087c9228f9d0b1e072486682ad040e430a933c0331e6e00a4017802d1f963e74932c59724c30b340ea525da466456292dc5b50fb148ee15a923aa4af163c869524d8b6a00ac073924ca47f0584803523b8b1a0722842c40d07f10f660198f3707b2496c91f43d987b200cc79b8bc924764054842816302ce3e74803804f23aa0f0436d8bb10e062f2a91dd23b1f9600cc79b92571ec600ac2c7925d0f4a1c648668167040e461c803525d80663cdc92b8f630056499a1ecc40724763f2c0198f3724ae3d8c015925d204e10ac2129015203a163c2d9926121fe1d643cd83d9219948ee0198f3724ae3d8c01592652476405493585a70b82407492e803324d23cda933c03324ce3cda935c5970bc648ec80a926500663cdc92b8f63005649748138425203a16cc934d0ff0f36499e894816720521adc8035261a04e16cc0198f3724ae3d8c928c02b21b148ee2cb923b0856178a91dc59700a207549329261043a088c92e90270b82170c80e8fd120563dd421583ef0cfe48ec7558ea924a201c40cb926705b60d7408f906b073e06a2933c2a120d949962cb923ea4c70a8418a52618b2e074c026925fa48a3e7292ec0331e6e016402a8fd122d23dd292dc417249d49662468290a4af00cc79b8eab1d52495480381631f3a0f040238185052e0a640d482c3075a08a292ac03302ce3cda919c0331e6e48cc206804b2029494e11d80e4a4a307648038fb3062e0b9c5d2524f8b2a4052926c2492497021487181dea493105c80a522fa45e3eca923c4651ee9491601981631e6d490e0198f37248605747d9524380663cdc8a2924182ce401a91fc40700663cdc208901d247b17042f1523b80663cdc166923982c63e7291bc0331e6e056c0ab9007059a3e72210c42107d948d62e781eea46700cc79b8407081a087a918c549036548be0ab8f9ca26b10fc1fc913521a548a601a820d2199488e01d82b3039148762d081d4a41f13ac260515d8b2e074a86dd14121b6431282fd07d2401288e23e915c8fa700f42c7871705661d9e3d2871903911c5e24683da80cb010c821405da28a401a019c0331fe2017401480450086010401f90151f963e747b1848d041a0194047408b882a0a42032c40705210176821805d203a01bc032921c80bb022c02e808e843f40542ca880e80bb3ecc2568f7500ba00cc7f88407086240942d683fb0f621db410f91411fa1087e2038fb3095a3dd402e8431204a16b41fd87a920c601b421690150f1e44647ce408b80ca488c7b140659f66022c7ba806500d2087a388c04304650a462c790cd20be0f6a032cfb301163dd40348407084e483c2189119203a40548128f9d00ca12b401b85ad0ece448a045cfb300663fc404a80e9011e101c148818f0116446402e80331fe201bc036901d1fa212b42dd823f0e2e0fea045c08b1f6517762e18597228607bc0ea87d303a50a46047840700663fc40748fb3084e407426184ad02be288c803815902623e74148871123723f42148c041006a00dc7e59015059a08e62d181d4843f0224020808b82b23e72019d16105223f44036920f202a08e47ce808b1ec600cc10f8f750bba409c914901d22b21ea4831848d22460f6c812857b0b8648b621885e28117087c7ba82911fa217748139229203a45643d4906300da08e47ce803f011610c421690250f1e4052915c5a303a5489601f9224a453109c047429185224094218808e8aab08940e942918b5e458410f8f7500be08e47ce82911f96010c914900720e240542d181d3044a3d8c04a803320863ecc07b8554a453087c7ba82391f3a45841488fcb0ba2024435c42918b5e017c01c85832116431c3e49007040e17643ed87d503be08ec1e08290a11716bc8454239808208e48218fb2a44f14f425e4239808208e480e806f244b109c0444239808246dc7e8821f1eea017409784ad0b7608e41e0808f080e44ac3d687b10f8a1db48ce82e3244a0cbc0d881b305960b348fd818506960eb411b8290a44b1524047840705c60cbc16884dd2052122c21690148473057c803421f80d248947ce8239204a45a47e89227202a00ec246880d00863f2c2c7808f080e10a41ed821f2039489e022842f011508e611c92251f3a41c480a8069241d489603491188473))) (q (q (ReplayFast.packedGroup 6 0x19e436f455d8e2a157290fc6a50981486615082daa42f19dc90ac3850a3a1b7a8f4c7870ea1474e2cf83eca36b17240f6516d845e16740ea516588fa12fa880c07920d5430e087817ea11711f424e502989c61122812c5fd1635407609c82f2857f082c15f501585621e22803c72908853f467e8844483070da428780af022a060a7f8c5bd0bc53f463dd87469f97166c11782010c213ece02791649f3b02b40688277032a3dd60778f638e721d4a79bc58f24513aae02181d2885310a48e947d78b2a1f5a0c5c047025605c40c585068eb703fc013458b8b76077a249d22901da1d6a1ecc0fd05550c2e0399216858700bc076875b204d076e2dd925a83af14ec377405d8922162a019c05d08ce00ca099c073242902662c085d8812716bc862403383ae00cc79b8f7500aa04cc80a80310132021438f90d101263f4402e84631f3902667ba80331e6e03ac7f880990782490204ccf7500663cdc0738f6324be03ac7f88099030a011c7558ea90352495480382c32186186c0cc916c83af04cc80a805d00663cdc206830a827702540ed80d302761c4a099c1331ec6075c90d902483af04cc7b1925f01263f440198f371eea106c0eb83d901d63fc40c28453018e081c1128fcb005e422c3e443d9892604cc7b1925f009e00cc79b8f7500aa02140ae8167005e3ecc80383d91f95075e0998f6324be013c2bd85830afe3f2c81482d50936075c1f880bf024d124e0498fd100663cdc7ba80550e3e1c943ea87e1236a40942d7841b22024674249901d200d46d6099921b1ec5440639287e101263f440198f370b5e106c2ec509ba202176280ec0931fa216bc92f804f05ce3ecc2ec80fb0b0615fc7e5902905aa426a099cf7500663cdc073802b01263f44099901d0b7645be20890d8a20f00b420b8716a15701240e944938af6160c2bf8fcb20520144249509d8b4645ba7ced0eb2039024e049924320491776026926484c71954155425f8a861bba0e7c64b0bb5024e0198f3700ba17240498f9d039e42ac91f41cf80663cdc91780938bba00cc79b80931fe23dd4075805d0b9201547558ea9218601dc07d81ef2286098c12f82ff060a0d7480381cf1f9600bc2c19107010a1c84831907d236a48ec0e4901520520ab484e41cf809a0b4c0e783830c35441e0198f37008e013c7b19015204e10643b0872508c1437602685a105aa0752861d1e91f65425602583eaa0f703ac86c506f81d61f2a813c583245117c62d1805107e109762f88204812701742e48f750126409489c807b00ee40747d9902704ba1c7c868901d00663cdc7ba8055095a0fda813c0331e6e101c206924f0bc5024e02e8f7500663cdc049825d08260c2e231901c84bb017412e85c900663cdc7558ea908c23d8c8f48fb300ee42ac837900706160c140b082291f3a0a5404c9094812700cc79b8f7500aa024c099901c889f0eac377413388c60172049c71f21a200cc79b84130fc5017602e9025204e430c2278fcb0b0616a48cf90c301263d8c0198f370fc21c942308f750266016c883413380663cdc0498f6321861f8439284611eea04cc3ed48098b0616a4320905f2451118601580551011113e230871f21a2430c813907b21ba113c7ba91592039437686e8460a0f711840198f3700b6113c80e446180663cdc230805500b6441c7ba4461a18600cc79b80931ec600ac02e9025204e02140738f7502661f6c83d444f88c2405420f844e88c31c943f0902700ba40942d490c4889f017481290270e4a1f8486185a90b464204028844f089a0fbc23085d889270b3c0ea446180ba40947558ea90afe40a42498460a2df01441f750dd8e3e04ce86890c3204e017481285a908ca0fe480e40a1878e06d402b802b0fba1f6c3f0907d21a21c943e483fb010a04cc050871288c3118428350c380ba40942eec03308363cda049c05d204a00cc79b841b00ba40948618fcb0b06409c2d485dd01261c943f0919e8bbb00cc79b805522dd024e2ee8093203a00cc79b808521ba3fc40759246a1bb017481290c31f96160c2ee8093203a00cc79b91e91f664374236901524721d9e0238185227a186c24482ad0ece0f6a8f4c03302ba3cda86ec565079e00cc79b8eab00f2058c0b38f9d200e011c0c280fb0782048c01381a90596066486e50c380663cdc91c90c322df3dd4049910788ca4072861c0490bba441c8618ff0a20f00cc79b8055204e017481285a90c82090c07580850e461c943bd87e10516470c2eb8207202a15fc88382d52051430e7558ea9044a061404c90c305a60b1c91b835d1f660eec0cc81a8a26f09248e445dd812640740198f37005e00c47e590150b4611b620f880e87b3061407d8097859a048a049c0331e6e016c813805d204a16a4049804b202a160489b805d24424092049c0331e6e409c02e90250b52024c7ba91590f5e1f8404b90d901d63fc490f902700ba40942d4822503a615ec2ec409780ba40940198f37005e00c40168fcb202a3e742d1845307e2126c40590288127025c0198f3701264054229916f2471024e02e90250b0200cc79b805b204e16a4896919e80bb00cc79b83d91fe211b40768f6324364054018809308ca407491985dd0092011c7e58f9d0b1e1c5c0248fcb24661e6c3d291e90e3201747e845dd80663cdc1ec8ff108da03b47b1809308ca) (ReplayFast.packedGroup 6 0x34b41e186ef0c9230bc60986f918611de6108834506ae08d43248b808bff110483343dd8fd61e8c86941d183a220dc01485ff07ba1c8c1078589219a1d643f687791abe011473b477984760d5c1a685e70c7a18942d98779008a41cc735477986ae0d348398d5287bb0d141ab823504760d34136850509e60f5422c83dd0ef2179c31e87af1a621fdc3f290730fda456c6a947af89e614141ea845900864a046b98441183d1de66af80431c210f762c3802902e2083c86687590eba1d843f687e90f461de46c68d5f08820104565888907b91de62f3863d0c4a1fdc2d9927e8e471c8c02880451a811c8e6a780431c0d17fe1ab834d03a209a411d883700521c8c94085ff0b1243343ac875d0fda1dec3bc864905151de61ab834d047603b46c690730bce18f431285b31b051c8e1ab834d03a209a4136823b106e0d1411a850502ea13cc0bb909308b21c8c0768d8d1b7241cc2f3863d1b0616cc02d862507f21ebc3f84723809a05dc0ba9093047600a40b9887110a218f43918db904220a2c3bc87e70fee37240ab8161239737ac729910785fe44426dccd81081a49fa391c63d02ee05d484980850e421c8c831877b0516084448ecd811ada161c883487182ee05d4849805b24fe21c42328e8890e318f4108828b0ef21f9c3fb84651cd517fe9408d731c2203b431e828b0ef21f9c3fb8e07009e36e4146c17502e605840ab8e051bc20a2617f814c83a30744144828d123a3504076834506ae08d49408a28851b2474144834506ae08d441b81d110e218f4940817702e6071c3ae877b17f60a340728d34851b24741a28357046a20dc0e888710bce4a0431e8589038e1d743f4877b0bfe03b414680ed25020d141ab823509f60d3483a86f914a124761a28357046a20dc0e8887125020d141ab823502ee05cc9418b7685130d141ab8235106e07444389281123a35cc2c4863d005205c40b990cd0eba1dec48a8d6b04864634144491d89e6141441b804508b20d141ab823503a221c431e928102ee05cc48e81c70eba1fa43bd87f717f603946d14bfb848603a4145491d808a05dc0b98e0708822fec12180e51b2d21c6940850509e636344388d5f008a11644848e7690e321c46c64889822237620e8c34506ae08d4282817509e605dc849845903a2214673b8d8d03df11041088b7c83a313cc282817702ea424c22c883700860d141ab82350bce18f44448d3110a235d40f785a70b8607446c3488984222224484c44116f922261088d4f10e303b45144851848216d402c87f303bd20de1a28357046a4a1c428834506ae08d40ba834d02ee222494892812396242413481bb004e20dc4388d8d0c7a2472438c171250920de940817110e220dc6c54909a502242448a850502ea13ec0bb91410376009c1e78470a507090c0728d6aa5034a0c9408d8aa5232224428834506ae08d42828175069a13cc0bb8459079a009c0dd8269122a450448492832526362a941c20d0422383a8a0d141048608fc71451418a0a13ec27985011b320904843491582ee05cc072488990a20d141ab82350a0a05d41a684f302ee05cc7218d791c8e380448a821308b20f3401381bb04d2384c484824901ca3672428c34506ae08d4282817509e605dc8a08e431af221447008213122a222422c49159c02084c0ba81772396110471b8889879a234401348519af2390c1a28357046a14140ba817109e605dc0dc9093004e116471b8441122a22240548850a2830d141ab8235250e0d341a28357046a4a0c2338267228214140ba84f302ee4a4c10892911212009c1e684592396110470c823f1b454a4e6ba8d6b1ae608fc1078908a5234504108834506ae08d4468528782ea05dc94350ff880e43fa947d0e301094a1e0e981b90ac6009a8e5c17502ee244c48a8026a2830d141ab823502ea05dc8a080271b1606e4707820d08ce20cc0748daaa2830d141ab8235250638946c583cd079e39cc74280370b76019c8e58e0f041a163c86687590faa45042338daaa50714140ba84f302ee06ec01383cd0ac611649418d8b250e074c707528b8b5a4362943c171041a4a1a941c4f30a0a0f3422c928b25054a3682f87c8a517083c324891ca51341f42eac7dd0ba94a0e2b1817125060844943c915250b21c441bc0ab106d4a0e0e98d72921305d40bb8909120e009a940c20f1ae5472e2b181d283a305dc0ba90931b02010c0268d311ada10648e584911b1e16840b081d11afd49fe2328d828f8f148c1c087c6a4fb047c19741d1859e074293dc0af030149e62cd859909391e563c387948bdf1b3c2f785068243048433f84a2a4ef050c0a480268ce719cc3418578a4eb143493852738b3e47541f780bb8176063210dc4fd09ee130210bc21b0666085a8d3c53d234e11c2938c36f01520602937c5250cee49b61c386dea44314ac910526786c609d4933526b8ade1a1a137c69d0a7e1bba135c26f069609aa934c69d2389499e0fb8218a4cb14ec92fc3af20e9497628e9064a4b717340f652558cc20af2927c485020d49261bd9064a48f09e40fb85fb015e0862922d18f22360c4a921c59d03a544c62b49130a4830bfc03b906a87b319641ec523f8cf20b623bbc777049d48e62a18ce2a46f1a7c37747778eaa1dda919c3f308e148be0fb8279043148861c3906485770cec10482ba8e2b)) (q (ReplayFast.packedGroup 6 0x1841ab8175068a05c40bb9093045e0a246b98583005e0c2c3ee907d03920ab40ae81631ae235b43b2c04f0c350c2e0bb8175212635cc2c190af22161fac6c642898b360c2c076817702ea424c2cd82890e4a1f848578e11084711448a84289805605d40b9808502ce057402c8e051bc20a246ff430b81da00ac1069027058620243ae87610006016c3968725016610fc30a88830bd23a220eec1dd00c50c0602d83fa83bb077439287e1039d077621181dd0b021d9483187dd233243143f8910b0b5e20944418d831d123a3c70e846106020c2c6d2488388c611946c684611b59209673184631cad1d9601885810f1e0f6c89484890eca35fc0768461010a368402d84651cad1d9641280ed010a1d9402c81711c5a45c46dd47658eca20960b88d6d22e2363a3b2c17102e603b4042815d00b61d94920812705a237ea3b2cdcd100636ca2d5c17502e20134092442383ba34c46a584230b5616bc6b381f11a85108e01b858102ea05c42ec90710fba34e4831907d07b644a479b84891ac63504168804d025507762c0817502e207742ec90710fba418c83e81671a6234e401b8f3707b644a46a084891ac6013416a812a83bb16a42d681dd02ce07862318d5283bb059c6af40818bd24392031c063068a05c41a68173078606a2031c0811c7e01840ba817300c6053c0a682e305fe0c0c7098e4f03ba2ff448481e10fe201643ee8d4720c624720eec50109f612f41e78e4f0b5e12a40ba817702e634b401381b91c02160c0f0869100be1db46ce925303b9018e0ba81771bca2b4c21183cd00c6009c0dd8e1288472b24052c17502e213cc280812523da048a031cde500c6020471f85af00c22b4c6968d7906ae05d41a28177079a424c013822f1c0200d42c180a502ba351c21187651c75029603181b702e205cc4128883122222cc0528131026a473a696c407082a30be71b8c1f8b361f925fec41b082a351c0228e3695a7379452d8041159305646df4a5b9bca05746a3491d808a010471b878f1b7d24262c085831c6e014470047f18b5617623f2c45107d902060bb817501021fc401387e500c216442f184311a8e21440b38e32911311dc0d74851879e38ec1e68e3709f613cc28086b70d6a392c24e8e4f097a122c25589c4906f19dc36f47f19af206e41a28357045e05c4468886b015220ba3f2c17502ee459a391c4770355194620b87210e3e418c868914922a6392c3588e4e87c711cc2f1408180c2164404085bd07c648b46a343e3810216f403085910022004c2f485790e4638dc6bc841708c638ec1f181630fca36fa1f1c05b082e1c8438f906321a2452489d8e4b0ca2393a040c7231c6e02046a384171c8e00a46bc817109f60d341f1804d1c02163c3f2872120c641f48a490d3219a392c05790750d62393c3738ac68fcb05d427d850102e611846ce816702ba11947198de5231241ac18184bc87c70f8c040c7231c6e01842c88d7906ae0d142798501008601041178dbf093e123421880810f47170c2f140819c8e0d5c0b8834d1c2609a448a8d9d04922ff456980a914b5018641b8061010238dc391c04f1b7e01140b18d46810301846bc8e43106e02041098e01008601341f1cd470117058c6df408189e614141ea845900c235e4721834506ae08d44844061906e00a41a28357046a141427980611b160f8c22c8e730102356c02180412502383c6ea87230f4610c4749848d01151e8e742817108121de65218ac901563052391c46300c220dc0408d5b0086383c1a28357046a0f8c7398d8b1e6e1d743968029250201046ea8ea124b20d34279850108ca41cc6d5824310e2127c1eb8bfc8103018441b83e31ce600a46c580811c1e17fe02681d0810303b479b87610e4a0204742805b081a0212040cf370ec21c943ac872f010211842328daa810303b4040846308ca3a846d580950486035a1f1c045009e07be6ad81d182c63752030c837068a0d5c11a850509e607443bc87e507c6011422c806103de1c8c21884271cde17fc73540618a0213cc0228041093e141422c87e5042201842208c1b0f4621442318dcc8f4705c40888aca80c3140427980450082127c01487231b9216240da821108c639ac91483c70eb21d7439684671b46025407480610162291c08680088bff162432385ad081e17fa1f1c34506ae08d441b81d10ef21f9410883e308c6354c3f884410e46353c2c4804f038e41f43ee87a31aae191c2d6840f0bad1e8e21f84f30a0242cc3d184a08fe31de40e88837068a0d5c11a87e507c6118c6a982110052214439181c70eba1cb43f88871812a03a405948518a0a13cc1ea840908b230521f1c83703a21de43f2850509e621441ea844108b20f8a428c4070e46353c2c4842b083e355c6a986470b5a17fe82f81c687c7101c41b81d10ef20d141ab82350fca08442338d3501d217fc0b88acb1a9e013c69c83e30222306a3f8c4671a691f960148d31008a010c0208d81250235cc3f28d871ada360427985010862118c6c1849f0c9210242468cf08fcb161c32387c920fa1f742318d83081616b42eb477983a21de43f287eb88c6360a3f2c77903a220dc2338d6b082200a4075805b010a1c84831907d0fd635cc2c487e48fd705d40bb9093009a24723f2d281219a35ca3d7c4671b491e8e21f90b3068a13ec1a686b70d62) (ReplayFast.packedGroup 6 0x1cc6a1805300ea354c2dd81df0ed21dec5248d5b00161eac14586411bd50fde6988d47014e018c029809507ee354c03d8d4314ba47cc6ab4a5d9a8e018c1fb8d5300f601e41a680cd06ae099c6a1823f181634f4698800b068a29743d58b7717fa08ba605cd3d1a860d341a98d4b06220b9c5c34bfd8bba056469c4a5d9a8e018c1fb8d5300f6350c11f834d019a0d5c1338d31068a08d46ad821116ed2926108864705151eae1038e0487fb05c40b981aa87ef018c6fd8d4300ee34f425684fb0a020fcc25f8d311a8e029c1ab834507fa08ec1218d5f07ee08d46ad821114910fde0318d311a8e17242f4863700ee34f4256805300360d4c28091b50f560fdc3d4907d02b234e452e8d57204e35042ce90dd21ca1aa432e4a5d8bd217241a683530b222ff4872869906291eae203840f1c590ff60318dfb1a8601dc69e84ad09f614041f984bf1a620254053805314ba07940f48c0b01ae444c3d583fd07ee16b42038e2d8e46355a605c4ad1a62351c1ab834502e608d46ad8211181604d459a4e05841a490c6a04a5d80c601dc69e84ad09f614041f984bf014e29726fdc0631a8e16ec6988095014e014c88a4a5b8d3a12f2053c0a714b637ec07480eb1a6137ee52d80631bf634c46b5807102ba35c204bc17502e200b43b080971ad937ee52d80a700c6014c0768d3500ea01cc0388d531a8634f42568e050f621db46fd4e059a8616ec1fe4dfb843e37ae2338d5e94b7029c031806b00de01a46f58a5b1b0603a46d24deb9ae203a46ca4a5b82e205cc0d4834d068a12b41e1806300da002c6f58a5b02b236ea52dc063001605c40b981a909f637ac053806900d6140403784bf069a0d5c036826714b605646c94deb814a10b40474a5b82ea05c40b980e9047e2cf40ac81351ada31041938122814f018c029835702e213ec1a6850102e635e452d8d9d01ce351c035806d00de379470982671c7612fc0db85bb095a06ac0538aaf015611d45b040a7878e025406883fd15aa1ea409880a70e25296e034807114b537660ae8de48fcb166c022842d0fc9018e031817102e606ac23b808e9b73361c1068e0c9b0336e46c04dcd84d20392543c50509f613cc2808d83041a382a521ca87142202bc5214db9841a381a6d6c1b90086009a6d0c357069a05dc0b980e508de09a2696c0850e42418c87790d29923384473185dd1bb12ff60dd891c961b05c40b981ac95a7059c6bf4ac982b635fa48ec59106a614042f485790d6e1ad432e48ed810a438c10f47238b22178a0f9c66b0dbd073e2328da880c7018c0e787231aae23b41ab81f3069a11941368d871b52025474b805501da48d471085b5222923b60e7872311da3a02477d1071be523b60e787231aae07cc74b85b300c6361c076802b22dd1c8e39181f30a0a13ec47685c108e123b639181f300c2164447788ec922335d47148e1d03ba3662477c4250bc5209601580311b011c8e0bb834506ae209411781f302e20d340b980e504d21c8c8e34825904a05c40b98475035523b628284fb08e1222613a827d14992096030834509e6185c36f834502e20d340b988250d6e0f0c444482580c2164430a85670bc5108e3218c5087c740e40ef41f380c207cc211859107c64542404c411082e39aa3b0c02f005635ca211c06103e60a240e780631b0e355c737802b01da108c7068f370b1e1d8439288090926118402d88249013103447644239aae1674211880900b60154412ce8108de36a2404c59d22a210fc1448e6f010a1c8483190d30aa2118c86c8e8083e701840e7806306ae0d141178809104a361c2ce842302ee05d48498e6f078a03b401588ef08c63a0402d81f3010a08ec38f84670e5e46ec6d448ef9d3a22cc476c4631d0122ce02d90d722a507ce015805b010a1c7c39790d10e42119c6d490d907ee43ac04a80d50ab2388438981f3027a37ca412c5bd00c217a41a28357045e16740dc84fb069a13cc41286ef1106471c23986110dbe19ac33c857900260752441c357069a18dc2338266904b16f403085e9068a0d5c117859d02e20d3427981730d6a1ac41e186df0c22178c23c81ae87c716f41f1480980c6073c1a28357045e05dc0ba909303720d3427985011a9e355c2318809004e01340e58d39093e123441286b50786352c1da8bb4904b354c0b884fb0a02359c25e84ab1922043c586480988c605dc0ba90931aa613ec28088091ace12f425588ee9013353c27985010d6212746b18803891623b2211c17702ea424c203846308463fc46ab4423880e108c2068ff11d01108e2038ff11cdd073e030835702ea0d140bb81cf08461fac849822f05111fae23188030832104c3f548039aa6102c6a74423839e106c21147f18a0a13ec27985011c161fc474444238846018c6988d5f1a821fc632085a90b064a248134423839e018c1ab8175069a05dc84987f11a62357c6a7840b1aa6119469a826d01d2108a3f8c17702ea424c0318357069a10642098d811cee39ac076846504da368c211c24314550c2e6c082898b36108a0f0c0672159077604a80e922fd073e031817502ee07740e78d311a9e424c6a09027101241f46af87dd02ee05d48498d410b06442c0f041cf80c60a246c0830b039d1fae2318e6a861703b401587e10e4a02140b3815d00b601647298deb1cd6200c70c428980c6)))) (q (q (q (ReplayFast.packedGroup 6 0x10b46ad817502e2059c09182cd1cbd02860868dd5009e00d42168d5b005604346ea842b1d26160c20f8e850b5a101c0b881e31d4a202c3ee80a120fa37dc8d481c883c704346ea817502e2126c092410d806a10b40b18d5a806b00d40f1810d1b5601d40348718821b078c01a810d1bee01ac03c8718821b37ec0868e7307c6039c3accdeb1b150f8e3ac812f006a033403f807d1c4a0d5c1a683e31456118c13843e384920f8a3acc1e3006a01ec03687199d0a10446ad41e3806a1c640398dab03c6356c0868e731bd6362c0738a328e33078c6ad80350e3236ac038872782ba37da38cce2503c6356c0868e73006a1c646fb80791d0a16ec6f58d8b0056039c86c4719819a38940f18035025e01f40f18d5b021a39cc01a80531bd6362c92683e388c63a820f1c173006a014c27d850103c5043601a871900da356c01883e31c8601cc6d580eb00f63a14086805300160d5c1a2817102ee0214390906320fa1c9c2a885ad21a63a4c21f91c71c1e08c486680c925011c9e01a871900f63a140398dab021a0f8c721806d20de356a38cc3e3021a00d438c8d5b00621d647218e251ab61c9c742475987c6390c71287191ab6043401a8357069a01d46d58267047e03ac52b472780a616ec0ae8df700e236ac075928f0fb11c6671283e31c86043401a835709f60d34280806900de01ac6d582671d0a37dc25f823f095a313a1f1c173021a00d402984fb0a020f8c6ad81e380d201b4037806b1b5638947428df7097e16ec256912b15162d643d880d10eda078a1f1cd4b0397059c72f410d821a105c6ad410d806a01bc2048e84806b1c9c74980351ce610541f18d8b0e4e3a4c03080351ce6043438c8dab012a160401b83c509e6141422c8357068a05c43ac8d5b01ce290c5088849046e01340e58dd514ca045408583db00aa47323acc10d006a39cc279850507c611646c58357068a05c428080410086127c6ea8237091a2bfc67580af182d1c660bb81730e31043601a8e7307c601843938e9302ee05cc086871988ca0394742825b0b5a102c712806707f1043601a8e7307c6362c3938e9306ae05d41a281771b561c6420584191d0a356c1e78463004e34c411b810c8e330f8c6c5817502ee213c07380891ab504366d581bb1c4a0d5c0b8834d1d4209c4124883910e602a44834035821a356c01a8088821b1c9c749817702ea0f3401a8027037638942d783e300c201640868dab08ca3a1420983f8821b05dc0ba83cd006a009c0dd8e2507c6362c3938e9306ae0d3406680e7109e104c74284631d4209c41248838806b0f8c6c5817702ea424c70787271d2605c4022804f1ab6375438c83e70eb23a142328dab083601540738095006a06d4230884d02191d663938e9307c6362c01a81b500c205c41e385ad0826016c1fc8dab012a039c230810d94222a24390810d0e250fe60bb817307f11c660bb817521261c9c74980451ab60d5c1f18345046e01846c5817102e61c6474285ad0826016c52180e71b560fe6072823b04b60fe489f8e248e3301146ad835707c60d140bb8175212608dc6c587271d2605c42328dab01ce106c52143e38e4e3a4c6f58e730e323a142318ea107c600a401f80471ab6375420c91230b5237ac739858120c61f748cf43e38e4e3a4c38c8e8508c63a842d483cf1bd639cc2c0817502e205dc0608dad004e11941038e25037236ac707805f049200f41f147198e4e3a4c6f58e730b0205c40bb8b7b1c5a1d6421f87d70182081c1128e0f007a495c3d2871921991f5e01f804703dd1d662d68deb1ce616040b881770186031c014803f0092081c6ad8e0f00b643343eb87589bd7012c6f54e2d8826102c6ad8e73007e37ae22990f696f71c9c7498e0508a639cc2058e0508a639cc21f87271d262dec2c085ad006237ac8694e0586ae0d140b881770186031c02482309bd7016c3cd87d7a1a24212393c7270fae2dee8bc8d5a8faf1c9c90d8e7302e600c43eb8e2500b22dec742840d0b7643ac59190d90f621db40ef823b01a243f46d54b7b9c4a486c7398357069a11942318dab1d4209c4124841717151f5e393921b1ce60d1427983530a02170c3eb83cf1b5a012402385e31c1e37542c98ea505be129415b849117311f5e0dd8727243639cc7428deb081a390c1ab8175068a05dc51988e5004e01241188b7b050a2f22393c7271d0a11946d58d8b011e356c07385c10a0a0d5c1a284f30fae178c22c8e730b2e08dc0b8841714851c9e0308d8b02ee05cc1f98deb1c4a019c2dd8e0521d61ec43b6872703be08ec0728dab08c237ea702c4111bf7023c6ad4deb8a0a13ec8b4913908e136b60ba8177037601ec01343e387c643326a5c3c10f5534f602c80849a6305d40bb8dac981714dc0ca4bfd82ba37e2552ce3f082638ea52ec07b246929263c983b68f5705c40b981a887ef0cb41e1428b80c6002c6a383f71a6a01cc145834506ae1eac11a8d5b1a62084403a8d531a8601c469e8173164245746a081c70eb21f5409a91468f57351c3d58a490c86357a524c28b00c60fdc69a8a4900e234f40398d4300ea354c6a582e72266101c3b44a498032006c2de891c8f57018c1fb8d3500e234f403a8d53014e13ec28084bf095a2a923b4c5911fe10a2e03183f71a6a01cc6a18d47014e34c414582411bd50a2e69a8d471aae) (ReplayFast.packedGroup 6 0xfe42c083d503ba00241618075008e022a161cda122820b0c02a846101d60212230c71f0e4a1f543f091c90eb10b0e6cc82c300b242b21fcc3f903b90c2e6df80eb1b250b0e28284fb09e614042329086851b0c2c146415782e6381c6e485831cee16a42eb87dd20fa431c0ab91ca84cb074470341dd801207741618265005201d2132c035039600d4132845508c10996024800b0a0a13ec2798501040e099483e87c91c164a2c07584671b2d099613287210f52021407587e30f5d09960bb817300b6016402a8e1d1b4a0994072446182e2031a185c11303910b0e1618e3a812f05c40bb80968587016c01a817102ee025c01a81cb0b5a05c40248e010586012c71b89090b5a44d20eec009006a077471d805b039600a42d6803502e2012470084550587031c103830a83bb00d40b881dd00b616b416184550396031c0148049040e3844185d2230f910b0e2d6803502e21904161845521ee031c014804b0092081c703858325190b0e2d6805b225a46620eec03502e23a2422a81cb1bd6031c01480491cd6081c704919921061f2206bc22d08aa032204bc029006200bc71b8e0108ae08b4064407d8052436203ac1cb0069002601a8063014e014c03a800900e601c406b809703ba01f46ba8e1d1bc600ac2d680850e3e09e6868912a80fb018c004807301ae00d403a809703ba01c413c802b1af2360c6b8807d1b1a07840ad857f1afe1acc6c742798b5e018c02980a7010a1c7c3ea91c904f2090486c8e3a84f3018c0388bfc83bb018c02980a71c7e361c7108e97005623b204bc5e5012e104474040978826025a06bc467001101f66c38d711aea364420987ce801301d40318053014e00d4004807d1d0238ec6d28d83012a00ac04b84610e421c7c39587d50e5e466c70e80d70476090c0ee8e8883db04b427d834d0ddd077601a859d00c6006c2f490e50b92006400580a706a614040ea81d303da081c0599131087e1aa430886730cb9025e20384190bfe39aa03ec06300a6002c053807d082616b40ee807724a216b42098d6b098a35c404b8ac883bb104c031805303ba00ac6bc8d6b229a35d20eec5ad0826029c86c413d887e03562c090d280fb018c02980a71c7e361c6d4802b0822021438f87d500fa37cc03b8e210b761f6203ec0351c7e36a46c380630822077474b85e9014e014c01580850e3e1cbc86880950012167403a8019003601fc1a284f3025e1f3403e8e9d0b92439409e823b025a17a431b861108e61aa43538a7101a904f620880530056021438f872f2375002603a806300a6029c01a8357069a05cc87487610bca0214390871f20fa434438c83c704f208ec13381e504da01dc0048e3f1c1a361c6d48df3036a124c10680950e261544590813d07f500261e380a700c6014c3b080850e3e1cbc86890e90b5a0fec1618d971ae6378404a80d3027a04fc46d80088587029c0318053010a1c7c86885ad07f60f1c3978721036a0b0c6ce8d791bca0254389813d01a50b0e2d6803505861f2c18547199d0238ec54387c91c1117968748aa508223a046c184191cd60a243f8427980ea1d840538279154a38ec9458e3e84f3029c51590e9014e28a413c8a3880eb018c03d85e5069a01d41ab826700a6002c01a84630f621c647108dff1c2635d43b58e188f63107c60f471980c6014c38c8e471d2e38446c68e770ed7106416147198ec243a40318053014e1e943b58725010a1c641248b770f62360420c8db88f6338fc20c8e368f4b16d410f81df049236723acce211c52466470c4727883e17fa38ccda90832368a04bc08508c2025a2f2c5e51c7e35e403180751b3a01ec7098053006a1c6492684631c8d1c6620384191c6e17fe22890808bcb018c03a807b0bca118c8a045e5869a018c03a835700f6099c0538a2a8963244470941d18092074224dc34d09f6179483a8e47228a37940da85c3037616441a985011c9e0fe435b85b10dce38ec2638e4b0cba0f1c258864f0b1a126a2f2c5c30376214448e449b8d1627ac2f2857887f30d341ab83e3a0e629720f7c05100c1078e1158455018d076e2e1872283a3167411681d28397115487b40a18b221852048c591247901861139242806b00d40308d5b084e3a142188e93014239cc0488e0f0b1e101c8c8803500c2356c0508e730122383c2c7803d080e05d40b883db0e2e12246ea804102490186393803500c202847428e730122383c01e84070396076c4598e25061e3aa20e5c03500fe0184050843303a236ac03881e3039507460738d8b014239cc0488e0f0b1e00f401a84070ece07420f1c0611d0a016c01a840722d238942dd83f88397024401a8357068a05c4118806308e6031a030c0a11ce60244707858f007a00d4203817102e6058c6ea815d02ce37dc72f81a900f21d9c1e080608123024402185ff1ab5024601a80911d2610c46ad81e30bba072a0f1c03501223a4c21881ee821b030c0534091814213cc2808091093a16ac01a810d1ab602440508e73084e3a142d685810372101c0ba834506a605dc0b98dd500761c5c3cd90d1225637dc03580270ac6075416d8329029902460868d5b0122397c0f181651ba9078e0ba817105aa048a086c1b902ea05dc0868e85079e009c03c8726821b00d403f85d101420fcc21940a18eb200d42168d5b03a202847078051006a)) (q (ReplayFast.packedGroup 6 0xcde33c86dc861714640c043018c5e1a6c37542f78a2e02ac17ac0ef0e6a1cdc3a687b720520652172c53b05871a7437542918c1e42f2146c6290af10a2e2a481b0848702ac0c041ed8d3645520efc27d04f62a320eec3b123a1072e19d838b076e062e172824a82ef16b42c0910b00621f743ed906321a20f6c0abc4cd060104ee17b833705e903de07e826281af01648e440d38b0247e48a440bd809e47fa04bc57d2379025629084351445022e035909680a70adc0e4402f8c7e470a004c08b001200bc145803506ae05c41a68455012a099c13680971aae014c6a983cf1b5a131401480470092353c3f58d391a82031c24682070521014e004802f012e355c01a8d470516103c2d681cb0096014a04bc03501160d5c1a6809504da17a4004802f051611541ad850502ea13ec280859103a2486c23191830c2235046a78d53040e00f420482910912122c2468d631a7219e40c54095812a025c8548097001200bc0458d47051600d46ab80bd1abe19042d480d31aa60f3c6d684c5008e353c69c841523ad034e28284fb246502f604b80952239025e004802f011634d46a380351a86017c04b8d53017a355c207914c817b00240178035011634d46a1805f012e354c6a3828b2436353c204914c812f350c1458d47098a118c6a78d5f012e055c6ab40978b0210548564095805e00241fc828a81170024017828b006a05c422a81cb08ca37ac0638029008e01246a98d4f040e34e46a0840924b100be0458035005e072c031402f811600d427d850100de01b4034806b097e00bc1a6835704ce05cc5158a1b146a04dc6f28de3047e3652045c00b007e018a03ec067051901d6033902a80a7353c2c0803508aa05c40e580c70092081c6a0805320fa1f748d74053807a163c866402d82ea05dc46a88d7004d002601a80bd005a01f400480a5101100be0e580a6805b022c05e803500120d5c0ba834d02ee077c01683cf1b5a1094232826708c645044968c51004e014c03c81cb069a0d5c1339141125624bc05380850e421c7c3ea872f0c86141427d84f30a0236347149087027637e2016c035001202f40ef802d011601d403180a700a6021438f87d5005e01cc70e821f08ce3a22017c02d006a002405e80a51cd601d46c1808b03be029c0318053010a1c8438f872f0faa0f141ab834d1b4a00bc04a8e8904da1e941218e1d01a601dc46991f51bdd00be07b8768805b002404b802b005a00bc3b08d6d0bba2b4a017c035017a025c017803101ae077470340d7806a02f40b8817701ad077e017803102e205dc052882501ae381a04bc0bd006a072c04b410d803643b204bc035001202f40ef809701ef018c00c85910b7a006c2f4857906a6140407b865d0cde19ac0ea90e90c2503de00c85910b7a006c2f4834509e604b42398610812f016c05380850e3e1f543908063078e022c004850509f613cc2808097021a01dc86c85510ab216cc6c690871bf2124c04a871301ee056c64841df806a00243b4805b014e021438f87d50116164404b87a3021b0fcc25891410b15025e053806300e6452c86c85b31c51022e01a8009017a029471b8031011638ec04b805b021a10fc22a80a71a59043601a80bd011638ec04b8009014a38dc0b88177021a00c402d8651010902962158c1e812f101c2068c2e8117022c03c8dd881170f3c05e8009006a05d40bb8063004e025c8b18e37082e376471b81b91c02163c031808b1c661f4c3b38dbe8117029404540bd8016018c02581df1c6e105c0ef80bd00fa38ea05ec00b00c6011c0ef8dbf0092380401a800900b6058471982c31c2607b42de80bd04760a320f6ce131c8e07b48158d9c858707c424d41df806a00240ef85c302e205cc0d584770e45077e0ef807d006a0024161800b00c6012c70c8e1d081a00a471481ed0b6641ec6cc41df80fa002c031804b001200d40ec805910120b0c0f6914106161c7c3ea821f03be16ec744430b8016018c0238029010a058c18542c38016018c2f485bd110618d405e428d8b76462a0f6c357069a09a448a40bd8022004c2c8834509e617a431b81ed0c2202f4309407d8012170403e803484cb044c0888a0c839f043c0bd41578b8201f62128722801301f420d807d001200d420387a7082e39ba03ec357069a05dc0b981571c7e0a3471081cf1d020994005807d01d636a42338dcc80fb16ec03e426580ea00220e7c00907f20f3c0ab800902ea05dc0e78e0d0372012401341cf80120a340ab8e211c7e01641328e6f0062073c042872120fa418c2c7807507b6072402381131ba10a360ab80091c7e05cc16183cf1b5a011c6e881cf02c20a3472d805711dd073e07581ce851b055c0048e3f04ca39bc16183cf1b5a0124706858f008e374403d8031010a1c84831907d051a0f6a161c0351d020b0c706804903950b0e02d82651cde00c401a81710b1e01d40238dd1058603ac6d4845508ce031c74b82070b66488c86642c38b1e016c01880850e42418c38b4265806a012c0eec45721ed055e004803503ba055c018802f098a09920abc1dd08c600240ee82c3079e11846d6804b008e012471b8e770c82055a230c00903ba0b0c1fc8035098a38646d080591c6e368c0758461010913162cd846c88c338dc8a0846087f30fe401a42c3801200d416183f98016072a161c1dd08c6) (ReplayFast.packedGroup 6 0x17dc36a47778eee24aa19ec755067927be16c859d13dd37ce06882f49bdf307c10c413b87361dcc3c2813a9bd70c8c1db4de580e205326f1c3a5052537660d981ab074605f41ba829385260f0a6eac5410296067a65bc393073632da0c5c74f0ea61c343ba818a9ba305ac3a44dcd89fe13c424f4dbf8e8e1dc410b4247971a09dc5bf417d848e05f43978679048d05f60be81b29b7340b407948ef8a2623ba6d6d0fd001643e2427c84f177136068c084709abf19e439781b2954b144c1b288ef822205fa35dc06900da099a354c6c907f2032c2a385c51a811a0e4778bb88be30e841e1417d865a05f219bc3f10be2012c117417d86fa05f4164c3a1051e0f0a0bec24702fa0df41d283c305921b241be83a502e6413c0d085470d061f1c1e18679066e36b4552822705461aa46af82dc82fb2fc45c6824706fa0a445e98db917da36fc31082730f8e2f74287839b03422b04055811102fa1d043a388190f761c6c33c83370bea193422485d109c6360435d4db986fa0f0c1d18db89b934464020801702490b2612386c906fa0a441dd81ab02e214ac39792210c0a08ac11082c9031936fe1238db9951606aa341c37d0d06182c36e4dad86fa19e419b822705b136ae055817c9b5310942384da586e6090a123c2471b220e941d881b09b470dcc8204da189061a5c3378ac89b2335fc5f74247848e41a46c88ce09b3b1d340c84d999ad62caa6c8c32d048e0a3c6c84d7585420c42123cd75048e2ee2459c06b1165091e19682469b2f1d346b54d959e0a1b4c78042479aea091c5dc4d93964247ea123c2471b230df41e14d8789d61fc6277847089f710d423842f984fe2fb2128c5250fe1091e1238d7507822ee2123cbef1b060be41238d8684970b5c33f8124848f0a840ec827306fa2e345f68d911a6a2cac1cc86f517e21b2c35682470ea61dd4128824b0c3a07d427d8ce29b232fb437a8bf107f2032c187813303b9361e17c8bef236a496c3768d7e801b01a4043800d01c90be617c8bef1afe09bc5f281ab1b0e047c6c7c4cd17b9361e55288f311ee361a6c6c4870a0d361e617828d8a860c0414690749aff361c5f642f997de05cc17c82a106260df46988d7f1a5a1a8c34c89ed1b1e36343eb4d8f8dea27d26c6c6f513ed213647b88f30fad0be65c682f917510b1e163835c85f3360c17c8bee90931e143a042f9834209cc36288f711e62fb4560816b06e63634097819b0dea2fc455283f901961a74424810901f641040a987410e8e002c39c81250cfe213417c86a90b221b0a426c67f11e623dc31480f1010621345e3484997da1bd45f88aa511e623dc61786a910910be63c2839307f221243448d2d05361e2412282f8909321241fc4d8d97da1bd45f88d8b83ba119c0654d878dea2fc26c1cd75177135fe1508d7e9b031a243744d7f8d3e0c4a648c0d112561884648875289f713ec1ae4d79880e17626bac88317dd0bc634f83f8849b4444821413b85e20cec125824d019a1b9c09d819e85e30bbc178812f0dce067c06682509ae71a940a583149ae304d41794d6b8a6e42fa6b1c7ff0ccd357e00981248eef18843bb4d5ba09205ea6a5c333076d350e2e286ae951719e4397420384062a2a17ac50f05e9091e1238b8c9a8341140964073a38a01cc2e682688c3f02ac81741fb83f6187c1274d3986ca090a69acb8d01a22caa698c6cf04020d72696c37d039a19f416c42eb82da1d343b982eb0f1124ae29b892a995b1a7c12f4c918eea0942538c0bf14e130be0e6867d05b92c8606f8b2096f72dec1db4849a17607b2123cb2b10922f920cac33b048e0bc208dc399032902ee08d80ba909303441cc8848985b499c60fc7710e8d2ff687e800b21f504ee097813a96f740d40c84b2181b6009a569ccad026e2d32564c2a50cb927be16c82db009a074a4f6c9ed13de15e2552c2a50cde42da545c4390be52a1e33e86ba85d7092c175819094e314a40c6407384d201cc1364a29a09e481c1ae49eb80924572039c073228524ae0688194923b2f4c1218ac0922b40d41db491180960fc2484c01d02a523be13d8b8c91db220c5dc48db8cae15e2469c5430dd522ce03481dc91071c0c5f64851850e0a0461646f38a8e0ec437946318c6215e2427c28717d9213636186bd0bc207b2424c535032915560248554904b04fc29a81928fe30df408f80bf03191fae08f87ea87c30f842d247eb87be128a3f1c5790fae079c18947d9846608dc0fe82968faf1a6435185788fa70a8490947cf87fe130a3e6c3991f391f2e2d790da82ef102c0bb40d38836034a3e4c43122410aee1b482ba8f5f102c89745838b3e160a2a8c5250aa1025e2d4809680a7163402947a786d6430a3d2c047240905be02c913681f305bc07c476b86de1a9a19bc381066d0c2e1b9830a8603150c180476780de489202ec417229100ee01d805c8ab315142ac40f7859203da05ec59f01791d86028922a8eb30dec92e472f8a5649b238cc42f23b91c5e03d911a8d530e9467191ab0ddd1a9e28b927a8ca3145c824927a8bcb42043d3822e8b6704740c645118a2204441b9817e889f14ec227458b86c60a041db458387d214a493942438a2e090a2acc3ad01c6067a2a8c11f098b19fc25044b18296477a24dc1951ec603c2249c535026e064a230c28520610fe62a383b10ddd))) (q (q (ReplayFast.packedGroup 6 0x3e61bd832b01f2396c0f383169d53079c2534ea586f6085e1cf82169d430a740e14e9d86f6073a74bc21901de07d481f4e9386c20af2747c04d045d3a260a585589d0b012c87d4e778d2e120c25e4e6b9dfe103c77e4e578a4a288a721ce4f22f138a62e590d49bab1d443c38c6e9ae307dc1b4870c98df0a741908d70967f31bc4958b3e84ab14f412a4c4382262d3619082bc89cf0cec14e8b4d09ce310a158c0b9031908563b7870d056208526c7c6a50d7907ce1c281f29aff0c7c48a49f1a09e0e144f84cb5870a0d723cac31f0f2909861308cb49583167430841c386d6070c710491d803e006407246a987621b2c0b9904f0d524192476d0e10f4d015602a81b282770c7c1db4055827641a40d588ed027601540a0891d0a462f745608b9b171a38843a0878505e22ea41c9829d07f21a241d2826f17ca04e4587c32105e524761bb83a50d9605cc82792490d53181435447838e861e9a38ec36b02d61df43c187890e3a13843d348f5a0b61e9a478c0470245196e1b58e2120b6395a133c65b090a0aaa09dcbf1027623c40d581b300aa0a3c1d6838503fa085c13348f19c862fba426d1110c3520de15483128e63457c3604671803a003c0614655803a030a2a2c27f01dd139e13f8776832b0654374413b827606aa230c113161d095e1c28290827704ec0d9424788ce47ea0fcc6a50d8104ee0fc8ba917e235fc5f7814117360a743638b8d07362b041b5816b074601541bb829117a62474087832101561d043a387450f121ce43c082bd0cbe1b7c27582f90276091407741f9874601541bb81f9042f0cac1e141f99afe2fbc02a827302822e6c560836b07460ddc1488bd3123a02ac3a3873901de03346ea8be51b1e073e291883683870454441405580aa2dfa085c1ed0a4e39aa02ac055036503e63518e5a80ab2b0402a81aa81b342f430486030a4e1b7c47b88f30cd6396c4268e0f03ce414202ac5c902822e6c4768247039e063c054836f047623d44788bed17a6247428b85fb0e821d1c23087390ee21eec71482170432112402a81c3067607e427380d90ab21cc40978713021603e20e7c5c902822e6c054836f039e0dec29386df217a182430185f507421b240b9904f01520dbc0a087470ee208640fa835d0caa05cc36485450ab2038c12b9045020219c4707826303ce09c2739c37b0dbd39ae30486750db5396e29390bd0dbe180c30492108eef0e643bb4e338b8215e265bc6770db5091e12381b28d4f48bc60f86a6848f091c5bf4749853a1d243534247958223b41bd814106de02a45cd8b8d048e2fb40fb810f02f61d1c3b882190bea17ec85e8bd298df32dc621839718dd162e3c8858a995b0eac6564ca38716162a130ce5b1945026e130809a841308243c448ed835623b47198bee83ab165c0ea4e638cda43d272fc6bd0b261b0272dc70319651e563ca87989caf045492a4e538b261a1a725c5190f4d1e563ca83b69c8f19ec3614e2186d6144c08a817e9c3b01040914825872a2092476cbef1c3a2fbc4768ba9171a0e4c5f78ac10a3205045cd829d1c4206ac1d187a70e821e147218bf107f209bc344901d17c9390e37a8bec9c4305046c0cb9b06422ea26bac3ad04cd08e60288238827f04fc29a82f323d2064a4f7c29d0a32043c3d38883a0b60af240ac8150e3a1e9a3f8c00f002e021a349c67b0af119ce024921c85f30be45c646698a6e064a332c01f0022030a318c3d3079a12722f8c04d2181154e33485530cc91266315863084af038c2ac8545208a383c72186150bd6126412ac47107fe11ea0a0ce21151605020cdc5eb08e105060d9832d028105f60058124828336041508e2102fa220c0a0852b0cf20e044f786e282830e841fe83810d920a841ae8693209e06ac2f8825304ae09543e38d75062637540cd81411c8e19cc2b4855f0b96121c3f886c92492141c21a86149c8f43040e945f1870217c2339c381002619cc71dc2db009a0b626c8c1851b21360644183a11c420e040be8e4b06a2391c36f872f0dba13ac27785270356038c71d8d809c9f005400580c49c9738841c0817d1c8e27bc36e4e478cf23882721c5590a8a10d42388507096e126271fc537073a064a605c39d181538ee8c186c29c6f44440444d819b0209c2719c2f11afd38b66b286d31ab938a605680f289f713ec239918e9c4b0e2c1db4e2197de220c70ed0691afd2dae09c813516d538667b181909c2710e451141d385ae381c0e94e118a6e126a309c59d0c251a4e36786929c1f18b43198578828f051c0a0802684cf038c2ac826d00ee099a706c3750be117265bf828517d909b613682670b92450a705c3810e29097629090908137026c12e4de3a09e14ac0b892210d5217a4065488391062a2c6f148b39166022205dc52906fe02ea441cbef1106378c0d088ec9bf344648be818c9107220c19681b09bc7220c19681b29bb3121428342f58bf602b417a4d73875235ca08fc67f0a4a047a6c8ce0721560b5a59fcb3f18de35ac62148839bb20dfc0b88df90d96220c29592211bc60ec4065904f0bd21aa2441cbef11063642704c3ab246d381e16b85a105b537ee88180f29bf337645458bf11b221be45f74d919b222ee219ec33d1255378e0d88d919b222a2c6ec4d9182fa37641bf8de31b211dde0688776823f047c81b4df78a2a) (ReplayFast.packedGroup 6 0x16442ca80d920822fcc8218bbb17be198466f8bab063e3fec670c409082e338266fc69f0df22fd226ac4d508ea337a670c6b10d6a17842c880d920822fcc8008f110e0a10a434e847519c140168028ffaa0871ac435a85e10b22165406c904117e6410c5ef50058da63fda7aed0051ff6102420b844120023c443b38f5ca08719845dd8bd507ae3fec265831f17ce1a945d550418eee1b6c28e8bc917be13545f64f0b9a220f5c68e4ef59e1a3c2c31d84631e1d3bbe777863b08c63bd281fcefb08123bf2785cf0908123c2a777ceed08123bba81ac69d1a1540ae67f869d19e93d8e27e84ef09392fbe61285fd1a092e1e29c916481b316542c885e10d6a1ac45f78b8708ea03620bec01702f903665f780d917da1ac42c8859517de1ad42f08b87179213542678bdf1ec62f9a5c3cb8708f5036638080d9146d2e1e8158bc9170e2f0c2668bc50d3a40c637a8bcc970f2f24251851b093a04240d281a708fa2c8c55d8bc523c214d437a8e5b179a0e541cc869f20d22e1a815d02b09b2134c5e7902717a140ae26c902b011e40bc2fb8ff702ce3c62815c417081240ac2fb902f97be134c28d849d08fa2f9a815c08f1e463c348c7815f1dcd2fbe35885911e6e16542f08bcb17de11ec79b84d909a62f845f490278a36422a80ec6fb17ed2e0e2fd8b829f3b1ffc2a94bef8bc21ac42c88f371796165423a8bef099e13545f48be11ec714848454f3786f61b7276ec51f03193aae28d90369d2f49e430886cf2325396e6d190e1032536ae3d390e109251bb61d786ec8fd70dac0bf440d881a10642098fd28c5b145c6d543578cfe1faa199c3850665014e01c8052840718b4101434586ae00242fa83450469378e03390988ca30dbc3284dbf80f249126ccc6a509791d6e33f8631024247dc3ad84a283030dbc0c04d8d899e13544e24d81871e124a69ac0772209046e068811a91b714f425f44f589ea236a694c079080924462e7857888af115c4884d23861e12f2206cfd5081a3f7a690c67d039a1692205ceff1df6102c77e4d178abe1012666c4fd09de128265bd17508e132ce00e800f0189326e07f812497e306e45f84c918a561b8a538c48114e1310e286903097e306f411846198b3a18625d4c5f500112e6e2c9859705b12e362ca83ee96ef135c2688ccc96d7135c2688d16967f135c5f14b2b85460d541528d8c90730fb4008857890672cac41c827510652cae140827b120d2b4e412898894e30a8c8f34a338b3a3aaa16ad081093e0b5424e49f194662e2c13d8bb09257166c1f449118b362442484c04105bd222602191b0909f213c5c4890916f1213e4278888921309dc518456f8ade081246dc4fd08e122264448a2a909f0a0413d8b76903b0054484469389da197218bc39902da0c5a336c66d0d251dde2918cb68edb02bc2fd8dbf0ed5042e18085430216180c85d410b9cb6042c19f86ee8d4f02bc2fd86a68eab166430a471b80aa28da32cc74d217d0c5e3a687850f12064412282ee85f31664935861080ab01540d880d9828203641d2805520d2150c17c8ce30dde0c5c38d826f05c219642338d351ed51c6e1e0831701b236041d290690a861bbc671805504de0b8432c84671a6a3db232ccb6b15a519361ca8dd484c30e9412f405581b2015437481a107f21a241d88141109e0bc413782610cb204e43268bb90e062fba374c3b102e21b2c1c38de28d230ec4178826f02a519366598cdf1a520d9c32646599a42335c3818d228c9b337c64d85b987161e522d9c661022a3b72273c01d002e03921cdd04511b6141a17bc39901a20bda19bc54308c6338a199c60b0cea1b7218bccad01b10bd632c82aa85230a7409fc395027d09b6291849c8443166434341f5870629c20ecc04120863e7a06ccbf1028203645cd41058a4a0e0c05c85b281fb02ac6dc824281ef01dc83640d985ea2fb45dc805502e203641bb814101fa085c0fa86c9052214ac39781cf0cea07640fe83a1066e0f0c1ae86b701ee098c0c68017020a09b48be846b086611ea0ecc0d906ee085c0d084e705f21cbc32f81cf17522e345958b3f0eee1d3c199877f18862f7207ec0d9051e09cc02a817106ee1bd40a081f50d920a44295872f2442073c32f86750bea181411581a107820eec110818d13e20a6c07e8109025203dc009800b05c61f5c6cc8b8d165618841cd8537125632443bb874f0ea61d540ec805906661dfc38d881d062e0af437491050b7212a43b680830d221932708c0d1093536665c68b2b1a6a0e6c7084bd3873624aa5bfc29b0b93197c0e14461821e118206cc0d905eb1bf45f640d982822e6c02a8bed01b22ee215fd1190082005c09440d981b22dfc1bc81f50e5e073c32f836917522f7414e832102260af43be874d034236620fac6f517dd03665bf86f501b23cda07cc6a5029d03661b48379065606841d081710d8e23dc4798bef16561cbc91081cf02da0e7429b865f0cea19ac5ee811301b202b45e980f90c0604bc3f1819305361d3c386877f057d03660e78bdd0bea0e7436488f311ee0e842e48e0f01b21d3c3a9876f0e7208640fa835d1d2e2f4c30a82f50bd61334066825517c93a5e47988f7074203e41828e9681b323dc4798e0f0a6e0e746058193092603340978be501b21a948d3845b04a93cde2e481a116fe2e3459581f70eed)) (q (ReplayFast.packedGroup 6 0x15ee1678dcd0d0d135626a80651be913560af8e5c83df34ac0f74459800e174a0f7cbbf1772043637b8bbc80fb0c4c867402b809a4982010c07d005607bc27c83f309fe1a2425e85970d9e1b3427881b90bbe15e40868021002607543ad84591c7212ac4e2848d0916370486e8e4c88b313541968347069e15ea0f7c02b00fa07bc2cb80070d9e1b341a3834f09e206e42ef8579021a008400981d50eb6116471c8e7f0d6a15ee1e184d488b30d1c1a784590d621ad41e184d51006393226ac83111f60a1c470445988b2450c19481671cd111667288359069e38c441888fb1dde09fc13488d6805700ac113807d0b2e1b3c36684f10372177c2bc810d0042004c0ea875b11f6116436486cb1382281c4ec85f71cea123424584c59bae437475344598d9211dc37a86fb13e501f600386c90d96116426282270056471c5e68bcb17922f0431085f700fa389a262c5971fe2001c1ac834f0d96471c134846d979a2f243108b8a88b3165c7f883f3000e13e427f84d51d5e12f48d141ef88b2165c0f780b3044e11cc6a48597000e0d641a786c90d963fc48e38d611a8a09a41208c5518a21bd462941ef88b207bc6ae44598b2e0fcc28184f908623fc4444847083df35442c381ef1aca35442cb86cf0d9a13c436484ff037211646b485bf0af21274716848b13a511666b28d51000e193c22c8d3b0bba1a2435e44599aca00ec24887a10fde38b433141efa1ba34ec35b81651a9902ce36786c90c2100ae28184f1044e15ec22c4007880e4584003802b213a3382015d161000e3384059802b0bba437466385bf0d7902ce8b08007016608e467040b389e213fc262402b805645840038d5908223a0a015c00722c2106c2078d54800f101c00391170ba9001e7888f0b083639c405981ef1d2a001c2c2802b1d3502ce785846d0ec1001e20d8f0b1e2239c466385c71d3213e41e781b909e21b3c281835b0b4638a474f89111c46169c3b08207080e427484082390e4e203c74a8d890bce00ac0038e9a8057437477c4007805606dc244843f055a193c33380830ff21ff4387872d000e02ca2eacf111e16101c6ac8d51047242742ea857f0cfe35922eacf111aa2331c2e38d610b46101c2d387611e1635641ac83470e4e203c78e82350fce39ec2ea4f1d998e171c6b09081087e1d8410385a31e1635641ac83470e4e203c11a8d5d1cf61802788c4151e16105c6ac8407222d3c2e0dc85971c653c2689e8dce9b6311946d849118d9e1b341e789108e2712ac1fa422d8d9e1b243098611045a10fc699803701a916be901805c81eb160420c914e819f16bc02c80d7036e38e40188581100e39342ec858100620f143ee87e120c61c9406a914f0076021421f84891b820134166812901ea1c4c06780a31b3e447c6be48078b021b3436482cf0b421a1c24483db20b2201a236c5a31e1211b46c44f0986b20d1c04f872704693be60b18dd29c671b3c36683cf1c653bd61e78e289bc701c46f1416182c2373a209c41300b24652777c6cf0d9618dc11d807c9ddb110486942278d9e1b241134e7b8d9e1b2431c8d5d044f089c3094d0588c63582670cce11aa210447364ce18812105c6aa47cb80be1f2a663c6cf0d9a06e41e685a30af102661e786cf0d9a06e466385790b4e171c04c90af1cf1337e75191991ce9331e2ce85a1198e16bc7138e2f0c8e4612663d07f23ca3a9a5f6c5ad0b5e387a5d9c64b238507865d98da71b3607846d74bb3a1a21f548cd8e2b22b2387a54bc5810afe39ea4f5c9eb155217f454b49eb8bf617e454c48078b5e17623ffc2cd22190c5e1c78361053a0edc18b879089ab13542df85e28e2b0e0428e87148fef0e9437747c1886a42323b3c0310b0e0f6a339c2cf0ce51d7e352814c8af708944f543dd8f8212ca0e2c441006e0f743fb41218bc2023c06cc4d5024203642ca85910b2e17842bd86b50d621d9c3ff8807038a10245d98eef0ebe3bd25d9cf270c76118c79c475f807a122c15a8f9d2475071635886b50af617842cb859501b2048426a85910ece1ffc4038f091dda3c7432482b51df607143af87ef09b2154a0e2c1c5040e0a62403c411082e059c31d8ff508c63fe23ffc7ff082e059c7fb47ff9e1a3cd47798f1909160ad401e85530ffe07223b3c767100e3c3478c86f50e0610245df8f230d3e463c5d191811dce0b9c77c4807882e059c80247678bee1c043818bb308ea2ee226ac0d90bc22ec426a81210b2217843588bcb0db614743838bc689ab048406c85e10e062ec216ec6f919fd048635885e10b2203648208bf302422eec1918cdf1755048678886b10d6a17842c8859501b241045f99005100e0b74204841709aa334409087670da63c340468ffe89ab40141eb84d5198d201e35885910bc203648208bf319822fb467886f9099a40aa16ec6b10d6a16442f085970b2a41045f98d0509962fb478882dd0df2201c7fd8f5d19c240d47854d059e221ac435a859705ba16542c88bed100e3fec7ae8ce11a092fb635885e10b2a12245e4902f09b62fb2788cb9d0bc23c445e4479982721e62788d05b20851d9e7b18f5d1ff6331c20484170a424004788876708b1201e35886b50b2217842ca904117e61b4c7fb8409082e3ffc4038f0ca0b71ac42ca84890bc2164406c904117e62eec382902f17d9410e35886b50bc2) (ReplayFast.packedGroup 6 0x1b0c00083470ec217fc1ac85a3101e08d40478cc70b4e001c78585bd0b7e170c0018d4d1cb239847328e691c2e0f1c2f39153036e1ea473385850c9e1b62001c355069e16fc2e183130d9600ec0018ba508da0c8c1478bb0807713e427f84bd1a8a35a46aa82e90956329a01bc1671ab100be5e49031179500a65fa86f717e50086327913b21e6199a001c5bd02ce3992000c0010042000c014813d1d0500a62cb8f0b1aaa10c47f8802f1d15000e01080030002001c36786cd09e21b2427f81b9005239b474183c50b0e165c01b85dd019e373c2528e8d007612443cd806504f215e2032c5a70b7a16fc2e18e8b1d22387c2f3864f036e1c3a01bc001006e177c00080370b2e000c36786cd0d9206e42bc88ff11f617dc23988e8806f165c00386cf0d9a06e40328e59069e0d542df85c31d2201f470f402980423c2c0018029019e3a6c73884f10d9213fc24e848b0da62f82014cf0b02ce3972010c001004200a473684631cf100a6010802900061914000800709e213fc01b85db0fba418c3c78dcf21ba3a3424e848b17bd00de04c8d04805300a401b807f0ba2001c2198bc8806f191400140298042000c23183cf0c8a001c36786cd037200a42d090dd0af2376c2d391d6805316bc7564021805201a401b80211a92059c71a4021805200dc03485a9000618e4010808120c6025c0b38e551cce1e3c86e8dc6812f00a401b865f0ba21b0a040c5a90c7215f400392008043000c2be800724023544001857d0bea001c83187fb004234cc1128555221a16841568d65091638b42a94037810201a42d480030c72179c2be8007012e1f743ed90630faa1fb405880cf01a600dc6a88d65004200ec69980b31a75034e8b98a5c806f033c83180030afa001c01b816f1c3638bc010803b1aee36f4059c2250ffd00de00180cf0b52001c6d8803700b2467417180b2819f1b3436485a121ba15ea059c6cd0d921b2c05985cb0d5e1b4c1ff8bca8167197c2e886b88163001c6a485d3019e385204bc0030afa1162040c0690b52000c31c857d0002001c7368e3d1aaa02048fc8007004236141128673221a3a34166803b1b9d020601885a90c7215f4003834706aa470c3ee9063004203546c2843f044a031c6c8910c80d3000c2be8001000e02647368e3d012e1f7483187fb00421e3c6c28dcf044a43748868e8d055a122c8ec402f8086187428184f9236211c2014c029013200a413985a9000618e42be800706b20d3c0178d510bae1f6c3ea806907c6386a034c24101ad00be00391990fb61fb401485a9000618e42f3802f0c4a08ec1208a5d1a8900be00380030c7246640148a3901d61f6c3f685a90bce00ba01bc4651b3500be1398359069e18942329073048229746cd4029800618742be8001000e39b40e28d8523321f743ed9063005235543b38489005e122400386731d1a00ec6e782cd23d500be0038e5902b637c40178e8d00763c22017d0dd02c100a60008e6d000615f40038029005e1e3c86e8dce805f39b4746803b2232373a014c06900da0782001c001005e39b474381d11b0a00dc0598e83044e38f40148e8b0c82000c6aa8a33040e010c00391990fbe1dec5fd880d1b4d00a60018d551466081c0e88d85006e02cc74182271c7a001c0ab843f01aa1e7c831872d0fba21c46d3813317da2eca001c1d11b0a00dc0598e83044e38f42ce80070d9a03b400191991d16055c014843f1c3e03543478d3c8053020423988e4800716040e88d85006e001c3ee87e120c61cac392802907b6021410384890006015c0588df102f204442f88dce8167089c71e81d11b0a167400386cf0d9202cc21f8613040e034c6aa821f1c3e11cc8e3421f81da016469e87210e3e1cac3ea8871043e369c2338e8a81a738f40038359069e010c21887c91fe2387c74582690482108a017c0070d9e1b340dc83cf1e1600bc7388e9503a216741138d89122215e472080371c46169c2e38e990482034c09ec0991ab1034e0768059249500be231802f044e39d475185a9013235740188e75000e034c75390dd20e2375a069d12920b2431204cc427222d00be01780988053001c92184d5005204f204cc00706b20d3c0dc8e751cf238e42ce89111c3609a4120903d171601642138d50805f001c0dc80d3005e337c2ce8911013100be0038e490b5200ba069cf0b079e001c367850306b613e427881b901a639140e8859d1afa244471480371c2a1ae440386c081a71f6c3ea81b901a63a8c2ce89111c56466c2328dae81a71f748318581000e16a43208bc9084e034c2ce8157045a10fc01890d281a735743c780d30989174e1ac834f07c5135636786c90c3109e636989d282af1b3c3648ac080cb23942bc4021806e3bb2000c00709aa16b400090dd0042431483887db21a244ac6db80651bbe0c3c8758dbc80cb16b43894021800243746e5802102b237b2010c00121ba372c03281631aa1000626a85ad00420fcc0038a97000217643ed90d1225637b413c806502ae354213cc4ff09e212740038bc300ca10ca000c4d502ee16b400380010916359403290c51bfa09e43ed400189aa001c2d680010f5d135601083f3000e13e427884ff1ce2135424e8e9b09162f0c2198065097e37d42568bda89ab008473883f3000e1b3436485a121ba37346e98687091a0b3c5e184d50865))))) (q (q (q (ReplayFast.packedGroup 6 0xdac0b5829d0ada15dc37281ad032a05bc32d8da30dee1d043a2874d0f121e046b582bd0cbe083445d88c31d561abc35e420d8376199c7c241958566008c008824b0246043c6e281b91f0606ec7c281bd01f206fc6e3835d035a0e241b5816b053a073c106865f0dbe142428e87a70e821d3440c87850f1235ac0ca866787460eb40ce8927048a3da20cac38903763e1400c8023029a22bc4618f7b074214bc1768195114508361b5810f053a0af40e1877d130a1d341d18d6b117505be00c802313260e8c0a6816f119106b61c4836b021e0a740de81b90df21bfc37e81ad0e821df43c887a702f63a4c1db8509013e197c139820d0dbe08bc48f41ad8df20ecc1c4836b021e05ac14e874d0f1235ac33387450e861e043c98e93076e197c11e866d0dbe14740d683ad126d19b646483ad1279199e71089f9039e2722331c69d1f1d0b9e190832312890ace190824b11b103e60088019004605cc0b8824b024603e40a686630566229c09a8de702ca36ca159c023003205cc07c814d0566379c0ac8dc2856706ec0dc8667056637841738dfe8ccf36ec1738db28cc7008c00c817301f2053400881710496048c43d8943021e370c0af8db281f30d340b981bb0032008c0df80f88497004401181bf0372092c16c4641837e06e491f89428c7305c43648387209d0c4637c890081f30c4407c83128c63256419289928c5f2344054886a8c4b0a745874619863e0a42309c31f1d4117c605680ab15a1176e4f58a45149a17dc52745d981323c5200ac0150016030a2a9c5530ddd175e23184c28bab14c408d45d3815237bc93a45c58d3a19ac2bd858e8b5f14ec3fb45a189421d9424e459d88fa41822c7c53f0dd5161e29592210e5e15543aa45858a3a14e43bb86771d56422c8b2804f0f6115f629d851d0dde154c83a457b8c5e18a41f145798af21bd437e8bbc8af32fdc3818bbe8aeb2eec5fa86f917e515c602a88568ad7150c340455d9b0615742b1cbbb0e022ef22aec7070e0a2fca2aac38503e60ccc832860507c5154e2e290650bd204b2227c69f089d13e62f485c707c5135632984970d0d133e29c91c0898b012c22b83f10b3e1b8a009c0131071042e009810a897f004c33641478026051a252c0131c1d12660098498851b004c14644918026364a236c013164111660098a2883db004c0f6442380261f8a209c0130fad10360099276822f004c08b440b802643c21fec0130dc104b6009812c87c7004c2bc40278026009a161c53f05850f6e19490a087a701141f541eba4120c540f540d98d9e1b242c8861080cb16fc06c85e280a3019402843d187a22f742688bda87a3135c2668be4804b2ddc012403d801e443a012cccf099a335a00dc1b50b1e00f42ae4013802623dc00d8024879f14ec375433d873e0cf21e6c32721410d6e1d0828f20a5071608781c4867b0c9c93142fd873a124a174c08301e50b360b686c7073a0cf215ac9151b01056e1ba815a84db04d411dc0d104ee3daa012c025120904f61b786a6804b1bec47d401b804a006c1368547076204f46718691048d08b614380f0827b09b42a38549036604f41168701047509e654581ac84db150c14583a504de1b2c2a481ab07fa04f4822852516d61c0426b89cc84771c1c4cb422d93fa1c144c84227870a4192112c3b104dd087e1cc8daa83c30e6470841d1826a0c847b641c59e863d0479f82b5041e1b520dbc3a504dd05be09a8f7a82c30e1c0c6415b864e4832099c3750265055e2938e0a827b1b240b8852b208904ce150832705b50466150832701af0e7c18840d5851e4172009c47700262392067c6870d85020629c84be8027004c203801b0112101c2b58563079e0f3404085e30167104420d841720110266204840f1e2d020604080cf01660f3c20484151e421ac404c8677023204ca04cc3cf0102033c20484151e421ac405984d309b615c42b58563079e15d41e989ed13b627cc25e86f50a7e27da040c0cf016615c42b58563079e15d404c84a90812133c09989ed010203544db861113e617dc79140d5879a0f4c1364099819e02cc2b88563079e0f341e98409013204cc040849d0a46184406b8f228133158c1e780cf08123c9c0598571079a0f4c06a8081093a13ac29180990c223c8c36989fd13e61bec50340d5819e122c05980d5138d04ce6c689db0996271a08cc3cf07a6489a06bc9b513c217dc4f340d5939a14f404c86fb13b1033e1e684070ac615ac1e78f15081e178c78b40b3879a0f3c67080cf081210446a780b281a7105479040cf879a0f3c67080cf1aa602ca067c3cd079e338440480b387a20f4c2a7854d0a0d02c604b8da481330f3c1e98a5a812f02ac7e840818a4218c203ec7bb088501d617e91b280d3157c2b3861480cb044c0878abc80a32e640888ab8807710342054037893e474c250402b8a3a39ca001cd1b0df23342000c0010472000c2d180510cfe423a010c6a10979000e00080030b4600ac27884ff0942014484740038002000c003c0510b46423a001c001198e08e415680070912000c216842b083e00dc6a68e5d1cce39642bf805b004239a42e68e170826202a01bc0010006107c215842d068e08e41aa82db0232331c003803b0b8a173401b81671aca35546b08d450afe057c03a8d3f1bc634da01dc001000610ac85282388007) (q (ReplayFast.packedGroup 6 0x6b628d847d05ce08f424f400581f20acc0d6800512a2251428d820d05da06a2106c94501f219cc4ac4005835a0acc07c8011004608341b08325000a068c18d8123044a0bbc28d90370cbe0c4444d8a0313de25ea188c6f911f90bbe4e786f913a9001610681ad0a720acc07c8019004600144e786f913aa113c34e814d0bae1baa002c1a9000a08340d680f905db0b9c23e8171047a127c0c281870ae615940dd81bd037211d4232846308b6184451182370d960d3c1388311127a20cc14a88c910be03446cf420d835a14e415980f90032264c4c2836d0a3611f410688af05ce08f424f908b0cbe0bb4260812f20d6113c4cc8e3f0e9e20444c68df708ea2602176c6890d3a1a944cc895f072e37546b542e78a72006401191650ebe133a11ec5650022107c23a83ec841b06b4159898508fa146c07c899306da004401181a30636048c43f895f0942043c173829d0cbe220c6d141ad8cca03e447e82ed08ae0bb44c481ad034622bc09b816d108a03e447e836d0d8a008c00c814f0a76113c4af820d05ce0a741ca874f0ea204fc38687870d120bbc37783af123a249c068823d052e3daa176c0f9035a068c47e836d05da18c438189dd118a0c941c784930e9a1e441db827b20d224e2318c70310b50bb607c8194835b03e447e81ad05da223c43f836d035218c437c889a8c63209c17883f910f61a241c5813911260a1c3ca42ed835a06a4011801905da198c22bc9990dea2632176c31105e20fe4176870313b90bb634485190f4e1d043c287030f3225ca0d6c1a9004600644a281ad02a61be46c5895a835b0bc40d642b381f219a40d4866d05660bc40ca42b381f2199c33481a90cda15942bb84890d0e0acc17684cd13c50bb6011801902a60044244812908ae19847bf82ed10f604e444742ed8c2613344b742b381f219a40d4866d056618c433082ec8c6303e433481a90cda2564318889710be25dc1b58aa507161d0c3c983b7050e27e2159c2b312b2225c309897685670acc339c6f9044a256a159c2b30df208944bd42b38c261be4159466d928a21fc4c984cd13120c6c4af82e70cb70a7432d431b837606fc1d4814b0d4a0c6a334c6670022008c244812901f2068c33288df0032008c19286691192217c3368a03089e05344bb81351b6a19cc834893c8ce709ec18b466d8dfa27e2334c01900461334381831113ba113c34e858f029a175a333c1130ccb251407c895905db1c0c4ab41ad8df2256a0cac31111f903e607c8639071249bc910872f070e06b428e80110032008c09481a3034e063404f819505da22bc422898d0226199413f8927074e05344af813505ce3dec35b864b1ef9199642280110032007c23a8477018a02244be822b01063b3a176c65f07120d84176882b118a044c1928287076e1e4c3bf8e93053a22ac22786fd11990bb632f809f0bea115423b82ed09b2212a176c32506c20e2417683b7050e13644d342ed864a044c1c487930efe3a4c14e84d912c6269c4ce83a7050e37cc496419590a62614192836113920a1c1db87970e7211dc17489a081f30654176818f0d9215cc2b281bd037206a41bd875908ea18541178667077603e48274195804600640ca8867034a21fc44986fd1136198e1d88691048e032a159c22511350656011801102460654159885309b211dc42542b38cc60aca0cac0230022048c0d68665113e06b4011801102460c740ca81a505ce0c740df832512be26146b984cd1311199623a82b308ea0bb41b586c9037a06fc0dc8665015202ac45b8913135e05cc1c28e2106ba08bc3a181a5071209cc3c983b7130119961768477021e004400c80891d62020c47146638eee19dc22884a285db004400f80c104ae1992159c5730aca073c3bb83850c2909160978e3e841b2b4c4af41ad835a0914106831d037606fc17686a5062635cc15988a685db0c744a1816f06f60b9a159c1ad048a083418e833f07120acc3a0874d05da06ec22784a712b604bc334420d834e25141738943089e0832122c24512a2115e2668952856721dc1228951035a0c7436481bd037e0acc1ae8aa5128a0e7c176c16f12850ace0d6831d01f109160d6831d0022008c9378123032906b612281ad12a60bb433b84cd12a106b6122801100460bb40d68677025106b628e80110032007c1598951035a0e1c91081a7031a251422b8455107a2534062822b12ae0a1c23b89490112020c1eb8efa835b14741598951048a06b43318257070a199e00881bd0372007c0d480c3078208ba331c87702221b24008801f121620f40d480c101520ee41bd8d6d209d0bb6397802b0351091628e8011004608fc0d18123048a2544159c677206d09160d28945107a008c00881a3024621dc11f8aa50e8606b43c9824507f20832122c6b30d4a48544a18ca3121508fe4a9847709a62522106c95b0dfa255a0d6c011032a254426c8477129106563bb867709460294361416f8496236443581bd01f206fc01180110496048c159810f1b8e0d740dd8f8506d605ac14e801902de06540d6814d1ef604d409c82ed119a198c45f41ad871206ec7c28dc5075a0ec40ce89411ed2091411f870d149106560ca83a3076226620cac019004605347bd8135119a0e94457416f821e008c008824b02460acc0de80f9037e371c1ae838903763e140dc8f831b8a) (ReplayFast.packedGroup 6 0x14236420d800a08320f6c00503d908260028208872f0014209430d800a103208bc005022d092e00287d0837b00141fe412d800a04b20dcc00507c5009e002802681f30c3436f40638dd206c2011d26f025100460ac81631dc5001600880050046237a002c005037a06e40318377046217d400480f9074500661b08018805b02bc616876a800b0014008802d04950016002802da0d20e5a002c5710022001401643a391fa240437a88f8872f0a5c1cb800587820efc0024397802215c447e870111f10de609a832316f5092e1258a030df627e2125c7010dee27fa002c1a704960012008c011105d0dc61d680e486db11f429e840100410da629281ae869f46046914331854e493a18dc47f0f810c460908e4685df0e1c64842ed8b26164436d42eb801e002c0a9410785fe0bec08342cd958a1bd456142cb87fe1cca095c4f702550266208809885930ddc164426d873e0f3211fc0011c05061e1658187024d08561b4821484770e4c175420d8d9235020e5c331039508261d3842283eb0d4c59541d186c216e20dfc39518dd06ee1c286a8835b2f7c37d8be283570dec1d281958aa6338a08ac3872096183c05f81f521ba1f6207cc1bd037e1b2c1d2835c81cb1b2465a40c1875e0d72016c19501f1008e47c870311f900661c78d7f1049004e18f8650802309b43648011003203041c280130c72413c0b98b0d041a09cc176828f04ae00b4473889f10d6007e055823a80270454060826d003e06ac0d683b907760e841cf823f0376039402a809f22ae082416680130df609fc11d88cc8027008c00c814d1756231400981d112ad0b361d089410df624e20d5c11504da0b320c4c27b047504560608385022a09b40c483a5036106260608385022a09b40d5412b89fa11a425e40e58032007c0ce80e48183004400f812b018a03040c48455217904ae136831106360154177811502550c6e13681b1062309b40d6823f077606ae31c81aa8027004c46242ef870e06ca176c26d11e50b9e29887cc85af0dac12142cd91e604ae09588de85770344157c61f1a7109b638a8004847f06f40dc837b045e018a0d6c1730d9206b211dc5d501a23dd2104c1bf03720df416b418b8d3a16720c0c531217d04560b9811482c309d4328412b8e0e1bfc4ff4123815205ea08ac6cb0762413a064c52b02c1018e06480630742234446a8277105d032603183a3073e032419f81bf03720cb416c82d7024619e408a83a1074a0e24468889f1202235447e81f702da14dc3638371026a42fc4178fa101a2062a091c01920d5045603180c9073e0e944bd82ad067e0cb432089770dee25c40d3824a8193045403183a3113e032403183a5074224841cf897b07460064011814d026a250400c801f01ca08ec43140c98192018c1d081230046018c1cf8019074605341d0801f01ca04ac468826d105d04ae03183a10032007c1d180e5073e004401181b9121a25dc4a1884103ee09dc74e836901a20b347b78129055e3d9a091c907073e0e8449289230d8e05b41d180190046053409a81230e9e38fa091c39f07422494190829d06d20e243bf870d05760ee47d040c980c60e841cf83a507460e240648115123e280c4ac88c912ee0b9c49e4115822a018c1d0839f074a0e24362812302da14c4095895b124225ec4a0836d03ee0a74386874f217d04ae37b81148247045403183a507461bdc4664115800a018c1d0839f074a0e8c1c4891913ea230c4b8893705ce2552064c65f0e5e004400f8063067e1b7c29380c90a12008c74e812b07420e7c1d283a3071208fc091895b12f623344a089bd113627541b4829d02da07dc0c180af022a1d046b787888247008c008812b0412229c4a1894d10ee02bc091818084131b1c1b48209116e22ec45588a310ce060c14e81f71ba108261b486c702da0824445893512d626bc0fb8748841305b41b486c703720824492896710f607dc0c180af022a1d0480a8f3e841305b41b486c703720a7417388731262388408a80af0e823cfc1048f4085cf0a740b686c71ae21d3c6b5423f80c60e7c1d283a31242242c450890d122e21b471081239b2e1d02031c0630246001436486cb11fa240437b88f28247018c1a383f680c700440de8019037e007c091837b0c720d7400480630bea42f406441c5885a128a091c23f077a23441bc837506be004400f886b11fa1464060882f24e218bc3a5881710d6146446c8011004606e409181c4847f06f40df823f06b90ace40a86d4847f004400c801f02e20304031420d837a06fc1bb8bf117520d720ddc60f070a2fc20d6c3a306f6413a0b7c3ed093d03e622b899281af422465b40878a3611f481b86b30981004e42d80d11271001646c8013000a069c07c8087063a0cac43588fd11d6196c46e40878aca15dc07c868700460044091886b11fa23ac08780110032021c33085b302ce3e32009c023002200140d38123034a03e4106889f004600640d281ad029e069c23b80d7034e06940d6816f08ee11d4009416f867e0e7c1594013804600640a7823f0025035e1e083bf01ae05bc0dd42b387120ee40b7887b12ee25bc28c8daa847f004400c8089077a035c0dd8135064208f20ddc96f09a6258a009c5730ada159400880190aee007c061801300c6373482740d7837606fc06b423d9ef6058c772420d847e))) (q (q (ReplayFast.packedGroup 6 0x2c42c143eb837a0f1423b83eb078a107444888550a3202c423a89b2883b16bc34485350d8a05b41e583c7079204dc25987bf0f861cf43ab85190af50eae1e2801908ee0eac4bf84d313150eae20e83c508ee069c1d5441d888a0f1423b841d0c62268a20ece9d02f2069420e84750ae910760b5841d0b061b1c1e283cb079214dc1ce873d0e9e11d4249441d82d61b1c1e583c9083a14cc39e84e90e9e1d2c17e88cb1b4a20b2222c6c7078a00644c5853308ea260c2488846883b1b1c1e288c10b0e21521e2c019083a211c1e2899b08ee25fc04186ad20d2263c4b0892904fe111411288b0888b0e4c09a80d10ccd0f1620e8019108e107400c847513061b1c1e28881034622c40b68537003211dc4bf84d9130e49bc4c7857d13290f1600c847712fe0f141e48517016202ac4ca84450f7a13643a585b9130d161e29b84918a2e12422bec3c507960f2428a85c8883b069c0db857d078a0f2c1e4841d034a20a4416886502d6145c29b86c70f161ed422185f50eb2218437a885c883b06dc2be81a5083912461e283cb079205ac2d9441d883a10fc24885750b0e22740588a048b0f10fc2ba83c507960f24363889502d602ac22287b50f7a1e2c3a585370616232a248c7590bea280436384910c3e2252248c537118d10762ce87590bea11dc1e283c7079212444d6889d0106145c05584430f721ef43d9873b083a192c07944918b3a1d642fa84770922221474e84d911191246363816b0b0e14dc74e84911179167621f83c507960f242ba866d11322814465816b01561b1c29b859c8cdb1bd444e80b1878a0f24058457d88ee11d44cf857d08fa13644d8457d88ea069445c857d026a25a40978539243d15f623a81a51172069c23b899f09b226c40db8e9d137e15d4363857c8b9317dc80345758aea226428b89ba8b0b14e489343eb93ca134c4d543ab9122134c44240978b0a19dc2d04019812e0fac1d580190b0711d445c43ab803211dc23a85c90dfa1c0c4df83ab13750fae04b8475003211dc4cf84d31366089437e89be812f006423a89b8803311dc00c85830a7626a404b885d1c12068c8348975118e24ec1f581350106034413d86679c3203c204bc019012d19961f690268c8313344d2463189b2134c4e14619a172425476e45838032280430c86c70c62160c00c83cb0792231c0b68537039e49bc3bb8385112a17d448d8517015e1e32318c01914021be44fd46198032068c04b45838b0600644e54583803211dc26c89a88923136445a43eb871a0e3c4524097912a025c42e422d87d60fa40058d1680fb0fa4495859f0db5006637e807d0e0600642488a050a7638244bc838f026a41a449f88610106034470c822c892300642c1849124de13644eb44918b0601f40c7843f08ee0eae1c386630a76488439785990d92147c0b8926f060219ac248841308aa06542838487002e03fc202818d17fa066a00cc7030b06147c03e8477135a26ac1c3872f0756198c832859912ca24bc13e8a8b0826252c00c89a48b0701f40c7918c80fb11dc1e2807d0b06186428e81a3110a20a414380830dfa22740dd886f0bf602b46fd46198e06160c03e86308b07190403e8869070e1bf44678663114a09f491083ab115a1cbc2cc851f08ee0ecc1e281cf0602104c2c184551182054414a81391f4501f604b807d0dfa219203ec619076201f230cc7030c32232a03ec53b0dde1c0c04b88610a3a1a7c705884300fa20fa30cc715089e22a4456807d871601f22e4c7030dfa19944dd8887137e147429d8715089e253c4b4831f053a18644d9826f067e073c36f85c91361186600c861904fa1a2485a89328ccb1bf41c78665140a227438a807d12b919963328667012e2182333c51d012e199a03ec517078a0f243d386690e8e192403e466986ca0c9482487a68ccf41a4180883b08aa04f441a4665871e226428e8715089e21e443e8361063e20a4143906906020edc43a84550f2621bc3b780ad0bf648ba331c3af0819190638188ca8c731a240e8c13903a118c60d188988c5f0a846b946258e8636922dcc16b0d8e16e431682d70a6604244a3898b0d0a3aaa30fc16b0b0d180e0d281a710d117161c3840c812f0f141e48d390a2e025a249c493136516e61e283cb0792145c2d9c0ab0b3b1ca4222458787960f2428b80ab0f1915f61ce8537032705b41e583c909d21d5c0c9457b9052046c43a85798c6a49922bbc69d20c115d628c8515110d0eae1d5840c8ae70a1405485fb0ed63d643a383c10e723d6c0b380f28ae3061474781288adb02ec53883ba8acb02ac08d80d104fe3dd22aac7a7109218922a9c3c907961cf2292c6030371049657b8af90dea2bea023c0470caa0492284c451125500161d2837b0a4e001227cc32d1d3a049a25fc4af09563ea2251c4a319f61c0468041d5809a0752252c1fd04e1128e37d86f519f112867d484ab1f55126624c810f02262bfa24ccadf0222320a248c1b90c2a18443359214833717a40cd446d8af215d20e4c2b71ac607220cac5990bd606e2002c005032906ae00281aa88d3001427c4457800a15ea22ac0050aa9108e0028586882700142e2440d800a15f21fec0051c650e6e002839a8217001408543f7800a12fa1f1c0051de9051e0028146879b001425243bf800a1262146c00505190eee00284908747) (ReplayFast.packedGroup 6 0x2f4c3a68791064a0eda009c0130036120451a8bb70596315c1c6801900af1c546468b0506ca19a408783250a260edc68187930cee1d0c90a83cf02f500660098bb70036007437e8d0c80272edc37e8a35176e0b2c00c805700262c6463582bb16dd004e5db84130036120438a8a350596006428e844f05de0a5406383cf1af6028c0788ad5186e2ffc0098c4081e3137c06882af15ca2b3411d8af0814713a455740578036120438a8a3505962edc02b831b1632326428b866880af006c2408a35059614741fc80cb076206ec227828d052a031c1e78675024247bc7ab8477048e118c14482eb21963d547a981771d6d00665db86fd003612045db8a35059614741c386df0cbe41942fa8715039e007418d8c6b193234641b0850f03462dbc06880ef013e02b405180c91856042422a85a7064a0edc3c887930f2e1d343b9877f0f6e1ce408d819103f63a4c16080f109c6015c098829f0032110a00ec387039e00720f6c33303d913ee05c802689bf0d941b08ae4877f0ccc22a81f3077e1a6c37644b38d2a0efa24dc0ad0bf60862248c60b0c0a06e2240ca3500aa12041e5c3cb0e0e1bfc6934481836206cc374801a87c30f84140828519b10f86608828718510b2e1658c4b050e319a165c27b04fe33620a9c54302a61bbc090860d0cfa0b2a11dc1f701a20e3418f823b0b150c6e1c883e08447193c1f340ff8d96151c3e0848106360ec407f421d843a088c1ae43cf879e02b40558acc879f30740548b04849f1c0402a41cb8df62faa0dfc1bf03221a243a9874d079e1dd43c8861d049d06fe1c78323026a06443a987510e9a1dd43c387910395006e5f4801b037e0f242bc849086f31b34853401b86f211d41e440198032006a249c0190db10f9e00c868a828f07fc0a34379837e28d41e483e706f1124638186f91a4d104e1c7838d16790f9e38183671a16319c69c838d04f61d0c37c87931a4e0edc2278323195d0de61f3870306ce2db4633839901a21be413d8d27089e0de45d543e783461c0c58b41bf882606fc5db43e58106126a0dfc3c908ea06fc55f849107ca41a425943e597ce28d48348da50e8e1eec3a0874d0156146437a844916de138c85f8cb106560b2430b80c70ae630aa0dfca35157e0f2424881bf096602ac1f283e70dea124c63341bf97a214ec34084df08ae28d46d287470f761d043c2874d015614640df44e9967a2db409e8b34837f16bc344853b1c1228d42748b2909f6138c2248c97037e32ba224c5f7089113ee08d90bf188113a62d78121065a131633e86c28967342c37a8d0c89272f4c37a874f0c4a342a248c1a5079111160888e5a85d31d1c39c82e888270f240d38bb687cf349c6358d0d04fe14542fb80ee87cb2dbc37a8b6c81df034407787350e6e1d343db902902350f861c68c6a849f352c12743dd8e021c1466c43cb99ba1bec66c4335851e0cd21e4c3c900aa28d21e4cbe90e022f9a1e3c33d1a6a09b21e2c38508190eee199828d8a86054a138c64d217d054e3778695051904061388305020201dc0a94335865a3832177c30108a90b2e0e683e08163167c1f44019803202c448141338cfe04ca058c0b1078a1bdc29940b181623a7400c83c50596275c37d89ca816300641dd83c505de266a00cc3bb078a00640588701066a12a40db826f05861a742628349075e24a4180810b130604f4487833308aa0eae209869308ad0cd61dd80b1078a1c041e38335098a3a741d543a5874a150c2b5828d06221bba1e3c98b066b13441e240b187ba0eec00c83c50a1a05ac1e583c70792263c0db89df0a5a0f943448139016212cc4fd87bf1d3a1d0c39e89cb066a23ba1f2c3bb04c2263a1eeccad12e90eee1e287070dfe1c1416583bb078a13444ef43bb940209bc19f89fb039e272a179c6a10d2e06e2165c4d70789067e1c281ce832717ac832418b8c161b8a07fc3e507ce115c17983bb09f61bca058c0190a321b140b583cb078e0f241ee4019803203fc058416d8a820c340cf40ff81fe136c26b84d1110a2234448847d02da15dc44e416d888a03fe0c580ff0a96136c26b89a3075614bc36386ff02da068445e839d032604bc09a82cb12d90eae26b84d113850bbe37f84e882db135c4c340ff831603fc26b89d681ff05b40c5801d075503162c9859105dd00762a1852b0d9205c4085872f24420c0422a866b0cea06542098507090e007400780ff018a03221d5ca0513a2132424984c4831705b41d5926f140a136c26889ab031627921d5c16d24de124446581a10755124624884d113c912461ce852f0d8e136c4d5854b032604bc09a82cb12f105b637b816d09b6135c2688491119e22d445e818b118112460d086f70922136c26b84d10e02272c4d4818b13bd05b629886c50a1605b42a9874f031e1c042ba80190362219426881b710a915d62ea8a0120d224ea299c6fb13f513a637d898e87e314ac1f844c593ca06dc4ca44938e0e27ea248c7051335111637d889485e711143e041cb83960bca222c481074506ae29181aa883b151c00243f18a8606aa1f5c3870a561314064804f017a0fc42cd82ee878b006405843ab8dfe2652058c05510b1006600c8489078a11dc318864080330f1400c80b1131611dc269897e81630eac1e28477034e02c44f484d3135902c60de81a507d6180c465882d0a32)) (q (ReplayFast.packedGroup 6 0x15a633f86c2893b09f413d8aa888970c9c905435b97de346a0a3c1470fa5027619e826d00ee053a024c44b06b601240f38490803f007c24e83ad02e6152404e842309d21b242ac8e890366050c3979221070e19d433c866b00d2098c22c44e9844a07ba04ec01f20d2027474e8b3f09d202722a9c4bb0d7113c61b683f6893b007c8348549036200a474e84f08937152483b857882772cdc2fe8b70826304d41ca813a803f007c0db8131003e126c74e849d09ae318a24ece9d0df6135c62f449b82620f861f08c750e0231ca1f0c6f70df631c2098c01f036e04c212ac5fb204904c62b482550262007c74e84d71a1109561f0801f0ad204c412a82e71d3a126c0d084d716d1126e00f856902623a7412a8ac7027a12721f0c5690262007c74e83e084ab108c5c241318ad215d42118569003e1524078849b0aee04c42bc82550aa6093c0d08b1c84ab07dc09e82550af717f469745799866093c618457785ce30cc3808c308aeb34443808d128ae71dac0578dee8ad3007c2b484e98df63a7427445698dca00a22a9c1a1163d152e2fb85fb167114ae33581b88a2b17c450c80af14a1126e13b827f18611126142849a860b145422440878a72021a169c1711cad04361b5810c853f0b4c14f40ff82e603fa07bc30501ed035e29e80d689ab167c26a4317863e0c5a12ac36f0ba506261c6839118b504ee0878e5a803f0a2c00f8225013d00ee01d8bb0803f48c4910872f0b320e1c295801f0d9215040b985490c2a382c21c85e90bda09542838197033a04ec35281888a7731fc37d8c7a8a67044463c406380c606ca297cc310bee30ca27dc08d051300fc1444345801213ec1a245238d9e384a28cc6ab106d143684085e50461142e2f485bd0c6d012614781fd06ee0122053c009014e13ee2fa8e04893f1b242918a22866311f424f83310111127e0228041093d0cc6035806f22c905160e58185028a0cc20a6d111002a0532024c0d5009208c2211c423003e3a740db84f1967e1bec274c4d717bd137e87087ea894715242518cfd0dee33fa17ac35d02760bd4260414d8caa053221ec6a10242178a211c01f013b06dc014c09d00510eae14781fd06ee45b406a43698abe47f2133c5690bc507ee91e84c2839b05d43b1416f8cf605ba0c6c01522f1033e8cb80ce813b1c0480e40278402009c21e809c82ab194c729413b89fe099c1ae409d804e072c04e410d853a043c5a640b59a721d0c3c98dea803f007c05a813b15021bec0868a8482771c1c37f8aab021b09bc1a482c30d3a0eaa05ac0b515021c0454140b58e0e1c14554409f82aa043200fc01f04ae152404f84430219027e00f82570e0e1bfc3828d2f0d5a0894934826f19722dc4638834d071209ec2ea81cd0e9a32743c883610275007e00f80b508fa15240cf810d0a7e0894934869d04de0b0c25e8349067e0d2c1a685c71cc6027c0dc83690bdd027e33d86b90b22165c14b8230803f1c1437f8707016a067c6978225031a027c00f418d844a108c00f40b5816a137c2a4818d1abe04320c6c549088504360868ce70e0233a205ac28b09be48c405a86fb09ae33420c4c7cf08f502d61128ce70e0233a4295845503f602d4160409f8e0a1bfc38384e91b420df4382870720d22a2c13782c318e22dc422b8189013e0632274ca8b1a5d007e834869d04de0b0c1a4801f07570ccc1d582ee803f2c6c6388d0f16e209ec00f44df89be0a2a211c6ad20d20c0413782c317560e24314842318e232745b8827b0baa0d846bf44df8dfe1c1c112849d89ae3472114c1430555073629e8da10d3a163c377834b06920df4180845705d207340c682292065120e23e84bd00f2449a106c28704f62e3a0c9c1930419120684e823286e307f41b84049809243e2235ca1115123884532440b82ea37620c5c3850cea062a0a4c31f0cb502de0a480b7004d09961328a15021e29a2060c6cb03fa030211ac2350466013420542298d9608a41d78296888708940d84437855615a48a14413865218ba1f0c4d715450f3e276920e863717cc0dc42e98c1a181c0dc41498292009a163c6b905a21b0214fc001058d06361a581cd052e08ba05cc3a3090a11ac46d40b5832e02d405c81990286052c2a0838302e20ffc73b82ab1a620b2c174818d053e13b4278802121910ba684f804108650b2e2ef85e103710b0620086a109850aee24184c0855f08e490e849c8293102c21b40b58292050c20580b4853f15041c184711b0e10ec0c680b9061902d60a18383061a04a405a818d09de0272144c0410191091e0948027016a032211dc4f511b507ee2a4847a839702d427d4177854e039208dc11b02632dcc3808b7482371bdc37d8b7081e303c45568701155503c637b86fb1551028e00b800b025101560098a35034e0154051801b07e2004a051c1cb17cd015e68a86fb1a310066192810f1ab5004e00984750901004e5db8481003628d400980191a1641a469383910e2a11dc64b8cf500ae2c5c28b84d90cd234540cf83e080af49bc26c8d148033006c2408bb70026006451a801b20d211dc14380a31a1a0e4402b40a3850e1bf458c8cf701560ba469c4019870e198c93784770dfa346426c8cf680272edc240801b146a0b2c0098d0b18ce006458b8517071a1c543348c9680330e3438a801d0346325c6938b6d06c2) (ReplayFast.packedGroup 6 0x9de30b803484cf33cc37e8cbc849f33f416e8cc0848b038c0d442318d9a1b3c0dc41ff83fe085210ec51d08a908561d781d683ff12cc93241ef8e9a09120f5c52309e1074e2299094835f001442841ad800a2ee20a0c005178d045624e8a5e821700140a040ff97de17e42fb8c1a817f1c0c37c8b72813f001454e8a7f154206f4551409b817e045430780d480e7044c0878b1480c70b4c02a40578c6a0ebc0394029803e2a7c1408c24803f0a1c1418a46800b00a4002821d0052015c0e98005803e001438380630052026c5a34005a0d2027c02b8029000a06ba04fc0570ac5018e02b80290a92063c031809f01fe09e427540ff8052018c02b853b0a92027c54591a480c7007c02b802903d6063c0d74057803e018c83481b703fe3a7402b8029000a2d0c2648b448137032c31a800480af07fc07f802903de41a402b8063805207ba02bc1ff07e206b401480630baa1d3c3a180570052026c93a8c070df6302202bc1ad0052018c2ea874f0e8607fc74e81b700ae301493a8ae480af018c10a810b00ad08562648c02835b07fc0148a6b0df629bc11881ad00521bec5378215058a28fa118c02903fe29ac37d83f114dd085601486fb14de283409e810b14cd07fe0148214835b41a4031405784ee03441738c4315c100a602b8029035a1c1c37d8bbe835b015c0148bbb0dfe2fd2014c0291d3a135c0d6402980ae00a20d6c0570359030e18f826680af030c02b854909c206be2a4801d035d030e2a4855d00af030c02b81b707b9030e8f883f1195a030c2a481ff049e06dc8f880550a5a150c3fb8689165e09c45d641ff836e47c402a8cad175614b42a187f70d1209c459640c3a3e228e438083f11475015e20e8056809708c411985a503fe012c22980c284cf0d84712421d803e13aa0f5c21d0e0e07aa128c8231009074e0e98056843b0bc463d409b81362ba210acb9f0e022e720fcc53303eb043c0898af283df2e8437d8b9c83d731f43808c7a83a7139429d40cf819e099c343416f89fa13bc0b78ccc830713dc0c141c9800208720bbc17502ed06860b98370832715c409340b982e602e20c1c4ef032500e601c81c8830317e468941578306307c10a411b8a2a2a6a069c38d07222b6a059c52f1845007e21d82ad003e41a401440998b0602cc04c80d281e30a045c040438086242200fc4d1003d0256000821d03a5007e00f843b0035007e08d809500c606dc211801f073214c40ab80f101a2126c13b847307ca128a0abc157003d046e04a8005003e055c0db811a82a70ca40fc409580c600140d0809519b21c1421d8d24812b007c27281570d9609bc1a6809503021c140a9418182ae07ac272826f05861ab4652861d071206043a9877508462a044278c1301a244220f5c3d10e0a2dc20d0c70703420f2c1d48a8b02ae2bd42bb813d058a30420d0c01f09ca055c383826f069a1b2c04a870109ae334a0a9c4d71a35018e031815318761c0461c415382a6018c61c86fb021630f20a9c00506f9018e03181530e022e3a0a9c43b07c206dc2688c68817705940af8e5a80c70014145402583d60462002c0bb076209bc2a3854900ae009400283c8804b009403180bb246215240d086e914c631f41278c7a81ff095c02b40bb80ae11cc01284db19161bec643409b8df62bb201dc67d08ad009601281a1007613b402b854707620cb42b587f702a61a6c146808f00ca0ba46968c2f1a420a8c07f90e6807713b4012837507620cb4149402589da018c2a481b30762152437484e903de0fe4146803b004a015a01dc295109e015c09083b10176026c07f83570ada22cc8c7803a804b0944012409b8a8e10d40b986cb0a52141c1bf83b103ea0d7424381dd0136032a243c103103a15bc24344e5813e149c27244ed80ae055c01444eb8e0e46fa272ce0b013d138637481b285e31c1464e40638e0e1c141d9854905e2327437f8063193d0bc6178843b9c16149c02b42f18766152427483c883df0bc40f742b5871e0ad2206c04f07d90f3603c814e877f0efc0b281671db50efe7c581631e1d00460088f7902ba3b3a1ddcf7702ba3b32175c2eb0c350ede4768d6a857b122c0e142b986de15ca10ac36f248d082e23e85a082d70e2c1b183b70f2605ac087829d0efe1d0c0bf817b05720af42708213041608520b6c43b02d90eae3c884e50cb10e86192904703550d1626183cf08d241920f6c3af077e13ac92f86ef0c5607b2199c3730cc238843fa8df685df0a0c32842c586660e1418083bb05de0d2416290bb0a561b72162c4ed0c0a124436b81ed0cb903e61c0840c80931a64150866f1592486471d8c9a801f00ac3ac859906f6147436483a1051e07f4164834501ca03e40d382c5079a0124155800f0ce20eaa2c6c45b0971162e7d184af1fb9161e232826a82ef07f41d381768b0702cc2ec42df8b2e0b7a2bec69d0bae0b922bcc6a51c7e04bc2c24577998a1c1c68541c98b1a07222bac139026e2d2a14fccb31c9e053a0d5c32506c20eda02bc01f06fa015c0d585750dd213441e541aba462015e00f857500ae0df42a381ab053d15d600f83dd8a920f2626883c887a32d443808b5287530f7466d437d803e47c4268805480af007c01484d109ae0f2c74e8056853f15241e8414786fa05cc1d483290542486471d82d91a6234b414f8397028d)))) (q (q (q (ReplayFast.packedGroup 6 0x6f464585370aca0862007c715172a2aec289851d1c421d043a6812d242a062c1c2821d03e6003c0f6865f169e330c11a84cd181638fc5d28cbf019a04bc35181e7068a4142096cbb10eb200ac03486750cd604b406385e303723d1c2f48f490c7e2f2200cc1ff15761c540d28499024e00646608c77197a32ec53d836b0a1e0b5c05587470ee2055c623814b018e30347a28285089203f419d81670579052e0d2871518ee485410e81a10cbe0a6c11a84cd03862e9465f831d02963aa20abc1a514f61c5463b82d70e8e1ce4055850f1982055c2a28c0d019a485432f8235099a2e942588cbe8033093c6788abb17aa143c38a8b9d064a069400c8cff072219a460c83f1242a2dfc0d042679902388467541af8e2a49bc00c8bcd035e099a13ac475190106be5d8926f00322f3455d9217072209d45c08a39183206ba13ad26f049f006437e8bcc8487069c24c4219951e1c5453241ff87d224ac16041f78a3a47bc832866b06860c6a0efc49b160602a460d4005800a0b9c16141d7807a432a096c12d0ef106ce9108f3723de06ca0e8c01d035106fe00e81bf20d2314c3818c50837f068c0dd844f174a07440df8703151d07463818b5c8377113c5d28b5b037e28e20b0d18d089e2e941c681a315760064580847503be37ac3c987431782090c547813d8e0628e200ccabb00320b1423a813d089e2e941c98715064605840dd827d02d619a428b8c1482c330040b08c80837714742278ba503761b7c19f81d704de1a2467a8b8104ea07420ddc65f0cee08d4309851719d504f60de813d058a303209ec44f174a06f438a8c77053a0e4c28e81f70e3a043432f91ef0dbe0d0419f90b703ae1a6c6608487027a32ea00cc1bd003241a462340198e2a06f428e844f157606a483481bb186a295c00c8bf882f704bc09a8423174900660878361050202a40bd80190e8e0ce461f824f0ee208640ff85f5058319d48f7426798ee1bf45ce424f87160e44654402585420e7c012423b86ea112a0d7c0a9003106b60d781ac846b23d4086420788aa15d4655419d846211620c0c181033a2e0c5eb419d8bf217dc5be418197aa2e042fe8bf28237081c0c0811a825b081c0968a4301522bf20cccf4b02ba3ae20c1c18302c6056475941839e7a0574758416d81be199206dc5b5234102e651c80b90e061bf4556402f805e036c0cc823a81b70674017c02f02da036c1d1830d090a236a0b6c02f0a8205b4238402f805e0ea40658234805f0ea423b81a3034a060c0178343068205cc1c080e5024e093c2ac884f052a1272127c02f068e0e040b983a90a9e06942a0814b032e11c406b843905e619d417681f9865e1b0a0fac1f903ea2b720cac84f07c9060e1d480df0a3605cc0f540dfa04e013c755402f819606541ac83a902e600bc06f8d8701ae150427a802108e2060c11ac1a508d9081657b8b1d0df22c6a100cb9d021e10d20a4c6450c7e3cca096c49b1485037e0cb802e81732a0c37a8a848087146c511402f8752032c8fd80db0ab206940ca835908ea05cc2a7847708be288c261802f0402010c350812c808706541d48475034a15648fd80db01be068c065854f08ee0d6422f8173144602e4017820106a20a5c26185410816032c0b98235125618442cc8591008605241278267040a3f542458fec840b093c133863f1fe6122c7ec414987c201040a481591f12103c7c341499f4a103c7d34043840a026402180410d4a052451c82650c86192c7cc414985820a1c0a48b9c85830b0413f84d919a108d625182350022081425385bf02420e6a253c4a7212a0262102c3f120aa415c10244a7875602644f84235808e08d2251d1790e21081653d86fd152100be14a884f040a15842f683e920ca023c1f2802e832b15040ca84ff0a0611c40cb88da832b0ea40d28195019611b2160c4d9189106560ca82ab8e2a0ea20cac173032a0d72114c14b045106561d4851d08ea05cc36f90650cea065410e86a10582065c06b41958a8239dc0348615032a066c20581970e660aaa158c38305611276047801085cf0444173449b815602b455b439987320a8a243c6090a49120e74b823689031bf45ba447382a22d2411e44618dfa2c7a22bc4bf200511562ba813516c1111635e80650d8510ee05f8b7088471474924832b0d4a129c2118732812f1c5428e847d012d00661b28018886b2e740898b10885f11f4242812888471b0421281da883b3684172869d0d821af42c98456829309ec62f8c71188a052456b43f1951a314413d8cc087cb40fc20b84111fa50f86735841108363f7a1d5c92b0901008e38a8022862f0e746d540c3826a030c1d583168217042c15143dd81e640b40bd423d847a059c0b28eca830314540548b0a816702cc1ee85fb03010f762bd8d1086fb2b2c2fc8b0886e3152c59985f916c904ee09d8b6284ab2b3c12a8b0685bb176c3ac837105ba17ec1be43d183d614f481b9127090641aa0f0c27f03c10f2e1b48722879310bc02283ee826f14d409b8444800b001423043a9800a1c6a1ccc0050d050e260028c6c86fb00145534371800a2a521b7c0050e110d5e002870a863f001426e42f1800a3172173c00519250b760028a4a8587001457342a3800a28da149c00518c9048e1b78122851707ac81b41bf864604d41c7827b01a206fa13cc6890429) (ReplayFast.packedGroup 6 0xb5a020c03f1dd6010405e808b82c63e02020cfc30afe0102037c1671f6d01060208fbb007e3bac20f822480cf068c1514041807e3bac112805b0b5a0b7c6bc403f807e109c7dd80411f6e05947c08067095a0762033c03f08623ef40208fb7085a3ee403380931f6a05948dc8f8080cf00fc2188fbd084e3eec2d682750fb501060378f81007e109c7dd8067011600fc2138fbb00de01047c0408b895212b4045406f807e10c47de84271f7610b47dc848d0f1e1e843e2808d051d019e01f842d1f72109c7dd84311f7a03140338f81091a1e3c3d087c5051d019e01f84271f760314020c4311f7a16b42168fb9008246dc7da806705021eb43e2828f0912122c037408b81163e7a046c4a9095a0234062c4ab095a0b9c7e2408da35a3e7a037cfc305a20afa01fc3a9007e3eec1268fbd04863ee438c820b0a4211343f2823f1c02023403781ae811b14e412e406f807e3eec1218fb9008a0aec16e403f847e38041d4847500de3ee41378fbd0b82178c22d8e01075208fc23a806f1f7209bc7de8429008616442c98fbf1f86122c046803f1ea208cc22080ff1526341c06281de80df01141f683d30abe01ba15dc4a905750b9e1818f9e85cb06140c542dfa1fe1f6a13ad0d104e90b768658f9e85af118c7e042cf894212b422b42c7834e0a8a161c1a5054503f61b2828701f90b061c284910fb100de28d8036857b2eec518827f17110aee25691e306323eea15cc40721a50a3e203831e8503101c1fd4275880e0fd2007c417001d09be20a800e84cf134c00742578996003a127c411001d0936207800e8487102400742258836003a024c3290091046e28a811a804b0c9c01242198bea0b720a5d0950755025e937809681b7057c0a5405f80be036a105c595079103e607c810a83db013c1f681d188ea0ea20dfc361074105ae191816a836f0c941918b9082ab1654206412b807a186a04cc0131d3a006a01dc013037a006a00ec00f07ca42cc1f04019836e007400c803b08ee003a01dc0190a7e06dc28f826f069a0894172844f00761a7436584070afa04ac0df846307a2444426a8155219602620dbc225036e06a20dfc019089e00ec0db869d065e1af201dc03b075106565cd8a868077107434e803b058e11dc00782e50b7a09bc1a5822524d2113c0db81bf052e178c3b48595206615f4231824d032900ee34e826f06920cfc1728da1007611dc2de85e30cfa0b7a0dfc2cf0d7211dc2de90b0807700ec35c41bb89b2003a0d7c0132492006a0c8c6970575063e09382eb0a36082a041c083001d04ee1b8813a82f705ec0af823c8237046c611417f9ed205647b6417b847a052e0ac815d1da101ce0398aec82833ccc2318f2280df01bc22d80430809021601885810832426c042412d8132003a091c3d7001d00660db8442801f052c0a081a5001e006409681231d3a05fc2354123825a3a740a0812d0032003c0bf8abb048618b4091826704ae305c7108c00825b0064007814102fe2aec0968c8902f6369413a417b80322992096c00f02fe2aec72581410f4e145c096401980321c540a040198032003c0bf8abb179605ec28886f519e105ee00c832d028205fc55d800f1796368c084851119e616bc22781b705c22d24047823c803305fc55d800f003204246d187c702822a3c316812d88ea33b200cc0190281043619683a48033146c33f832d026640dc0478472801f0504007810d034a2d040a08715003104360a080190a3a382c0a08019037a003c3a0874d191638fc17e817b190900660a087410e9a006408681ae8033006400d81b7031e050200cc141001e1d1c3dd87410e9a05fc00d81b700322e946b58395217e04d46808a911916064427180d118aa11d419a8cef19fe1454182401986561a9436086bd0b2600643d1826c80331a940db8141001e1d043a68c8b1c7e04bc2c2812c801f1d043a68141001e00640dd801b021b209417e810c837705040d7c1a5164504365d2844f1799006600787410e9a05040d28e9d00322d642668b56803305040de8bcd05fa2f12007c00f174a05040bf8abb0e8a1e040db810d0cbe00ac00c818f834a2d6c5af86f516b900663a0874d1ad62f32007c14108ea0cac35286c10d7a164c1cf82ad0f461a9436086bd0b260c4c28c8353001e146c0f5400f82fe00640078686825b14e419586a50982086c1e785010259062e33888f082ff052c0d3814082c311f474b414b80322ec205ac5130cd1006600c80b5028206fc0b040b5829605fc59d80b502820ecc38183f918a61a740d78013099a31320bfc0b502960ecc0c7870303a2314a05ac18b02fe2aec1b2814b028200642278c3f174a0ecc1f88a8d016a2f520c5c475028105fe0bf80190282068c0dd417f8296314200cc0191799055e32883390571052e00c9069179904b635e81550d81006637e8bc8801f006455d87150932049c0078cbd19062d5c675802b037a0dac28b865f19e605fc11a839d0e822e946d5874d1d4a062c147812c801f2aec007814b035238843a0874d06d6144c3ac802b037a17d432f8235099a2e94752827302ae062c5af8c5505ee33ba0c5c1571d4a09cc19581bd0eb2062c5ad8b5516b22cec07e86a50c4201fc1df850b0d81062e5e98e3f02f6313a0abc1bd1522287c51a817b1c7d052e38a86d1173a31dc6408b41186a)) (q (ReplayFast.packedGroup 6 0x4e474e851b14720b0c04f8067027a0dd4196867f0d861af42df813f204e10ac078413f8546146c17186af054a195c16c847705a904f609882a30a360b8c28b8179072a04d409e86f514de36ac11a8555146a197c3449037031e161209ecaad076e29b209cca390586030c04f80670a2e2c9c55186f5154235ac155874f0f0629a2017c46708ca00ba09bca6f06662ab2098ca270dea2892061c2a3017711dc0dd409f813e0a8c0d28a1a813f006451a8395013e019c28b8dab1459027e00c8a350dca0ecc033810d0176133404f40bb854628e419681a506ea006451a85af0d12286c1b98139072a14d44128e5b0e9e04244088df70cbe0b6c14d80bb027d019e15180671442030c533813114fa0b1c509813d153606f42d78a99065a113c00c82e114e628d410383950a6a04dc72d8a93021219fc11e81c5011d04f60618a67055609ac54c41319472030c53382ab02d5030e09e8a73053a04c454c82a3018600ac32f8e9d15260b1c19081c3142504f60988a9901863a7454982a3037a2a6c0338a21034e284c2668e21146a1d040f78422818728e453e80c30dfa2a6a061c067144229f40988a9904ba0a8c227801914e628d4061829104f22962098c06714420a8c1358a9b089e00645398a350a6a04c4509813d034e29f2135c6f51471097653e832504b9019e15181a514fa019c54d80f98dfa28e2033c2a3076228e40338a45078a05aa033ca390762019c53380f902d504f61518a13027a068c510413d942609ac09e8a9884d70a8c2e283af14b2030e51c827d018609761558a6682d71c0c54c406780ce284c14182a302d6113c53940af9532285c0578a4e8423084475a41198e2e046212bc1a30751013e226804f092a2e3212acf4f02be3d6a124d0891a5103d61a1833f04d2119c07a423f88ba0b4a111c2131d6d08361b082b484170d9c15a83250e062e7205fc0bf090210ea0f8d00d049e3c6a0eec1dd049a089479141ed8a7246041a7808083bb3cac127901683b3076478c826f1e5507660078225202106de0db8f2304863c620dbc00f049e402a0dac255156e17ec1be41b186ca0d8c55b41499626043c088cc9502222baa002c3e90b3e0f4c49585a3216600140d881491e563bc479782b70da6153c36d81bb192905260d883d3125608040a4861d0c8a09340a041b1810609920d6c6a507b5046608c918f04d9065e194867f1b1d042e237918f03b903fe12782431df503d619f917a81db0e9c0fe86ba80af14e46cc4041808211dc02b40eb830a05ea073d06908d9015e0d6839903fa09cc073404180820cbc155827300de01e40fe805708d90106076808f01d6153c0dd82670082004a078c6c3206e0554813404184e6029c02081eb088903b623d80eb84e611d41cc81ad03fa039e6ba81b081bf06ec5da40c5836e2e8c1908b92817b3cc41378f1e814b093c7af40a3814603ac051824f01da3cea051c09301d23b1c1218ec481273aec1218ebc81170934121901280f3083415e406f80de0a141438b7880df03c45dd405d9e52090c78f4041976a0a1c5ef403f8082170402e846500f2437c38b8d290016118c135803f1d863c0c77b8ee3049201bc04582930d6a12bc783408b8a36021613381ae80df3b0c7818ef7049209ac5c6806f1df6095c091829308ea315a01fc46321be002c38b8465001e02145c68f711fb23f5c7e685e70c7600fa042c00f21be002c2e08d290d6a022c23a851b0842162c0d740798082119402e80310806116c2318085001e01e435b83a9204e11d406f91da80f3118c25481b50d6a1adc045847521663f647eb8fdd1fb6179c373858900f1022e04182a2810b022c0428efb011b0744859408b9e063b0c6a48d470a7a127c021808b04d63bdc12483890d6e3652045d14503e2449a042cf011e06179c2c484a9036a1adc782848b00de07c478386e700f316c4111406f9e063b0c1358ef704920bc435b91ef1b2a318202ec0910081016613380128083010402c824f04863bec28486b51e0e12ac02dc3a9099e026202cc041049e090c77d8595006206d478085890d6a1adc7838f05095616dc3278ff11e06179c37383e680833bf435a800f1fa60104052804f02c63e1a020cfe7001e3f4c2ca8031036a3f842c486b71fca193c3698ff11fc616c42f386e70c76124c410836e807f017c2da82490fe500c601f8eeb006205747cf4031807e3bac0b181671f023edc018805900f100c60378fbb00623ef4255804080b301bc7dd80311f7a45147da85bb007e3bac02d80591f72003c14087a90f5a418c3e2805d051e3f0c24482d1014501e601f8eeb00de3eec0188fbd228a3ed42dd805b00b23ee40078085212e12a403c408580de3eec0188fbd228a3ed42dd803f1dd6016c02c8fb9001e031403cc2810f52418c02e86b71f8501be01f8eeb00b23ee40078031084a3ef202cc0311f7a00fc775859500b207b40454059806210ac7de40418d6a3f12018c031008200fc775822507be00fc77581631f0203ec84f8479021500c6020843f007e3bac1128fb9011a00c42c090c520b20ae2020c03f1dd608942e880411f7210cc03c808d218a41c43ee87db1f02418c3ea80f5091201bc7da8059233a0214171906b227a065c7a880e71edd01be01f8eeb044a01bc03c82ff07fe425a046c5d1007e3bac11284330b52) (ReplayFast.packedGroup 6 0x1654859815500160ff403b90df01d601740b18ddd2111017603b8d670515016e133808f039a093c02e805b216507367948163001e3e540aa900e813f027c5ea41bd837a03fa0e5c1d5039607320eac1d503963fa20eac1cb0c8640820e6c64b0c7e3fba0e5c63b0c9219147f5416d981e1bf4613401da1660f4c0b6801c839301b428341c78c9207720e2c167049e058c0ae82251ffa3e449208fb0826f07141278136838b3bf41268efe838310341f6911102f506f632180a18142090c0f841a7893628e200bc0171faa003c77f41a584fa28aa0cbc07b00ee0cc2050c1f1001e3c92003c0070b7e0284047805c814316fc2b381d1216601dc0728197006602840cf8368832f17d404240078b7a16fc007824f203e403c90d8f61000e3f1c0cb815502c63e52003c5bf049e003c80780070bfe068e03b80e50109065e21f8451006616240e382130eba1fa431d8600832701b42c64191887a05140fd41798df22eb204fc09f0e061bd4665416180f601dc0b0416d83ba191c31e816ba032093c79641458b26048435e413182620ea2094cb87075100de01b83a881e303c41d4405780ae0ea201dc03b075104760b683a88087010c1d4410783ee0ea207dc1ff0751025e04b83a881ef08741d440ed8c320ea2075c5850751021e04383a881cb133c1d440d9a04e0ea2015c02b0751031676e83a881831d641d440b7a42a0ea204dc6f1075102060de83a880f714e41d440778a360ea203ac1a5075101b62a783a8809b15341d440278a3e0ea2011c51d0751005e112826f1df500061d4851f02e2068c0fe8383027e026c01180171bf2000476e81cb004e0e9c1bc81e7054e06741ae84ff22ee041c1878e5e804f0cbc0a880ea80030ea428f8383002e37e4011809b027e009c19783a9070607f40b8807503ce068c8b58231000205c40fe83a707060de411b82e901b2166c2cc8190804f0ea40d18023002e441428f83831bf2026c09f81fd02e2013406283a706f2079c0368307039a072c0bc825b004e065c11b40278752087403b81b9004e047411086bc80ef16442cc86be80db0ea41aa831508ee08c409086cf0e2e04b412586c2809b0ea40d18023002e44141c1813f0026026c0fe8171009a11dc38b404d859e17348a183071cb212b46f440178752013409f809b03ca031419781e900da01dc03d80170046004c1c181a302e2030407682cf02f21abc1ec86cd04a501361d4813f01360794197806d00ee0e0c0d180ed1db9008e1d4809b027e0e0c0d1851f00463b7415891b7009a079403b832f01d901361d481cb028a12140f640238752026c011800b00f601dc217808080470ea407d809b03fa072c0bc825b009a04a405b802302d501361d4817103460e0c09f809b01f6072c0bc82590a7207040fe811d009a08dc07b825301ca13fc36681ed098212f411082ff034e1afa07bc3a903fa08dc29c81c1224a096c1aa8437055203dc03a81e70582088410d86bf1b52076a0bcc38303fa05e408e819283831734352914281f7026c00b848501f607048a186a5075214e426041c1875214e42e685cf098d03b68b5817a813704fc04d80ed037f006423640ed8752068c0768151027e06fc0e1809b070605c40bd846d01830ea410a83d9018106fe076813f065d05de231858681370ea409f80ed043a026c2e585c1065e1b0204dc3a9043a159c04d926f07d6147c0f986c901da04fc0d181c3025a16f42df82cb02ee054429c879d08163794238417789860162076c3a9027e0e0c0fe81a30a3e05c41d381c101ca05dc93780ed056204240c983a904e6485432f829b08ee06ec5938bb5071e06fc5cc40ed8752070410e809b24de0fac9108177074e0e0c0fe8023048e3b74115826920f203b42de812c8387063c04741c1827e0702096c433025907061d4844f08d9064635c86a30321069e2c883fc832f075486e86c28323063c202812c831f11dc1d4417983fa45b4826416b87520e0c28f81710a7210bc1578482827f069c1d440ff827e03fc7e9413f81fe003c77e413da1be002c8ed4137844a3f7a08acdb90615030e37a8cd28177045413d828718e1027e66486fd1a2501260248e9d1472019c28b82a3013e02ec061839d0dea04c4536810f0fd636ac3a08a350e9a15e2098c32b034a19fc0998197078e1b0c351831108ee178a061c2a3089e3a740d281308177027c19582a3089e012474e8a3900ce145c55683730bee02ec51a8d8f032e197c1598a6e81770a8c23b8266813f0a8c0248e9d034a28e404f80670a2e287453b86f514f200640868a3514c2087c8348a548093027c51780490546113c0338517034a02ec51a80c3099a2a8c18b8a688187133459340bb8546019c51c8049065605e413281a5026e113c211812f018602ec59340c3809205e413280670a2e030c5518a6909be38fa09bc2a3089e145c0988139026e133451a86f50a721a9453686bd0d821fac2c986870e8207bc0c8413995461bd4550404994720a8c0bc806706ea0cb41558139089e085c024813f146a04f42668aa0827f0dd4150839f05560cb435281ad02a6065419e85c300ee42a419a819d043209da09ec39f06ea1bd42fb837304e60a8428b8aa30a221d2c40b86d50cbe486416c81c10b5607243b68a5082730aac51c809f14ea29dc37a8a790032133451a409f8546))) (q (q (ReplayFast.packedGroup 6 0xe62328717074e118c01c8176802300240ca80d9001201ec196832b027e0744232807502a2023c38b8e9d09f20f0402480510022020c1dd8ed71d821f2c769407b8012074411682670131014e51c81a50579002e0dd800280130024029832b027e0cb404780d903a201d403d9081011a00ec04381270a12074c0058183077a0f04074809f0935021e840832d010e0f047d982e504660604005408d8aa612dc8889101006e02c203dc06d00a60744004832d011e03641e0807b0136020c024407b83a2023c027846308b6010c25c86b905f2072c0dd8bde8013014c195832d00f61b24011802b01820dec1e083b90cea19ac35985f508d20024200845b08ca035c0dc840b0bda0bd2029c40103a2023c06c8465037e03dc155809705320cbc07d86a50962013c02986b9035205dc1d386750cd60e1c17d819c8007023400186fd0185036635b808f03a2073402f800b036606b40de80d90b2a04740b140d981b2058a0dec03b037606f404641cd8032058a0dec0030bee1bf466941ad827e1ad4195832d0d6e074402f808f001606f4041806d00ea0f04053816307a242cc0dd8127035a19245ef41ad81fe35240d68010837b1adc0de816384ce058a0dec08f0d6e06f409f81d10056017c02e800a837b006435b80b90366074402f41af8e0611820aec36502b905fe0bf816502be3d920d6c5c10491068e072819584ce006a0c9c12d01ca1ae40e880b0830f064c12681868327355c1278e80830f08946a94179811e04b20b1c0130056006a018c031041e088a018c211006105761b98ce482a701dc14540ef8c4209fc0578ac71662145c077409f9f9608ca01dc09f17ae00ec5ea86f517b104361ba832d073e0a843528153035a06543d1403b80ea2c9400c803b0a6a32b4266815d021a2f3a0aecba704c21a241388b96813f027c0a6c0190076046e0c78266815302a437a811a829318440cf8614828310bc46d413d864a0832024c13f009104e60558db90c5904d635186c0822b0aac093411380ea0542051c145247a10fc0a28115027201d41bb82c907860d2c1cf850d014203fc0de813d022608bc05180ab238e206c5588bab15ae04d41208ee0827b01346d6814d08e21e940bd4115829210fc91c82730226078c90d80650bc603040508045027a050437381151a5d052621f80ab00ca01140a285e30282103485991db02f601d4072803c828310fc91c81bb01421b9c58e8b150c763a741b4800a827b078c90d800b0c76028209cc43f018e126c089ceb9012605942068eb0822309ec6394107a436055406240e9827e017205ecc5901562b62057cac717b202ac51e40a9815e02f424d80a9161102f6057849b1841026e6ac826f1aa102465b380ab1569023668f8d1d0e063352045c017012203fa044c04d0a0d02161c58dea80b7080402d870303e901a60bc8bae80bf16441e585e3016e01a2024c0491415017651c804900ce17dc50b405b82220ab4089814880ab3b5c1268ed480a70a544278016809f013c112800f1cdd013e6ab826f1a9d00e614c84a5052d00ce1e68151054e36fa005c00b03ba002c01981b6806b01245044033806a165402785bf0462013401c80330016093c0b18f92809f002c0d1808c80670744027800b03ba06dc79190b30d6a01dc01980e5095606ba027cf0d001607740db8d5d006a059476c804d0073013c0aa400b80160f5401c81d8807f015451c40398b82116c231806d00ba00e401a80531aba0924773804d0a0e0fcc0a081d10376057c1338f0d035e1ad423e803f0dce347468f86430e063c041e08cd48073020c00581d100ce048c51c806d08c6116c01a80530072030402ac049027e286437a8a168073118c51c80390eee02e2029c04d11a642ec09083e2807329fc37e870315462a8404d90648017074401c800b1d2a39d42ca83fc801700e401a845b0016015402980432166064c35c4053806a0154840846508c61c5c116813d00b6014a02ec2ed020d002e0058035010605741338fad039a28d2029cfc91ee640847e790231f2e017c81c8052801700e401a8f191e5635742ca81d107d20fb403b800b21be116c5114039806a089478c8d5d00723cd40e880558162013422d84968073357401a8039006607440c9822d00ee021201cc64f03a2357401a90811de6015424480391db2016e026845b092901568408ef321723b642478038808b099c02a805b00ba022480d804501150226126826f201e011602287e5011201ac261801b004606ba02ec05d1e520934798405d849e089480d405b80aa099c047805d017a016c00d8013005601d406091d50f623b7c01e81591dd1016e02e808f03a2016a02ec055044a058c0078f9b2026475435c405b9ad2359c02d8077211203aa02dcd6700aa02f46b483e92172157c76f815903b63ba202ac1d1011e011e023805b00ba0752023c05b0b82099c0dd803f214628d402a801b002600541bd8ebf039e03dc0ef403f80b60794774815f1e2603ac0ac8edf030e0f3c0dd846311a61adc36f803f027228e201fc05b03ca3ba40af8f1301d6056476f81870bba119476481bb0b82011c0c2813f1d7e03a401f80910fb2461a023c5dd024e011c1968ebf0e461f640ef41e59ace35a42e081db80da09220eac2670106003c0ae8a351cfe39f47d781cd80da422202ec05b23b6) (ReplayFast.packedGroup 6 0x3600383f907620a340908cad03f1000e00183b1001a00b2001c007003a006400981d1055600ec12b8079009200e41b287430f26021403481470cfe1334001401983a20aac01d8257000e0064209807900720d943a18793009202140344049803e1be405d401d803a0aac024401d83fa0eb42ac80e3003a012407b81a10c660402024d069000e11b2010c10f1739007600e8559025e41a412b80071d12063c0a18043004201e401c80470e8a2e7439f8325021e05a2010c0b704c6068200ec55903a2001c01d811b055600840d0822900250046008801c808f03f400e404381060072020c3dd003900fe053801c807b01340cd40399a72007201bc0ad003900d6055801c806703cc00e4031850e007200fc01d050e044200ec00700621b9400f81d10172063c0dd8a7f0eee19dc02f801c8063007c0038a850032046c51a402d84be0a3409084c48057001c0d4401f94720ecc018801f033e03e40158283109e41a4528402b83a200ac018801f24de00b403385170f4e1d0c3c980f9064a073c1af87770bea067c042815714a232b4520402b81f200c400f8097146a0ecc93781a9005a067c51c8a19156e32b41fc82830c72283a00fc0331472007c37e8aa2803f074401882ab006629a4192836100ce28e4656801914ea28d41c58035148e007c17782b50056285201ac2c5006100b601887770bea067c15581d100ce28e45068a3f005a1bf4529906914dd00ce0c781ba806328e43818a3a8057095c593402780ee03c2012c07703d5002600380088043008c0f9401b8046089a00ac0270561001e003800d831e0012003c00d00ee07440c7800701e2058a003c1d1001a063c74e801500ea001c0ca867b00ee03ac0cb81eb0d6207040274015801a063c0e8807500ee001c09f8113222211f407880370cfe2132006c18f000e04fc0068015003605f403a906b0322065200dc015001a0514003813f00360084089801903a200ec01f80831fe2028a010c06b00ea38da00ac00700ea011c00a81510037023c0bd4015809a003401586b100ea008c3648007003616f42e08021002a14042428de501ad006e00687230181003600386c30d82006c06080750102011c28480250e62023c006817a804b172c0bc401b8d820744047804d002e013c096833708b600fc0ca8083096a026c0e4400da22212ec81d812c800f003435286c1028a1af425482e3027e0ecc0c7810d011e178c2de85c101ca001c09380cf077e1b44373855704a20d5a00ac4c3084a0642006c1d1001a01d4019813f018e0054164802522fa062c0bd400d80ea00cc656813f007a0b2401c803502f60034047801b01ee10c409a401b82f601fc09f801b007600c401f8535015601040bf80d115ae1bd405e4035827e011c01d8035007d010658e81e115b500d605582cd015d00c601d8035015600c4048403980860564020803902be0662021cf4b02ce05947598041007300e46e4403d80ea00cc656813f00860424023801b0c2e00f412a805d016606d409d82fd0e9e1d0c316803a808f04fc74e8114808701d401981c302f501067a1815f1e7900f601d80a9034d00ce01e839f03a2063c01981d70086012c1f680411fe204b2021c04d00e2053c27382a7020605d40eb804b08be01b428386cd0d9e0822020c04d03a2010401e839f031e00cc0eb847100960efc0b7843907da010c1cb812d008e1af42d886e7031e074465682e3027e0ecc06786d101820d5c2fa881f0fda2004346855b0c4e188c02480ef17b1012e1cf81450d861b042cf8309025a063c6df40438c3a010401e839f06ea056c1508e070476010c2fa8095009a140427981750a0a204c1cb809c80870a841ba8e070266056c0c7823b02320fbc03081b6808300f409f812b0262430201cc08f0fe210c42b48e1c80632ac437a8ab2803b00143614017800a42cc05886c2802301bc0008050800b023c002400980320162002c1d1000a005c008400584ce03640048187025a0cb409f803903ba0304074801b0106007485c800500a900760a987650251005e06c8009030e04b400b803104ce007401cc5091d3a058404c401d802e00c409f8267065a002406c812d0472077406082030036064c1e083bd0d660bcc02580c7003900c600b800901b204b4228845303ba035400ec32d001203640968239078204dc3248a39010600c45c0401783a2007406c8009030e04b400b906903ba099c0dd8013008600e40e3800302a6042405c803b0c761914041813902d6356411f80788073002406c812d003a005c0218267002606ec0ee8a39007209cc020814b06b50106004847d00ae0102021c02300a500e600480d9026e28e40418bd504ce004c0dd801d20d2061c01c8257000608140a980ab02ba04241ee4039a0d206a401c80010531007606c800903a2016403d812d048a00740fe83830a1900760dd80dd01c2038c233845f025a42040c38e8500fa0d1c1c380f50086185c0e2801d03ba00c4612407d818a045c076407b80b2074400480d9025a0a6412280010706047c0764079824a06bc10240538eee01f201cc02701b200240c3812d05560ca41bf80ed034649f4145855108fe350c27a4017809a066c2cd81490a11004600480d9052e014409b400980120364047807b0022005c01c832f0556023c0738017852e005c028c07900a5)) (q (ReplayFast.packedGroup 4 0xaac14484fb0192432c0a04001800e000c0008173031e002406f800d800a074401280268013001c02c4001831e0744003800500121b04000815523b600540d44001811e001400486c1028a001c2f183010b8211b415581a900020044006400f8126003c05240199d66003c7a64009805600240e8808f003e0072001c1d1000600ac0c78019003e023c00d401f800a0e0c076810506220fb200dc019031e006c00ec0650259006e00c802b031e0026004818f000a001c2e580f708b6002c188823104ce018a00cc18f000a1b040a2923d031e023c00c88d30056063c0e88045070600143608107000e0284373801d0556006c000801f052e022a00ec02b031e001435e8171000e02fc005867f004a00040098049041604f46504019831e001436081451fe1003614b80fe8007074412b801d0006003400c818f000a001c0108bd5031200c437e8c8f161602d468440218086008400d85f5005a080437e804700e500b6016803500761bf40dd8b14807706ec588402d8086049c01683b51da206347a1402d808600cc39b87390e861edc3cb8039088e034c09181ab15c5008603c804900b600d41b280408033000c00e825703a2001c0cf818f007601e40248043006a0d940238021008100361fc83b1051a04840658003001a167c0c7810b02f1) (ReplayFast.packedGroup 3 0x8003000e063c02c818f000a0744003800d012e009c1b6803f0c2e0fdc10182948007000400481d1029a063c0018bd50dfa06ec68440038012002c011818f0086074400280070f561b240a680110006031c721818504ae1cbc91081bb02f6036c59386750c2a00a414f9089071e00cc01e8735019a3672001c0090016008c364818f000e1eac0e88017029a0044007804304ce06ec0098029000600cc0d8802b0e6e1ce401787430f2e12c401c808515dd003e0218005000e003c75c845b04ce057c0448013096e0062008c037037605b4612400b829a001c0c7800a8013001c0c780de8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28343 : (runProg 6 (evenMask 217) (s28343,get4 s28343 0) p28343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h44 h64 h72 h76 h80 h84 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3850,Z7702,(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R Z4719 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),Z5433,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2757,Z6354,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z150 12),Z4147,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1215,(R (R Z4855 u72 72) u120 120),Z1215,Z1215⟩,⟨(R u109 Z2116 109),Z5608,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2989,Z6578,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4310 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z5155,Z1395,Z1395⟩,⟨(R u109 Z2324 109),Z5788,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3278 64),Z6824,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4518,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),(R (R (R Z5323 u20 20) u84 84) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2525 49),Z6062,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3566,Z7203,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3888,Z7833,(R u65 Z30 65)⟩,⟨Z1125,(R Z4775 u72 72),Z1125,Z1125⟩,⟨Z1847,Z5479,Z1847,Z1847⟩,⟨Z2796,Z6426,Z2796,Z2796⟩⟩,⟨⟨Z250,Z4194,Z250,Z250⟩,⟨(R u93 Z1281 93),(R Z4887 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2185 u108 108),Z5652,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3033 124),Z6674,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z505,Z4366,Z505,Z505⟩,⟨(R u12 Z1416 12),(R (R Z5193 u20 20) u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2360 109),(R Z5853 u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3352,Z6850,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z806 80),Z4562,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1581 93),(R (R Z5351 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),Z6126,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3637,Z7332,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4002 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1155,(R Z4801 u72 72),Z1155,Z1155⟩,⟨Z1943,Z5526,Z1943,Z1943⟩,⟨Z2847,Z6472,Z2847,Z2847⟩⟩,⟨⟨(R Z294 u72 72),Z4231,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1333,(R (R Z5083 u20 20) u84 84),Z1333,Z1333⟩,⟨(R Z2238 u108 108),(R Z5713 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6731,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z550,Z4418,Z550,Z550⟩,⟨(R u93 Z1485 93),Z5237,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z5974,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,Z6905,Z3451,Z3451⟩⟩,⟨⟨Z883,Z4620,Z883,Z883⟩,⟨(R u80 Z1649 80),(R (R Z5373 u20 20) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2604 113),Z6188,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3719,Z7508,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4043 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,(R Z4826 u72 72),Z1190,Z1190⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5570,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2965,Z6516,Z2965,Z2965⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4272 u20 20) u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1359,Z5118,Z1359,Z1359⟩,⟨(R u45 Z2300 45),Z5745,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3208 u128 128),Z6766,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u12 Z579 12),Z4471,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1501 29),Z5279,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z6016,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3495,Z7007,Z3495,Z3495⟩⟩,⟨⟨(R Z960 u20 20),(R Z4680 u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1750,(R (R Z5401 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u124 Z2668 124),Z6238,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3799,Z7655,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3857,Z7735,(R u1 Z18 1)⟩,⟨Z1096,(R Z4751 u72 72),Z1096,Z1096⟩,⟨(R u44 Z1820 44),Z5442,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2777,Z6366,Z2777,Z2777⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4156,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1223 u20 20),(R Z4861 u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨Z2999,Z6586,Z2999,Z2999⟩⟩,⟨⟨Z459,Z4316,Z459,Z459⟩,⟨Z1402,Z5163,Z1402,Z1402⟩,⟨Z2329,Z5801,Z2329,Z2329⟩,⟨(R u64 (R Z3285 u60 60) 64),Z6829,(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩,⟨⟨(R u80 Z711 80),Z4530,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1553,(R (R Z5329 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2529 49),Z6080,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,Z7232,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,(R Z3979 u72 72),Z7846,Z35⟩,⟨Z1135,(R (R (R Z4784 u20 20) u72 72) u84 84),Z1135,Z1135⟩,⟨Z1854,(R Z5495 u120 120),Z1854,Z1854⟩,⟨(R u103 Z2827 103),Z6434,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z261,Z4203,Z261,Z261⟩,⟨(R u93 Z1293 93),(R (R Z4899 u72 72) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z5671,Z2189,Z2189⟩,⟨Z3038,Z6682,Z3038,Z3038⟩⟩,⟨⟨(R Z509 u76 76),Z4379,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u124 Z1443 124),(R (R Z5202 u20 20) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2364 109),(R Z5864 u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3372,Z6854,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4575 u120 120),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),(R (R Z5358 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2576 49),Z6146,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3644,Z7344,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4009 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R Z4807 u72 72),Z1167,Z1167⟩,⟨(R Z1948 u40 40),Z5535,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u64 Z2855 64),Z6480,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z298,Z4246,Z298,Z298⟩,⟨Z1343,Z5092,Z1343,Z1343⟩,⟨(R u44 Z2243 44),Z5723,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6746,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z556,Z4430,Z556,Z556⟩,⟨(R u93 Z1489 93),Z5248,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,Z5984,Z2435,Z2435⟩,⟨Z3456,Z6913,Z3456,Z3456⟩⟩,⟨⟨(R Z907 u20 20),(R Z4658 u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5378 u20 20) u84 84) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),Z6194,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3735,Z7552,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4123,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1196,(R Z4831 u72 72),Z1196,Z1196⟩,⟨(R u103 Z2015 103),Z5575,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2972 u60 60),Z6528,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z356,(R (R Z4280 u20 20) u84 84),Z356,Z356⟩,⟨Z1369,(R Z5123 u120 120),Z1369,Z1369⟩,⟨(R u45 Z2312 45),Z5752,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z6777,Z3237,Z3237⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4479,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1505 29),Z5297,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),Z6024,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,Z7042,Z3501,Z3501⟩⟩,⟨⟨Z981,Z4691,Z981,Z981⟩,⟨Z1759,(R (R Z5406 u20 20) u84 84),Z1759,Z1759⟩,⟨(R u113 Z2708 113),Z6252,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3813,Z7673,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,Z7754,(R u65 Z22 65)⟩,⟨Z1111,(R Z4758 u72 72),Z1111,Z1111⟩,⟨(R u44 Z1827 44),Z5458,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2781 u120 120),Z6386,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4167,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4867 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2156,Z5632,Z2156,Z2156⟩,⟨(R Z3023 u60 60),Z6596,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z472 12),Z4330,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1407,(R Z5174 u120 120),Z1407,Z1407⟩,⟨(R u45 Z2335 45),(R Z5813 u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3319,Z6836,Z3319,Z3319⟩⟩,⟨⟨(R Z745 u16 16),(R Z4540 u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5340 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2549 113),Z6094,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,Z7259,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3988 u20 20) u72 72) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1143,(R (R (R Z4788 u20 20) u72 72) u84 84),Z1143,Z1143⟩,⟨(R u104 Z1863 104),(R Z5505 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2831,Z6444,Z2831,Z2831⟩⟩,⟨⟨Z268,Z4211,Z268,Z268⟩,⟨Z1316,(R Z5069 u120 120),Z1316,Z1316⟩,⟨Z2209,Z5697,Z2209,Z2209⟩,⟨(R u124 Z3080 124),Z6714,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4386,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1469 29),(R (R Z5207 u20 20) u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2386 45),Z5954,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3384,Z6872,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4595,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1595 93),(R (R Z5363 u20 20) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2586 49),Z6160,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3651,Z7364,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4016 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1173,(R Z4812 u72 72),Z1173,Z1173⟩,⟨(R u104 Z1962 104),(R Z5547 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2921 113),Z6488,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z308,(R (R Z4254 u20 20) u84 84),Z308,Z308⟩,⟨Z1349,Z5101,Z1349,Z1349⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5734 u120 120),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3158,Z6753,Z3158,Z3158⟩⟩,⟨⟨(R Z561 u76 76),Z4442,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5264 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2490 49),Z5992,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3463,Z6947,Z3463,Z3463⟩⟩,⟨⟨(R Z931 u84 84),Z4667,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5384 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2628,Z6210,Z2628,Z2628⟩,⟨Z3756,Z7625,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4132,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,(R Z4839 u72 72),Z1200,Z1200⟩,⟨(R u103 Z2029 103),(R Z5582 u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2978,Z6548,Z2978,Z2978⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4293 u20 20) u84 84),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1382,Z5132,Z1382,Z1382⟩,⟨(R u109 Z2316 109),(R Z5770 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3261 u128 128),Z6800,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4494,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5308 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),Z6038,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3531,Z7108,Z3531,Z3531⟩⟩,⟨⟨(R Z986 u84 84),Z4702,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1763,(R (R Z5411 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u113 Z2720 113),Z6260,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3824,Z7680,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,Z7783,(R u65 Z26 65)⟩,⟨Z1119,(R Z4767 u72 72),Z1119,Z1119⟩,⟨Z1834,(R Z5469 u120 120),Z1834,Z1834⟩,⟨Z2785,Z6410,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z226 65),Z4183,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4874 u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z2180,Z5642,Z2180,Z2180⟩,⟨(R u124 Z3029 124),Z6660,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z495,Z4350,Z495,Z495⟩,⟨Z1411,Z5182,Z1411,Z1411⟩,⟨(R u45 Z2339 45),Z5842,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3328,Z6843,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z756 80),Z4550,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1567 29),(R (R Z5345 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2553 113),Z6118,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3620,Z7279,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3994 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1147,(R (R (R (R Z4795 u20 20) u72 72) u84 84) u120 120),Z1147,Z1147⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5517 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2841,Z6456,Z2841,Z2841⟩⟩,⟨⟨Z290,Z4219,Z290,Z290⟩,⟨Z1328,(R (R Z5075 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2232,(R Z5703 u120 120),Z2232,Z2232⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6720,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4406 u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1474 29),Z5220,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),Z5962,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3395,Z6878,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4607 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1638 80),(R (R Z5368 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2590 49),Z6178,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3674,Z7502,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4031 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1179,(R Z4817 u72 72),Z1179,Z1179⟩,⟨Z1975,Z5557,Z1975,Z1975⟩,⟨(R u113 Z2934 113),Z6500,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4262 u20 20) u84 84),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1355,Z5113,Z1355,Z1355⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5739 u120 120),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3202,Z6759,Z3202,Z3202⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4462,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1497 93),Z5271,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2498 49),Z6008,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3488,Z6977,Z3488,Z3488⟩⟩,⟨⟨Z936,Z4672,Z936,Z936⟩,⟨Z1735,(R (R Z5389 u20 20) u84 84),Z1735,Z1735⟩,⟨(R (R Z2652 u20 20) u60 60),Z6218,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3773,Z7648,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1205,(R Z4848 u72 72),Z1205,Z1205⟩,⟨(R u104 Z2067 104),Z5601,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u124 Z2985 124),Z6556,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z429,(R (R (R Z4298 u20 20) u84 84) u120 120),Z429,Z429⟩,⟨Z1386,Z5146,Z1386,Z1386⟩,⟨(R u109 Z2320 109),Z5781,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3268 64),Z6813,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z671,Z4507,Z671,Z671⟩,⟨(R u93 Z1529 93),(R (R Z5316 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2521 113),Z6054,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3546,Z7176,Z3546,Z3546⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4714 u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1788 u39 39),Z5421,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2749,Z6278,Z2749,Z2749⟩,⟨Z3842,Z7693,Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3852,Z7703,(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),Z4730,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),Z5436,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2768,Z6356,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z159 12),Z4150,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1216,(R Z4857 u72 72),Z1216,Z1216⟩,⟨(R u109 Z2121 109),Z5610,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2990,Z6580,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4311 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z5158,Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z5796,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3279 64),Z6825,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z696,Z4519,Z696,Z696⟩,⟨(R u93 Z1534 93),(R (R Z5325 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),Z6066,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3569,Z7204,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3889,Z7834,(R u65 Z31 65)⟩,⟨Z1132,(R Z4778 u72 72),Z1132,Z1132⟩,⟨Z1848,Z5480,Z1848,Z1848⟩,⟨(R Z2808 u39 39),Z6428,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z251,Z4198,Z251,Z251⟩,⟨(R u93 Z1286 93),(R Z4888 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),Z5658,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3034 124),Z6676,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4370,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z5198 u20 20) u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2361 109),Z5855,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3353,Z6851,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z807 80),Z4563,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1582 93),(R (R Z5352 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2558 113),Z6130,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,Z7333,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4003 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1158,(R Z4803 u72 72),Z1158,Z1158⟩,⟨(R Z1945 u40 40),Z5527,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u64 Z2849 64),Z6474,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z295 u72 72),Z4234,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1336,(R (R (R Z5084 u20 20) u84 84) u120 120),Z1336,Z1336⟩,⟨(R Z2239 u108 108),Z5716,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6736,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨Z551,Z4422,Z551,Z551⟩,⟨(R u93 Z1486 93),Z5240,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5978,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3452,Z6906,Z3452,Z3452⟩⟩,⟨⟨Z900,Z4651,Z900,Z900⟩,⟨(R Z1654 u128 128),(R (R Z5375 u20 20) u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2605 113),Z6190,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3724,Z7509,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4046 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1192,(R Z4827 u72 72),Z1192,Z1192⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5571,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R Z2967 u60 60),Z6518,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4274 u20 20) u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,Z5120,Z1360,Z1360⟩,⟨(R u45 Z2303 45),Z5746,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3209,Z6767,Z3209,Z3209⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4474,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1502 29),(R Z5281 u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),Z6018,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,Z7029,Z3496,Z3496⟩⟩,⟨⟨Z962,Z4686,Z962,Z962⟩,⟨Z1753,(R (R Z5402 u20 20) u84 84),Z1753,Z1753⟩,⟨(R (R Z2677 u84 84) u120 120),Z6242,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3800,Z7656,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,Z7736,(R u65 Z19 65)⟩,⟨Z1101,(R (R (R Z4752 u20 20) u72 72) u84 84),Z1101,Z1101⟩,⟨Z1821,Z5448,Z1821,Z1821⟩,⟨Z2778,Z6368,Z2778,Z2778⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4162,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1224 u20 20),(R Z4862 u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u44 Z2150 44),Z5616,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3020 u60 60),Z6588,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z465,Z4318,Z465,Z465⟩,⟨Z1403,Z5164,Z1403,Z1403⟩,⟨(R u45 Z2332 45),(R Z5803 u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R Z3287 u60 60) 64),Z6830,(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩,⟨⟨Z715,Z4531,Z715,Z715⟩,⟨(R u29 Z1554 29),(R (R Z5330 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),Z6082,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,Z7244,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3982 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1137,(R (R (R Z4785 u20 20) u72 72) u84 84),Z1137,Z1137⟩,⟨(R u104 Z1856 104),Z5498,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2828,Z6436,Z2828,Z2828⟩⟩,⟨⟨Z262,Z4206,Z262,Z262⟩,⟨Z1304,(R (R Z4900 u72 72) u120 120),Z1304,Z1304⟩,⟨(R u44 Z2197 44),Z5674,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3041,Z6684,Z3041,Z3041⟩⟩,⟨⟨Z510,Z4381,Z510,Z510⟩,⟨(R u124 Z1446 124),(R (R Z5203 u20 20) u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2365 109),(R Z5865 u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3373,Z6869,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4583,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1592 93),(R (R (R Z5359 u20 20) u84 84) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),Z6150,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3645,Z7351,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4010 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1169,(R Z4808 u72 72),Z1169,Z1169⟩,⟨(R Z1950 u40 40),Z5536,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u64 Z2858 64),Z6482,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z299 u72 72),Z4247,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1345,Z5093,Z1345,Z1345⟩,⟨(R u44 Z2244 44),Z5724,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6748,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z557,Z4431,Z557,Z557⟩,⟨(R u93 Z1490 93),Z5249,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z5986,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩,⟨Z3458,Z6921,Z3458,Z3458⟩⟩,⟨⟨Z926,(R Z4659 u120 120),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5380 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),Z6196,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3737,Z7559,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4126 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1197,(R (R Z4834 u72 72) u120 120),Z1197,Z1197⟩,⟨(R u103 Z2016 103),Z5576,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z2973 124),Z6534,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z359,(R (R Z4286 u20 20) u84 84),Z359,Z359⟩,⟨Z1374,Z5125,Z1374,Z1374⟩,⟨(R u109 Z2313 109),Z5754,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3258 u128 128),Z6794,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4486,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5298,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2513 113),Z6030,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z7056,Z3505,Z3505⟩⟩,⟨⟨(R Z983 u84 84),Z4692,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1760,(R (R Z5407 u20 20) u84 84),Z1760,Z1760⟩,⟨(R u113 Z2713 113),Z6254,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3816,Z7674,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,Z7757,(R u65 Z23 65)⟩,⟨Z1114,(R Z4759 u72 72),Z1114,Z1114⟩,⟨Z1828,(R Z5460 u120 120),Z1828,Z1828⟩,⟨(R Z2782 u120 120),Z6402,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z194,(R Z4174 u120 120),Z194,Z194⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4869 u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2170,Z5633,Z2170,Z2170⟩,⟨(R Z3024 u60 60),Z6654,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u12 Z475 12),Z4334,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1408,Z5176,Z1408,Z1408⟩,⟨(R u45 Z2336 45),Z5816,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,Z6837,Z3320,Z3320⟩⟩,⟨⟨(R Z747 u16 16),Z4546,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5341 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),Z6102,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,Z7260,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3990 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1144,(R (R (R Z4789 u20 20) u72 72) u84 84),Z1144,Z1144⟩,⟨(R Z1868 u108 108),Z5508,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u103 Z2832 103),Z6450,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z270,Z4214,Z270,Z270⟩,⟨Z1321,Z5071,Z1321,Z1321⟩,⟨Z2215,(R Z5698 u120 120),Z2215,Z2215⟩,⟨(R u124 Z3082 124),Z6715,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u12 Z516 12),Z4387,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1470 29),Z5213,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2394 45),Z5956,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3385,Z6874,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4599,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1606,(R (R Z5364 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 Z2587 49),Z6170,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3654,Z7390,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z88,(R Z4022 u72 72),Z88,Z88⟩,⟨Z1175,(R Z4813 u72 72),Z1175,Z1175⟩,⟨(R u104 Z1963 104),Z5549,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2927 113),Z6494,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z321,(R (R Z4257 u20 20) u84 84),Z321,Z321⟩,⟨Z1350,Z5108,Z1350,Z1350⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5736,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u64 Z3169 64),Z6754,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4446,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1494 93),Z5266,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2492 49),Z5994,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3464,Z6972,Z3464,Z3464⟩⟩,⟨⟨(R Z932 u84 84),Z4668,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5385 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2649 u60 60),Z6212,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3763,Z7643,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,(R Z4840 u72 72),Z1201,Z1201⟩,⟨(R u104 (R u103 Z2057 103) 104),(R Z5583 u120 120),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2979,Z6550,Z2979,Z2979⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4294 u20 20) u84 84),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1383,Z5141,Z1383,Z1383⟩,⟨(R u109 Z2317 109),Z5773,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,Z6801,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4498 u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),(R Z5309 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2517 113),Z6046,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3536,Z7158,Z3536,Z3536⟩⟩,⟨⟨Z988,Z4704,Z988,Z988⟩,⟨Z1765,(R (R (R Z5413 u20 20) u84 84) u120 120),Z1765,Z1765⟩,⟨Z2731,Z6270,Z2731,Z2731⟩,⟨Z3825,Z7682,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,Z7785,(R u65 Z27 65)⟩,⟨Z1121,(R (R (R Z4768 u20 20) u72 72) u84 84),Z1121,Z1121⟩,⟨(R u44 Z1838 44),Z5474,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2786 u120 120),Z6412,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4186,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R Z4875 u72 72),Z1254,Z1254⟩,⟨Z2182,(R Z5643 u120 120),Z2182,Z2182⟩,⟨(R u124 Z3030 124),Z6664,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z502,(R Z4355 u120 120),Z502,Z502⟩,⟨Z1412,(R Z5188 u120 120),Z1412,Z1412⟩,⟨(R u109 Z2356 109),(R Z5848 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,Z6844,Z3335,Z3335⟩⟩,⟨⟨(R u80 Z757 80),Z4551,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1568 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),Z6120,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3632,Z7281,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3995 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,(R (R (R Z4797 u20 20) u72 72) u84 84),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5519,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u64 Z2842 64),Z6458,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z291,Z4226,Z291,Z291⟩,⟨Z1329,(R (R Z5078 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2235,Z5708,Z2235,Z2235⟩,⟨(R (R u124 Z3100 124) u128 128),Z6721,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z524,(R Z4407 u120 120),Z524,Z524⟩,⟨(R u29 Z1477 29),Z5225,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2411 109),Z5964,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3399,Z6892,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4615,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1640 80),(R (R (R Z5369 u20 20) u84 84) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2591 49),Z6182,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3675,Z7503,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4034 u72 72) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1180,(R Z4819 u72 72),Z1180,Z1180⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5558,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u113 Z2939 113),Z6510,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4265 u20 20) u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1356,Z5114,Z1356,Z1356⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5741,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z3205 u128 128),Z6760,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u12 Z573 12),Z4466,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1498 93),(R Z5273 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2499 49),Z6010,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3489,Z6987,Z3489,Z3489⟩⟩,⟨⟨(R Z957 u20 20),Z4676,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1736,(R (R Z5397 u20 20) u84 84),Z1736,Z1736⟩,⟨(R (R Z2653 u20 20) u60 60),Z6220,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3793,Z7649,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1209,(R Z4849 u72 72),Z1209,Z1209⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R Z5604 u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R u124 Z2986 124),Z6560,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4300 u20 20) u84 84) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5147,Z1388,Z1388⟩,⟨(R u109 Z2321 109),Z5782,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3272 64),Z6819,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4510,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1530 93),(R (R Z5317 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2522,Z6055,Z2522,Z2522⟩,⟨Z3547,Z7177,Z3547,Z3547⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4715 u120 120),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1789,Z5422,Z1789,Z1789⟩,⟨Z2750,Z6282,Z2750,Z2750⟩,⟨Z3843,Z7694,Z3843,Z3843⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3853,Z7724,(R u1 Z11 1)⟩,⟨Z1091,Z4731,Z1091,Z1091⟩,⟨Z1815,Z5437,Z1815,Z1815⟩,⟨Z2769,Z6358,Z2769,Z2769⟩⟩,⟨⟨(R Z164 u20 20),Z4151,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1217,(R Z4858 u72 72),Z1217,Z1217⟩,⟨(R u109 Z2122 109),Z5611,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,Z6582,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4312 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,Z5159,Z1400,Z1400⟩,⟨(R u109 Z2326 109),(R Z5798 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3280 64),Z6826,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4526,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1535 93),(R (R Z5326 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2527 49),Z6068,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3572,Z7216,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3935,Z7835,(R u65 Z32 65)⟩,⟨Z1133,(R Z4782 u72 72),Z1133,Z1133⟩,⟨(R u104 Z1850 104),(R Z5490 u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2810 u39 39),Z6430,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z255,Z4199,Z255,Z255⟩,⟨(R u93 Z1287 93),(R (R Z4890 u72 72) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,(R Z5659 u120 120),Z2187,Z2187⟩,⟨(R u124 Z3035 124),Z6678,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4374,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1425 12),(R (R Z5199 u20 20) u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2362 109),(R Z5858 u120 120),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3357,Z6852,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z813 80),Z4567,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1583 93),(R (R Z5353 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2574,Z6134,Z2574,Z2574⟩,⟨Z3641,Z7334,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4006 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1160,(R Z4804 u72 72),Z1160,Z1160⟩,⟨(R Z1946 u40 40),(R Z5528 u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u64 Z2851 64),Z6476,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4238 u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1337,(R (R Z5086 u20 20) u84 84),Z1337,Z1337⟩,⟨(R Z2240 u108 108),Z5719,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6738,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z554,Z4426,Z554,Z554⟩,⟨(R u93 Z1487 93),Z5241,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5980,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3454,Z6907,Z3454,Z3454⟩⟩,⟨⟨(R Z905 u20 20),Z4652,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5376 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),Z6191,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3729,Z7510,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4047 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,(R Z4828 u72 72),Z1193,Z1193⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5572,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2969 u60 60),Z6520,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4276 u20 20) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1362,Z5121,Z1362,Z1362⟩,⟨(R u45 Z2304 45),(R Z5748 u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3211,Z6768,Z3211,Z3211⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4475,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1503 29),Z5283,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),Z6020,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,Z7037,Z3498,Z3498⟩⟩,⟨⟨Z979,Z4687,Z979,Z979⟩,⟨Z1755,(R (R Z5403 u20 20) u84 84),Z1755,Z1755⟩,⟨Z2681,Z6246,Z2681,Z2681⟩,⟨Z3810,Z7657,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,Z7737,(R u65 Z20 65)⟩,⟨Z1107,(R Z4755 u72 72),Z1107,Z1107⟩,⟨Z1822,Z5454,Z1822,Z1822⟩,⟨Z2779,Z6378,Z2779,Z2779⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4163,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1227 u20 20),(R (R Z4864 u72 72) u120 120),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u44 Z2151 44),Z5619,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3021 u60 60),Z6592,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z466,Z4322,Z466,Z466⟩,⟨Z1404,Z5172,Z1404,Z1404⟩,⟨(R u45 Z2333 45),Z5806,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,Z6834,Z3317,Z3317⟩⟩,⟨⟨Z722,(R Z4538 u120 120),Z722,Z722⟩,⟨(R u29 Z1555 29),(R (R Z5335 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),Z6086,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3595,Z7245,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3983 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,(R (R (R Z4786 u20 20) u72 72) u84 84),Z1140,Z1140⟩,⟨(R u104 Z1857 104),(R Z5499 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u103 Z2829 103),Z6438,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z263,Z4207,Z263,Z263⟩,⟨Z1307,(R Z4903 u72 72),Z1307,Z1307⟩,⟨(R u44 Z2198 44),Z5693,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3044,Z6692,Z3044,Z3044⟩⟩,⟨⟨(R Z511 u76 76),Z4382,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u124 Z1452 124),(R (R (R Z5204 u20 20) u84 84) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2383 45),Z5868,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3375,Z6870,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4587,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5361 u20 20) u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2578 49),Z6154,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3647,Z7357,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4011 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1170,(R (R Z4809 u72 72) u120 120),Z1170,Z1170⟩,⟨(R u104 Z1951 104),Z5544,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2863 u40 40),Z6484,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z300,Z4250,Z300,Z300⟩,⟨Z1347,Z5096,Z1347,Z1347⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5732,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6751,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z559 u76 76),Z4434,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1491 93),Z5253,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5988,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3460,Z6922,Z3460,Z3460⟩⟩,⟨⟨Z927,(R Z4660 u120 120),Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5381 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),Z6198,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3738,Z7568,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4130,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1198,(R Z4836 u72 72),Z1198,Z1198⟩,⟨(R u103 Z2021 103),Z5579,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2975 124),Z6536,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z365,(R (R Z4288 u20 20) u84 84),Z365,Z365⟩,⟨Z1380,Z5126,Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z5759,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3259 u128 128),Z6796,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4487,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1507 29),(R Z5299 u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),Z6034,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,Z7057,Z3506,Z3506⟩⟩,⟨⟨(R Z984 u84 84),(R Z4694 u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1761,(R (R (R Z5408 u20 20) u84 84) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2714 113),Z6256,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3818,Z7675,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,Z7761,(R u65 Z24 65)⟩,⟨Z1117,(R Z4761 u72 72),Z1117,Z1117⟩,⟨(R u44 Z1832 44),Z5464,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2783 u120 120),Z6404,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4175 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4871 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2171,Z5636,Z2171,Z2171⟩,⟨(R u124 Z3026 124),Z6656,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z478,Z4336,Z478,Z478⟩,⟨Z1409,Z5177,Z1409,Z1409⟩,⟨(R u45 Z2337 45),(R Z5839 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,Z6839,Z3325,Z3325⟩⟩,⟨⟨(R Z748 u16 16),Z4547,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5342 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),Z6106,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,Z7263,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3991 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1145,(R (R (R Z4793 u20 20) u72 72) u84 84),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5511,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2833 103),Z6452,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z281,Z4215,Z281,Z281⟩,⟨Z1322,Z5072,Z1322,Z1322⟩,⟨Z2229,Z5700,Z2229,Z2229⟩,⟨(R u124 Z3087 124),Z6717,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4394,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1472 29),Z5216,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2395 45),Z5958,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3392,Z6875,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4600,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1624 64),(R (R Z5366 u20 20) u84 84),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2588 49),Z6171,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3671,Z7489,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4027 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1177,(R Z4814 u72 72),Z1177,Z1177⟩,⟨(R u104 Z1966 104),Z5550,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2928 113),Z6496,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4258 u20 20) u84 84),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1353,Z5109,Z1353,Z1353⟩,⟨(R u44 Z2253 44),Z5737,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3183,Z6755,Z3183,Z3183⟩⟩,⟨⟨(R Z563 u76 76),Z4450,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1495 93),Z5268,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2493 49),Z5996,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3465,Z6973,Z3465,Z3465⟩⟩,⟨⟨(R Z933 u84 84),Z4670,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1712,(R (R (R Z5386 u20 20) u84 84) u120 120),Z1712,Z1712⟩,⟨(R (R Z2650 u20 20) u60 60),Z6214,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3765,Z7646,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,(R Z4842 u72 72),Z1203,Z1203⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5586,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u124 Z2983 124),Z6552,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z406,(R (R Z4295 u20 20) u84 84),Z406,Z406⟩,⟨Z1384,Z5142,Z1384,Z1384⟩,⟨(R u109 Z2318 109),(R Z5775 u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3266 64),Z6802,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4499 u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z5312,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),Z6050,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,Z7165,Z3540,Z3540⟩⟩,⟨⟨Z1042,Z4706,Z1042,Z1042⟩,⟨(R Z1786 u39 39),(R (R (R Z5414 u20 20) u84 84) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2734,Z6272,Z2734,Z2734⟩,⟨Z3829,Z7688,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,Z7789,(R u65 Z28 65)⟩,⟨Z1122,(R Z4772 u72 72),Z1122,Z1122⟩,⟨(R Z1841 u40 40),Z5475,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2787,Z6414,Z2787,Z2787⟩⟩,⟨⟨Z244,Z4187,Z244,Z244⟩,⟨(R u29 Z1255 29),(R Z4884 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2183 u108 108),(R Z5648 u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3031 124),Z6666,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z503,(R Z4356 u120 120),Z503,Z503⟩,⟨Z1413,(R Z5189 u120 120),Z1413,Z1413⟩,⟨(R u109 Z2358 109),(R Z5849 u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3337,Z6845,Z3337,Z3337⟩⟩,⟨⟨(R u80 Z758 80),Z4554,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z5348 u20 20) u84 84) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2555 113),Z6122,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3633,Z7285,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3998 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1149,(R (R (R Z4798 u20 20) u72 72) u84 84),Z1149,Z1149⟩,⟨(R u109 Z1917 109),Z5520,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2844,Z6460,Z2844,Z2844⟩⟩,⟨⟨Z292,Z4227,Z292,Z292⟩,⟨Z1330,(R (R Z5081 u20 20) u84 84),Z1330,Z1330⟩,⟨(R Z2236 u108 108),Z5710,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6722,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨Z525,Z4414,Z525,Z525⟩,⟨(R u29 Z1483 29),Z5229,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5966,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3401,Z6901,Z3401,Z3401⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4618,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1644 80),(R (R Z5371 u20 20) u84 84),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2602 113),Z6184,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3679,Z7506,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4035 u72 72) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1181,(R Z4820 u72 72),Z1181,Z1181⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5567,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2942,Z6512,Z2942,Z2942⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4266 u20 20) u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1357,Z5116,Z1357,Z1357⟩,⟨(R (R u44 Z2263 44) u60 60),Z5742,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R Z3206 u128 128),Z6761,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4467,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1499 93),Z5275,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z6012,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,Z6989,Z3491,Z3491⟩⟩,⟨⟨(R Z958 u20 20),(R Z4678 u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1737,(R (R Z5398 u20 20) u84 84),Z1737,Z1737⟩,⟨(R (R Z2654 u20 20) u60 60),Z6226,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3794,Z7650,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z139,Z4143,Z139,Z139⟩,⟨Z1210,(R Z4850 u72 72),Z1210,Z1210⟩,⟨(R u109 Z2110 109),Z5606,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2987 124),Z6562,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4306 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,Z5148,Z1391,Z1391⟩,⟨(R u109 Z2322 109),(R Z5784 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3273 64),Z6820,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4514,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),Z6056,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3563,Z7182,Z3563,Z3563⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4716 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),Z5424,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2754,Z6284,Z2754,Z2754⟩,⟨Z3845,Z7699,Z3845,Z3845⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3854,Z7725,(R u1 Z14 1)⟩,⟨Z1095,Z4732,Z1095,Z1095⟩,⟨Z1818,(R Z5439 u120 120),Z1818,Z1818⟩,⟨Z2770,Z6362,Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4155,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1221,(R Z4859 u72 72),Z1221,Z1221⟩,⟨Z2133,(R Z5613 u120 120),Z2133,Z2133⟩,⟨Z2997,Z6584,Z2997,Z2997⟩⟩,⟨⟨Z455,Z4314,Z455,Z455⟩,⟨Z1401,(R Z5161 u120 120),Z1401,Z1401⟩,⟨(R u109 Z2328 109),Z5800,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3284 64),Z6827,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4527,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1536 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2528 49),Z6078,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3575,Z7229,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3978 u72 72),Z7844,(R u65 Z34 65)⟩,⟨Z1134,(R Z4783 u72 72),Z1134,Z1134⟩,⟨(R u104 Z1851 104),Z5493,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2813 u39 39),Z6432,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z258,Z4202,Z258,Z258⟩,⟨(R u93 Z1292 93),(R (R Z4894 u72 72) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2188 u108 108),Z5666,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3037,Z6680,Z3037,Z3037⟩⟩,⟨⟨(R Z508 u76 76),Z4378,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1440,(R (R Z5201 u20 20) u84 84),Z1440,Z1440⟩,⟨(R u109 Z2363 109),(R Z5859 u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3359,Z6853,Z3359,Z3359⟩⟩,⟨⟨(R u80 Z819 80),(R Z4574 u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1590 93),(R (R Z5354 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,Z6136,Z2575,Z2575⟩,⟨Z3642,Z7337,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4007 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1161,(R Z4806 u72 72),Z1161,Z1161⟩,⟨(R Z1947 u40 40),Z5532,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2853,Z6478,Z2853,Z2853⟩⟩,⟨⟨(R Z297 u72 72),(R Z4239 u120 120),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1341,(R (R Z5087 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2241,(R Z5721 u120 120),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6739,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z555,Z4427,Z555,Z555⟩,⟨(R u93 Z1488 93),(R Z5243 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),Z5982,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3455,Z6911,Z3455,Z3455⟩⟩,⟨⟨(R Z906 u20 20),Z4656,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5377 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),Z6192,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3733,Z7537,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4122,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1195,(R Z4829 u72 72),Z1195,Z1195⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5573 u120 120),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R Z2970 u60 60),Z6524,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z354,(R (R Z4278 u20 20) u84 84),Z354,Z354⟩,⟨Z1368,Z5122,Z1368,Z1368⟩,⟨(R u45 Z2306 45),(R Z5749 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3216 64),Z6774,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4478,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1504 29),Z5284,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),Z6022,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,Z7041,Z3500,Z3500⟩⟩,⟨⟨Z980,Z4688,Z980,Z980⟩,⟨Z1756,(R (R (R Z5404 u20 20) u84 84) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2682 49),Z6250,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3811,Z7658,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,Z7739,(R u65 Z21 65)⟩,⟨Z1108,(R Z4756 u72 72),Z1108,Z1108⟩,⟨(R u44 Z1826 44),Z5457,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2780,Z6382,Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4166,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1229,(R Z4866 u72 72),Z1229,Z1229⟩,⟨(R u44 Z2152 44),Z5624,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3022 u60 60),Z6594,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u12 Z471 12),Z4327,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1406,Z5173,Z1406,Z1406⟩,⟨(R u45 Z2334 45),(R Z5812 u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,Z6835,Z3318,Z3318⟩⟩,⟨⟨Z724,(R Z4539 u120 120),Z724,Z724⟩,⟨(R u29 Z1556 29),(R (R (R Z5336 u20 20) u84 84) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),Z6090,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,Z7246,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3986 u20 20) u72 72) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,(R (R (R Z4787 u20 20) u72 72) u84 84),Z1142,Z1142⟩,⟨Z1860,(R Z5504 u120 120),Z1860,Z1860⟩,⟨(R u103 Z2830 103),Z6440,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z267,Z4210,Z267,Z267⟩,⟨Z1315,Z5067,Z1315,Z1315⟩,⟨(R u44 Z2199 44),(R Z5694 u120 120),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3051,Z6696,Z3051,Z3051⟩⟩,⟨⟨Z512,Z4383,Z512,Z512⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z5206 u20 20) u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2385 45),(R Z5871 u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3382,Z6871,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4594,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1594 93),(R (R Z5362 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2579 49),Z6156,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3649,Z7360,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4012 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1172,(R Z4811 u72 72),Z1172,Z1172⟩,⟨(R u104 Z1961 104),Z5545,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u49 Z2895 49),Z6486,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z303,Z4251,Z303,Z303⟩,⟨Z1348,(R Z5098 u120 120),Z1348,Z1348⟩,⟨(R u44 Z2247 44),Z5733,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6752,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z560 u76 76),Z4435,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1492 93),Z5258,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5990,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3462,Z6927,Z3462,Z3462⟩⟩,⟨⟨(R Z930 u84 84),Z4666,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5383 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),Z6200,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3741,Z7618,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4131,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,(R Z4837 u72 72),Z1199,Z1199⟩,⟨(R u103 Z2022 103),Z5580,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2976 124),Z6546,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4292 u20 20) u84 84),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1381,Z5131,Z1381,Z1381⟩,⟨(R u109 Z2315 109),Z5760,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3260 u128 128),Z6797,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4490,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1508 29),Z5302,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),Z6035,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3528,Z7083,Z3528,Z3528⟩⟩,⟨⟨(R Z985 u84 84),(R Z4696 u120 120),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1762,(R (R Z5410 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u113 Z2719 113),Z6258,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3823,Z7678,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,Z7782,(R u65 Z25 65)⟩,⟨Z1118,(R Z4766 u72 72),Z1118,Z1118⟩,⟨(R u44 Z1833 44),Z5466,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2784 u120 120),Z6408,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4182,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z4872 u72 72) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2179,(R Z5639 u120 120),Z2179,Z2179⟩,⟨(R u124 Z3028 124),Z6658,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z492,Z4342,Z492,Z492⟩,⟨Z1410,(R Z5179 u120 120),Z1410,Z1410⟩,⟨(R u45 Z2338 45),Z5841,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3327,Z6842,Z3327,Z3327⟩⟩,⟨⟨(R u80 Z755 80),Z4548,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1566 29),(R (R Z5343 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2552 113),Z6114,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3617,Z7278,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3992 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1146,(R (R (R Z4794 u20 20) u72 72) u84 84),Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z5515,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2835 u120 120),Z6454,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z283,Z4218,Z283,Z283⟩,⟨Z1327,(R (R Z5073 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2230,Z5701,Z2230,Z2230⟩,⟨(R u124 Z3093 124),Z6719,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4402,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1473 29),(R Z5218 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2398 45),Z5960,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3393,Z6876,Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4604,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),(R (R Z5367 u20 20) u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2589 49),Z6172,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3672,Z7501,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4030 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1178,(R Z4816 u72 72),Z1178,Z1178⟩,⟨Z1969,Z5553,Z1969,Z1969⟩,⟨(R u113 Z2933 113),Z6498,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4260 u20 20) u84 84),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1354,(R Z5111 u120 120),Z1354,Z1354⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5738,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3201,Z6758,Z3201,Z3201⟩⟩,⟨⟨(R u12 Z567 12),(R Z4454 u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1496 93),Z5270,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2496 49),Z6006,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3467,Z6976,Z3467,Z3467⟩⟩,⟨⟨Z934,Z4671,Z934,Z934⟩,⟨Z1723,(R (R Z5388 u20 20) u84 84),Z1723,Z1723⟩,⟨(R Z2651 u20 20),Z6216,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3767,Z7647,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1204,(R Z4847 u72 72),Z1204,Z1204⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5598,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u124 Z2984 124),Z6554,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4296 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,(R Z5144 u120 120),Z1385,Z1385⟩,⟨(R u109 Z2319 109),Z5778,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3267 64),Z6806,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4506,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5313 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),Z6052,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3542,Z7175,Z3542,Z3542⟩⟩,⟨⟨(R u29 Z1044 29),Z4708,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1787 u39 39),(R (R Z5417 u20 20) u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2748,Z6274,Z2748,Z2748⟩,⟨Z3830,Z7692,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3887,Z7792,(R u65 Z29 65)⟩,⟨Z1124,(R Z4774 u72 72),Z1124,Z1124⟩,⟨(R u104 Z1845 104),(R Z5477 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2791,Z6416,Z2791,Z2791⟩⟩,⟨⟨Z247,(R (R Z4190 u20 20) u84 84),Z247,Z247⟩,⟨(R u29 Z1261 29),(R (R Z4885 u72 72) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2184 u108 108),(R Z5649 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3032 124),Z6668,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z504,Z4362,Z504,Z504⟩,⟨Z1414,Z5192,Z1414,Z1414⟩,⟨(R u109 Z2359 109),Z5852,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3351,Z6846,Z3351,Z3351⟩⟩,⟨⟨Z776,Z4555,Z776,Z776⟩,⟨(R u93 Z1580 93),(R (R Z5350 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2556 113),Z6124,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3635,Z7308,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3999 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1154,(R Z4800 u72 72),Z1154,Z1154⟩,⟨Z1924,Z5522,Z1924,Z1924⟩,⟨(R u64 Z2845 64),Z6470,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z293,Z4230,Z293,Z293⟩,⟨Z1332,(R (R Z5082 u20 20) u84 84),Z1332,Z1332⟩,⟨(R Z2237 u108 108),Z5711,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6729,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z531,Z4415,Z531,Z531⟩,⟨(R u93 Z1484 93),Z5230,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),Z5968,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3434,Z6903,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4619,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1646 80),(R (R Z5372 u20 20) u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2603 113),Z6186,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3718,Z7507,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4042 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,(R Z4824 u72 72),Z1187,Z1187⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5568 u120 120),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2946,Z6514,Z2946,Z2946⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4270 u20 20) u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1358,Z5117,Z1358,Z1358⟩,⟨(R u45 Z2299 45),(R Z5743 u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3207 u128 128),Z6762,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4470,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨Z1500,Z5276,Z1500,Z1500⟩,⟨(R u113 Z2506 113),Z6014,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3493,Z6992,Z3493,Z3493⟩⟩,⟨⟨(R Z959 u20 20),(R Z4679 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1749,(R (R (R Z5399 u20 20) u84 84) u120 120),Z1749,Z1749⟩,⟨(R u124 Z2662 124),Z6228,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3795,Z7654,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,⟨Z1211,(R Z4852 u72 72),Z1211,Z1211⟩,⟨(R u109 Z2115 109),Z5607,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2988 124),Z6564,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4308 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z5150,Z1394,Z1394⟩,⟨(R u109 Z2323 109),(R Z5785 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3274 64),Z6823,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4515,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),Z6058,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3564,Z7185,Z3564,Z3564⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4718 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),Z5425,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2756,Z6350,Z2756,Z2756⟩,⟨Z3847,Z7700,Z3847,Z3847⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28343 ok28343)
