import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s37452 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 6789194534027151147028) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1080969471201902627) (lf 31338833158153) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 7379562415175108132908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510321749) (lf 123153356161102) (lf 6510321749) (lf 6510321749))) (node (node (lf 4899282953) (lf 3293511) (lf 8560172045895129923620) (lf 4899282953)) (node (lf 97318524510375) (lf 123158389522528) (lf 97318524510375) (lf 97318524510375)) (node (lf 7969930299079227113608) (lf 8855337970971087274030) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 7674512142180183867400) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 3473779) (lf 8707800052675719594040) (lf 10134659219)) (node (lf 101716973625493) (lf 864776895597117468) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 9298122882434240004148) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 6789041407241773760524) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12684861589) (lf 783720904101576748) (lf 12684861589) (lf 12684861589)) (node (lf 352283) (lf 1008906378532012072) (lf 352283) (lf 352283)) (node (lf 47834326425623) (lf 8855392024062220468288) (lf 47834326425623) (lf 47834326425623)) (node (lf 1761463) (lf 7969885229540465754124) (lf 1761463) (lf 1761463)))) (node (node (node (lf 1089541) (lf 3424553) (lf 6125057705276382412822) (lf 1089541)) (node (lf 15772000427) (lf 1008916274136809539) (lf 15772000427) (lf 15772000427)) (node (lf 963880284776317062) (lf 7896125292435443646508) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 14832803997) (lf 1008923972329013334) (lf 14832803997) (lf 14832803997))) (node (node (lf 909820592747806859) (lf 3440975) (lf 7231916401692590342182) (lf 909820592747806859)) (node (lf 62125695688745) (lf 783712100156768284) (lf 62125695688745) (lf 62125695688745)) (node (lf 59928820162573) (lf 8265105211006091182126) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487820840) (lf 7305649318299359805448) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 117108525670547) (lf 3244417) (lf 9002983994349209714758) (lf 117108525670547)) (node (lf 11437233557518980268054) (lf 7896125283639350624284) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 5839167571) (lf 8855337975369133785142) (lf 5839167571) (lf 5839167571)) (node (lf 7584161873) (lf 8559955859918876213260) (lf 7584161873) (lf 7584161873))) (node (node (lf 1400995) (lf 94568939716652) (lf 1400995) (lf 1400995)) (node (lf 8389107757) (lf 1008916274136809512) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 918844283200045128) (lf 1777753) (lf 1777753)) (node (lf 114852565098911132447113276) (lf 6789077437138304417806) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 7969822184643240591382) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 112158239719491) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745221) (lf 9298122878036193493036) (lf 57730333745221) (lf 57730333745221)) (node (lf 123709823844560) (lf 936838890701586468) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 918820095354028164) (lf 3490135) (lf 7305739412282139934768) (lf 918820095354028164)) (node (lf 131953275027628) (lf 7822194192156302082076) (lf 131953275027628) (lf 131953275027628)) (node (lf 114912724033677) (lf 7379562419573154644020) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925323) (lf 7674638242969750470664) (lf 1925323) (lf 1925323))) (node (node (lf 12282159251) (lf 85767142006812) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 963856090218020892) (lf 66524279136309) (lf 66524279136309)) (node (lf 64327135043605) (lf 9298113876334496874550) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007283) (lf 7969732107153134878732) (lf 2007283) (lf 2007283))) (node (node (lf 1026919682631049378) (lf 864790088998453300) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581121) (lf 1080981565829988392) (lf 1581121) (lf 1581121)) (node (lf 6510288969) (lf 9298167929425630068808) (lf 6510288969) (lf 6510288969)) (node (lf 8120967233) (lf 7674638246268285353998) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 7305703376888051138596) (lf 9597689991)) (node (lf 6936768500368374268044) (lf 1008922871206674499) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035271) (lf 7822239238048180518958) (lf 128107132035271) (lf 128107132035271)) (node (lf 1597603) (lf 8559919828922833928200) (lf 1597603) (lf 1597603))) (node (node (lf 3288457229) (lf 3162467) (lf 8560262124484747264048) (lf 3288457229)) (node (lf 64324987412517) (lf 7527082315773431414812) (lf 64324987412517) (lf 64324987412517)) (node (lf 100948774286038799349235726) (lf 8265060178308352278580) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873101) (lf 7674737322161552801800) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5973155849) (lf 107213926793256) (lf 5973155849) (lf 5973155849)) (node (lf 105565532897460) (lf 1135001672419213352) (lf 105565532897460) (lf 105565532897460)) (node (lf 134704738771093) (lf 9298059838636526469184) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576213) (lf 8560081960708442816524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 95668720124038) (lf 100063611740214) (lf 95668720124038) (lf 95668720124038)) (node (lf 1613893) (lf 783720901215895596) (lf 1613893) (lf 1613893)) (node (lf 1007709) (lf 963882478497087564) (lf 1007709) (lf 1007709)) (node (lf 3547567) (lf 7969669061156398088212) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 9002803822876323872788) (lf 1335429)) (node (lf 57728186064937) (lf 105564055994432) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 6241820749) (lf 138546787582030) (lf 6241820749) (lf 6241820749))) (node (node (lf 109960357789828) (lf 3424585) (lf 8560181053094384680996) (lf 109960357789828)) (node (lf 11879702695) (lf 1135030264486920288) (lf 11879702695) (lf 11879702695)) (node (lf 8560262142083443753096) (lf 7896125293534955274286) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 9002677715489687502856) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161207443) (lf 3424633) (lf 8707908139066776682552) (lf 14161207443)) (node (lf 134702322458773) (lf 8855301932278463594524) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583965257) (lf 1080962874669400116) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007367613317292) (lf 7969633027961332547596) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 990895282651824268) (lf 864785690951942188) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1548459) (lf 900825483422728232) (lf 1548459) (lf 1548459)) (node (lf 12617996333166656897046) (lf 8855401031261475225664) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 8121131065) (lf 8560226075896518934540) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 7305649325995941199894) (lf 1409392645)) (node (lf 1417261) (lf 109964249989192) (lf 1417261) (lf 1417261)) (node (lf 48933166964805) (lf 9298077842039919706156) (lf 48933166964805) (lf 48933166964805)) (node (lf 9298167940976408625308) (lf 1135024762164019286) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 3020136461) (lf 3178833) (lf 8707655927592038826022) (lf 3020136461)) (node (lf 4362477613) (lf 954848888546983964) (lf 4362477613) (lf 4362477613)) (node (lf 100344827885064449117683724) (lf 8855446057362144362542) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205353373736) (lf 9002749773083725561864) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 117110136348821) (lf 774708756574732316) (lf 9003056061838852423768) (lf 117110136348821)) (node (lf 12416639155) (lf 9298077833243826683932) (lf 12416639155) (lf 12416639155)) (node (lf 14430150867) (lf 8265060179407863906358) (lf 14430150867) (lf 14430150867)) (node (lf 16175177961) (lf 6124994649384040972300) (lf 16175177961) (lf 16175177961))) (node (node (lf 55528894308389) (lf 878307492130979886) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559197) (lf 1080976068271767592) (lf 12953559197) (lf 12953559197)) (node (lf 5973401685) (lf 109959216480328) (lf 5973401685) (lf 5973401685)) (node (lf 139104597409980) (lf 7231862345302922264590) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 8707908120375079010326) (lf 7231862348606289805445)) (node (lf 130304007577771) (lf 117653516173379) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852041) (lf 1080958476622889004) (lf 48933703852041) (lf 48933703852041)) (node (lf 827427) (lf 972874284790382640) (lf 827427) (lf 827427))) (node (node (lf 1171471) (lf 3391835) (lf 8707691961886615994416) (lf 1171471)) (node (lf 1466419) (lf 774704905868115996) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 7896071253637961613364) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 9002803816279254106120) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14429642887) (lf 1008895937198424092) (lf 14429642887) (lf 14429642887)) (node (lf 3825655849) (lf 9298167905236374257692) (lf 3825655849) (lf 3825655849)) (node (lf 102762974708232082422267924) (lf 1008906380142968886) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1990835) (lf 6494001588452941152268) (lf 1990835) (lf 1990835))) (node (node (lf 1368103) (lf 954862082686738484) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 123153356161064) (lf 12953559225) (lf 12953559225)) (node (lf 123709622509781) (lf 963882476215320652) (lf 123709622509781) (lf 123709622509781)) (node (lf 1729450434148171840) (lf 9002803819577788989454) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 8707655926492527198244) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 116556286296131) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 7379562416274619760686) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 6789041405042750504968) (lf 7852597349) (lf 7852597349))) (node (node (lf 5436219407) (lf 3211625) (lf 7305793459875714990136) (lf 5436219407)) (node (lf 93091568025198314593337380) (lf 810733702887145500) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 954862082686828596) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 7969930263337716285448) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1261056277933637640) (lf 107215269134376) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12886417590) (lf 963865983540641832) (lf 12886417590) (lf 12886417590)) (node (lf 134704470204565) (lf 8265060184905422045248) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461493) (lf 7305739392490930634764) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31338833174565) (lf 918839882200670272) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 8264952087519248678956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778267) (lf 1080976068808933452) (lf 778267) (lf 778267)) (node (lf 3375377) (lf 6789140490831622602772) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 9002839851673342902292) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 1135012667535679552) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 98531217821735768226848834) (lf 7527172396562072010796) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6241755165) (lf 9298122900026426048596) (lf 6241755165) (lf 6241755165))) (node (node (lf 1006739467) (lf 3375437) (lf 8560226089090658467876) (lf 1006739467)) (node (lf 792729753094504590) (lf 131954482544752) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 15772262603) (lf 9298077843139431333934) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 7674521149379438624776) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946329107) (lf 3219847) (lf 7969930296323065118788) (lf 1946329107)) (node (lf 9002839869819446395028) (lf 7822320292945868685340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178579145) (lf 864791189248278582) (lf 132505178579145) (lf 132505178579145)) (node (lf 1925295) (lf 5534689831825006821388) (lf 1925295) (lf 1925295))) (node (node (lf 1843357) (lf 918828892922937388) (lf 1843357) (lf 1843357)) (node (lf 4362575925) (lf 963875879145439272) (lf 4362575925) (lf 4362575925)) (node (lf 14564384967) (lf 1008911877701107776) (lf 14564384967) (lf 14564384967)) (node (lf 8120901689) (lf 8707836057283482812428) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 4630683653) (lf 3522861) (lf 8707601875600417259542) (lf 4630683653)) (node (lf 59926403964965) (lf 112163272900684) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874311) (lf 1135001672419491884) (lf 57729796874311) (lf 57729796874311)) (node (lf 1843297) (lf 1135039055815180400) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049483) (lf 3424597) (lf 8560118003799113007142) (lf 95118293049483)) (node (lf 7583703081) (lf 1134992876326158364) (lf 7583703081) (lf 7583703081)) (node (lf 114912724082885) (lf 9298239972726016966702) (lf 114912724082885) (lf 114912724082885)) (node (lf 131957033566408) (lf 7674593206973476683784) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 954862087519248530) (lf 810733699330375708) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 100617327796375) (lf 85769960669212) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309182611) (lf 954863182198456374) (lf 16309182611) (lf 16309182611)) (node (lf 16175145137) (lf 7969669056758351577100) (lf 16175145137) (lf 16175145137))) (node (node (lf 88255274414894044227608610) (lf 1008901984982138926) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980091061) (lf 131948912164904) (lf 16980091061) (lf 16980091061)) (node (lf 66526426882121) (lf 954873080219074632) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389599345) (lf 8560027918612425900046) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 7305658340891777351716) (lf 2617319431)) (node (lf 103915728511141) (lf 131954482479182) (lf 103915728511141) (lf 103915728511141)) (node (lf 99135754491495030974873608) (lf 7379508373079091216430) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1990885) (lf 5534653800828964536328) (lf 1990885) (lf 1990885))) (node (node (lf 5301723143) (lf 3318163) (lf 7969876242132420296752) (lf 5301723143)) (node (lf 12282405043) (lf 7379481341585722294300) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 9298023803242437673012) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 7969822176946659196936) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3825393685) (lf 1080949679992627228) (lf 3825393685) (lf 3825393685)) (node (lf 4362543157) (lf 783720896249823272) (lf 4362543157) (lf 4362543157)) (node (lf 134704738771155) (lf 1135007169977974838) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867093) (lf 7969741114352389636108) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30239724199943) (lf 1080962874132160564) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 138546787581992) (lf 565315) (lf 565315)) (node (lf 1008925627905638600) (lf 1135019264605536332) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195139) (lf 7969822180245194080270) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 7674674287159932289060) (lf 13355901063)) (node (lf 25841409253391) (lf 117655797940291) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906181) (lf 7896071250339426730030) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 8707502788712033533960) (lf 7315693637) (lf 7315693637))) (node (node (lf 5436219401) (lf 3342697) (lf 8707746009480191049784) (lf 5436219401)) (node (lf 101716973740181) (lf 7527091322972686172188) (lf 101716973740181) (lf 101716973740181)) (node (lf 5436465229) (lf 1135006070466002996) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091597) (lf 8560262102494514708488) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 221195) (lf 123151745089571) (lf 221195) (lf 221195)) (node (lf 499755) (lf 1135002771930857512) (lf 499755) (lf 499755)) (node (lf 9002984002601856041108) (lf 954868679756595264) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513980596) (lf 8707691942095406694412) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 26940786663433) (lf 107215269249088) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 7084369473998944649260) (lf 125907840344261) (lf 125907840344261)) (node (lf 1007691) (lf 1080980466318344270) (lf 1007691) (lf 1007691)) (node (lf 3490065) (lf 7969732111551181389844) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597579) (lf 3211559) (lf 8707800032884510294036) (lf 1597579)) (node (lf 3020251147) (lf 109956397858883) (lf 3020251147) (lf 3020251147)) (node (lf 118210990497927) (lf 900814491527741484) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980386013) (lf 1080980466855444564) (lf 16980386013) (lf 16980386013))) (node (node (lf 13624254603) (lf 3490125) (lf 8707836070477622345764) (lf 13624254603)) (node (lf 3288719405) (lf 138549404860536) (lf 3288719405) (lf 3288719405)) (node (lf 44535388921925) (lf 8265096203806836424750) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642281) (lf 6125057697579801018376) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5704425477) (lf 3506557) (lf 7969930297422576746566) (lf 5704425477)) (node (lf 31339772698647) (lf 900805695434719260) (lf 31339772698647) (lf 31339772698647)) (node (lf 131955422757064) (lf 864791192066850870) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129722695761) (lf 7231790286609372577804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 303139) (lf 1008900885470511148) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 1135012667535654952) (lf 4094074925) (lf 4094074925)) (node (lf 118211661586583) (lf 1135012667536113728) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007731) (lf 9003074034455920082956) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 8560081966206000955414) (lf 11074084997)) (node (lf 59926403915789) (lf 1008918473160097859) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 9298113870836938735660) (lf 57729259986953) (lf 57729259986953)) (node (lf 123709890961617) (lf 792710508485935116) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 112710479093893) (lf 3359063) (lf 8560172046994641551398) (lf 112710479093893)) (node (lf 132504104607919) (lf 7084324429206577840156) (lf 132504104607919) (lf 132504104607919)) (node (lf 112713566560397) (lf 8264961099116549947444) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355992207901063725098) (lf 9002758780282980319240) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 3691175955) (lf 900805692213452828) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 954848890963263516) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 1135007169977630774) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057660081) (lf 6789140486433576091660) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99517413499013) (lf 95665565229102) (lf 99517413499013) (lf 99517413499013)) (node (lf 9298023808193998979228) (lf 1080980466318344232) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510288981) (lf 963880279473832008) (lf 6510288981) (lf 6510288981)) (node (lf 8389533761) (lf 6789149494732342476814) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 4764852231) (lf 3473723) (lf 8707610890496253411364) (lf 4764852231)) (node (lf 130304007577741) (lf 138549404860494) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125765) (lf 810743598491795502) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 6789032397843495747592) (lf 1925315) (lf 1925315))) (node (node (lf 11745222795) (lf 3473761) (lf 8560181059691454447664) (lf 11745222795)) (node (lf 16308953267) (lf 783712105122873372) (lf 16308953267) (lf 16308953267)) (node (lf 44535523106831) (lf 900818889574252596) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016824881924623630630988) (lf 7305793433487435923464) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5973155863) (lf 1134996726765027356) (lf 5973155863) (lf 5973155863)) (node (lf 4362543145) (lf 963864884028997672) (lf 4362543145) (lf 4362543145)) (node (lf 134705007239381) (lf 7896107289032050409536) (lf 134705007239381) (lf 134705007239381)) (node (lf 64328208916533) (lf 7231916387398939181068) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 88859811120682653817520134) (lf 864791194952532022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 7822203208151649861676) (lf 1614019) (lf 1614019)) (node (lf 123159866671304) (lf 954875279242330188) (lf 123159866671304) (lf 123159866671304)) (node (lf 3350935) (lf 6051207677487115059220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3162439) (lf 9002839860469435924516) (lf 73735)) (node (lf 11142049619144025096206) (lf 1080987063388209219) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 119311039013001) (lf 9298023799943902789678) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906709733) (lf 6124985639985762959368) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023082331226120) (lf 3244397) (lf 8560181064089500958776) (lf 1225023082331226120)) (node (lf 134702322573461) (lf 819740902141902876) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223439) (lf 9298113875234985246772) (lf 6510223439) (lf 6510223439)) (node (lf 139104127590573) (lf 5534662810227242549260) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10478164998020038606868) (lf 131952334995496) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 1008905279020367912) (lf 516139) (lf 516139)) (node (lf 48934106587207) (lf 105561169969216) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041811574325428) (lf 7969876222341210996748) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 57727112241161) (lf 963875879145463872) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907571875973) (lf 8264961094718503436332) (lf 125907571875973) (lf 125907571875973)) (node (lf 1810635) (lf 1080981565829988430) (lf 1810635) (lf 1810635)) (node (lf 3375385) (lf 6494001592850987663380) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 1106053) (lf 3375389) (lf 7674638249566820237332) (lf 1106053)) (node (lf 57728185999397) (lf 1080969474624847936) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 7527136367765052981292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510321741) (lf 1135030259721961550) (lf 6510321741) (lf 6510321741))) (node (node (lf 4899282953) (lf 3342663) (lf 8707745998485074772004) (lf 4899282953)) (node (lf 97318524510351) (lf 1135030259721961507) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560226109437932765320) (lf 900815591039369262) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 7969660047360073564168) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 3195253) (lf 9002947957855609290808) (lf 12013707411)) (node (lf 134702591025317) (lf 7822284264148849655836) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 8855446060660679245876) (lf 6510223437) (lf 6510223437)) (node (lf 8855504637150434525356) (lf 7231763265011608305676) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14832345237) (lf 878297596391964716) (lf 14832345237) (lf 14832345237)) (node (lf 1007659) (lf 1080963973643681832) (lf 1007659) (lf 1007659)) (node (lf 52232641372183) (lf 954868682172563520) (lf 52232641372183) (lf 52232641372183)) (node (lf 16242098358) (lf 8560181039900245147660) (lf 16242098358) (lf 16242098358)))) (node (node (node (lf 1409359877) (lf 3457321) (lf 6493992586751244533782) (lf 1409359877)) (node (lf 11745452171) (lf 1080973869248479299) (lf 11745452171) (lf 11745452171)) (node (lf 117661100425350) (lf 8265060173910305767468) (lf 117661100425350) (lf 117661100425350)) (node (lf 16980353229) (lf 9298167937122211463254) (lf 16980353229) (lf 16980353229))) (node (node (lf 1155085) (lf 3457359) (lf 7674638259462424887334) (lf 1155085)) (node (lf 4362477615) (lf 810733698323644444) (lf 4362477615) (lf 4362477615)) (node (lf 59928551661581) (lf 8855401021365870575662) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 7674584199774221926408) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 117110136283283) (lf 89620666974236) (lf 9003056051943247773766) (lf 117110136283283)) (node (lf 11437260579666835849238) (lf 8265060165114212745244) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5704933395) (lf 900819989085880374) (lf 5704933395) (lf 5704933395)) (node (lf 7584161841) (lf 8707529812508821061644) (lf 7584161841) (lf 7584161841))) (node (node (lf 1466531) (lf 94566053601324) (lf 1466531) (lf 1466531)) (node (lf 8389107741) (lf 109959216431144) (lf 8389107741) (lf 8389107741)) (node (lf 53332287348821) (lf 9298077857433082495048) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664527069) (lf 6125057700878335901710) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 8560117995003019984918) (lf 11074183301)) (node (lf 90673421238059478307602444) (lf 1135019267223158860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933166948361) (lf 8855446056262632734764) (lf 48933166948361) (lf 48933166948361)) (node (lf 843877) (lf 792724797103849499) (lf 843877) (lf 843877))) (node (node (lf 918828891447050372) (lf 3211609) (lf 7674674293757002055728) (lf 918828891447050372)) (node (lf 1080969475564880044) (lf 7895981168451274506268) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323533) (lf 7527136372163099492404) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925291) (lf 7969786148149640167432) (lf 1925291) (lf 1925291))) (node (node (lf 14429642899) (lf 954852741669879836) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558569) (lf 9298122869240100470812) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632900) (lf 963870383869182006) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662547) (lf 8560027917512914272268) (lf 16443662547) (lf 16443662547))) (node (node (lf 1026915284114751620) (lf 900818886352986164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362543153) (lf 117655797940264) (lf 4362543153) (lf 4362543153)) (node (lf 8120967257) (lf 1080973869785677896) (lf 8120967257) (lf 8120967257)) (node (lf 7584096321) (lf 7969786151448175050766) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 7674638258362913259556) (lf 10134560903)) (node (lf 8707709976289488486564) (lf 1008922877850550356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614601) (lf 8264961095818015064110) (lf 114912455614601) (lf 114912455614601)) (node (lf 1089999767986520226) (lf 8707493781512778776584) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 5435940877) (lf 3195235) (lf 8707836077074692112432) (lf 5435940877)) (node (lf 64325255864357) (lf 810733700068573212) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322848423588720623630) (lf 8855355988668131672116) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 132507057873069) (lf 7969885227341442498568) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1261038683465875464) (lf 107214061027368) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 105565532897460) (lf 864786790262095912) (lf 105565532897460) (lf 105565532897460)) (node (lf 134705007206597) (lf 918839882334961728) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 8707655913298387664908) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100066766635142) (lf 1135007172595253302) (lf 100066766635142) (lf 100066766635142)) (node (lf 46734412161093) (lf 9297942734051098345516) (lf 46734412161093) (lf 46734412161093)) (node (lf 778323) (lf 8855446073854818779212) (lf 778323) (lf 778323)) (node (lf 3383707) (lf 9002686729286012026900) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 7674674278363839266836) (lf 1597573)) (node (lf 57727649128457) (lf 105561169879104) (lf 57727649128457) (lf 57727649128457)) (node (lf 47834058006599) (lf 8855301941074556616748) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369941) (lf 8265105231896812109908) (lf 8389369941) (lf 8389369941))) (node (node (lf 13422895238) (lf 3457353) (lf 8707755005684329529380) (lf 13422895238)) (node (lf 11879702671) (lf 131949449314339) (lf 11879702671) (lf 11879702671)) (node (lf 1663051) (lf 8265060175009817395246) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 6051207670890045292552) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161436819) (lf 3449251) (lf 7674737355146901635140) (lf 14161436819)) (node (lf 6936804533563976614036) (lf 864776898415689756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7584096337) (lf 9298239976024551850036) (lf 7584096337) (lf 7584096337)) (node (lf 1974507) (lf 8559928838321111941132) (lf 1974507) (lf 1974507))) (node (node (lf 1237135) (lf 878307491996762156) (lf 1237135) (lf 1237135)) (node (lf 1466539) (lf 918839882200645672) (lf 1466539) (lf 1466539)) (node (lf 119311441748167) (lf 963875881427320896) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 8707800028486463782924) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 2483134469) (lf 3440941) (lf 7674584207470803320854) (lf 2483134469)) (node (lf 26941055131685) (lf 1135017068199903304) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259987013) (lf 1008900880974069804) (lf 57729259987013) (lf 57729259987013)) (node (lf 6510338135) (lf 1080987063925211232) (lf 6510338135) (lf 6510338135))) (node (node (lf 5167620109) (lf 3244369) (lf 9002803832771928522790) (lf 5167620109)) (node (lf 62126769446957) (lf 1008892084880736284) (lf 62126769446957) (lf 62126769446957)) (node (lf 100344827939109294114947084) (lf 1008901982096457774) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 6494001586253917896712) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136283269) (lf 774704902311346204) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 954848888547295260) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 8855355989767643299894) (lf 14295916691) (lf 14295916691)) (node (lf 16175177937) (lf 6493929530858903093260) (lf 16175177937) (lf 16175177937))) (node (node (lf 29140078338053) (lf 900815587818102830) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980123837) (lf 112158239719464) (lf 16980123837) (lf 16980123837)) (node (lf 53332287348809) (lf 1135017065582280776) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104597278908) (lf 7305649321597894688782) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 1105927) (lf 3408183) (lf 6494001601647080685604) (lf 1105927)) (node (lf 95119232770189) (lf 123151745400899) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 9298239971626505338924) (lf 57729796874249) (lf 57729796874249)) (node (lf 942183) (lf 936857582399258694) (lf 942183) (lf 942183))) (node (node (lf 3154239499) (lf 3440987) (lf 9002839867066505691184) (lf 3154239499)) (node (lf 3691421747) (lf 9297933718055750565916) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 8265006135112823734324) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722662957) (lf 7231952413996934955016) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14429905047) (lf 1008892084880957468) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 1080949680529866780) (lf 66524279136297) (lf 66524279136297)) (node (lf 102762974726246480931749908) (lf 9298167919530025418806) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16309182643) (lf 6789149493632830849036) (lf 16309182643) (lf 16309182643))) (node (node (lf 30239724216359) (lf 1008905279020490804) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559217) (lf 1135030259721961512) (lf 12953559217) (lf 12953559217)) (node (lf 119311441764553) (lf 1008918473160114252) (lf 119311441764553) (lf 119311441764553)) (node (lf 1729448235124916288) (lf 7231952417295469838350) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 9002803831672416895012) (lf 11208351879)) (node (lf 8707709976289488437388) (lf 1135023665269669972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013061) (lf 7527136368864564609070) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258181) (lf 7674485120582419595272) (lf 7047258181) (lf 7047258181))) (node (node (lf 3288440841) (lf 3228009) (lf 7674728341350577111096) (lf 3288440841)) (node (lf 93091568025198314593337364) (lf 9297969746852769595420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 44535523156041) (lf 1008905279020580916) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 8560226073697495678984) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1261056277933621256) (lf 109962102112296) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12886417588) (lf 1008901980485435432) (lf 12886417588) (lf 12886417588)) (node (lf 9003002018649834406084) (lf 8855355995265201438784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664330421) (lf 7674674273965792755724) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 22542605918217) (lf 918841539252813888) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 8855247897879028072492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 680011) (lf 9298239989218691383372) (lf 680011) (lf 680011)) (node (lf 3408145) (lf 7231862348601457147924) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 7674728321559367811092) (lf 1597575)) (node (lf 89464347826477860678565896) (lf 1135014321366990912) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 98530627489893313900199942) (lf 900814488709169196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389369885) (lf 8855446078252865290324) (lf 8389369885) (lf 8389369885))) (node (node (lf 80396297311661228071944203) (lf 3391821) (lf 8707800041680603316260) (lf 80396297311661228071944203)) (node (lf 1450033) (lf 1135039058432458864) (lf 1450033) (lf 1450033)) (node (lf 13758980235) (lf 1008901980485697582) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 7969669054559328321544) (lf 6912794663) (lf 6912794663))) (node (node (lf 29139004465171) (lf 3391869) (lf 8560226106682844512324) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 7896107269240841109532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132506252353741) (lf 7822284278442500816950) (lf 132506252353741) (lf 132506252353741)) (node (lf 16108044462) (lf 6051198665889813790732) (lf 16108044462) (lf 16108044462))) (node (node (lf 1843393) (lf 94563235029036) (lf 1843393) (lf 1843393)) (node (lf 4362575917) (lf 1008911876090232872) (lf 4362575917) (lf 4362575917)) (node (lf 119311441649815) (lf 9298167925027583557696) (lf 119311441649815) (lf 119311441649815)) (node (lf 66527500640313) (lf 9002983962463372509196) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 6789194535126662774806) (lf 4630814725)) (node (lf 26941055082509) (lf 954875276826345539) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120453641) (lf 8265096202707324796972) (lf 44535120453641) (lf 44535120453641)) (node (lf 6510338137) (lf 792708304429342728) (lf 6510338137) (lf 6510338137))) (node (node (lf 112710479093899) (lf 3473749) (lf 8707691956389057855526) (lf 112710479093899)) (node (lf 7583834161) (lf 6420241642551826022428) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323595) (lf 1135002771931463726) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638233288) (lf 7969741112153366380552) (lf 15638233288) (lf 15638233288))) (node (node (lf 954862087049461892) (lf 864780749122306076) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388631) (lf 1134992876326469660) (lf 12282388631) (lf 12282388631)) (node (lf 8929188018558074372242) (lf 1008906378532208694) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16174948529) (lf 9002686724887965515788) (lf 16174948529) (lf 16174948529))) (node (node (lf 88255274378863047984037892) (lf 1008901980485607470) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12684992669) (lf 8053702696) (lf 12684992669) (lf 12684992669)) (node (lf 5973401673) (lf 9298113886230101524552) (lf 5973401673) (lf 5973401673)) (node (lf 8389599329) (lf 8707601871202370748430) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 7674593222366639472676) (lf 4764803079)) (node (lf 97318390243469) (lf 10939727950) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877768) (lf 7527082325669036064814) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876163) (lf 6051162634893771505672) (lf 1876163) (lf 1876163))) (node (node (lf 5301985295) (lf 3375457) (lf 8560172052492199690288) (lf 5301985295)) (node (lf 12148170899) (lf 7527055294175667142684) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 7822320306140008218676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792429645) (lf 8560117987306438590472) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5972877333) (lf 1080971123422527516) (lf 5972877333) (lf 5972877333)) (node (lf 66524816023605) (lf 810742494416699432) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311307530389) (lf 7527172407557188288576) (lf 119311307530389) (lf 119311307530389)) (node (lf 68727597867061) (lf 8560036924712169029644) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 56628540203047) (lf 98966986227764) (lf 56628540203047) (lf 56628540203047)) (node (lf 581699) (lf 7084333445201925619756) (lf 581699) (lf 581699)) (node (lf 123159866687700) (lf 7896161338824648720460) (lf 123159866687700) (lf 123159866687700)) (node (lf 3219847) (lf 8560117990604973473806) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 7969822192339821985828) (lf 13356032135)) (node (lf 34637770711055) (lf 1135024764781297750) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502109321) (lf 8265006131814288850990) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693605) (lf 9002650693891923230728) (lf 7315693605) (lf 7315693605))) (node (node (lf 1225005487863463944) (lf 3539307) (lf 9002893914660080746552) (lf 1225005487863463944)) (node (lf 134702591025331) (lf 819740899323330588) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843434569) (lf 8265096207105371308084) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091565) (lf 9002983960264349253640) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1286173) (lf 123156241842216) (lf 1286173) (lf 1286173)) (node (lf 499739) (lf 819754091852234792) (lf 499739) (lf 499739)) (node (lf 9003002017000365523092) (lf 963875879145553984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513849524) (lf 9002839847275296391180) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 57727649128487) (lf 954868685058244672) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 7379517379178834346028) (lf 112713432342661) (lf 112713432342661)) (node (lf 614427) (lf 116556286296142) (lf 614427) (lf 614427)) (node (lf 3522833) (lf 8560027921910960783380) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335443) (lf 3309863) (lf 8560262109091584475156) (lf 1335443)) (node (lf 7181033515) (lf 109964249645128) (lf 7181033515) (lf 7181033515)) (node (lf 117661167575234) (lf 9298059827641410191404) (lf 117661167575234) (lf 117661167575234)) (node (lf 15101304989) (lf 9298239993616737894484) (lf 15101304989) (lf 15101304989))) (node (node (lf 11476787339) (lf 3539277) (lf 9002983975657512042532) (lf 11476787339)) (node (lf 62125695688749) (lf 138546787582019) (lf 62125695688749) (lf 62125695688749)) (node (lf 42336231399437) (lf 8855392014166615818286) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 6493992579054663139336) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5704687637) (lf 3539325) (lf 8560226107782356140102) (lf 5704687637)) (node (lf 30239992635415) (lf 9298059818845317169180) (lf 30239992635415) (lf 30239992635415)) (node (lf 131956429430988) (lf 9298023804341949300790) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722695729) (lf 7305577262904345001996) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 319523) (lf 1008900880973979692) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 109956397858856) (lf 4094074909) (lf 4094074909)) (node (lf 14430134423) (lf 918844280381472840) (lf 14430134423) (lf 14430134423)) (node (lf 1007723) (lf 6051198666989325418510) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221568645) (lf 3506479) (lf 8707655918795945803798) (lf 13221568645)) (node (lf 90671650296583557193433100) (lf 1008918479804039244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852101) (lf 8265105209906579554348) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101305049) (lf 972854493581082636) (lf 15101305049) (lf 15101305049))) (node (node (lf 112711552835717) (lf 3408215) (lf 8560226090190170095654) (lf 112711552835717)) (node (lf 132504104607917) (lf 7379472334386467536924) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886871693) (lf 8855256909476329340980) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941739) (lf 6789194527430081380360) (lf 1941739) (lf 1941739))) (node (node (lf 5838659603) (lf 900827138327379996) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558581) (lf 9298113862040845713436) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972254741) (lf 8265096208204882935862) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085497268139327664) (lf 7231862344203410636812) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 125906229502117) (lf 1135002774548742190) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 116556286296104) (lf 4362592311) (lf 4362592311)) (node (lf 5973385289) (lf 9298122893429356281928) (lf 5973385289) (lf 5973385289)) (node (lf 8389402689) (lf 8560036925811680657422) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 2617434119) (lf 3506491) (lf 9002758795676143108132) (lf 2617434119)) (node (lf 103915460010125) (lf 138546787237955) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147973) (lf 9297969756748374245422) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 7305541231908302716936) (lf 1925283) (lf 1925283))) (node (node (lf 11745222791) (lf 3490145) (lf 7969930285327948841008) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 9297942725255005323292) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 43435743043599) (lf 9298059832039456702516) (lf 43435743043599) (lf 43435743043599)) (node (lf 110016824881924623630434348) (lf 7674728314962298044424) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3825377289) (lf 1134992876326379548) (lf 3825377289) (lf 3825377289)) (node (lf 8120705081) (lf 1008900880973791272) (lf 8120705081) (lf 8120705081)) (node (lf 121510599237781) (lf 8265042170506912530496) (lf 121510599237781) (lf 121510599237781)) (node (lf 112434676557187077582389300) (lf 7305703363693911605260) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88859811120685952352403462) (lf 1008906378532118582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 7895990184446622285868) (lf 1630403) (lf 1630403)) (node (lf 778333) (lf 9298113888429124780108) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 6493929535256949604372) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73733) (lf 3211591) (lf 7305793448880598712356) (lf 73733)) (node (lf 11142112670088899674126) (lf 1080987068958376032) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 128107132035209) (lf 7527172397661583638574) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 6493920521460625080328) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225023082331209736) (lf 3260781) (lf 9002902921859335503928) (lf 1225023082331209736)) (node (lf 103916265447589) (lf 9297978754052024352796) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965263) (lf 8265105214304626065460) (lf 7583965263) (lf 7583965263)) (node (lf 130307497500845) (lf 6051171644292049518604) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164998020038606860) (lf 10939727912) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516123) (lf 98964099989544) (lf 516123) (lf 516123)) (node (lf 48934106587159) (lf 1135012667535769664) (lf 48934106587159) (lf 48934106587159)) (node (lf 1990871) (lf 8560172032700990390284) (lf 1990871) (lf 1990871))) (node (node (lf 31339370061861) (lf 1008911880586788928) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377247941) (lf 8855256905078282829868) (lf 125908377247941) (lf 125908377247941)) (node (lf 1728715) (lf 117655797940302) (lf 1728715) (lf 1728715)) (node (lf 3408153) (lf 6789149498030877360148) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 1138821) (lf 3391773) (lf 7969786154746709934100) (lf 1138821)) (node (lf 57727112224777) (lf 1080969471201927232) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 7822284272944942678060) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8389402717) (lf 131949449314382) (lf 8389402717) (lf 8389402717))) (node (node (lf 9195012228) (lf 3375433) (lf 7674737337554715590692) (lf 9195012228)) (node (lf 11879702699) (lf 1135030262339436640) (lf 11879702699) (lf 11879702699)) (node (lf 8560262138234951729288) (lf 9298059828740921819182) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 8559955857719852957704) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161191059) (lf 3277173) (lf 8560262128882793775160) (lf 14161191059)) (node (lf 134702591025301) (lf 7896071240443822080028) (lf 134702591025301) (lf 134702591025301)) (node (lf 7583965261) (lf 1008905280631341108) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368015970476) (lf 7305550241306580729868) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12684861581) (lf 810742501865848876) (lf 12684861581) (lf 12684861581)) (node (lf 94905178124558540946620442) (lf 100063611633704) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12617996333166656897094) (lf 9298113881832055013440) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 8121131113) (lf 8707754992490189996044) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 2483101701) (lf 3506473) (lf 6789140491931134230550) (lf 2483101701)) (node (lf 15772016811) (lf 1080973874818842696) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 8855355984270085161004) (lf 1646665) (lf 1646665)) (node (lf 14832738461) (lf 1080981566367072342) (lf 14832738461) (lf 14832738461))) (node (node (lf 1946263563) (lf 3490127) (lf 7969786164642314584102) (lf 1946263563)) (node (lf 7583703087) (lf 864776894657396764) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114947140) (lf 963865985822670894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751456828358694338600) (lf 7969732104954111623176) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 99516339626117) (lf 85766403588124) (lf 8560262142076933308496) (lf 99516339626117)) (node (lf 101717107957927) (lf 8855355975473992138780) (lf 101717107957927) (lf 101717107957927)) (node (lf 7718232147) (lf 9298059833138968330294) (lf 7718232147) (lf 7718232147)) (node (lf 62129454063665) (lf 9002677717688710758412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1351717) (lf 1135001675037114412) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 1135017065582231592) (lf 12953559221) (lf 12953559221)) (node (lf 48934106603593) (lf 963880277192065096) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664527037) (lf 6493992582353198022670) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221666949) (lf 3506485) (lf 7969930271034297679894) (lf 13221666949)) (node (lf 97318390292645) (lf 1135019264605519939) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 1008900882584829996) (lf 57729259970569) (lf 57729259970569)) (node (lf 876645) (lf 828753594659684379) (lf 876645) (lf 876645))) (node (node (lf 918828892453707914) (lf 3277145) (lf 7969822198936891752496) (lf 918828892453707914)) (node (lf 131954281685166) (lf 8264916049926136627228) (lf 131954281685166) (lf 131954281685166)) (node (lf 130306960629957) (lf 864790089736650804) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 8560081958509419560968) (lf 15772246187) (lf 15772246187))) (node (node (lf 118209782145171) (lf 954848888547205148) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 8855446047466539712540) (lf 4362543159) (lf 4362543159)) (node (lf 102762089264516544363790356) (lf 9298122883533751631926) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 8707601870102859120652) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026919682161262724) (lf 98961281540148) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11806208975238779568176) (lf 1135024762163740712) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8120901705) (lf 9298239987019668127816) (lf 8120901705) (lf 8120901705)) (node (lf 1729450434685173856) (lf 8560081961807954444302) (lf 1729450434685173856) (lf 1729450434685173856)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 7969786163542802956324) (lf 11208302727)) (node (lf 8707655931444491223180) (lf 1080980466318344259) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906183) (lf 819750797746552878) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 6124958618387998687240) (lf 1876069) (lf 1876069))) (node (node (lf 3288457225) (lf 3309923) (lf 9002983982254581809200) (lf 3288457225)) (node (lf 64324987297813) (lf 8264952078723155656732) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322848423588720590862) (lf 918833288083767348) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104127639757) (lf 8560181037701221892104) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1261056275651919880) (lf 98966985670696) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 105565532897460) (lf 900815587817930792) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510330671253) (lf 7822338327135587500096) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706483601589) (lf 9002803818478277361676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 819750800901554310) (lf 900825483422752832) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943860034904130) (lf 7084360466799689891884) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778315) (lf 1008918474770874444) (lf 778315) (lf 778315)) (node (lf 3358987) (lf 6125057704176870785044) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 7969822183543728963604) (lf 1138823)) (node (lf 57728185999369) (lf 107215269593152) (lf 57728185999369) (lf 57728185999369)) (node (lf 56630687948871) (lf 864785694508711980) (lf 56630687948871) (lf 56630687948871)) (node (lf 6241820701) (lf 8855401042256591503444) (lf 6241820701) (lf 6241820701))) (node (node (lf 13422895236) (lf 3490121) (lf 9002902910864219226148) (lf 13422895236)) (node (lf 11745452175) (lf 131952335061104) (lf 11745452175) (lf 11745452175)) (node (lf 5302231115) (lf 8855355985369596788782) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041038983332) (lf 6493929528659879837704) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 945853788350218387) (lf 3539321) (lf 7969885260326791331908) (lf 945853788350218387)) (node (lf 9002857885867424759972) (lf 9298023790048298139676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461298487368) (lf 1135006070466347060) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175161519) (lf 8707502790911056789516) (lf 16175161519) (lf 16175161519))) (node (node (lf 1228942) (lf 900814488306286627) (lf 1228942) (lf 1228942)) (node (lf 12617924778) (lf 105558351282216) (lf 12617924778) (lf 12617924778)) (node (lf 14564384979) (lf 9298122889031309770816) (lf 14564384979) (lf 14564384979)) (node (lf 8121032793) (lf 9002947933666353479692) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 7969732112650693017622) (lf 4630618117)) (node (lf 59926672416811) (lf 1135017065582231619) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 1080958476085739564) (lf 40136939708425) (lf 40136939708425)) (node (lf 6510338127) (lf 9298240000213807661152) (lf 6510338127) (lf 6510338127))) (node (node (lf 5167751181) (lf 3375445) (lf 7674674288259443916838) (lf 5167751181)) (node (lf 7583703085) (lf 1080949679992406044) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939107644646129676) (lf 9298167915131978907694) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957033566408) (lf 6789149491433807593480) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 810733704834072708) (lf 783712101566103580) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416639143) (lf 1008892084881047580) (lf 12416639143) (lf 12416639143)) (node (lf 16309215443) (lf 918834387595395126) (lf 16309215443) (lf 16309215443)) (node (lf 16175177905) (lf 6789077436038792790028) (lf 16175177905) (lf 16175177905))) (node (node (lf 55528894341157) (lf 900827139535339566) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 1135019264605519912) (lf 12685058221) (lf 12685058221)) (node (lf 66526963769431) (lf 8265096218100487585864) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104060407996) (lf 7674584203072756809742) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 6789149506826970382372) (lf 1006706695)) (node (lf 130303739125925) (lf 123158389325902) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 1135001672419835948) (lf 57730333745161) (lf 57730333745161)) (node (lf 106994141370981130044981282) (lf 5239505895649074839560) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5301723147) (lf 3473755) (lf 7305793455477668479024) (lf 5301723147)) (node (lf 3557187603) (lf 6715398554930970476572) (lf 3557187603) (lf 3557187603)) (node (lf 8117504253868195217548) (lf 8855301945472603127860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 7305739390291907379208) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 963870385950048390) (lf 1008913529384468508) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120639543) (lf 9298239962830412316700) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400518164) (lf 1080963974181027894) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 7231871351402665394188) (lf 2007157) (lf 2007157))) (node (node (lf 25841275035655) (lf 1008913530995081268) (lf 25841275035655) (lf 25841275035655)) (node (lf 12953526449) (lf 131949449314344) (lf 12953526449) (lf 12953526449)) (node (lf 123709622509769) (lf 1080976068271784012) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162371) (lf 7305739393590442262542) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 7231952429390097743908) (lf 13355835527)) (node (lf 1433647) (lf 1135023662652096579) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 864786791201767470) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 7969633025762309292040) (lf 7047258149) (lf 7047258149))) (node (node (lf 5435924489) (lf 3260777) (lf 7969876246530466807864) (lf 5435924489)) (node (lf 93091568025198314593222676) (lf 7084369465202851627036) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750412365) (lf 1080962874132250676) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 8707800026287440527368) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 237595) (lf 109964249595944) (lf 237595) (lf 237595)) (node (lf 516157) (lf 1080959575597105192) (lf 516157) (lf 516157)) (node (lf 8117540287063797563540) (lf 918839885153534016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705544077493) (lf 7969822179145682452492) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 57727112241189) (lf 105564055650368) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 810742498980167724) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1007699) (lf 1135019264605880396) (lf 1007699) (lf 1007699)) (node (lf 3440913) (lf 7305649324896429572116) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 7969876226739257507860) (lf 1204363)) (node (lf 1400875) (lf 918844280247222339) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 7896107278036934131756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101305045) (lf 1008922872817385556) (lf 15101305045) (lf 15101305045))) (node (node (lf 9597722763) (lf 3440973) (lf 9002947946860493013028) (lf 9597722763)) (node (lf 26941189365801) (lf 1135039055815114819) (lf 26941189365801) (lf 26941189365801)) (node (lf 1053954476615417994) (lf 95665565319214) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908841) (lf 8707538817509052563464) (lf 1908841) (lf 1908841))) (node (node (lf 3557007381) (lf 3416479) (lf 8560262135479863541828) (lf 3557007381)) (node (lf 9002857885867424645268) (lf 8265042150715703230492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132506252353737) (lf 8265006136212335362102) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 6493920523659648335884) (lf 1974385) (lf 1974385))) (node (node (lf 15101075613) (lf 107213927071788) (lf 15101075613) (lf 15101075613)) (node (lf 4362575901) (lf 1080969471201902632) (lf 4362575901) (lf 4362575901)) (node (lf 14564384919) (lf 1080969471739166784) (lf 14564384919) (lf 14564384919)) (node (lf 13872496542763149099064) (lf 8707908114877520871436) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 9463472261) (lf 3408175) (lf 7674638250666331865110) (lf 9463472261)) (node (lf 59926672416805) (lf 963882476215304259) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 8855392013067104190508) (lf 57730333745223) (lf 57730333745223)) (node (lf 6510288977) (lf 666609712476880908) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552835723) (lf 3490133) (lf 9002839861568947552294) (lf 112711552835723)) (node (lf 106114751783085) (lf 6641602571436743295004) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082829) (lf 7084369478396991160372) (lf 114912724082829) (lf 114912724082829)) (node (lf 16108036296) (lf 8560036922513145774088) (lf 16108036296) (lf 16108036296))) (node (node (lf 954862087519248516) (lf 864776894858919964) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12282290327) (lf 8265096193911231774748) (lf 12282290327) (lf 12282290327)) (node (lf 1744981) (lf 1080963973643878454) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 6125057699778824273932) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88255274414891845003001860) (lf 1008913530592428078) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 138546787237928) (lf 16980091053) (lf 16980091053)) (node (lf 8120901719) (lf 8265105225299742343240) (lf 8120901719) (lf 8120901719)) (node (lf 8389599297) (lf 9002749776382260445198) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1543626759) (lf 3391803) (lf 7969741127546529169444) (lf 1543626759)) (node (lf 130304007577765) (lf 8053702723) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485861384) (lf 8264952088618760306734) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876131) (lf 6124949611188743929864) (lf 1876131) (lf 1876131))) (node (node (lf 43433863536651) (lf 3408225) (lf 7674737344151785357360) (lf 43433863536651)) (node (lf 16308936883) (lf 8264925057125391384604) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 8265042163909842763828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 59930162339885) (lf 8707691939896383438856) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3825393673) (lf 89620667629596) (lf 3825393673) (lf 3825393673)) (node (lf 3825639465) (lf 864785690750451752) (lf 3825639465) (lf 3825639465)) (node (lf 134704470319301) (lf 900825483825446976) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528305913909) (lf 8707610877302113878028) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88858040197222780681601030) (lf 98964100112436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 614467) (lf 7379481350381815316524) (lf 614467) (lf 614467)) (node (lf 119311374647496) (lf 8265096220299510841420) (lf 119311374647496) (lf 119311374647496)) (node (lf 3293443) (lf 7969930266636251168782) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 8560118002699601379364) (lf 7305658333200028598407)) (node (lf 91276186993368266130636814) (lf 1135024762163740739) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595131529) (lf 8855301942174068244526) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 5534689829625983565832) (lf 7852564549) (lf 7852564549))) (node (node (lf 1225023080049508360) (lf 3178861) (lf 7674737348549831868472) (lf 1225023080049508360)) (node (lf 99517816152213) (lf 8264961085922410414108) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465225) (lf 8855392017465150701620) (lf 5436465225) (lf 5436465225)) (node (lf 132507057627309) (lf 8707908112678497615880) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10478020865789331144716) (lf 123151745310760) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1007677) (lf 864790088797028392) (lf 1007677) (lf 1007677)) (node (lf 9003002018649834291348) (lf 1008911876090347584) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1103514964915290292) (lf 7305793435686459179020) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31338833174537) (lf 954868679756505152) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 7527091331768779194412) (lf 125908377215173) (lf 125908377215173)) (node (lf 104576584825608356753915930) (lf 1135023662652096590) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3358995) (lf 8707601874500905631764) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1597587) (lf 3326247) (lf 8707836061681529323540) (lf 1597587)) (node (lf 11745468587) (lf 954873077803057219) (lf 11745468587) (lf 11745468587)) (node (lf 963880284776317062) (lf 918828887218683948) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 14832804045) (lf 1135023662652391508) (lf 14832804045) (lf 14832804045))) (node (node (lf 13624270987) (lf 3359055) (lf 8707908128071660404772) (lf 13624270987)) (node (lf 35737416622121) (lf 138551552344184) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162629) (lf 954858786567913518) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500509225) (lf 6789140484234552836104) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 46732801187861) (lf 3383707) (lf 9002947965552190685254) (lf 46732801187861)) (node (lf 11437260579666835947558) (lf 918820091125661724) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 131956429430984) (lf 7527172402059630149686) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584194641) (lf 7674512144379207122956) (lf 7584194641) (lf 7584194641))) (node (node (lf 1351843) (lf 1008913530458210348) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 954873077803057192) (lf 8389107765) (lf 8389107765)) (node (lf 14430036119) (lf 7822338331533634011208) (lf 14430036119) (lf 14430036119)) (node (lf 2072701) (lf 6789068429939049660430) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3522863) (lf 9002803823975835500566) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 1080976068271767619) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 8855401020266358947884) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101305041) (lf 1062926485121359884) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552966797) (lf 3424599) (lf 8560262118987189125158) (lf 112711552966797)) (node (lf 105564995961004) (lf 7527046286976412385308) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510062301381) (lf 819754096281436212) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 7231916385199915925512) (lf 15906726091) (lf 15906726091))) (node (node (lf 5838921751) (lf 918823944650850332) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813353) (lf 8265105201110486532124) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327403610133) (lf 8855392018564662329398) (lf 64327403610133) (lf 64327403610133)) (node (lf 1990771) (lf 7305649320498383061004) (lf 1990771) (lf 1990771))) (node (node (lf 125906229436549) (lf 819754099167117364) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 1135023662652096552) (lf 4362592303) (lf 4362592303)) (node (lf 8120901717) (lf 8855446071655795523656) (lf 8120901717) (lf 8120901717)) (node (lf 8121098337) (lf 9002758783581515202574) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 6789194542823244169252) (lf 4764917767)) (node (lf 130304812884133) (lf 138551552344142) (lf 130304812884133) (lf 130304812884133)) (node (lf 110514274869385) (lf 7379517380278345973806) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 7674476113383164837896) (lf 1990851) (lf 1990851))) (node (node (lf 95667109314694) (lf 3514795) (lf 8560226095687728234544) (lf 95667109314694)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1482805) (lf 1482805)) (node (lf 52232104501263) (lf 918833285265195060) (lf 52232104501263) (lf 52232104501263)) (node (lf 110016824881924623227781164) (lf 7969876220142187741192) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 5972860937) (lf 94568939094056) (lf 5972860937) (lf 5972860937)) (node (lf 8120639529) (lf 1080958476085461032) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771141) (lf 8855337980866691924032) (lf 134704738771141) (lf 134704738771141)) (node (lf 112434528969722038816768052) (lf 7674638245168773726220) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 100617059360903) (lf 1080963977066709046) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 8264925065921484406828) (lf 1663171) (lf 1663171)) (node (lf 761939) (lf 8265105227498765598796) (lf 761939) (lf 761939)) (node (lf 3482023) (lf 6789077440436839301140) (lf 3482023) (lf 3482023)))) (node (node (node (lf 335881) (lf 3227975) (lf 7674728330355460833316) (lf 335881)) (node (lf 11142112670088899641358) (lf 123156242038880) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 128107668906121) (lf 7822320302841473335342) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 6789068426640514777096) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 3285391) (lf 7969930289725995352120) (lf 1543675923)) (node (lf 103916265447573) (lf 7379562406379015110684) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843418185) (lf 8855401024664405458996) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 6124958620587021942796) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85837127663780156267462668) (lf 8053612584) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1007679) (lf 1135006070465789992) (lf 1007679) (lf 1007679)) (node (lf 52232775720983) (lf 7896161332227578953792) (lf 52232775720983) (lf 52232775720983)) (node (lf 1990839) (lf 8707745985290935238668) (lf 1990839) (lf 1990839))) (node (node (lf 26940786647049) (lf 1008911876090257472) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747289221) (lf 819749698234925100) (lf 117111747289221) (lf 117111747289221)) (node (lf 14765670602) (lf 1135024762163740750) (lf 14765670602) (lf 14765670602)) (node (lf 3424537) (lf 7969741118750436147220) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 1204357) (lf 3440925) (lf 8560081965106489327636) (lf 1204357)) (node (lf 31339370061833) (lf 1080971125838446656) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 7896071249239915102252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510321693) (lf 1135039055815114830) (lf 6510321693) (lf 6510321693))) (node (node (lf 109960357789828) (lf 3408201) (lf 7969885242734605287460) (lf 109960357789828)) (node (lf 97318524477583) (lf 1135030259721961539) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262142083443769480) (lf 7822338317239982850094) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 8707529810309797806088) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013723795) (lf 3252619) (lf 9002983986652628320312) (lf 12013723795)) (node (lf 134702859460757) (lf 8265006121918684200988) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223433) (lf 9298167918430513791028) (lf 6510223433) (lf 6510223433)) (node (lf 9298226494919463764140) (lf 7674485122781442850828) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14832345229) (lf 864785697394393132) (lf 14832345229) (lf 14832345229)) (node (lf 1548467) (lf 1135007169977434152) (lf 1548467) (lf 1548467)) (node (lf 103366625961301253300994070) (lf 8265105220901695832128) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121131097) (lf 7969930265536739541004) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 4630585349) (lf 3375405) (lf 7231862349700968775702) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 109959216431171) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453701) (lf 918828890037256236) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980353181) (lf 9298239994716249522262) (lf 16980353181) (lf 16980353181))) (node (node (lf 1946263557) (lf 3539279) (lf 8560081975002093977638) (lf 1946263557)) (node (lf 3288703017) (lf 900805692213231644) (lf 3288703017) (lf 3288703017)) (node (lf 100344237589254090412032012) (lf 9298122879135705120814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487591464) (lf 8560027915313891016712) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 117108525670533) (lf 107212853018652) (lf 8707836094666878156880) (lf 117108525670533)) (node (lf 101717107957911) (lf 918820093944234012) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839151123) (lf 918834384776822838) (lf 5839151123) (lf 5839151123)) (node (lf 7583965233) (lf 6051207673089068548108) (lf 7583965233) (lf 7583965233))) (node (node (lf 29140078370853) (lf 864786796906020910) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 1008918473160097832) (lf 12953559213) (lf 12953559213)) (node (lf 66526426882133) (lf 1080973869248528456) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104597410012) (lf 6789140487533087719438) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 13221798021) (lf 3522869) (lf 9002947939163911618582) (lf 13221798021)) (node (lf 97318390292621) (lf 116553870327875) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333810761) (lf 9298167914032467279916) (lf 57730333810761) (lf 57730333810761)) (node (lf 827459) (lf 972874282441244699) (lf 827459) (lf 827459))) (node (node (lf 918828892453707908) (lf 3359067) (lf 8560118009296671146032) (lf 918828892453707908)) (node (lf 131954281685164) (lf 8855211860285916020764) (lf 131954281685164) (lf 131954281685164)) (node (lf 121509793800333) (lf 7822284277342989189172) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 8707655911099364409352) (lf 1941613) (lf 1941613))) (node (node (lf 12282159239) (lf 963856087936163868) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 1008892086491807772) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762974726248130400632852) (lf 8855446061760190873654) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990867) (lf 9002749775282748817420) (lf 1990867) (lf 1990867))) (node (node (lf 8412526040113556504708) (lf 954862087988478004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 1080987063388209192) (lf 106115557171377) (lf 106115557171377)) (node (lf 103972048137830297584173128) (lf 1135017065582624840) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1729450434685173824) (lf 8707655914397899292686) (lf 1729450434685173824) (lf 1729450434685173824)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 8560081973902582349860) (lf 13355786375)) (node (lf 8707709976289488486540) (lf 116559172272212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125705) (lf 9297978763947629002798) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726437) (lf 6493893499862860808200) (lf 7315726437) (lf 7315726437))) (node (node (lf 5435940873) (lf 3178857) (lf 9003056039848619868208) (lf 5435940873)) (node (lf 93089501971846011145191444) (lf 8855247889082935050268) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322848423038629232654) (lf 9298077846437966217268) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104127639725) (lf 9002902895471056437256) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1261056277933637652) (lf 105564055535656) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12416630964) (lf 954858784151683112) (lf 12416630964) (lf 12416630964)) (node (lf 134705007206549) (lf 7896125303430559924288) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461525) (lf 7231952416195958210572) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26940786663461) (lf 918839888039215168) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926090784102505085681668) (lf 7527082324569524437036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007711) (lf 9298167931624653324364) (lf 1007711) (lf 1007711)) (node (lf 3162383) (lf 6493992585651732906004) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 8560117993903508357140) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 1135012670153392192) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 47834057990151) (lf 9298023798844391161900) (lf 47834057990151) (lf 47834057990151)) (node (lf 8389369933) (lf 963886876543598676) (lf 8389369933) (lf 8389369933))) (node (node (lf 1138699) (lf 3539273) (lf 7969930278730879074340) (lf 1138699)) (node (lf 11745419407) (lf 131949449314371) (lf 11745419407) (lf 11745419407)) (node (lf 7181295691) (lf 918829989548884014) (lf 7181295691) (lf 7181295691)) (node (lf 7047274567) (lf 6789077433839769534472) (lf 7047274567) (lf 7047274567))) (node (node (lf 1220629) (lf 3187075) (lf 8560181070686570725444) (lf 1220629)) (node (lf 9002857885867424759956) (lf 7527172387765978988572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 7379562420672666271798) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974447) (lf 9002650696090946486284) (lf 1974447) (lf 1974447))) (node (node (lf 1581213) (lf 900814488306475052) (lf 1581213) (lf 1581213)) (node (lf 1548349) (lf 954868679756480552) (lf 1548349) (lf 1548349)) (node (lf 119311441748119) (lf 8855446067257749012544) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121032761) (lf 8560262104693537964044) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 8560027923010472411158) (lf 2483200005)) (node (lf 24741897609229) (lf 112155421147203) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852103) (lf 94566053691436) (lf 48933703852103) (lf 48933703852103)) (node (lf 6376054863) (lf 1135030259722158176) (lf 6376054863) (lf 6376054863))) (node (node (lf 42334217805837) (lf 3391829) (lf 7969822193439333613606) (lf 42334217805837)) (node (lf 4362477609) (lf 85769960357916) (lf 4362477609) (lf 4362477609)) (node (lf 100344827939109294114897932) (lf 1080959576134516782) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16108036324) (lf 7231871349203642138632) (lf 16108036324) (lf 16108036324))) (node (node (lf 954848892909928580) (lf 810737553593761820) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639127) (lf 1080949679992717340) (lf 12416639127) (lf 12416639127)) (node (lf 14430134419) (lf 9298077847537477845046) (lf 14430134419) (lf 14430134419)) (node (lf 16175145169) (lf 7674521151578461880332) (lf 16175145169) (lf 16175145169))) (node (node (lf 88253503491431971867082756) (lf 918829986596020270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058205) (lf 123151745400872) (lf 12685058205) (lf 12685058205)) (node (lf 6510288983) (lf 8855392028460266979400) (lf 6510288983) (lf 6510288983)) (node (lf 1139544861982818492) (lf 7969732108252646506510) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1543577607) (lf 3473719) (lf 7231871364596804927524) (lf 1543577607)) (node (lf 130303739125901) (lf 131948912164931) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135164195684672269221896) (lf 7084360467899201519662) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925349) (lf 5460866824533992112136) (lf 1925349) (lf 1925349))) (node (node (lf 3154239495) (lf 3539291) (lf 7674728336952530599984) (lf 3154239495)) (node (lf 7717969971) (lf 7084333436405832597532) (lf 7717969971) (lf 7717969971)) (node (lf 8707800064226900869260) (lf 864790092555223092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930605) (lf 7674674271766769500168) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1543675913) (lf 1080953531236483100) (lf 1543675913) (lf 1543675913)) (node (lf 35737953542185) (lf 1134992876326813724) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311307530437) (lf 9298239977124063477814) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528306159669) (lf 7305658327697637818380) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 56628003282983) (lf 1080962877555081268) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115490054320) (lf 1135039055815114792) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709622493385) (lf 112158239735884) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 7674674275065304383502) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 7305739405685070168100) (lf 11208417415)) (node (lf 26941189316623) (lf 1008923970718318659) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 7822284274044454305838) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 8559928836122088685576) (lf 7852630117) (lf 7852630117))) (node (node (lf 5436219405) (lf 3309929) (lf 8560172056890246201400) (lf 5436219405)) (node (lf 101716973740197) (lf 7379517370382741323804) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843434573) (lf 98964100202548) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823917) (lf 9002947931467330224136) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 221203) (lf 13086867496) (lf 221203) (lf 221203)) (node (lf 499763) (lf 95665565057064) (lf 499763) (lf 499763)) (node (lf 9003002018649834406036) (lf 9298077853035035983936) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513980628) (lf 8560117989505461846028) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 31339370061863) (lf 105558351306816) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 9297969755648862617644) (lf 117111747322053) (lf 117111747322053)) (node (lf 679963) (lf 1008922871206674510) (lf 679963) (lf 679963)) (node (lf 3457297) (lf 7674584206371291693076) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 7969885233938512265236) (lf 1335435)) (node (lf 3154485291) (lf 918844288233209928) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 8855337969871575646252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101305037) (lf 9298167936022699835476) (lf 15101305037) (lf 15101305037))) (node (node (lf 11476770955) (lf 3457357) (lf 8560262117887677497380) (lf 11476770955)) (node (lf 35737416622125) (lf 1135039060579942512) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 1135002771931119662) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 9002686722688942260232) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5704491029) (lf 3473789) (lf 8707836088069808390212) (lf 5704491029)) (node (lf 1499191) (lf 8855337961075482624028) (lf 1499191) (lf 1499191)) (node (lf 123159329734856) (lf 8855301946572114755638) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584194665) (lf 6789068428839538032652) (lf 7584194665) (lf 7584194665))) (node (node (lf 15033958556) (lf 954857684640227372) (lf 15033958556) (lf 15033958556)) (node (lf 8389140541) (lf 105561169854504) (lf 8389140541) (lf 8389140541)) (node (lf 14430134471) (lf 9298239982621621616704) (lf 14430134471) (lf 14430134471)) (node (lf 1024123) (lf 9003056020057410568204) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10000343173) (lf 3440943) (lf 7969786155846221561878) (lf 10000343173)) (node (lf 59926672416781) (lf 1008918477656555596) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964745) (lf 954857687056285740) (lf 48933166964745) (lf 48933166964745)) (node (lf 12986944728738600517712) (lf 666609718919331852) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95118293049477) (lf 3539285) (lf 7674728331454972461094) (lf 95118293049477)) (node (lf 132503030849709) (lf 6715389547731715719196) (lf 132503030849709) (lf 132503030849709)) (node (lf 130305886871749) (lf 7379517383576880857140) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 8707610875103090622472) (lf 7315742795) (lf 7315742795))) (node (node (lf 1237015) (lf 878307490923020316) (lf 1237015) (lf 1237015)) (node (lf 828762948696850582) (lf 8855392004271011168284) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 46734814781461) (lf 100063611830326) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856689) (lf 6493992581253686394892) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88255274414894044026257412) (lf 95668451344430) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091037) (lf 1008922871206674472) (lf 16980091037) (lf 16980091037)) (node (lf 66526963769429) (lf 8855401035659521736776) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389533793) (lf 6494001589552452780046) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 2617368583) (lf 3440955) (lf 8560036937906308562980) (lf 2617368583)) (node (lf 103915728511117) (lf 13087211598) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455614661) (lf 8855247898978539700270) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990891) (lf 6493884492663606050824) (lf 1990891) (lf 1990891))) (node (node (lf 9961593105863866925062) (lf 3440993) (lf 7969885249331675054128) (lf 9961593105863866925062)) (node (lf 12282388627) (lf 8855220867485170778140) (lf 12282388627) (lf 12282388627)) (node (lf 44535523139655) (lf 8855337974269622157364) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792233005) (lf 9002839845076273135624) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5972877321) (lf 85769960579100) (lf 5972877321) (lf 5972877321)) (node (lf 8120639541) (lf 900814488306286632) (lf 8120639541) (lf 8120639541)) (node (lf 117112149942421) (lf 7822320312737077985344) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329169461) (lf 6789194529629104635916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88859811084653856798556166) (lf 1135006073083625524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 680003) (lf 7527055302971760164908) (lf 680003) (lf 680003)) (node (lf 123159866687688) (lf 8855392030659290234956) (lf 123159866687688) (lf 123159866687688)) (node (lf 3326211) (lf 9003056021156922195982) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3342661) (lf 8707691955289546227748) (lf 1122313)) (node (lf 11142112670088899674150) (lf 1080987066810892384) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 128107668971721) (lf 864786794020339758) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 6051198663690790535176) (lf 6778560549) (lf 6778560549))) (node (node (lf 1225023082331226124) (lf 3195245) (lf 7969885253729721565240) (lf 1225023082331226124)) (node (lf 134702322573477) (lf 8855256896282189807644) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192783) (lf 954862085102796852) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127590605) (lf 9003056017858387312648) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10478164980977407000588) (lf 123158389325864) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 954862082686615592) (lf 516147) (lf 516147)) (node (lf 1761367) (lf 1080969471202017344) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 7674728317161321299980) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 57728185999399) (lf 954870336271843392) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 7822239236948668891180) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810643) (lf 1008923970718318670) (lf 1810643) (lf 1810643)) (node (lf 3162391) (lf 9002749779680795328532) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 7158066364012550996100) (lf 3375401) (lf 9002983966861419020308) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 963880277192015939) (lf 11611234443) (lf 11611234443)) (node (lf 109964519030918) (lf 7822338316140471222316) (lf 109964519030918) (lf 109964519030918)) (node (lf 16980353237) (lf 8855446079352376918102) (lf 16980353237) (lf 16980353237))) (node (node (lf 13624500363) (lf 3408207) (lf 6789194543922755797030) (lf 13624500363)) (node (lf 3288719401) (lf 774704900767809564) (lf 3288719401) (lf 3288719401)) (node (lf 44535388872717) (lf 9298113871936450363438) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487820872) (lf 7231862342004387381256) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 99516339626131) (lf 3211649) (lf 8560262136579375169606) (lf 99516339626131)) (node (lf 11437260579666835947542) (lf 7822338307344378200092) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1728595) (lf 8265042165009354391606) (lf 1728595) (lf 1728595)) (node (lf 7584194609) (lf 7969660049559096819724) (lf 7584194609) (lf 7584194609))) (node (node (lf 1368227) (lf 1080958479508570156) (lf 1368227) (lf 1368227)) (node (lf 4094009373) (lf 963880277192015912) (lf 4094009373) (lf 4094009373)) (node (lf 972895731106496662) (lf 7896125307828606435400) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8389566573) (lf 6051207674188580175886) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 7674674279463350894614) (lf 11074117765)) (node (lf 90673421184014633310388236) (lf 1080976073842098252) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120437257) (lf 963864886311043116) (lf 44535120437257) (lf 44535120437257)) (node (lf 15101272273) (lf 936838887815544859) (lf 15101272273) (lf 15101272273))) (node (node (lf 774704907278172292) (lf 3473751) (lf 8707908129171172032550) (lf 774704907278172292)) (node (lf 1080969475564880044) (lf 774704903049543708) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323589) (lf 9297978767246163886132) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 7305703361494888349704) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256777044238822162438) (lf 918820090991370268) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3825655861) (lf 8855401011470265925660) (lf 3825655861) (lf 3825655861)) (node (lf 51132995510293) (lf 954863184614424630) (lf 51132995510293) (lf 51132995510293)) (node (lf 13651140117478999998514) (lf 7674584201973245181964) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 810742502000967812) (lf 864790095440904244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228309039) (lf 1008923970718318632) (lf 4228309039) (lf 4228309039)) (node (lf 66526963769417) (lf 1008916275747618888) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121098305) (lf 6789194530728616263694) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 7231916400593078714404) (lf 4765048839)) (node (lf 130303739076749) (lf 963886874261880899) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013063) (lf 7527091332868290822190) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990819) (lf 7969624018563054534664) (lf 1990819) (lf 1990819))) (node (node (lf 1006739465) (lf 3539297) (lf 8707800048277673082928) (lf 1006739465)) (node (lf 29140480991253) (lf 7379508363183486566428) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322848423588720623686) (lf 7822338320538517733428) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104396091627) (lf 8560172030501967134728) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5973155861) (lf 94562496643112) (lf 5973155861) (lf 5973155861)) (node (lf 106115288719541) (lf 94566053412904) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307415701) (lf 900825486644019264) (lf 119311307415701) (lf 119311307415701)) (node (lf 112434676543674628493180980) (lf 7969786150348663422988) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 100067236438178) (lf 100066497855542) (lf 100067236438178) (lf 100067236438178)) (node (lf 1728707) (lf 8855220876281263800364) (lf 1728707) (lf 1728707)) (node (lf 761931) (lf 8855401037858544992332) (lf 761931) (lf 761931)) (node (lf 3514795) (lf 7674521155976508391444) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598025) (lf 3260743) (lf 7969876235535350530084) (lf 598025)) (node (lf 11142112669538808283150) (lf 123153356161091) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769540) (lf 7896107279136445759534) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 7305577260705321746440) (lf 15638241445) (lf 15638241445))) (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 8560226100085774745656) (lf 82814444134824463330082835)) (node (lf 134702859493557) (lf 7527136358968959959068) (lf 134702859493557) (lf 134702859493557)) (node (lf 5436448841) (lf 963869284357554228) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368016167116) (lf 6493893502061884063756) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10537312397) (lf 138549404860456) (lf 10537312397) (lf 10537312397)) (node (lf 417835) (lf 864791188308672552) (lf 417835) (lf 417835)) (node (lf 48934106488855) (lf 8265096213702441074752) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309215415) (lf 7674737324360576057356) (lf 16309215415) (lf 16309215415))) (node (node (lf 57727649128485) (lf 1008913531800387648) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172896167502018) (lf 9297978762848117375020) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810525) (lf 1080987063388209230) (lf 1810525) (lf 1810525)) (node (lf 3473689) (lf 9002758786880050085908) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p37452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fbc1e6836b05fa0e3495f8f3f258219f483e84a307d221d443688d1121e206c3e6887903b6105c136813b000201548fb52c381ba3eb2960c7310d5d4afe01e817f012e091c05f52bd82fe04ba95dc157211d4ae633c86aea56f1aec38152b5a0e2078e19681e2a5670f4401383eaa5631aec38952af8e521c4a947c3d9251d4a763a0929ca55b056c8158fef0b2a46b2112c22507194aae95292a982c2423a953c02724b54a961ed92a388ca107a947c045251d4a763ba85350aba4a72950c19b0d2607628fbd1f71f594a7e29a855f253b0fac83e529ba52640ac94a832d02aa41c294cc915252f235431b5295833e078a949c19f066a078a948c021004e008c7f7907d0abe0f6433e928f88e21012946c3d303361a4c0ec8417062e15dc3c1528b82ae40aa944c16120e14a1e0bf803d018d489e0cd9226a50b220446888ef0f1a1a7a923d24710394a0e00180130d0e1574202528182fe000c007855f025d49fe937927d8f0a425293dc257048e0e3293cc785247a425293bc13d082d49d68bd887aa4e742542a08feea4e30554815526f8006003c2b0926d860a04ca935c3cd06d149a6468881aa4c32204930869ea4cb09649325267a4c61a94849866b04b241f4932c4c90185498e33386a4a4c32344477525fa3c2239a92ec6570edd496e1e886750a720faa92cc18b1f59495e3888662a4ab01cc8cd52538e821a1c33152518a760faa927c6870aba47aa926c02707d2125c0a780e501d63fbc7d692491e7d492e01e924982fe4812923c85d11e21a82922c0670841015602a80910001490e3b782d50e1148fe0cd923ea483164c210523f8d22016c0ec523d8e821e0a20dc3db083548ee23e808c862b01b420f4311862a0e1c188523980e6078a91bc591083548d633e86aca46700d4042800d018548c61a78778a45f067401f81be8ef30d741ac8cce8ee7040409647098ef219443b947058e12193c382522d8a1e185c26a4917922e20b647f882ca4571d4c3aa8d84906321ac41852298d1e1a92913c81710f2075c06991faa44b085c13d52238d16071a2abc5570bf9488604a80bea43f1d043b8521d8e821a1c3b8521b86520e3290cc6d10a0a02b47c552178fe612a4435889aa42b13ec28585051b95484e0568b22a4230404099520f8d761c1a906d165071a1d2416d520b8e821dd2904c0dd043e0254134484d92162132903c26304d6087c0605205812a0302901c2f1025948060d0821f003d47fe1368712a3fb004433151fb8d2647e61e98414a3ef023c06e51f587a6017c20b490586ca403a47ec8fd120947ce168838ca3e30114097458f8212163c2994103820604b20f0c06503c147be47088e69153478445451ed843a0a42458c90b116147ae1ec8473007610128f4c199005619b40db51e7869a0d6c68751e58002203c48787cc921306648bb81b68fb71f6c48451e387a20fa2208c3d3082147864878878836706640d951df80c6021a8eec3d10cd610f41f451db8e26476610e838ca3af09241c651d58e8617f28e9c66b08821a928e8c76b0f55031e080812e818b031400280c6a39f18741f784cca39b144439d51cb8ece1d8433144af875618643d686bb026912a625485df095d47265a287b1168d471e31187ac826b1eac3d687410d02198a098c131000e04d2046c08d0006022a8e2c04508011f4e00087d30fa1470e3608494884701c421147fd92161ff2211c3db0b3a108a8e0c67d07fd46fe0cf832b03c546f62b085d28ac7060409645558aaa158c2fe51bb833e07828dcc67b0d5d46de16c838ca36b187426851b3808a04ca8d8c90f11cd46be8968b27015a2b228d6c101029946ae29485fca3531a0c2628406a34f204447451a58d16011c20151a391a221d2408c9111021468616e8364902b040c1c647d98fb22052140c2810719467e05580ad158d467624a85fc918b23f4462441d87b610728cdc3db083d46663d88c44a32f184c3038c46a32b05cc0cb489d913a24744694121824e048400f5193871a1d243c151918c3a15b28c7c3db084546360cf81e4a317185c28784cca3130e9c1e751878a5215ca8c2c91d113923e648388f8a3071d043b748478c2e13323f0c7e1108d46064838920a2ff18648bec3b10f5945ee488886e9173247445c48a38fe223523eec7dd114520a648a88289183237446051798fb622f28bbc87511a2204a8bac3a722c5230e4378911118545ce421890b100d45c6437891111d145be03e8e9aa2db0d7403e8ed0a2d71aec3805169a26a24628b3c36f063d45960d081a30719458e10e8266a2c30acc1548c16a2bf124c2fe515d876a1bf43d747e38fc6212418f513f877644fa8adc0c90fba1fbc07b480590c21fc648a88048fbf1f7c3f8515990c2210648a8840a2af0f741ef85fca2ab0b2c17551538742184c89951518a4216228a7c2ef228d4536038841ea2971b3c120514985a2451e10e83ad071945160b6861302f144e62ed9138a2871f8c45c8588a2830ef41dd8c5ca27f0b2c18f513d901e2386487881690d31f84434483d8fc220f23e7c7cf11c2193241cc8ff107120ce48e8832a27714a42b74913922a244a89cc5df09c544de1d68262a26b1f7c405513382da02a40bd913181ee44be40289150fd544b605480ab184d44ae24884ca89ef13dc6f484ed1c0913de27b85011b9d) (ReplayFast.packedGroup 6 0xf6c96a8074883f019c20f44058ad2101296ac425246d42468488ea300ea4a06212808ca1234b548428075212210dc216908f20fa4a3c7f792e920c6053c940902a91ef244447b52d5a10a01d421292d525d24b723f3c90f0fcd4ba68488075084a47da96ed09124763a8c8488075085a41f4831867d084a4ba402092dca5d30f6420184050c3a153c2fe84b925bb03ac79f52d5a11e10a483e843725223a8a966c55d0ba94a3e33e928ea553017c96652918076021a947c55f251d214e48e885307094936838808b82aa3a8a03ad091011601d40368fad00ce3a8c038924d205549ce1e682c6a49b4aec23280e520c647de39886b480eb022c0259091210a0f4c954807500c6019481590530d2647dc91d908f0afe105c44088d11036066c1e68369062e076c1369272a3ef019482980611f5a418c137804b00c640ac349819b07a6000c006923b211e15fc20b887b11022444468886f1036076c18b836723ee41f40a98fef060a425492d85390cea00b41f28f3f092e4bda8f5d2d323d641f215fc285071901d6848808b1d4601d49409063249a4244751929101164aa496a9053210a01d4940906300960f341b5836905a20c5c15f82fd071a1cc414282c4857f1a4c0cd83d31fde0afc0ed8819122221bc39886af0cca19f483e92dd07d50afe13687310d5e0afc33d92e1875a0c4a940c06901ca3eb2926c73125d101d696a92a900ea493483183cd01b649ce39882c4a49b4b54829804b20564214751807d02ae423c948814f1fde01d434992a907a6000c00780eb1e7e4b840bf9281025e41f4978924d10da49cc48792a110f249da971c19b062e4bd41af81db04da0af296ec67d0cf64b8c83e52d59d4601ac7d692a9065a0da41e692d4a5534aa48388063205648ec98152a9a0e2421475192dd25514c2e0bf812f07de030296ed07100964b74037806920a63eb434981f525220f4c0ad8fef01be489c79f890f250e21b497853098cf21aec3948702a5e34b4c94f52d78cae1c4a96ac0e520c5191e18c92a0811742443238ea3260e191c7519091210a0f4c96a923b011602148478475000e008401b803520fa3fbc79f853b261646fc978905300be1a4c984841720c621ec488886f07ce0fac251866525ae424a985c6471d46424404280371fde48ec847815320554c2601a8f3f01c24962983c3db08d2107a2bac19f247115c62b885f70ae94c1601b8086a607056484752b582a64ad2978c57725d70cbc0a652d987b2101296ad071011a11f4847815f25694b36950831725594ad67f792ab806e0212952c03501094a8e1c48290a53700d404351f788ea4b2a3fbc90f0fed191e848864723ee199494d8f3f01d64b34831529b8c8e4aac83891f7253640ac920908f02ba3fbc01e92a325aa4252951c66f0cea424c95a907ca5374a8c323528b86320762324c3d900824a92323d0850c92423c0b086468c934b64323d0712536418c03e807b00a647dc32486470c860f341b4836b062e4bc479f80df25163eb482992a1103a2174441841725d60c5c02992a1103224443e882d1029e04ec7f7800105fa023c1c6828301b94bc61e692bf1fde053c980902aa5b347dc0aa815b20563fbc969928725e14b4e2af856125b241f294dc0e51f5a4a6c0758f3f01ca3eb48fb92d320e24b8633292e120fa19d484a874126063fbc0a792eaa6070c142b08774a6030cbc1b452bf879a4afc1b592ff85fa0bc41c652fd8c2a190297dc0df1e7d4be60729258a5ef05fc06052f5865249ea976c31706d14ba635786b50cfa12028fbc07d23ed49061ed9240a5cf18ec2ad85d8a4831194920528b81d6037c831928b1f594a8e1ed81572546423a945c287237549a69348880a3ef47dc33c92d72516418a95ac3db0cf2010422d92a58992100a945d2b5210a4a94847842325154ad695a905325ce4bb484752b5833e4ad40728fad25a7055497551f7a3ee421496992e8a5e7131c25c85fca5a74a9484792ab25a641c22cbc5970bf94ba683180e51f5a47dc84292a52537423c0ab92eaa3ef4a6c82991f7211e4bb4831805102c241c41e692e906d14bb607280eb1f5a4bb479f52ad8b2a05328fbd29b20a6424c9739063255a41c48fb926aa55b4a6c9569052a5cf4a441e9805101ca03ac9738fad1e7e41c497792a106324baa956c15520564ab4978cf3f0316037c7d652ada5220f4c02892ef25420c5c18c92aca5df2064488886f02aa056c8158fef020200f40bf929f025d4bb634983d300a2066c962826d03ae207442e8883082e15fc975c18b20554ba634983d3062e0cbc950902b103a15fc42e8883082d4b9e0758f3f01ca3eb404a869300a2066c94892e120fa493493981d725cb09b406e527381d63cfc1e98819103a244442e886f11060fa41f58417092e15dc924923d24e54b8e2a09094a49b0f4c0288317065e4a848158819122221bc926814f007a3fba970c3d90cfa11c40208403080a4b7e26384b90a9e17f296ed27120e1492601e80e524923eb296dc17f007a0302966d2cd0d5e41f439b867121254b6633a9094a5af1cdc35752d582fe0c143b948e39222238c32651d78dfe1c0c3d291d6a5a7055c968d02b259f0cbc93552cd88b64b2e33e86b2a593011490852c78ad20c143ba52c5812a03728fbc31725221a4c0cd805307a60cbc194902b029e)) (q (ReplayFast.packedGroup 6 0x8c03a868f03ee1a94473890f102e1c6c815806302024aa2751c02300ea199433591ea973f00ec0424b9d83e64922490d24f24f923c60308085115f001406e40d581aa22ba43ac023092e128c43a8f3e8acb01d434788f10ac9240e8f786a2917b105c44088d111de1c8c35148af80c23eb229fc0630a7d21be40b81d704de496229fc14d000e021229bc6bb0cc50fae01883d311d2239c488890f10de21e41f483eb082e105429f85370c5e12342fa88bd0b1121d693d92328f8f1e3c9144565a5e21a8a210c19f065a077a011cea300fa008a20fc09b01b9078e0cf81e280473a8c03a8023088a41f41ec844d211e10e496a9084880b245445740238046107c210931681170f4433592508047022c20f85770046423c75180750d2a421424383d30d1e014c20b887b11022444468886f11de4a240ae90951fde159491491d30cca41f41ec8045080915960ae8fef00ea4b1c83e866b004e16f41f5441f8aca022c20f90631d460cbc3e38fef020246b4006800300d23eb497d817f240649ec05f47c78046423c0ae8ea28acb10848154557900a0f12210c023211e055c751432b87a64c4a047c32d2479022e0118b9f211d013e2b285568047022c2c8808b1d46013c19587c70116023c8158071009e3a8c03a832f247a46fc8d6909520a63fbc334869100461a948b884208f8f023c815804f06630cbc198442180e246b47f78075229a48f422c909520fa19a42a0828187a20faa047c7c720a63a8c027808b029e3fbc140808f20fa116497c408f829e3fbc03a869103360f6c1e8866b004e1a9447488e71222243c43787d1102e0fa494f923f092e174c18b81390c761e0c00086570e8e023c8ce428180ea1a44210845920fa0f44335802705021a8c473890f102e240a140c075050221d4468881b120748fc18b8330850301d43c29095060a0a02210c3db00ea49fc21047c7809e022c0cf832d2471013e838841f20c63a8c3e38051009e0134829902b1f5a0a1c0f247c781163a8c03a815b02aa3fbc8158071229a040422c814d031641f418b83351f5a0f44335802720a64bec0cd869125de07623adc19b03b11c6e0cd869125150a0603a929d0d021c5c849408b9d4601d484283d30d1e014c04582810aee105c44088d111de1c6c91486690cd6425483e92c71fde053c986471b850216548158ea3210a014c04580750d1e0f4c1408577082e2204468881b083e418c38d90530336076418b814f1fde0f341b2830524f91c6e20f9063033e0cb414481de8aa70ec41c64281a10a022c751805300ea1a3c20f906305020cbc1988783247a195c39e90950cd248a447488e711d6244448789071206205c49083c720a6066c0eb826d0e261c5439690930f3e1f1c3ad83c123410f1e14481e4850342140458ea300a601d434783d3083e418c34a902b0502414c1e3814f1fde1c6c24192c7212a19a491488e7121e205c43c9277247d0f1e842808b20563a8c03a8695029e3fbc38d930309050cc693c80748503067c196878303be1d2414083c706d1022e838833120a6022c8158ea300a601d4347841f20c6056c9878fef0aa6003400180691f5a489c97d91b124cd154e0808075255220740c5885d1f5a23c497d922925a64a1a198cea3066241c42ca9270866341c4751841f20c64934815806f02b63fbc080814d03160cc47d692fb007a49ec0bf9287017e156c2a9931083cb01bc0cf833503c9107e751841f173a15dc975908502ae4c5e2ce902aa62b1e3403a52eb80ea113410583d30d1e014c20b888111a205840ab815d11de41c48158fef02024a2484a830501d63cfc01e92e982fe04b2944c6690f1648a25cecea3083e2e749748157205601c40ae92eb1fdd2e7e9448ea2973b01d4751841f0b421a542438075041611345cf85a10b5e16a45d092fd17394c4e2bf8416a5d34ba483852f98abe1752195c0510656067c82948bd917a242c465441f883e423c2c8841f25f23a8a975c10125d54be607292991f590cae028804f20a640ac1959238a5d34ba497c8ea2a62302642fe530f8f1e01d2974d2711d454a66036918e883f107c84752498e461a9a263d299115d107e751908500a601d421c868f07a6082c20f905325d241c42638577082e2204468881b11de4a8418b836724924c362ca902aa49301d421c814f1fde0c1484a86690f0a48a2263cea324924ba4838841f20a64214751807508721a3c1058695098e120c0a78fef258e425433487230f0a1a8c5e188e7027a243c40b923ea60749f4963c7410d0e4b1a263c14f098d4ba675181552056165497444c78e363fba20fcea3249201d48428ea300a61a540a78fef083e131c24152e9a10a01d4751843904161a54974848302aa40ac0ad8fef0abe011406381910ba54bc63918074a5d301d4973c78f17454aee35e85fca4934be4815424f849e0e32848c073231d131e02283d9033e03940758fad1e7e01ac04a9249003e131c25c81050bf9107e842807504161c6c973858d0bfa01d434783d30872082c38d8577082e220446888ef01d63cfc92484bb083d1c6e03a843907a6175429a855f25a6158483e90950f0a009c1f591712451107e84986670e361a8a03ad09107b601d421292bb083e3a8a920c07124814b762a985fca57701d42129091229a40ac96e92baa29b0f6c8a652dda122) (q (ReplayFast.packedGroup 6 0x425624980a0a1271f5440d508f893e478a842c0e901c63cda83ec00110d941c68b88b9ca0c72e74335803111d245ec14050538d1e47e2815c05704de1a440eb4b9d8cd61a8a48ec92124d23cfa48ac6790d59243e24f91dc921700a429d849f07cd2406349826f12022482483c6830805240644191eb03ad23fe47f906703de415a47fc1f70412412a479c2892375239602f928c91bb1a048eb48db873e44ca20fc03d083d23463488b9c919f0e848a548cd80c20212465c06f236123261ec92528c8f017c32348c7878248c20bcc16d02f11e863cb87a0836306640d841b7833206da0d7c199035d06d60cc81b482f705b40bd417d82da05f20bac16d02e905de0b6817687cb0f441f243e787a20f9a1f6c3d107d921ae19d913e83b7066c0ed41d58336075220bc3d3082d075e0cd81d688270f4c209408b8882022a406c86b1019200643588008fe721ac3f948b591ba236a452c8dd1169226646e88a4911b237444c485d91ba22323ebc85d0fad1f5646887d491032344440489791fe225a445c8ff1115208e47f88228fdf23fc3f7488992162222421c90b1085208648588208feb24543fa47cd922a1f32449c9151125215648e885481ff247407f4093923a024a424c91d109122ae48388aa8003243c000473f92021cfa35cc8f30d711936472864c8beb233c2fa4859919617d242bc8cd0be9215646385f48feb23242fa438590ae0e123f2c85907091f3642a838481ff1fd407f40938fca024a000c7cd00011f563ea80008faf1f5c0004fef8d26017c26c91f89f5b018c9524f3f80be4a8218ac3db062938fe0ce922283c3067c0f0458f87be163a490c05f23f524461ee91c2917b0f648e2487987b246a243ac3d92381089e0d0822683bf067c0ef449587ba12520e3c19d038d07160ce81c4838306740e041c3833a070a200c3d90801101e1ec840685b7068c16d453387be14ca0dfc19d037d100e1ec840287ff0f641ff486f80de4a4a42dc06f237d2076039918c902f0f648d247d18c46457202ac05900be3e8a011c7d1210a0154011805924b11f46211802284d71674132c32f247901d629a926c80b709941c4826a8047008c02d806500ea423c40b87d100a9205e0118075211e016c032902b00ba42143e8c467233501d6011805b00ca4ad4815405ba056414c03a908f02a63fbc02d8055004600dc033808480eb008c02d80748acb019c043408b8062022a20fc17f066304b400a80be80eb01d402a40d580ce466a03ac46707b61644922405581aa01d48f787d120e2035402a859506610fa635d86fe80ab035403a9085004640ac40b8fef02a6423c49080d52056205c7f7815120e21594831841f079a0dac1b482d100aa0fa47d6441f879a0dac03a82ff24f90fa60118061071a0a0c20f41d9a4ea47e202ad02b102e3fbc0a890710046159483183cd06d60da4168924d03b2414c0cd8153211e0234239907d0062480c07e8075210a1a3c1e983e910ba1f5c40e805525c63cfa1f4d08507a621dc1f488752125076681588171fde05440ec4565a056205c7f78153211e480c0a89071004615940f19052902f035498a908f01aa4c3c0119071006e01d493f80848acb421403a81f30d1e0f4c2b2885d103a4a8409e88bc83b3076483847d1a61e03520ecc1e30045035601180750d2a03540ec902b00c60234042803b08fd192601b8e4083b301d484280d5211e10d434783d300461a542bf815302b2105c7f79071110200dc468808d010a23bc23f800f03b21a7c33490950ad249b20ecc0d5211e054c7f781d900ea421434783d3086a15fc20b888111a2206c0ac9071079a489c0cd8715058a09b40ed831706c20bc492641d980ea421406a908f086a489c34790630c92489c03a906303e60764815908503361a3c4374649921e239c5ce41d980ea421406a908f086a489c0a9815903b23fbc83886690cd64254963907c87d71a0c32440d580464a0406a83eb0fa24b4483147d181aa40ac9019227033601d4842868f03e648a4473890f10dd035642d8fef07d6480c9138075210a1a3c01180fd03b207cc83183cd011a0da41b58473062e0b4483e803101aa105634f8715249903560cd8075210a1a3c1e9802311d2239c488890f0fa2205c43c800103b6105413680d500ea42143478023010a001401a8f3f1c7e4b0a926c2c5228e0b1a0ecc19b0d1e0f4c91488e7121e205c43c927703b1216e011803710b640ac720c0630109216e01183eb10b6418c046847320fa39040308fad210a489c901819b00ea1a3c1e692bf06d20dac79f802d1c7e1a7c38a8ea3858a45241634e41a556008a71fc3d311d2239c488890f0fa221e402a813b082d216e9019227033601d4842868f07a6008c0f9922911ce243c40b88792542075c20b831704de15dc09e8fad205601848d643eb87d61094046802287d701d4913907103ee480c2d090850d1e008c7208e3f1d4648a47f788e702a2243c81583eb102e018c954907d000e11cc043480b90160e1446e885aa44f414c91380231fde492601b923980ca02128d8c1012361489e011905303c6008c032907102a24a4c8155203804601d4334866b212a493c83e51ef8f1a423a490c42b124241f20f1c06503c547ae42e881c8e3707dc38d51b1866a05328d0c03723bd467624984d0a1271cb48494ea39d46) (ReplayFast.packedGroup 6 0x8c3e3905100ce4a723e3c023011a105492c92650f8e422423390968f8f4704937846720521e3c83783cd25da3ecc7f692bf0f8d3ece34883d100ae066c07e80311f663cf483e91dd10da238400092758196076a937d08700ce4a22932cfad01c63d042338f3ca4b3008c3c6908900ce49da841d05721064152922d275093a47728e0d1c108ce49628e0d08708ba41fa841c7932099105604684250046105423e846908ea420c7d18faf1f563ea402a869323623e7c2bf841710f645ec0a98f9b006e021400781591f4e01d495f8efa80eb00b424f925b07ce01d47da51b18d26018c7d68e411df6001c0108037093e05347cd83170a760f9c43688e103b609b4398871325620b1416086c3079609a2841c08d082a11f4011908320aa44fc81080e31e6a00d4952800d02b2054c8268fe5079a05fc0cb91d7018144fe7d69292a107023420a847d084a008c8418fef10f645ec8d8913f01c63d0401a92a51f5a0034007902d01864704913c17f025e02fc29a8259244e0f928e0cff1238200c439b91e3244f19c484c51c19fe2470401883cd23c60b1c3389244a27f008c046842508fa46c47f7887f118a21ec8bd84d9244e038c9378037010a0034007913f02fe04bc06080bf0a6a125c12c83e50ce24994818513f9e4e44fc0ac8f390c6a171c29a853902660c147a3526f804602342128fef10f645ec8d884d9244e038c4858fd924cb15fc6fd4fd99fb200c429d83e7092e127491982592061242e93f890aa44f21ec8bd8fad1c82008492d80e323df3d1c33d92c092173c9c4858fd8a363023421280231fde21fc462847508fa41fc0718f3b006a4a947d6800f204e15fc8d885c7244e14d495e51b18c6a41fa841c08d082a11a423e9087210600d47d69029254a003400791b120de0f340a98fed02fe04bc06081970c3a19028ebc6170c81420e046841508d2008c3e3c0e31e791056046842500464a3420a87c71f463ec47d78fab237e11cc02a8fa90cd649f44878efb1f5a47bc7cf88e711c21c6c7d383cd06d24b8c1b547c7882a4a3404684250046499423f87c707a6136402c926f033646fc7f7887b1106038c8bd91eb210642047a180351f5a4a94817800d001e422c84e8259017e05fc7f9803101fa1f4c06581db062e0c649359074a117127433883e523c614d401892bd1fe5420e26c805924de3fbc8f088e7110647ac8df923125023eb48eb908b079a41ec8418259253f1cb4163528189b201649378fef23c2239c07191bf20f63cea937d057209e1a3c33591f923c2239c8f7508d80623f62845d06d20f719ac8f747c7884a4224828907b0d22015c3e3866b20de0f340718f3d254a47bc47488e711ee45ec47092ed03b609b415e82c50452096438a908b093a1b748ee879f006242349378feca4cb109401d847320aa425c84391bf1fde478404288e7001a48c484c9265250149d6813903123ba096424b92328053243c0148feaa3af015c3e3871b204d41f624b849d246609648454fb387a2015c0cd907c8f8f19ac0fb86a511d2239c8bd929f121e018c95287c6882b4a3404684250046168423f803b082a3e8c7d88fab237e01547208f9f0afe105c44191e123d6239c38d92311f4e3ecc042800f23ae13ec278872d0d3e377c33483ef02a63ed47cd83052365475e7d5857f082e21fc462802302a63e6c31a85c71bee14d40c8812e882b023494685a108fe1094011841520ae414426c80590d1e47e48f088e7246241640718f3504b213249194415811a4a342d0847f0076008c8df91d7082a0214006800f00c640bc0718f4302a64c2c7f9441580760234042800d001e018c20a52618c321e9a20ac3cd084a008c07192a924c2054c93a8fef0afe21fc8f088c511ce171c29a9231254204bc8d9817f05e20c147a38669082949d679e930b1fd9498681492751fde199c38c9260a55318d401152a19fea499478952759e4e499481851d7a51a02342d0847f0076475c83a808500c649d28ebc08d251a168423f803b010a018c00691bf084a008c8eb906f1fde478447380e31e72499483b92318cce1c6434f51d7a37e10940fb929f11ce475c18c9230a53f015c47091e10e363fbc814529da54a4a4e0718f34a51b019c8c7528b91d245ec48792a51df54a26952928181c63d0293fc1531e2549de9529276a4fb45ec47491eea4f3096483b527781c63d0a93ac159205d49c63c8905ca4db18542b652678c2a17f292cc47320f5494e348842520c241947f7847323c2494c82f51d7884a11cc816879323ad494e4738721173948c602b9230a4a3185c26540c3892e1274061924584b24262918c75b11c2239c8eb47c79e7a3cd479d8fef0cd6478447387c6a0fb0244016907ca38347047f4815320e5489e7f5815320fd076683a8f3903b241b2911c1230219243e016890ea407064c6af51fb827a105a8f7c7210d3d240681484d91201475e3908642a38b41940a98fe6a38709bc0eb51c182a205647f851bf8d221a4c84451b182b2421a2b2c03b0ac924068108057205240bc81181f3120146a6169810c91ff23fc83a904d03e6417283ed07d121d4696016868f121e457693a8416a29717ec26641d9805a243c34781d88d53019447946a79e4e40bc81490270d1e136402c802d03b2243a321c6a90c861a9a89fcf270afe3d02899c0670839)))) (q (q (ReplayFast.packedGroup 6 0x47160df800323754706038841ca3631a4c0eb45538eea1dbc1688552a2ef41ec1c646a980d61aa28b8c105025944fe13d88390fc9427614582bc8d4f01ac353509b90a620fc17550998d221e4c8e9508f8cae1dd2846c03f0385422e33f86aea0df1a2c83747458e8a0b6a7d1c68b008e3e8a844d1bb22924a52843c8bb0b09420e0208400a0ff1a2c0238406a0fb0264488507b8d86089a83bc6570c9e1dd2838c303038941be02392d88b17162c2fe506d896217f282cc55f117941463048521209f12ac44b8856a0630c040e2502f8cee478a814c677211d409e23b86b4a043118418a4ff5848a0e3217dc631032d096e17d825a915f22bc0434ff38e4a10c43514fef8072070a7f6d1e322e21a8a7f5c68903893f961d691629fb319fc0e14fb3902223a435147d990ee1f640da4fb18a760a0212dc25b037d3ebe01a88cc9f5715fc21784169f5300e40434fa78cee06cc8bb82809f474a548dd81c52292070a7cfc68b03893e6e23c808c973b00ec237808892171a2c0e1490180ce4c1a455c039037d21f640881b48f97005409947c785164b1238dc0390109135634881f903ad133e26785f909a91afe349805f11c24b940eb46a9851e4632353c28f2375191e838890e8ad31a3c47488e722f647848ee84f123f1156e2ad92dc805315a401480650046021401a8efb01de23cc7d2432b80ba0caa2b4c02900ca008c95286a921091056406817a88271afc04843e585a20c2a18cc569080d030e3618091812e089a02ad1710d3d00a60468425004600a40488fa31f4a030c7d580550d2603bc77d8fad1f3e0c647d7847d08e63ec47d481f30e4a2e7447388e123c247ec91f4319812200a47d2802301de3bec7d68f9f1f4602340618fab0d26015421287270afe105c43e8883230247ac18c8fa707ca0a7c15781db062e48f431a8fb50f0e1f2a1f2cbc30eb60c5c2e1836903262efa18cc1ef0c8d07662e181d881873e94212846900ce11747d88fa90d2207cc392928b1739024601480230632008c074808d012211d423e84250186008c7f7887b22f600a4209906520be408c842815302b200d49528fe720ba0034007817f25ee04b40978497060a14d4835867507c9024601180e9011a109406180231fde4784473888323d621ec8bd86930336016426c840907a600a4833841312021c6c82e9085006a4a94006841520ca494c239905f0cd641ec34c8091092e4bdc0608fe7006203f414087d30a6a032c2e981db032a4bb220ad0670812109401185a108fe10542d0923120d2132497b91c4882b1e2c83592c72389104e7d69084863303a482540c3804600a406180e920c107662d78e248187019c952908480eb19e439486ae8053023420a80291f464a347d5805500ea3ebc23e8fb10f1e3e9c967818c80eb02349468fab0d26109401187911f4e030c23a8fa923623e7c2bf841710f645ec0a98f9b006e4afc0428efb001e01d2061c78d1f6100a60468425004600a423e846908ea030c8289055209e136402c913f204215fc209887b22f6038c79a8035254a003400781531fca05fc97b812f017e125c29a825907ca19c482c40c3811a00a423a846908fa1054212802303b2421c83f83d30d263fbc43d888322f647ac0718f41006a4a947d6800d001e40b40618319244e3fc218cd17b00ae066c07e80310fa6478c065867103b6426418c873704b249cc83941d9811a11d4212802303b213647f7887b10fa45ec45580e30d4e1f1c4858037010a00340078fb30e2a1cdc2e1850d092e127497b8f449f67008c7f7887b22f63ecc0bf92f7017e04bc24b82590a6a0f943389031257e056483b4fb39e4e05647d98f3892173fbc43d917b01c61f1c43e88ab09b2242c38a87370c6a143424e8ff502a640c2485cfef10f645ec07187c712163f640ac81531fd23ece1e68ea386d23a8c1b5490b81c63fbc43d917b12151f1e7d68e410042496c8f746a79e763eb4813815920da4afc0a98fea83b3023423480230f2241bc0718f3d1f5a4afc81481531fd900a620a808d084a008c3e384d900b200a482b868f23f2076482a8473209e19ac0718f350e421e3c048904d092e0f341b492f52465076682b84090b421e2c841847f20b60f3496393011fca054c81040298046136404684251fde21ec43e917b11563ecc014909708e642040718f43006a4a94006800f2116427412c9233017e125c0bf8ff300620f9c29a85d30c6206542868715058d00a621280231fde220c8f5887b22f61a4c02c8409205e07641e6836906d60c5c0ed826d058a0af4353907d25c600a2048c87d115621ec8bd83e50a1a14d431885d280530f3402c8fef110647ac3498369062e076c13682c506d600a418280e30f0a3d1a014cfef10f645ec0cd802901c63c4c018872d23ba12747a24029a2f601641e98feb1e7603f404880290fa541f61d683d9007611cc04280110e5a1e1484d87410d0e4b8c13486c30cc51a9e212902d08e6409c35392bf211a49120ecc425205e3fbc44191eb10f645ec02c84d920fa1c6c839847303b241b401a92a50cd6003c84491dd07ca00c429a92bd1fd1422624b849d24f248ca83ec78f204940be02c84d900c63eb472080070076053418b891d03ee0cbc0ec4fb3811a008c20485a108fe00ec720878d205e056483a80e302a63d0c95f8ff28f8f) (ReplayFast.packedGroup 6 0x174aa08c38d22ca088433153cd875a4f32a07c3ad05a21df41c6821f044247f406e540d974e4df4555540b875a0b44197877d071a063410f82210192037407b91fd014606ec02d5409949a034c4da540780fa2f22a02c21f01b9500e8ab9200a8030e5c38787b5075a0ce46558e0105460ef406983c510be20cc13d821527994ffe01d8e40a7fb48249fb806d090d4fee5b58ba7175e2efc9fcc48d01a613c431784e2a7ef01849044ff5875a0bbc7fa53f58082101a9f9c01502994fc615782a316d54fbe9e593eaa27b44f40da53ed8e8e198a9f5cd8f0f623642946c489251a11fa9f4cec721524f9e032918ca7cb00d49f1ce4127c302149ecc06103194f4e9e993d8a29f08741d6914f04c14f7e05e8196a7bb0dfc13b53db87de132a9ecc369032e0b441d7838d26024f5e361818d27ab026c11353d386d2065c16883af071a4c049e253d184421c4a9e7c1b900b54f3613182ef07194f2e3da87b91c554f26087813702c54f1e0948188a78b0a340c653c39f5a3afa9dccd072772332a9e0c77d0cc54efe06984f101f14ef605693bb89e24baa9d1c6d727454ee63da8d04a76f0ecc05e8266a76b034c67553b381a609ea9d8c5fb09954ebe1d68129017a06229d6c61326554eae1f8868ca7530fbc2b853a7871609a217ac2f504d14e9602d8269043a0b129d1c0ad04814e86446882ea73f09ec9cec83310bd4e6e0bf830aa7331fcc4535395875a4e529cbc4f127054e5615b81bb043a098a9c1c0ad26694d9e38686628ad3109c2b4534b8c4641b2191c42b064501562268054a6771a449b344998bbe1262997c39f26953fce3478ff28c8f10f432351a58862469293fc62b2705470e276933aa133188c9975029873649fa7d8c1f721313eae02e8faa805700ac8144fa780663e9a39fc0311f6105be02b91c281ff05bc07f46b98f321cfa0b8c79b0d71024e0b88092a7270e7c9a6538187464e02817c033205d46c602f91b083831a240e052a788864a9a97bc3a125ed4e4633f81c484b700fc12d502b83e640aa91bc3db246d0c6634383189217011c485531387564c4a992c627264901ce039841c9c7f011c71f52fba5f608ea9a6c61126994e3e30885572699049e0938188a71b182c08b83a302f14e2e30b85130c814e261c982a907894e1e306932aa6fb18449be5385855a236a9c1c5a322a149e61d6927906194e06309817aa6ff1bf48e3537d815605ea914cd610f66357a262c4b7098a17f2191c68f004e19ac19192290b7a16d48ae82808647009c47488e722f6478414085a926b50c86191837706413eee3cc879b0f9d0dce1ba837310ad135602884d480ab19ac953878b00a90c6602283189cdf00cc33b82809ccb3994737820b03f23eda737cfc503e23eea732ce651cce07cc737537b853e3e947db81eb1ccd4de62e285c30b6a36d29bbcb6f05462e5a9bac72d2561240e001919a83af240c0eb51ff8d26017c47091ff03ad4dce019867703654dc637a80c0a3fb004c8fe536f8cd6478a9b6c4bf102d097e01f868504be070a983c255260d4dae01b812ea0e31a24838535f8d0e4d7a9b4c55d0ee94d9e33381f90d454d9603991baa6c721841e2449b89362152358c72f0d614abe35d92aea6bf11ac9af53618016198a9afc55d07fd4d760228772a6b7014c20b5359837209829abc08509054d564ae80a912454d4e55d80ab18214d463978518a69f1ecc61351d18c3e0ec48e84fa380e63e8a0e0c30303814d36057817a8dc31b843768662a69713b430180af02f6489c99d53498d061a042b55347909a218a9a2c6c10bf94d0e303927ea683050c0a4801ea67f14a42e5856ca67b15442e9533b8c064baa99cc6eb0dbe198a99bc7630ed2198a99ac2a7266701f407d5331a31e120245fc7dd117d4cbe37884d2a65b181c99542438fe6237a05cc0b9031108fe1218371047d4cae1cf80a902f54ca68898eeb085a446a95bc72b256d4c9e213843f1d994c961db87aaa64714842d48546a64341f42fe52f18c4e4bc298ec393052e4c7298fc689038d12662f584990a894c7610b8240a6370ec498cc6c70f594c5e2908854a62b4c5466c8347196d4c561a9833b1a454c4e30c87aca6231d5c175530f8a5e0432986c3ab0f594c2e035918ca60f1a140e1483d84f620f4271508f8d02423c38153038e8e14ca115c22b05cd45a634281c082fb4bdc8b4817ca5f70dfc17452f9905e44d40be48a5906609ea422c6890d0a1eba2f7c2eb107e211442988a50bde151a14dc2170536090297bc6d70c1e1e82978c3b70f594b96414884125c94bbe1bb82eaa5d7123425552e584820dfc17552e38efa4b7637786e30cc54b5e18b81cb0696077c85852d58c320ed43d686e702694af61da92bca5a71a0c96c52d185d61f8445b52cf8bf61342961c3b5257f18643d552bd8c324a0295ad18509c54aa60f590a6a543203445b529d8a52167a949c1cb06394a2e24684e2a51320e442752818de61eb23f2c2cb03961f9441c82768fc704dc3f1527f822a05e293ec31324f30e2c1315277a5ae1e0a939c6d7169949be4588542a4cb15442fe525b827a0c7a92cc2cb10a5494e91384a6a48b04740be523fa44e05f241ec83d114d48c68ee8162a44f225c40451fb8d1207028f7c4950bf947763f887faa2e3010c8b841bf808606fa8e9c67f0381)) (q (ReplayFast.packedGroup 6 0x47a410754b781a6380a9fbc833195a525ca5f8e029feb3fd4717835b195a0ef41518197075a2f2c03e93f705a21e041c68e23042a380c2da94b70fd21fe49df816b298a379aa5bce03114b034c45253f7979601f4717835b195a0ef4151949706d2352c0ef8e03213e3ab4069872d287a3ee440f93f7034a083aa21c5c50b7638529e3c621278d3fd69f88397296e3fd41e287b5077a32aa7fad44310ca1fbc16e94231fea4fc43da8dbf00fa530c70054cd80064632a65c2c9061553260468ebb298f01f403f8ba0a98b043ca1c54c381a6530627a80f8a97f034c13e549f806e0c2a9e5d3cb293d52f60059204a9770d146a55497a92e352aa5cc38b062552de1ad8359179152d61818262a9670ec4a4e46dd814605d236dc55702e9191636e86450db54c1e1d881b9260e0bdc3d454b186e20f12a57d3871c2d520ea41823aa74f0eb49d3830aa95b1b1c3d4549990665262a55c6f500b552a62788dfe9bbb14146ee54a78de64bc2a52c7f1270d04d68ab8134a947455c92b54a19932072c69d549f9c5e1efc716549d8de2471a9cecc4729324e749c4549b872a4df2a4cccad188e380c10b93b2a92f2f2c0e58caca92b102c2d890d6a9270694188515396b62aac5d09153175d52460d1944aa91f128c875548d8dea492aa45c2210719522662193ad168950e605e9438a2a713d48a9548583963ee2a30cbdd275a2b52a27d46117f1510e3da8caaa87b212441981cb0686510aa13c0d31ae94ff61699146a773036ca27539ba84638cc9dc939b27fa1c3c6048c73111a35a428882d11aea034c3858197075e18941c694270dda50f29fed423277238cc9cd870f27f902e609280b8a7fb302463982991aea034c6398d1517260af41a481cb1f7e4c2c84f539ba90a36443878c731aea034c9cd835d17254e6e16883ad071a065c9cd82211b2227ec4ff878125c64f046c386ab03760fd42da805b0ba64ff47e854858e1e5212a43cfad0319521668a8d91069a31cc6ba80d3075a2e4c0e5807d053e077c7dc909f1d5a1cb49fb806103720212a41c1a506155206069947f877e50ee10b8299287551f605493ad263b4c74a3bc82d1011518e064818ca8c34eb457a5443a5260dfc13a542595ea4df46945209a40e000c9045423832e4ee471993cb28c2508ca219424a86f0fbc99f5425a8d250941d7870b286e0e34113800d002a026c04f818d029a517e2cd85fca84b1894a12543785aa077c3858397283e502ca3483c510c2224ca3e94370d56517ca3b872d0e6650941f884cea84b0e5ca0f9424a86f0ebc8b2944d286e198ca318a3aa8fb0b54a3483af22ca061c8ab86630d56517c15e9477a0ba431c84f81ed1fe9517e3448685057a51eaa21c19728d251dc1d6838d2736088410f916528fa23243a0945f0ca61bbc35581bb0eda016c1858733023e060c09284cf003e1254a21547d875a0c349f88245049a51ee864879f2195517ea2f86630ede51e63109156a7370eb4125939aa8ef1c2c16a838b075a45943c1947728ea198c3da8a80a8ef0e2c38582d5075a45940c380b701624c848ab93410b1a198c96e818d0d5606ec13193fd8e664ff2a3ac3ad0dde06ec1345321830e02f499054738b523852a36c0dd0319508ea369423032d51c610b943ba8764eb2a11c2d1075e45941c6870b044e006410a941f072e1ed46558e010efa0ef4069827b106a20a4a1185110c4a1b84a13546d8e1651b40cb546f823e049400f546d85a20eb41c6821522ca1ed43c08cab15023804710877d05460ef49e080d328be06ec13d874d0eda0c2c41a8e15021e10143059322a8d71dbc188546986b60d146a45467912e4eeaa32c3ef099d51161f8876d2889518e9de87b51c01518638793caa77b183c36b93bca8bf0eb4186830f0376060c8ab8662a8bb04a40cb545b80d60632a2cc06f0319515e09e8166a8ab072c1a1909ea8a74f441c6545187160e24186544f81b2007aa26c999133a198a53bca7714f6198aa25c2d3003d51263889447875a451c8b282d50cc551162e9928ca88717f429984190b1a11faa20c61d07de4ec42b5543f857a1ceaa1ecc0918e60a6410b89fb13fe50dc9e08b071a2a4eb41df943b914a200a446c299042e0e8430786d7015a4e8c417888d277635d2a1cc625031150de1d7862522ca455c33182d50e8e50d61c6942b0bf95096a0583c510c220a4a125433a51a000c01d918f090d50c615782a916b550be01f8312a85b1c3c15e542b8922124c113542980821222719d3b927de38cc9e954278186089c04f84d0a84b1ed4a11ccab188a379410b93a2a83f0a8c1548bdc9fb300fc7ec541d80fa4efaa07cd3301a6318aa05c3bd2845500603e80f89feb1ed45e44e33a83a3fd4a00941f279a087c38780dd00d61c2c63989fb13fe38cc39d86ab0cc6503c5c987411a2a0a7c0e590a90f3e42aa719c70f0f2e13a42888d690c1e35d46b4848d18e62e4c14f93cd043e03740368061031635d41b4807d0f02502c7198ebf1d1a361c3f7862f0b02215aa00d41d2801508e1dd8c62a84347f4331801901b95076a0e941fa6020632a0ec70f0dde503c1b4541b85aa0e32a00cff528010fd61fa876d0d19506659a937d1ba9505e3288782a82b4e9c1894ff58e1e1cc439983ad1fea4c040c693fd24124fdc036836909061e04a07941387ea) (q (ReplayFast.packedGroup 6 0x62c918810f022e0c4c69d874d04e2503c9bd427195ea184c1d1808d254a02141fb805b000e1b1c0a687a1267e246430e9135284906be1d6948b04520b7403e802b035e0eb40dbc38d043e51b20d7cad5136a26c403e83ad026e48c40878117062606bc64c402b853e072c091904b2556023495280851ff210947a480210076428433b81b71026468c39f802b214a11e485141d182223f8c19c83ad07160984952827103a109ce03e940f22d909c61c5826101460b243cb8137031625d46318af5053e4dec03e816d07464e04755827304e2202a4bac38b04c2028c13186c700fa048c6558ad50746184c9c08807101a1ff448d81690f0e1e82091c29f03963aaa088cfe316d62f245c08aab0222048c002946c82470eb419c8bc903a22dac1df897712ea53bc091813d177e06347e3838d261e48027e3c3ad280a098ca46826082472f244bb83ad02460c4c1c69201021a14ac297933d176e045c2de8fe08247184c1d18977075a043c0bc88070ffa059c2de8bb70246534a4bac613074605b44bb8797075a3f1c1c6810f060a085490081790246200c5db88530ea242ac18d903c83a30e2c13092c503190446555861307462e041df8339075a08a416e81370316537ca4594e7071a087ca7a800700420534a7c83130e9a0444a7781d101d601fc9c08ba1101a246c3d086c700b601042ca859d090a25c6397848083a325cc4bb9231022e2edc0d7c76d0eca198a088c13712ea25c44b98977022201fc5d087b1178e1d042ca859d0cc62324355848482233a6c9188eab1cce06bc08881d101964792a7cc6130746043c01e812b02f2016c5db880d0d8e1d44a7bc91b0f4153d64b98977003e4d0408082650625539e09b8aab0c260e8c1d680771c823eb4955808d2462001c01d805b0626045c0a686c70e9a2edc3d085cb0a5224648c891352819537e164838b04c2028ca6f93809fc70ce41d681b906060bbc18080851ce23f8c7e4829f136a318c56a807d071a4804086852b0a5e32646508117027a39d27f1c97717922e04555838d24020434295852f176e2efc08b8751027a3f8a7e3c977071a4804086852b0a5e2edc5df8117027a3f6a738c19d026e062c7e389b516d632ac56a807d29ce0e3410f824d268232842da81690ff61fc49c080e11ce1539e7639371849a0e327e3cfc7053e3f261c6824d00fa3b1a7e3c137033a25dc5e48b811f8e0e3410f824b049a4d045df85b51f9203ac0728f0d0f3e3c3a7e4c1690ff22124190826f1ce13f1e1c6824d175e034c7e4879f1f8d3b1e764879f1d8d04961d6838b05de098c9b8826080d704948dd806b28b104967fa94f529ce3454168833713fe0492a73cff529ea31cc2b38b9303960a7ca7354f58ace53ce1d683ce9f83399c77f80ed1f8153c67338e5701c63b02a77c2a5053e2f1aa6fd4df063d53b67558fb701be3d22a75c35d1a9153a60e5834b213d539e1a4909ea4d70e2c13045678ace49ac1af82c529ce1cc41af8ff5172601f46c891e905ba4e6c6ad87810b8a1a742eb8ef0a9cf49ac2b3835f29cd49ae9358566a9cf0b148f482dd273602329d7c621275d36f66df87b11b79535e3f787fe8acf516c2b3549f80d646eaa2dc86f237b1a9c0c6516da70244bc0794567a8b60aec8f494d705a20cdc0a5949f031e53641d682d1291647a43be9165071a0914185830d021e1d348de85670eda53a470994e70b7a45b22b3c76f0cc6159c8ab54e98e9a1db43d894e79c422d1c70a8613271a4a8499154e58f06194435754e381f21f7c41d54d7a8b647a4a6b82bb29c332a43d88caaa4630e8c9189144a9af516c15d91e929ae536e6a387b11a91535ea2d94d723d25374a6d54df9092200aa6ec07d297d536e15d94d9978e39ce3d88bc89ce339cc3cf8e709d2b3a5c3cf8e94a9af0eb48b294d7293e018c7208fad05aa4aac00581b9274e14dc3408310a9af0eb40c6916500c2021495292ab001606e49d383110d021d0429b54d58f622f1aa68c0d3175d527e1d68063293e0212a2dcff513fe53440ef94d528b646eaa6ac2d1024b051c0a08125032d527e0dc949ea9a33fd416294d118e504961d6812529a748041c64125875a06e4092830aa9a33fd45c9807d13f627fc8f483ad05ba4e6c6ad808d297e345416892e329160e3493d8781278236441229451274e46f49bc869d0cf63bc2a5fc1cb06923ab29acc07f1ab547a67fa8d93297e0f348f48bcb00fa2a249ac82b10e1a38b29acc35f26b2533e42d86a903194d6610e8e2f17962a2454282910e1a38b434c93fd279a4d6403a8ec4a98b00d413051e99fea364ca5f835f179601f471783cd292e32b414f8d4b077e0ce41d6822905ba077ca62838d042a09dc41b882104221a643e4891f102247a2a62c38b05e64f3485580750f0a429a93cc1bb24f152fe5e58ff51b260eb41e782b5057638b403e94bf075a0b44a458a89150a38bc1ae8699071a1e0412294512782388c185867b0b6a46f488254bfa5ae38b29ecc06327b14b5e5e58d4b0692525c0ef8ead011a32b45e58e2f0d324b5c23d8075215a1c74859544785224e560329294a6b308741d680db27724a949ac470da72a1c34a2353f7801a0302352c4250d493fd61e08ff527954e5637793949feb1c3c7fa51518b5245428f4ccad296e2f2c03e949727ee1fa440f80f30422) (ReplayFast.packedGroup 6 0x1f403c86cb036a17ac291880f01260002987c50901f54bde1688d4aa2a7201c3fe8164936326c403594fc93630e948b289b10e9a01ac1e782930e161ccc39687311192454c5a48ac5165a2aac10b80d300fa4bdc59184cf0146030c079838d0fd20b444198af5077e09ea8a9c8c90e8201aca7f80a922a62a24a5b8bcb0cc601f43b680f31c2e52943f5515381520e7c10b874d00d64eb497b88031012201c419882d0ffa08ec987916d04f609e41df81eb17022e9c4bb91530f0251149e0530f8e8203240699409031a2ebc331813700fa38043b6930f2a030d740b454ff988e30ac5ad80d300fa45b405180ab099e308aa7ec3a529e70b041e754cb874a062ca6f8aab15ea4c2c0e5834929ba09d47228061010a4aac41a87cd0072532a97bc3a125ee245c9d151e9829606324d8c3a50e9a01ac65689b1136a2b545ee946129e602a440388b1079e0a4c5b5807d22da03248f4876d0eca1c2c33151e995aa184c64c91e9022e063409b814b24620d2463154fb904e200c1cf80a92832090436391c6a9f313c446d5419873e4e1ca0c54f7a8ee08eaa7ac203214d53ce6568ad517ba32a4a30861307461b3ca75c80d29ed539e054916ca9bf527c09254db988e02a45a454d59d5a3a641018eb4a9a705b440554d1a9022ebaa62ccad15aa2f74a3094bd815252d6404882d047d52360768e68a8b320240549425842e503e416823aa80b501414c829f16b550165b582a717b94fde09b8166849f326465585bd02d501ae035824f0c4e0eb49fb86e72807459409a53f780d64bc412753f189e24fbe06980f6849f093c0cb537ba25e03ea9b8d1dd02d54ca63069328a60f4a9401a93f6a5534c1c83392a91d894c1e98381f9040a412a9b0c1470282500a99ec60d072a4ca608b8178a61f16f46f751fd80c2019414842f787160bdc131508981be3aea709d3f117260a7c63942599c56384c5a2834d0b7a18340b591dd02ed093e035825923fa0ad410e835f075a4dfc7389089228e4594127914f05aa533c29b94bd052147f612c83cd23fa096403583ad22ca4ac473883ad0f524224987876304424d82127c3ad0c4e4c94978830505e6093c0c4530f875a4dfc97887a90606481a177c3ad05de4dc2983ce9b03da3aaa8fec25900d60eb4379949d1ce24bc43d490890ec60c0c0d0822126c2481a8f4cc9915aa32848f2c117264542261d694b50f5109661d682591fc70ad41e74f2f875a06e4a62425980d60eb41e791d126fe0a4c15d8f2f16d62edc5d38bc70c12141484483ad26fe0962797c06b1ce247441d683cf031e459479782d129163f8c9e091a3801600740974f2f875a0f3c15d818f1ce21abc8b291d103be3f1c03e91a305aa4c1c797818f27b23f249528085274e002c29b51a3875a0e347f182451f923cba844caab0156045c0bb88090fde534407b4ff5968a045c7094fe3875a0e34122830a9f934aac01b800f025d3f1e1a494ea9e5f3a7476981ed1d590966313932525e21b9c12c88dd05f2062274ac149031939c61d687690df21ea2719c00d231925d6055817692330a7c1588ca88e1b0e8c9be431b840e082c0f890b081030e8c8a2406b80d63fd404089ff23d21c349f7408180d60c6c04045678d764f3218dd14921121aa4a2c427180fe4ca476d81d188563b82040c06b056a47a4040818f0e1e087414880c9075a53643889147279a0b541778261014609c403e87b103a109c63638b451bfe29dc30993810df62024a338de283a32d1c71582b122d904961688336810301ac15a94f280d701ac2108080822301fc2e2816881033fd40888c7300d6159c8f482dd024a0a7c6c88e331ab602041b4808d0b8a1e040d7c5d71d8504967fa8b93022301ac2b391e9024a0442091c29f0396048c85587850f0e429c91d90a4824b0d7c1d6818f035e0494a45807d03a2318c14f93d904e20c0c7e441d1835e0eb4092807d291600440018013067206dc6558ad527b207443d88ca906360c4c3a091fd25ba19ec3b692070e76326428881170b7a1764741431b95aa184c1d18003001e043c09781792462201c09b813d0ffa0634650816b00da14a42d0859e84e33aac74d81ed1d8a01d476387410cf647f20e8c3ad00fa0e34a45833903760c0c738824d1d2a04f40c68ca10ef650820dbc07d036d0496001800d024a01f4a6d94e1036f4f6409141af8022000c009800d06721e5c1d68b6b17922e0455583bf02da0e8c0d7948b036e074403f8ba104e253bc07580e52702200c40388330ffa0e3410a827f10a60c6c48c83130e8247f496e867b239a481a48cc003001e043c09781670b4216d45df81491027106494e427195560e8c1df83ad071a08543d88bc7175e034c13d88350fe24e04a0680a3295507461d6948b16d60e3410a8baf01a60744087811706262edc3a0876d23f9074630983a302da0efc3cb81792462200c4198853063609fa0dbcb6b27b20eb40068003179206bca458aab074605b45c083bf06721e5c0dd83031ce206dca7781d101d603c4072807f27022e844018833230a0e348fe8215049609fc3bd885327f60c6c2888f2e83a3522c1c6824d1d2a04f45df877b23f906dea45838d049a47f43bd8bbf027a40f43cf903a835f0494a6a4111a3d2159c035835f06720eb40c78fe3022207440d781b700fa318c57a83ad026e))))) (q (q (q (ReplayFast.packedGroup 6 0x388c6e088c9267d0966a5b800107920e3410a870f044a53240358259285e1d8c46787b1168a2f1c054807d29c1233e5a38e2b1f824eb4a3b88ce84b31d043a6806b0ec6245c3d88d47168a29dc5e380a90eda01f47fa8258922f2d1c7158fc10c261b3c48b54e19eca395c3c287871ec248ec7af542fa3ba00f4a1754d18b9614a4a65c3ef23215326000806b29871c3c9e154bb988e0a9c5e554b780025064a5b93cb1b2552de00094b727971c3c9e554b7a832511400054afa8625296a528c08a95b0d245c954a5854e2e4aa50c70f000152667e3834d1701524e864905d04723d5a0e4c3af278e04a40e45483861632a40e154459b221ec43878d8ea86b09ac75d54278a52172c30e83ef0ad5508e0a38141003d507e83d806f052150661d283cea7d700f401f8310a7874a545ad82ad178d4a5615382b11885477691080bf001a088c83dd29505213f0662280a9168d0dee9e5837a9c1718748d545538aa64b1264cd1dd158a02ac611409b813641ea413c07d155509ae9528035001a02fa091c07d1701000609183b126b20002127d4f11f82037c0738f5c841f16f4705402b8c4e45149784001832e048c1d8800100d600ac31392f1264a0c14179820f031100ae091800123a20ec48b2806b079a0d7c19c824f03be00ac9098c9900fa2aac5c0882704d652b2909c623238e1b9409a4c99a80a03148ee8e5719323f245558bb7022e3c528eec0a92425326672b93e71f923d2478a81cb2942045c57a424f95aa2f745b58c9900fa045c9c391dd049d048e0358123031e4f4c0004303826e518a0dbd3d9010d02e631283af0171048e000806b032e0f241af83cd280a077c01593eb036e048c139cd4b15ea2e0405482728247077c035800104d60c0c0918bca8607048ca688aaa824701f4091426ba80a459418282f30e8248f41c680c30d86089c4648005001a006404d80850cc60634a76876d0cf609ac2ca81cb090a2aac5db94c7022e39ea0dbd405195a2b54a308b6b0152202403e916d0fde324c0649335031a136421193c31eb500ae16e8bdd188a2fe45ad807d036e048c181802aa7d732ac5a38d491792077c054807d039606dc7a492a51d554f2629785fca73b1ff40b34a37946e28ec00f41c999524234185400180020ebc0e493598c4e4bc48b291458d7604d20e4c1c9228a4f2a90bc7b918854516a0c81c900d6451400082dd242e4d64a119145057a51a4a64539b831a4f240c45359a81652ec9ce52178e160ebc8b282d10f021df41c680c3044e4f1c00a8019013e14cc33185fd030632a61858689061d223690b80fa839350640e4837ba7d6364a0e4d4191b2601ac60483a118e6085c3cb914500020ebc16e939b284e22346ad8d690c4a4d646ba94c30fd21fac419882904f609e41bd83bf039232a468a8125283e50d43c081410efa4f1c299542180e20532a0fc3af014605fca4149178742090448b87a0a28b507c8a28c72a833063c0005409815a1b5c11f52f780fa2f2a69dd42b0719104e03e8b5a841f104c1c64001832e01ac10783b129e6000410783b11a761ea28a2c2a30532302269dc72d079d209e1cf80a90532085ca0c8825a8ee0902107c19700d653f41d2820f16921e5c0358ac507422b5410b829900022cb455580d300fa1c2c41282d1061e0e345a3822706ba003404d92ab1cd1209656a8af5077e2bd456a94cb155601f41a481cb1cd24f9c7dc481f8782065a365c3450789083e0cb86cb074a0004035820f188e536c14c8217103e209497b8c4705320efca4c4825873e200c41381751a7608ea40fc39f061a0c3c0d2810f1049083e36583a500020e8c10780a90532085c9d68809105a08ec0d2830d05a2207a107c3a3074a00040358c45041e0b44187810f228a201c3fe878118762d6c2da921986ba01f40b5420f8d960e9400083cf0526083a8ccc0a9042e08ea412d4f702e9207e0b687970746083c0548217275a200c404882d0476069418682c910a60efc1398b80841f01ac5ad8bf900fa0d241df81cb104a0b2410788490639083e1d18803103e45141078d3b821e524a412c3a3061a0c3c0d2810f041e451489a88248d9701ac65694611012201c3f787fd0d9632ac0358bdd01520e941e7829316d601f41ae933522da03240c68c9308461cc409b84d921f21e340b44ca985920b4442983bf1a2929ee3179185117226c627185eb0b111d8e8cc8c428d97538465640018002065a2a9c0032441148e9d694ae800301ac1d289b10ec61da48b28001129a2b1429b9337238e1c2c0628b230a3648645a2400193620e941e7829322ca1da43b1876b0e9a01ac16e85230d9632a410b94fb106629ec069871304f609e436183bf0336154c4ed8d471a92000469d4a7b81520e948b287690ec61dac53d85371bfe471c062851b242a372c3688f8a94f700640058a7b2346455c53180bf0c461e8c08b8a3b0da23c8a654c3a522ca1da43b1876b133a30cca268c430a6e045c3618c2b238e0e3427d80c50a36308c17c80ab1e391b2e1d291650ed21d8ca4e870b018a4cdca26942112ee2a04a0480a906ba3c02291c7690ec61dac1d2806b136a2f7464c8537266e02a430693871926471c3858809191632a444b86d12775024e30e84ca800302a41cf860d022e4e1c2de8809100e1fbc41688b101e6090411d8547004a) (ReplayFast.packedGroup 6 0x21aa83dc11d26213f1e0818001074e0f2ca30810307960e9c0008fc715ca2bd4562833d054e069c82e91fb22d251ea7e3c10307960e9ca2c8389071e00047e3907b17f2513c15381a701522024416823b06fe53ec90b507b82060e24a2c83a707963f1c1c78001067a0b2c83d94d3100e210ca6184131d76045497d9000a9a7184c81454c3834e4b5c3cf82e8a0f7040ca2c83a729853f1e0008be9054e02a47e38f57245e477482e8003006a41ec75d81eb0d52427a9a3d347078951660cb810300020e9c1e5945928c3341c6a5833d2975516608183a7280a0f2c000945915ca2b5457a81cb067a534aa2cc103074e50147e383cb071e53f4a308c6317f25164a275461a80a51840e594d383be427aa62c39b0c1a04740bc54bb9a0e52ec62394db034e3d5c917905ca97b00dc096410382062e045e58aab0c2600045bc82cb073a52f408a9029100e210c1758753179152f6081800116f20cfc5c041038206065aa57cb491a96311ca6d82cb067a0e6c0d38115122605d2081c103079e000415f828b0e92063408382daa42f0e7490b93aca90300045728be91a0602a49d688090fde4cd427d8ceaa5af02a4a5a93aca16b000465c8af51a8e2fe4a2786cf034e52f2081c103032d048e000812318a909ce0238f9e820700040818d071a960cf41e792d70576077ca8141038002040ca02827319722fe4631944f15ea0e74a2c4273820609cc1e782c11f8e077ca30872d039642cc3cf90b4a8c3000462a8bdd15aa5184165839d034e485e08a8913900e210c173412397ba069ca62410384e600040818cb929f6048c48987531a91244e65c8af5022a3b5c80893d92555040e0008fc71226485c3a983cf03be32ac3cf81cb29ba42cc12a8249209a0e341728ffb006e040a97dd2ab006e003c096521780020f3c15d8e459a061ec4682491384e63f1c00094ef0396077c85a42738e9a244c1398e4516b62f2c55580a929921b3c3878bc69c8b09cc489874d0002391465c8bf91a96513c57a839d034e0a9c0548809100e532441688430d9e4bec6a394cf22b30ae41e74e458002244c8fd82730e9a5204a5794cf1c8a341c6238d930596069c1cc83bb078a45641744e458002533c3a68e4529e241740d38c090e1e485a722c70f1c8952061e7800129e139160008d0715ca340c5f480a90d9e5322139c9130fca09cc0cb47e580022de45ad8b6b17962e0455582cb042e0e849d683bf0f2e534a139c913280a1d341e782c11f8e077c8b2870b0e5a1ccc46487e504e62fe23f2d40500025204a818797073a53bc1df81cb1c8a1f9410b94ff158952060008d0729022b92a2cc1a728b1540e62394db292e069c7a5922f209953f60008d0715ca32e4a40cc5517d2520467554fb86920d5465c49139226065aa78c2bf0e8a041c145818ca9d7028c26754cfa99e32e41a78d14a99f0cf41a18ccaa13702aca6449139fc61d3400083cf05260aeca75821512262de45b58bcb17022aac1ce82cb067e0efc3cb816d022a426a489c1df12264b5e71692f725ad244e000891319722bd46a38123073a184c08a8355205248c4404880d026e1fbc48d818d0f420324a6749138f2e0004a7783bf039609dc41a883712262084a78839d067a39143f254f195ca340c30983a3069201f43d08717042153be62a8ad5073a0cf41658613022a40a4a76d17305d553ae000838d0e8a041ca36c015001e51b2a70c007001e0212a67c71d01f1532630983a329d64e02a50c26704c600fc7f54919a9de24645b55089802e002406049179ed63b3c06f8fce84b33d5c8448fbe8003096400083b126b100060cb818f000101ae76087211d89000612c83b10002459403594a127860f34909851b2946031464c8f5c8003000412c83b1079e245c16882be922f0964a50806b031e245aa5bcf6d0f1a3dba48bc3b122ca484c0628c990a36528c48b8f6aa95b000c0974fd59faa3e1c06f8ee8a953031ca4154a3a42a52a46f154998032002c05f546987621dac30f87aea88b4eec5d7519187fa04ac8c854438c3a134c2fd8572a85f10948174ff5a88636b42de8dbe900b20149c44917a9323f1c5e44523a8d252b468a42599fea0004291825905a20e9415f45238002148c035825904471c3c16340b3844602cc84a48cf815a4ef4278889b0fe64cd23f1c3bb0789148e12c8293000201ac1e682b90fc62a146238bcb25ee38bc7168fc70d32063ca6d8b49073e380c27d93350fd61fb43f888210a464cac0ba82130bfe043c0d283110eda1d94a5147e38002096415c83cd052650bc0c7806b0ec61ec46a491c9122e1ec49d680c91792233c401818d1f8e0de41bf87e2a85f01ac6218d471c564f2c1a6818f168a5224054880922da1fbc06480fb1bfe13640c684231ed209ac76653d38fde4cd29e5c07d178d44e633f867b0621096603594b704b20d7c9e9425984b23fd600093cb288a364a12cc18f04b13f0632b878284b352dc000806b299209641c5870f299e0a440648fc1188e536c5a492f71c0638b407984fb0fd2236c8c291389f8301ac48bc763239202a48b6807d29b10966a5b83c929920ce4000806b044a1c3c8b2838d051a08540c6813704b2311ca6d8b4917964bdc7178e2d1c060e7c27d93350fd61fb43f888290ffa4e4c2918175047605a46f3861d021e06942da85c50626)) (q (ReplayFast.packedGroup 6 0x20bc41087df04261c8499a41a98e2e1c7410981a926695166a578102a8af03cc081544f87220baaa22c04304c150d627f80faa81b046c99154058b8a05aa2bdc0c90af51f3610b83990f994ede37a93b68f970cfc17542e1800a1f2a11ec8290f9a0b8411e537f876a0e32982c4910e254bee19d92fa92930e6c4a494c49ce7027424a4211a2ca39cc3d64113802a003c06e4103832e044c00083a70206087415a821126fe2aac5bc8baf174e0e6c30880ab26fa202444b93bb0d8e4c12108cbcb0422040e0818113000247342ff861f176e2aac5bc94c5023a0e6c4038843116250145c082cb17920d0478d5407867e0c7aa02c78117922efc9fdc755264547361d39165261a39ce37381348207000408983a71ce61fdc1e681029ce72aac5e5861300022de41cd811317921d4c08a83572052200c403880d230a1ff43ed891b0f4239cc3638781178e2efc15d85b527f61e540b58695239a531a2f4c27b107a20d42f487cc9c2f1d5470b5259877e49629e5c5b528ad0e1608a839b02da4e7417385e107094f0e8b99028a76b0e340d282c9273b0e6c08a8913922640a29a6c14f1d754d1e01e812ca0f70e6ca62917320f54c661da86fd29421f42982d4a10f510ba616582e8a5ef005400380c0a3bb0cfc17351cf8d8e1d343d051c982362cd28ccc3b526fd1fde1b383ce827f203c3fb813ea2b3123427884e292930474a76411382262d6a48cc6f10f4d209e1e98826919f1b44a3388088aa71fc40ba4123802e002405f4113832e2aac09188cf0002044c48c8b79075645641cf80a9293a154c40388431012225c19c8ba70c2204544a494449c7318449dd49498d8e08d43d4874d05d9246609183ab0226527406288cf00022de41d582b901520e7c000855312320de44a449198756456419c82b901520e7c0008807108624641bf811505d63c543a681310c3e1eaa48cc809105a200c71c839f02da246416f88528227048c84980a9073e2f1c5d3940d0c221b444048897288903fe08980fea26b45cc0ba5093875641e68b292129fc70eac3d54f1b8eaa0baa722c0050ee538ae29085449507000c06e48cf832e2d6c09183ab22ca484c0628c990002233c38581350bfe2a0c5728c5519c233ac14c8dbd81a653e2541caab16d60eac8b2870b026a0004909861f15060a6410b8dbc95070f3c3998aab16f22e9c5d78131022a13c478e48cf96d6048c1d5916524262a0c5558217053200041d58c99119e03146dec3cd1291233e5728d0318aa233c670839f05370a6ca3b934c9507048c1d594f29293045448cc39f02ea3c544048131105a187c98c8240870b210c1c248cf8d8e1b448e38ce085bf0b7c11d482780be424c8d84823a73a201a198c03d06611d8e1dd938881370a3404d422b908608aa3a7c377026e518c13d457d8b42059a2bdc07701e9088e9828f1a8247048c5e58b5b00022de455581150672184c99588071086200c41980a9073653645e4875305da53243878231046a088c5b5412397962aac3098b5b2656201c4218803106600045bc839b02460a4c10d811529b20ae45b5821704472f245d783570ea6034c175837704f5086e11182bc82472f2c5558b5b015200045bc81150246084638794d882472de4a02931106ae2f22079c0010246084407982930572086c6838b4925ee311ca6d8e2d07360d5408a81a702ea20243f78823105a4cd41098719047d086e09180f305720a4c108948106aa4724a698809100e20b44218763073a15ea079c21100024d1c1088001043603cc4138ac506aa0a9c0d391dc81e7040c091821104361c3c9e1878101e515ee0d380a929860dfc11d421b80022fa415388ce8423048c0e7c3a71fc504ee342813a839b00fc9c841a990421fb20b8c205218d04ee01c81c48247040c0008123123215ec6838a83150e32b45a48e2d25ee0e6c1aa81150f0238bc71186990b6a05ac3fc87fb0ffe200445c87f10fde208c486902902ea084410987950bbe176c2ee80a7014a073c0e681a90e9e162409b813b031a1f54064864d01f2086c38e81708af7472448c810300021e0472280f38c2600043f28e2b02da1e5c3d894071c42045481489491006202440381370fde1ff40c6816b019216cc2d4857d0af603cc07c8dbd1c2a215405180ab09d2122c8e78de49c574f2c7158e1f022a40a42da9370929301f413ec115246109e613e837904f1233e0008ae50fca4662209c67f00b5048e000841305260aec0918d07195a2d2462394db07363f1c41791350aa704540ba412388260aec000812315ca2b544a48ac5104e069c1aa8b47165a1cb438587330ea6034c4678b2320f2133c2a9826b1cd141e671f88c920f1048e149810300020e8c3c087e5024546262889464882700048c48413268f341c1aa94ba88274624a02800108262b9456281a7104e0d548eecebb115641728cccbe9015201f49a3441387464624a02810323ba1e04091d19929a6048c4048807105a1ff47e38c45082630ec08a85b502d54d1ea1a8f568247534c403884307462f740918115034e1e7c17651dd86aa46660008c5517d201f49da94e69f8f069c8cc47e586aa0d746824103832e3f1c5558bcb00022de408183a707962d6c3f280a90e1e2f1c9e186cf29924b5c17282e320023d5c01e91dca6233d5c20f90009f8f3f1c0cb52fba68e) (q (ReplayFast.packedGroup 6 0x1e345a8826d02de395492a92631cb60abc1538435180105be0f986910d42239c470816f252a393418a8e5aa4c71e3492a8e5b0d1e10d493188e723c20cac728870f03c919d629c86750eb9452e30e914b0ae5075e34881d6aa7b045c411932887db19dc1f65453875a451ca29553b89221342a9cc253121547d634991f4a08b05548225537827a21aaa9ac5391dad54ce0d3835520b94a6ea89929a921318742b543ed92120fb2a56c00f295954c63db80f2aa5f05dc4518636a6470eac3d444c78c0218ac2639322aa5b3e4431f8f8aaa57186c0c4513b8c2a172489d52bba6924aec37f552987565272a93c39b02f1543ea87844508724332015c3b7005525d630889748647014c1915505872a54129a1c39b26854b961cc92e4a71f0e7c9c7552587ee0b4c00f54cf83fe079c85d54c7a98e533a93cc67b24f1548ea7c94a32a433b7421e8ef0aa3f170c2d78c3eaa3b0054097551b873e05ea104c209040e07ec7535505873e5412a8ccec103d6428aa8bc24f01ca03840748e5caa2b03c40778e4caa27003400180beaa2315bc2b6876d2a13010420153f5aa1239b40758f08899313249fa550fa1a610b486c5415a82a1002a86d4f929f73b74a7d8ef0a9e353c477881f31d65542e7628ebd08563afaa61d4c30ae5542607080e51cbd541e2fd85f90add0416082812e9d63079c0fe8eb0aa0b0e8c60753c7875e4f1a169c52b05a5540e2229110a9ff181c46d53f386364fcaa7ec39502f553e6a7c9115085a447aa7dc42b1dc553e621c8445221953ce1518bd6a4bb08d41198f8a8e0f1a0492e8706a9e307c410590bca9df19f496c54db8c0a18046c254d9872a0e4c5645415808e5052a6ace591d7603bc76742f7875a0bdaa67d065214a07ac761431b8636533c0f982091d59533e18d8eb503de3b4aa37c3af29220c3c186819d28dd531ea638eb303ce3a92a63c1fd03e24152265c6250995530e40b8310a447100c004866293030aa415189808b7f35642df8d8a85a70b4c91154bb8caa196c3834fef8d0a3fba932c81724c952e630286070c062ca2a5ac5c30b5e17046dc52658ada0c242b545598ab249925b2cb65055e0a7c6344b6596ca0a8c5c454af86220c3c1d681c2a8230eb4a084b3b8c0a181c3008b3aa91f523c88054a3a232449421c8ee8a4fb0eb493e43ff8d060ffa9fac68327e9522601b8312a8b3019c7d45457a82e460a82bd05728b2515c0f6820529a9516682b820d03ee5352a2bce9d03f2413282bd05728ae07a410094d4a8af42c40f58ed2a0af41d482b81f51d4d512e2e185c11745510e343876ea82b0eb402080452829503e1c5838906254fce9f9909f214e083475553f3a7e63b140fb8ebaa7e707e40fa90c6a39b47346c585b71af94fb633f867b240e016c131803d29714fa62e185b90b8236c29ebc67f0d654f4e0558ab8a5f70a646384b5196a24bea9e2c6050c0635ba9acc3af266b4594a25838ca5f74bec14f829916a94bee5e982a716c54b5e0e590aca52b07cc8d8522fa15e44140f681f920e600e476852178b8616e46c15213877e4a4a8e6c5ad0b46360a8ded00f1d86056c8025177a06e3b0c0a79004a16b16bc2e185b91c1d2d4615482a3055e2d42807d0c51d7605748004ffb8c5616127f4c5af0b86362a721c00d27e538b605786d1296a4e4a14dc0af0da20a6a70bc3cd1fd1363e14a8d8e978f2f1c0c64d8f842e09da64cc90b22d248bc2674c438c3e472c3d5431f82ce1fe43fd88490fe20c7c1b7932892931d544a44325871a0c9414841358c4e04d2415c82b1c2e341a415c75310552f1e15f838c960f005416b91769507533c5c08b7906762e4a079c0f3123a063c1bd491d876e4d62425c42512391f960898b0686670cbc1b242bf86660afa1e3ce5d1f0e057478e432987764bea079c0f3032d040e0028a8281e7040c07983a7079e00043fb83291096514a081c197079a040a160d15727da17f2081c0f30206094412a81970002515c98687a90c3e1a249054103878e065c081800101e6515c8e6861f058204c43f28bc723922b9408b8cf2978f3fec80781ed1fd10f1e1e391bc8eef1a1c3bb40f381e6065a5a2d0650f1a419a160c3ab0d5e19ec33c87a8857f041c58340f381e60eac8b29213018a32640008103057e1fdc15f83cd2946146ca7d8f6a857f0afc1e7884b178d0afe160828b057e0ccc0c64b078e920b6a079c81f01e6364c6c78b071812000408192d719951b3e9e9880881e7040c07994430792000436787f710970ca419793c507191b3e000810301e60ce45a283c928864a542108bc7109632e45f48d0718aa1b3c03e8c429097040c94a94590f2e42d41658e2d077e072c9498e4310961fc43e694d3158938b60818ad525ae2f72621c1cb25624fa25e3c329065e4f5c1c64b4582064a547168b451a06310c99a8bc70746485c054880906fe503a922c39b24894f760d38b92a48b1834922434b83960d2c9ee9292a8730ecca1c5481806e51ee7209022a5af0ac40d392d68353069c158807d06aa06a296bc6cf25ad519e18b81da824f18841d980b7024d5196055937b26f95186164874d1291472608a91c8a8870f340794bc7978e069c6214e3fa3f645a49178e3f037e510a99ad4891c5920ae3a88cf2904347ec8b487a884274aac01b800f026506a60d4823f1056) (ReplayFast.packedGroup 6 0x14149c246bf91c61afa41cc61b22ad209e15a91748d7f0f6c009800b07b2209a339c1ff03ce42f20d9c67303651ac630c86408b83170421288388b83109432983db07b21afc2e086b112e353e421b844d0886443a490c429086a3b7a2e0c9710b822a0455186bf0e5e171455445c18b822a8c35f872f15511afe35f892087db00cc1f64aa987b60f64a7d4aa392e21094551851d12412a8e21286bf12e214724c6c4411dc925c64b888e30d7d25c649088e387ba0f7c471492187b60f644908edd1dc6109c774492187b60f644908433087e4432490c3db07b24444216911891ef1a3c8ae936e91c718f42fe46bf8d7e0f6c1ec88e283a311140e848e391a23b642178eda91a310ec2148ee08d7f110c35f48398026002c0434827810a12023f3c0ab24a5035e3f380d69037043c0404819900e22c42a2473f8002273236cc63b22ad1afe1ed83d9089210dc88546b9806a50a231cc11b022a2aa22c9cb77022e2a8a26ec6b312e21aba26dd50f2a15123e33681ff1fe50cae30c8fe2864713e46e742cf80b2136482942238b9e2f22102c0432061075e0cd8826838319ac22292b28333348c1a28d5e82df164c8e04057a0de143c83f40558a261cbc062805500ae0814730405780aa05bc28980c500aa0b3c39585150e2a03540cc805700c24a440e081d71f0a3d547be868f03e619ac351832311cd075e33380c503820184948863f03ae07cc34886a311d2239c8bd83231eea3e0439f8222864707cc03086bf000a021a0ebc63f09d23d3c1918f510d1e3cd43c680390d3e497c0eb41c180c24a4424741b3846a06ca02bc1990a2a035428980c500aa0b3c397872b0e2a015c0e0848f0076100c343832b0cca3e647c28f550f0a1a3c0f9924720550cae06a848f0076100c34388170cce136c79a91bf03e640ac1958f46891f123c215843509b9123e7ba8441091d136e33380d503fe08d431c8f4f0d2240ac40c88e11022239c9b986a11eea1e3426d46398d1e10ac21a84db09bb18fc7bc44db8076100c343863f1ea23e4c815832b8f0a491a0e0cf051e1a10ac21a8f031e12205c9af86391df61e9c78782350f3e1e1462640578a26031428a84e90e2a07040ff866d06461a4402b86a31e1a23a411a881110350c8e33681ff1eaa3d3c11a868f1f66206a0e0c5130a2a1c540e08f551e1a3d1402b88170cd63df20e0c7150cce0c8c7a78f0500af015c0e043238cce145438a868f06463bf477d81f300721a8c47391e10c7e477c784832b1df10c8e34786670a2a1c5402c81c11e6a00e431f81d7250a3d420ebc63f23be3d441958f28838307cc13781d68333145406a8513018a0154167872b0e2a070419186b90db21a3c0cc8efb1e8a0164333863f1e821e3434f88e709b6478479d832b0076477c79344db91d2239c8bd91e1082e15dc195873f1e4e232c78941998d1e0f4c06284e9033207fc33686a311d2239c8bd881123c23eec40d82351c7a3c3402c9053082e136c26e883900660a04828902e907301949488f7c9037304455d8c13036206cc9b9848d0c220e6c017923f094d1b661918f851e7a08d40ff8b568d73019435c843508822e747ba46b980ca123c215863f173a3de2247c63f1f010c8e0328fa8859f1ccc72b82058a2a02320e0c065051e22ba02ac513018a1cbc39587330a2a1c5402a81c11ec23d247b18205087211142268f5b1eb23d7c8cd841b0b92000c2004205840a3d6c8cd841b001a01c44888f2b26b6055c7af420583f21a44028933b11ce23843ad91e111d2199c0eb819b09d20f4c49091f50c5e0efc47b866701a6263410b827b107a20e42f5848d091e1b64471879f059e1ae20e0c0550a260314397872b0a2a13a438a81c1040a206c31f80c50416395419188d116ad3956072868f0416014c1e9952d1ea2199c99d81d711ce0a648f08c13131a47d2468c29911a23d547a68235102e3cd2468d29511c2239c3c688d090371454289872b0e5e03140e0820500aa3e547a981f10c7e3e3c5ab8299046a46c47a188191036205c8bd88811ef647d433885a92565081621c82048383144c062872f0a2a070472a919b08360034001891124c64d6c7c784431e163dea931c445089a498c9adc6390b15498e7bc8f0b8802100c0278e638d0e44ea72acf830c7e11347c041c180aa144c062872f0e56145438a81c09c9b226c4069392838303940e08f85062a3c320e0c0e500ee070418a919b00e218fc77c815727e907067a78f8303e6014433381d705320a8c0c98c0080ab144c06287330a2a495402a8f5b01ca1a9c78240558a2a144c399872b0e5e031438a925500aa070434784391caa3d8c33386a311ce47847318e4d26b615dc195815d1e563c54196806f2359398e7ab81611c99395628a85130e661cac39780c50e2a495402a81c108721a3c02983d300ee13a40728e550cce1a8c47391e120a64d6c4c682a9046a0a64731863f27ea3bec19188171e05398e28a828f032631a272ac6a71e19263631786a311ce26346088abb1f761234308915902da227c3f888930fea25d4253852120c507060e08f60840b10dc31f8f8e83831a9c0728f0a80ab1a9c02a8f0b01ca3d8202ac205041608347ab8f371eb6070440b868f1eca3d6402a8e4d8c7e3d7a0b7c513018a1cbc39587330a2a1c5472b8e611cc6199c0c9863f1cbe)))) (q (q (ReplayFast.packedGroup 6 0xf6e0118eb12a310f1e0fe81e703fe3ad20f8d04d20ba07c474e401da13e07b4863400b8016007436c83c687b3148408b849910a907162dc8a0c830f0a9c0d38f368017061c00540199dda1e7c77740138f3e3a22005c00b13d6258c00e400b8b821b6449b81c50026170432c865307b2002c98983db0e05002e2e0801907b20eac83c85d90a36002a1eec62d0c6d0f6636c83d8803317041ee801887b7170431f898a8033006400e861522ad0f6600c801c838b20e42e081c528f217620e2c00b10720f6200cc3db13e22a5a009c0191072071400983d987b2455a009c9a90cb2194c4d683b30cb21c4c15a801287b71edc3d98a9087b3189428d41c5803220e449b401387be4c848b1400b8ca60f6c009800b07b2156200cc6590e26002c00c89530182071437f89eb12c2007237fc6ff0cb21c4c4a98019001603040e289368dff18648ab41c5843a1964329800b074e0ad413382610dfe3c3c8a781c4926f24dc00e495392a646644c1801d13e31edc3de8a9c9307185c8ab49538b82168432c895313d600743038a910f662a5c1da871314a218b431b88d50fe2224c8cc821d12a6002c00c80c1147e02ac9be93bb072a1b1c4c18a0693d71b642e045598d5e4d5a1eec3dd07b20f7c2ad85591d510a6e1cf829a935b304c37f49a987ba0f6431280bd099917061ec85c107b626a423f86530d5d26a61e3801d126e146c4d48a910f66424c54b49a9878e00743db87bd21262a724cec6d1265d265615a91ec9317196432983dd07b2526426684cf0c461c024c1c2b504cd24de49b87c30f822a422e0c3c7003a170451287bd145125be0ad8fe092db181c5184969872a54f24b0c961140e1eec54b49618f6e25824b1c1870a162a8a4b0c7c31425249e994811726e1198644b88d8830f1984493802b142e061a493c18711e70f0417d46bf8b7218dc451932889bb1f7446c8636830f18c4009800b0032455c47984dd13e225a435f89270c4a1c3c06e89a92376063414f80d3030e39041278e6508ee145a493c8f305f6137632983db0026002c1ec8019031e1c3c06e91bb031a390449383a7079e3be42e084dd090a25b44d68a1b01a63992493c01900260374329800b03865264493899512c2260c03e829f01a6399a493c0132376249c15392a90e5e093a493c92712de258c05480d305323bfa479d1570bfe2674329801300160a4c4c582bb0572070c4798731010a0f340c7905712c2249c4b7896301a6236a4c5d1570d7e16844f8862d12d217fc4ce86310c6e235446c88930fde065c4f882930c4a189c4f58a13277a262c15b941d135128de0699158946318dc4519342933b2674518952914ba1ecc27c8a56946313e44f849ff827a54f24cec50309f228c24bbc349034e0b2c9ce494d86be506239fc11502cd197637892f0854318349fd401d8e7e0b744bb80f30ca6002c15092f10de626740e3801d14c627fa00ec73f12ee0a841db800b003a03cca4e801925e21bcc5408357002628dc4ce80ad264a1d343638efd15120aa49c492e510c10a8639f897701e63bf41ee83d9129a0a841cd89ff15120d4432e88610fe205d49be80a3213228ea782c3b50de61ea2781c3b525012a2678180f2939b0ef41e249b5a98a4a842a3465d929a0a844ff83c50526253415089ff12ee03cc32c86530016197400c82a3271226d4a26821d23320ed437980c104cd25de4e689ff12ee1cfc1a782dd1512194c009800b0cba021403e8a810ee20dac3a98ed69e070ef438789b494c7004c0058977010a069c03e8355054e3a74526c3cd1d352736150818f12991a6627792ea854327345268f0d136a3c0c0b98f0515021974329865914ee3bf44bb86af05421a6480349cd9e0605cc00e800b025a3c9c5268f0d1e06273477e86530026002c4bb81c523762a045318f3b20123ffc0f38ff69e77194c32e87710eea3cd630f8f298de64c32793ca4d1e1a3c0c0b98f2694c70f641ef874d0ea61d545448ea914c53c9e329800b038e26744da89cd1dfa00744bb81a7052a04b47f34a4d879a03cc7938293149a2a2478689b51e0627341cd8efd057654a44bb899d14763f1c054861125f13c9e5268a891e1f0eac1e74a4d95021e7478689b51e0627340b986590ca6004c32e80190ea61dc43d88a77149a3c9c15d949901ba267405480d31e1d3c9e32986131e0627341cd81731dfa007400583cf074e02044ce81c7101a246ca4c812d01523c2a786c70f01e53c2e78b8f151e260b8c11a87a09e0b0074005812c9e070b7439f4efd9e063c143108efc9e0b043c329865d07b20f7c39f80010236298c78285729e073c0c4a64f0598261dc2781c1150e7d3bf6531811b0e7d3bee1db818898230e946084ef9803a004c19792ac9d53187c2b94e55a0d6416c0f88ea89c7b187c2b64c138c4e455a608c2d106be0c3a19bc2d106be0cda52ec4f914b92e768ac918510052aa636b932e954713e45284a178f821eec54e4a0d822e54ba4fbc137029e063406480f492771c5428d46bf878e27fc35f8937940e1ef450646bf8d7e24dc3138a13078e27fc3d98a0c8d7f28340b983c713fe004c00580190f66284c311861f13d627dc2db80c101561c3c4f889a901ba034c78443c78d7e455c2e08a1b0b8218f430b8a170c3624ec30a8013001600640608087234602ac27883c691c7) (q (ReplayFast.packedGroup 6 0xf2632a80090036197c3b8812d227625ac497400b8556250c4db89590caa002400d865f150a1ed49c59165075a1dc409689d3001604541e49010855745944ac89b712862a641ad89d713c60eb415589a493af1954004801b0cbe1dc409689d7227604544b5901085572a149c582ab271e290a4f1c3bb0f02278a4a1c9b707821e041b289b70f022a149c583390012006c535800b025e28ac4a1400b8cb6195432f86150db2002c73c4a6ba716196c32a865f0ede0c1430a85291cf215b4005c515001526ee53587b514cd264605480ab132126de4dd87b512b226ec53991650c260e54542870f14a626dc4d083bd075a274c81487f110c2399a539d1650c260d441ad89d3075a26845428a538e1e26dc52983bd042e0a5c99588a5914a200a497c92f202128ae0d1819d25c126ee77689bb13ae195432f877114e62564004801b025a29dc08a8a2b1df6173c9d44efb93ae25ac5358a598a4226d2515ca9914e6004420e8a2b00120044043807f1cfe102c52c4eed92b23bb44ac8a731376275c54c8a4306a6002400d88070ffa22c40968a77022a0a84535908901563c1c78f85cf14553bb6a4d8a42937726ec549c3ad22c926ee4d282ab12b20e5454c8a8506b61c3c4dd83bd042e0f1442f883327662962155c2ab052e2a4c38789ba900b0eec40293ac9d730a5c1e249198c462462758c3bd271d39e62e486408aa7154c3fd4a8d8b7a54f24efc0a902e9250e32a865f034606743b78313075e250c4d087b51349250e4a187f110c21d8c4ef87b513c5250e4a1938712b325644aa494392864eb45354a85950a2a643df8a92950b1ed43dc8a8c92b31ed44ac4a7d875e54aa53bca990b6a29ca4e3ceed14fa1ed4542492f925e3df44e349d98cb61954004801b0cbe005c3df87c1139e29dc0c880bf025a253c05489d887bb13e41ee49818246260438783a894b31ed452c4e5593a6002400d8017017e3be44aa812d13b3045478a49bd878a1f04a0549998b2a175a4c2c6271df50ea67ac8a03055a261a171cf27137a0d444ec42358a224f6a091c1a10346048c1d5838c82473d4c8b28123074a269432a865f0ee2268477f8234846f067c0ce8eb0846b0e944c283a90f6626647aa8efd06ae4042091d16505c60ea41d28123046902260048011011108d632a865f033a1dc472a82371d7208d473c8f389d731b1c0ce8e79292508de0ce8239046e417473cc79f0f122a6272ace55047208dc8354e559e8e08d47b2496b92d62a644eb875514d525ae1e489c70ea2274a4b2c1f31d4d257672a8eb9215607ac7644923a0aa07cc84b4735887a3fb2380c1f109b73aec0f5909e87931d4c3ab8a6685c745941d483a5071e002400d819d002e02fc1718f95025a136c9aa892312ca25fc4ae93810c260454406891b07923c2a26dc01b001204b40cf819d054e3bf403e8e7703ce39e2171c65b0caa00240088f630e0252ec1718735097e14448cd8087033e067495484db12d50b8e1d48009002e02fc1d2819f033a3e541e48f991e6e3d247ab81e9124625944bf82e329913e660cf819d26aa0f6c0768ebb1d3607a47554f95801200440424f638752002400b80bf033e06747b1906921520f2486481e926a93e161d591649d7307f40f38eb89efb04544a14f5985520acc4cf4f558012006c0ca812c9ea70f248b24f4fa9da02027a6c74d05d53d1638780dc93ff16a44ff493d827a3a22497c117023624ba494c929015a24f27a1c50f0c8108461da82109e7b14543204f3b8012005c05f919921113c9e19f8345137d3c361db91649e0f01fca024eff934226143a989a49dfb261408a89289df3255405489a09ddf3bb450787b314113bb63dd87c1153139ae1659406849f093ca8b95151cd603ac7834e819d023a4481f815b1fbd3a067768e8102aa402a776c151029e3b3a468c9712a46234475ac9211db13ac624c895c9d53003400180c09d13208c0404b9d973a4df2272c62f09ea102c2724d4785464fba015c1911a8e063c0158d169ccf0a8c1e24e658cf6460a121c24301f1310e3aa854698271dec33149dd81522094996402b93ba1eec0158d4e954715bc9ae856a953b0ec43d54a978c322a224dac60d023a26d212ec24d04ba0e32548c7490cc522a6720818c8a1b10c428688a920a52a268a287ac90fb00bc351906311d2046c43e4a8180da107232bc86d11c247848ff865711c9298e8f9878294bb1af404c84948017002c9114a5780165492528c00b28dd28fe00594109477002ca484a2980164cd2512c00b26b1286e0058c42942f002ca114a138016495a506c00b2771281e005944893e3002c9e049eb80164b8a4d6c00b25b926a600593668a6f002c29b498b80164d024c1c00b26711b8600586e092c7002c99b4121801604824b0c00b25a9254e0059200926f002c8e544af801612ba331c00b0cc5007e005801e91ff157c96448398076100237fc10125d11b6629485c90ad501060c4856d0ade010434384b9080505de08b817682fb0e8c057817c8cb3011c4858fe51f3d08fe0d3823e8c7318e41ab8351172d18e65ba835b16f5164e31c85928ca7194c32c8f87093a3de232cc4a109464442329d1271f22127c88b45c1916222522acc2b12801126647f801d803a07ec0ff81e72161007600e81e929e908ce11c823321bd0f7e218844b1db1) (ReplayFast.packedGroup 6 0x1b0c3b6804683934f1c09483af0392092c1854973812e0b44189803f049619544b982d30c9e007c11380db031925ce168908d062525ae10e838705ae098c57b803f003d09d61df81cb053e09d24b3c3d507ae1fd24b1c6e5008d258619f8345199d25763d88b0c84674974119482b9056341470a87571c5d1dd633d8741065e278c3ba836512ab187c00440338c3200cc3d687a70762253e343920a806712fc1ff401b8066006a4a1c61111b50e8614c8217277a4e841d04937926e3b440f59072926f07a40fa8ea4925f415410090ae9193232408a811b1621232656f811719a5231e34086bd008d1f660ff81b48ebb19a43ae4009801226023b7c00918251b860048a888cc7002454b465f8012295a160c0090581196e0048a1a826b002409a46558012285a2b1c009142514de0048a0c89b700244f844af801227aa1e1c00913590bf600489a8846f002429b41f18012262a0f7c0091305068e00486e0834300244b14121801204820cfc00912c1067600488c88247002449b4089801212ba023c0090cc5007e004801e803739bc33b87d8802f011c8384011846a17eca654009846e196c0918008801707bc0fd8e988013006c005895512ce002400883c3010a253a005c01b12ce195400481a10022197c0d1801709b626fc387836b144a002c4d38295147e261a00dc08903e2196c0cf8967033a126432a84db14ee002400d892f026507c604480090036459417e8562811302244b3865b0caa067c0ce84db260212640f8876f14ee25ac507906a83e3259c32d819f033a12643b783108113259c32d819f033a02247ca92a8811302244a189670cb619540ce84db0d661dbc53b847d0622257446381f09287259c32d8655034606743b784db0d6629dc2e6895d06d626dc1d783128113259c32d819f033a250c8029065214a07ac76180890ede11d4872857121a215044dd89f29287259c32d819f033a25cc7f38ff903d240043b790090f0e195426d89bf0d66282428a894314e7186c3204a6782a6057c819476f8caa197c3b74a0f92ce196c0cf90ab03d2432a4b9c65b12e6280a3b7c4db14ee1dba501c15302ba3a324b9c08908ea25cc3a6853d0f0e15c453349738cb6195432f84db14ee1dbc0a9903c92cf08dc501897312cd280e32d812382460e9c8b249fb87621dd24f6c0af263a4e4a3b8c54f0ba9196e32d870f14e608dc4df465b8ee2196c38949bf950a280c50787b114111dc673382370caa067c008865f033a005c15d8e7901ba136c0058a0f134e259c4f68a090e62034c54989bf0ee21d4c7eb8fbd03da3ed24bfc3b3032d25ce4bf87bb13f625ca73cc3b322c9399e15e8a7387964592528c61514e524be32a80090022197c00b876f14a224ba4fdc1910015271e1d691f289b73bbc4e389fa83e3067c0ce81f1129e136a51dc1b914751a2e34582049cab026425a891095ef0adc8b14a998c3e2a4633d86790f4d29de30a86b30d5e29ce2e78f3c94d7001c001814c94bb016c13984ce94a71ec45ca4a43a01a053c768423384663d724e7c3bf139d253e149894e879313e41e442358c3a08d20bbc60d02ed05f6308817c854304741504921886e24820e8c43d03a128ae30a8e7893cf068c54846d98c2a1b6237fc03d0dfd0b3e21882ce93c719ec90f402b80562bda4ecc4bb14b9275e23180d493a70bf40c08130847b0e6411e434b877e0d2a4e7c29d287926961ff941486530e4419449a1869a496a4cfc34d27950e861d093a2932319e493c498187562a224bdc21d276d25e6302860715622f443e0818f173125764f98a0f0caa067c32f819d08fa28243b7875112b925564aa800900220a4c4b38085129d25560cf8009002206744b381ef03f6081c0428e98929f067c0ce893383e2079c0fe8eac92530cec165944e846f08dc7c288dd923a065a1e4c29901a653fa1d4c39b26f908de7868f3b046e0f241d48193140624cc4a7892911ba3d7427d89ec925308dc0c98933129e282479d83c9075218fc46e8928929f02a405589872332279a494c6551ebe1e343578f6091bb064c1e48f3b0c32196c0d081a3033a0b1c1da919904d223743d543c9832608dc79d83c9129e279c95e8987137e24a44f6805509e2067401181a712cd0f2695e82371e7618640d1819d076247443d6949d0d8e24a44aa830b0792261c49989e70c224e4c4048897277627b21e4c3cd07912556004801b025d24a64c88928929f186432a865f0de2144c9c584cf26d21e9a11bc3c122ca0ec411b88c70c7108de11b92bd129e0a4c4c0494fa2ca0ec411b92bd07823cec4a793550e1e0af41b58f56929f459411b92bd078250b41d883c1033e0024008819d010a0dac38042378342068c9bf823712aa0a2c4a783c11e7600248b2818d07621dcc1b589791df2274c1a8895892f30d6c3df899f139e02a44acc1151e2d25561e08655033e06748b283b106d61abc24c8954846f3cec1d483c10caa45941da83b105863954357836b13b208da4aac97b0f7e25e24a7c94f0f7e25521d4c1a1033a0a4c1e483a9076a09821e4c1a1033a0eac130812285c70e54308817880170f044db800b0f020b8c1b283c8801726dc00585c9125e0f04155c78106d1002e4ac82ab0c26002c54287b514a62682497c6550012006c32f819d025e51aa005c9b70782002c549878105c5))) (q (ReplayFast.packedGroup 6 0xf5c50e8a570de2471c3d392f107621d3449c89b5138513be42c81111446044442c84eb1109044622885c50aa613d42778111032211441ad844f111e200478387bf0f6a254454a8115141d13be08886150aa61fcc42e84ef0a5213ac387938b0bfa19044d7870b092a1ccc06982a3013a3f0a277c4eb271613ba42ec61509d219023f9c55309ea04442e4855309d61fcc277c4ef14691fce2e4863f0322154c22887f30f6a13bc53a47f38b92185442c83d107a64af437887a70aba133c8859513083904460c8855308a213ac42c84f5124a185c42e85130c8224ac37887a707a60d6c03f844f111e1fcc400811102d627dc05184cf2506493c8cd8ee092571ed44d4485d832211443df885c8aa706444a084510b8a284c523835b072a13ac51785530f6a296a2a9d1d1233227144c981150152154c78349259466284c49f445188a229c442c8a2714aa221e27a84ee88a311442d085c913e5114622884eb27162902442d38b142916961e883d3110d114654788590b4a06442288a5510b2289c4f084ef0f0229c2228c3bb10b2169415983d107a60d14513895700fe0e541e288651116114434d897c89df18bc27745a58a1213ec50c45879116113a277c3d707a60f542d9844f110a461445c84e10606161a275c859092e13ac2d284ef0a3229ca443cee92232159488844ef89de169442c8a171445217653285bb141116962d284eb10b206444c7885d0fce28aa42ec191110e21723f3c70b0e1e1e040ef8191092e185429485fd1222001400a809f0fce15b40ce913a8fcf185439787330e56125c42c812d25fe499489b849900aa2494057895e8b4b1f9c38784eb10b2064420d892b131e0f4c4dc84ff128a24b42d282a322321ccc86b498f9432286c49c47e78e1e13ac42c86150c8213a40c8841b0e6624ac4c787e71271263e1e989b9125a16cc15190d69257287c4dc8946910f26e42e2895690bb13ac24b885907a20f5c1ea819110ba18244db89b909fe01fc22788871126101425385430a8a02b43a6811b125624c44d2808d1db9217642c8a1d032226e44a244eb89d628fc516879d0e1e217442c85d523a2184427788591372263c4d589c3052e0ef427e44eb947e28b495e870f0322217442c83d5128e24e4496892b077a0a5c10b894109d618bc53bc0d3107928b60c88a2d12ae1ed44ad4a2d90b229dc4dc8a2c94ef21643da89b9144d29164b39086947f13bc42c8a230322285e4dc8950941f47444e849b989fe1f9a227c3d107a601fc227488da30a22b242eca170b92168442c870f10ba283c44687e7142613fc50e488d90b224e449687b509fe0a8c4d4888d257a02b4495485d942e1c3c3c085a110b20f441e98a3f148a289c54d89e1137201fc27f839707760d14151844f10ba0f12522c5a1092e285c51f8a450f020f0442c83d107a60d6c52b807f09fe113c44788011e0e043c53e863f06ca164487a4a578f6a28b2522c61b20fa16342fe4a3fa64a4bc434086df0edd285e2e485a109de21641e883d707a6288c5328a17141201fc304932509fe1d342278543080a221a507ca0f12ad2826504895093e7283c4f94a17951e1ed454a4a09942629924c7c859144628b495e898e936f284c49c488d80fe0f441e980fb089e22243f6486791122252277c85907a228244338619032224e427782b300fe084449586d1015a2232433c7b9141228fa42ec85d10cd13f61ca83510aae40a2277c4fd09de28624d4c95b142629b242cc8590a2a26a44db84e90a1e28f43f3819112a126a64d489f30f7e26da4d4c9b710b2145428787bf142d265e09e832890b321644cb89a90d6228fe0c8895a944b0fdc99f49a9932e1ac44cb88590c82185c30a8a45135229b250dc4f10fcd285e5208a8f141314143f3499790b216842e685cf132e2822507ca1314d127263aa89b4932f26dc1ca83d707a6284c5368a5f0c32198c10883b1132e2724054811502ea200c45c8a0f0b09284e1e883d7141b183408b88192679282642c85cf0b4226dc4f983d1032225144ad835b0c32198c108838f076224ac49882a90eaa046c2a488b70fc321a43f089f1a5de0f1242cc859141a173c2d089b713e21ed45344859941a216451589b70c260f441eb83d50f6a29a408b933d1012201c44b88b10a961e7c3208617148202ac2564859936e28244db88590f6a29c242cc9b70c2605b40c892fd0f6a29a452a862f10b1283e3178a46941b26dc504c7b513e706444ab49eb8b9e4bf24dbc9b70326064449a89eb0d6228444f992fd13e927ce4f885bd141527c630983d107ae045c40c938c93d7064c0c8893507a20f5c2d085cf13ea183408b8545116e20349c6932914220e3c33149bfa5424ca24dbc5150a1e13a40c989b707a20f5450889e9140a183c36684a51136203438689bb832224d24dbc3d107aa186404489e9140a247410889350cc62624308838f0da2129444d880d26f91f9e1e883d5293618443f349ad80ce4a9242cc79707ae0f5442a8803271a255c2de88589353045c2ff83d107aa02ac4ba8809112e129c2788a5a934f185c7a1485987a20f5c1ea87970ea249bc42c498b80fa0d540b5454d874a47ca2a4c5490bba15324c3c17f288a04ca4c1c62d10be219c8c288b51247138c2ef86368ce719cc49149818a6e06324b9d3c702520ebc8f9877d12e6) (q (ReplayFast.packedGroup 6 0x16dc30f8123110a3c0c48c86c713124cbc4f445b782221fcc2e08a0b13de1ecc50889f50b6e044431684f30c0e0b8c2d289c109da0ec4a4e89e88b8304443f984f30c0e05b41eb83d307aa1f043dd8a9b14aa18b42e086350e16137c44f87f50fce1dbc3758925110b187c09187a68fcf1c2c088863507a6168c1a0861f0246392c39587a68b8304443e08a550c5a13cc30385a502221f043f98a550f762a6c27983d709da2904a4e891907621d3438589d5136a048c53445879c9a12922a9c4f30222181c1eb83d3116513be279816d0222181c4b3889f09de18d4442893e8683463c211806d03190b8e08884f3298a047440388b10b81044608882e314c20d0453785a90222000408882e314c20d0453784f313965314525858710050b8e0888a7f0222154c543861f05c61d340888553150e3f8c4fe84f30f7e08443d38a7913361b1c378870f147227b44d946bd8c3e1e9c2a5c6f70dca136a171c1110aa62a1c30f82e313fa04442a98009150d0b8e088835b1496152c4e584f3072a04441a08a6f0aa62a1c2da81150b0e200c41f885f0f7e0b8c1758a7914720ddc3879199078a26cc14b899a8b0f18bc1eb83d3117216122a5c1110aa6474454344ad8a9622dc40694c4882b1af43d6434182221e044ed8a7f0aa62a1c27983d107aa161c530860d0fce1dbc1a089cb076239c40d086e113361ea4311839f0d8e28e405784ad082a226a1a0c4f30c1a0e6c165875506820474968854a90bb0b2c1a089488fcf044438580f28b0f1dec0888553150e187c2c381ef0f4e1c2c09145878222154c543895513fa221c53f4553822229fc088879709e6184c2a98a6f0b6a05b43f384ee8a9713cc1e883d7023a152a2a9c1110aa61d4c2c3455389e60e8c088885d1086154c3c089cb13b604541ab915490bb13cc3098111100e40a42c344f3822213cc42e8a7f125616f4530492b90ba04442798a7f125616d4537492b90ba044453f84f30b8a28844a586210a5217f40c789fd128224ac04c809d013e4f1c4a28181178d251642e811114fe252c4c287b5150d250627985a110ba04443c0894b031e29fc2e28a210c4214a42fe929d031a154c20c809d06ca292c0909437267e28e422b845d09e23a0249cc1f1031924b6110821f23dd217642e84f30b86255a42ec4f310ba24b448e8938927f16bc52445b7941616dc4fa493994da16dc54d492d89e62174496493594ea16b454d492d8b8624e454d492b8c4205240f88121144924962dc85c314d121760c784f30b861eec50545a38b4629c42db8a5e8b4716b42d18a6890b31884294892c8b830f441eb86010a8913ce42c84f3022224942e08a8714de0444313800913fa29fc42e88878f7e29e242ec1110c4e00244fe83b707a20f5ca4e94a7126a1c3c42e899b264a1e0453089b307261d344ed82970a860d1c45b88691379170642c8925110e216449287c11256170449cc621001224d43f9492b90b224944958a6d0c02296c433c62d10cd24d6978932512631b7c091492d8b9615ba495c91d10b12496492892b0f66063c505492b8f7624960888a7f031e1ed44fe488f8c5a13b42d2488d949e22161e983d50a5f18b426f411f8a5e050c08f91a890b304444a588850222252c4a0862d09e6251c1e883d707a60f5442c89570f661ef43bd895b12a207bc1d5909312aa1ea449f89450e9a13b42a1888d09bd216608888591295219e27c85a490bb044442e8a610c1228e242ec6010c0628ca3f9c7f30f861f0454745a587a60f5426e84de89e713cc2d2888f128a219c42e893490cf223c43385a4911f16940c7888f123a28443d98a0a917f527454748b38c6e234c45c8ffa911f1eec3e08887923a2a6a442c93510cf1f044ab485d92ae25543d9895a90b3180c302893f12b654a44a887bd12ad1fce50587bd14091f9e3178a4a8b4b04442d280f28b83063c50844f389e604444a586010c560f441eb83d31ff622ec8bc840511ae151431b811b126217044ad83b120f224fc27689408b8304444a586010f6e2544387892d0fce2502279c91d0b8213ca3f3c3d307aa13e40698637113a13822e0c60b07ae0f4c2e0862b0f763fec8bc88d70c6e063c27c89ee8b8304442d28a790f72063c4fe45a582220f5c1e983d50e1e26cc3f98a4a8b0f272c2a9c111000113ce0888a87031e28443e08a9a8643072c19044eb823613aa228c3d107ae0f54228444f94b654a451741118222064c22789f910b2279444389ee89df0f5c1e98a4488a3182425385c10a89113e0c9811110b2279422784f513dd113e22781110b9227d42d0811110b227941e883d7032224d430681170aa5113e088819308a227a4279885913ca13bc4fa85bb089d13be30a86410326044422889e910b21f9c28c4451832604444dd819302224e2c502861709e621644f283d10b0e27d4294807f14161a5c2e284510b4a275c2774587822221644f283d107ae045c2dd860d0aa715142c388b289e7064c088885913ca154c4f4938b140a13cc4f745538326044442c84ff13c9113e088885913ca0f441ea8191126a1844055844f10ce129a2a4c491008d13be8368edc89d71d542a4445187a20f4c88f92352219044622887bf10b213ac0888a150c2e11441eb83d307aa288c27785a10aa6172450f870f143226ac3f9c62f0b0a034c45f84e68aa7) (ReplayFast.packedGroup 6 0x6ac0d6864c929702b4368824082131d1c0848532928f1be43738046928b1d5408d944e9283065c49ac91d0b4924ae49a892a895b12b44a0488d911a2da41588ca2911b0a94446494197b60a8c603493f8c5a0e8c5ce493585520ab46c4492b980e0acc61e417b873605ea492c6b924091f562d1838b28a519363ea864c8be717cc89f48df848a09441c648d191a202b40558ac291a330840548b20906b142c6ee45a5906a169446f8e2711a21c3c65348df85622f122d2c835124a16943878e268b4b20d42d288df1b19249641a8ca712560ef413a892503222d0c1ca8dfd01a624d445d8dbb14a23844714933d06b6155a49ac3950fde21941e2835b1c5124ae41a85a51b19249671388df8f7e38a2468c29f178922fe1d685a2916702ac32d48ad8a1e173ca2048a580fe13d407a488f86b60d4467f4835906a1c3c4474835803209d441a88ad05460ef40c887b5187e2d046fd889f842e22949d648359166006413a888f115a0a8c1de938b0f6a227c30984fd1bf633fc06983ad0b46085413d883510761fc43ef933d1176383c2e78db8917701fca6048b78a1213ec6d2414d829a4b62459c019116609d2088c1111f751f5e08887d68c9b044432647cf82221f3a3eac1110fa91f4e08887d29167227c45988ad293620243f780ab05464fc43da8dfa91671ed46f048ad8f6a329244fc7b503222d02447c0190f721ed471240198b4a0062446c29f1781221e1df833f05964a4a3f3c2bb079d16de90d91928b4b064c13a40198b4a09d43f385b71ace144c30b8641160a1c3c6388d7301a60064603829929ce01f45c840198e1e31c46b980d30e16168428986f51b1600645288d7d271a045c40387fd24322e4200ccd590baa01fc27a8019099e028c9c08867a25e03d200cc3fd033a06dc00c45b7960a16dc3878c708b6f16dc6b9485780fe50d22dbc0d3015613c42db865a8feb01fc98747e79b121ec46c5465ba2624e022d2c19104eb169471182751b0e1ed47104623856e25ea2d2c5a50f76169413a86228c6b0efc7354633817a52aa311c7b31b1516de14f8b908b4b09d46c687c11c5111461de88d311be20cc43494b104f5113e15183bd042e4e7c9c4427584ea388c079818f0e1e37dc59e8ca101a6184c1d1800119f640a408a8803100e20cc421844f18760e9c15d83cf067238843a982eb06fe0ddc13d829f177d113e14c94e700fa2efa13ac45104ea1c3c2274587854e54ca13ac451031e09d4227455387de175ca83427584ea154c2db83a30c0a161c3d98dfb19fe18b427c80d3268628c45ce8803216a52d46f0918507de1bd428884e30916024a2c3c7b30b0d09d61d285a3042a169415d894d04ea16de3d98ca484eb1ecc6fd8bc31a8613e4069807d053e538c13a45a587160e941a0870b0136030c113818d000a027c721894d06be1cb43988733290622a4a5491b50ab6013c24288d11b3e31fc6d283a11829168ea0d8a628b0f37ec1e48c3e8aa71ecc5a04543a7ca133a297c2cb00fa0a7c90980f90fbe2142279c34925ad129628585031bbd114625284511c4d1296387818f1bfa12946538b430c5a13e415d86071c52170c51886371a02234c4a68833109235145e2829f069513be2818636895b0aa497d44a59686329c62083c91bf911463de8e28889f1edc3d98e2487af0f5c5ed82a716d10f5e14c829f16b10f5639c92f087a70f0c4b5430b83960d0c14e909e829b001c2994107a74e0c2c37d924280df041c037814c87a314a430f87a70ece0b8e9a2876e82230f4c2db83d107560b8c27981110c0e0f5c54788bf0e1629041ea876f14aa168c44743d78b6e0f4c1e884f30222181c8498955148212b428084a514a90f4e08887bd07a20b8c2db83d707a6424c4aa84ad09de14bc3b780470e8229247fd88bb0fe2113c51e862b0a061142227c3d10f3a16dc2798f0513264e4c227452f8e16293a277c3d10b6e255425684f30222181c43344ad924a0442228c1110b5a154a1e8c7f50e16227c08884f90222227c31684f30c0e1694088889f0c5a0b8c3b789350f2e1ecc2778a7085c7044417185c307a10f561d5865a87a3044417186350c9e16dc279860707a20f5422883ab0cb629a425693230d8e1be437b89a30b0e2902256c4f30222181c3a681a1095a2752228c11105c618d431984f30c0e05b41eb83d307aa2a6c44f879710ae1f7426f42e38c460b8c44f81110c5a13cc30385a485c71144311864f0b6e13cc08886070756170432d874d03420b8c52384a58c5a1692171c11109e6181c1e883d707a60f542a188ad230a0b8c29789c488a3193c2db87f50756196c2528a6908a24c8c0d082e313a9114632787f50b6e0eac32d84a514d2188c27986f90dee268c52080af022e1142252c7f50b6e188c27981110c0e0f441ea87bd0fce221c99186c7094a22448c2888c910f193c3fa85b70756196c08887bd14ca068417189d08feb1fd408846238222221c31187f58fea1ecc3de8a948feb044454d87b7151d188e44385b702220eac3fa8a8f0a02188c52047f5910e1fd408887bd149d221e0888503110d227e44f8a5a910f1fd4443889f82221ecc52a4887889e16da3fac4f902211fce355873a8fcf16dc0888a8f147a1ecc54a83ab0c47188c37b87ac8b831bac99145b78b8204443f98a0b13de1ecc50884f30e16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120433e86ae93b73b4474181511d2527568f494cd127126ee27c8507173503967e790c301ca3b3a043c5290ada2694043456d807600dc2b649a580c6019c94e41e583ca167a4cdc827134a098a339c67320ca42940f690e0926f00540038113127124be76190c503ea4292228c451126e24ba4b2c02312ca080c0f490ba92cb43fc0f690ac915f1c6c13048a7a37a403c0b0815f1cf521ae03088ae878f01f495483c712ca3a62297d005218a054481b4451926e3aca102c26108a2081226ed1fd25491146133868504c1050e1e680b78c62271405b8143032e1c2c3c086f5017a0da43b7894103761a1c3198733099d050e05b9199138a1c3c0a189e51326034c27c89e10e1e27943c0896108a21ecc68d852f1731114668c852f172d050e17d80b72332271438787bb0f8232cc3c08d510286343470480d30c5a13e415193af1c3a259c30085b908a218da0a1c3bd05460e4419d83c510be219442487ef1c1221ac27c80d31306055c07c40b7938a050c4dd8631016e065a1b8cd6f0f6635b205bc371138a1c3c4f281431326034c3168835016e229c3d984dd1add229e3168d6d09bb180c26e9158816f18c42d080b7242d0dc60a189c513760dc2434c62d0d7d0dc63dd87c11bda1c3c2818cb31c1218b424680d3077a0a8c3c0896722b220f4453837110d20f120a1c9c513aa2714387878113b627844f289930286034c4cd89e9873a0e6c586499b8c5a266c3d98d6f173a2c324cdcd6d173a2c2a4c9cd790f6635ea0a1c9930a52188409385fd12f6050a4c9c6310f020d944b089c50e1e276c41a870912be485c881899b0a2e1ccc4c9847921963dcc0758ed693cb31e43d98c7693c3333c3d98cd093b71f043dd8d511bda343465983bb06760e4415183c510be4614704862d146d1f2e16581150f95275e22684411db52756a5382fa8d7f181c35f49cb93961f043e187bb1c6127164e289cb13a318c446e49c58c621f043e187bb138a065a4e5c9cb0f7a1edc6cc49cb9b2a1ecc6cb49c5923a38c24e1c7511615270623f803b090d1be637c8a06937b17dc9d849bb9e0a1c2c0d043f583761aac1fa49b98eda223a4dbc2b305460abc5b64415882a500a4d9c3fd0176133a4d7c21d26fd26ae27c85070a16369a4d4cd6d01562c2a4d2c03f2409268e05d8a5c920f00ec48341f183e202d400f499b92c20d9488349938b1a4c82328c77b0ca20b6ca45876e8ca3194432782db23b5263e18a818c93134fdc0c6497b8d8239ca4b0c97b12ad050e0a1818c92af255c4b08d1892fb01f45c4497b92ae0d6c1a88cbc92cf0d146a8496186ae32d24afc95f199e36643ab8d8292bf48ac6688751198d1b8e37186ef0edd204e1a68b7e816f188408f945d278e02dc40981ac92af0d344b042f587160bd24a0c1bb28a251d2374c6fb0dd2011a0f8c1f1003d24ae3a88546919f142c27c85031b9902de05880b6902714a4409951082870ecc0a18149057e254c1c648b784e63fac2b5488f87f624220f8c953212902de05b81f0835b02c40d6488d8b8616e46f9483589f2140c6b145b78b6e20a62d284ad07560aec1e78f050de6466449a870f04ca1c2c91e818d09b61a2490445b7895a16941d58829043a16dc0e748298b4a24d441a82110c3e18c48cc84a50ba6083c446829310522f047128ddf1c1a01f41ae80ab022e03eca6b816a911b1294446851b21b520a62d286310422187c49a88352332129414987bd1bc2383c5e180ab105120d65a087bd167d20a603e937b02ed15f600780030265129641a84a51c3d083e85a820f1c4112b62d289410afa12b430c85130c824af4378865d0f4e1c2c1a087410246011c0ce85d51522133c13584828dc33e347bb85411e3912b62d289410afa4af441488d1018a1c3c45b85a512824af438784ad0c321c2c02a86e10762223c46787a70e82011c548943e919f1c2c375872d09b60d947ab48b7895a359c6038b0518e235cc3088dbc8db70d4408a86da8afb22dc2be88cf0b4a250430c8211123a41e44958c3d167e0e3c1d880a91c4a33f41a989511c1a04540ba88070ffa3c1c6db850f12ad25461a9938712921fc41bb9362916f20a42be82b3119e16944a08619042241e41a0838f0762254445b87bf168230fc67f80a9022a05d440487ef0fea03ec6dc80770a1e256e1f785cf090122de27488b712af173c35849518b4a2504467882920f20ec430c82110afa0acc3df8b411bf630fc7078cff09f602a49c3860d023a202440393850fde1ff4064818d111e04dc3fa81671b7216847a1457d92a22c146c488cf128216948cc892b1b1635cc27d9079076233248cc8c07073e02a408a835702ea202440387ef0ffa03dc3fa80c91ab2063428781370afa1ac24a8c5a5076e41e4467c9410b4a233c4a88ddf1bf2389424684f1123a2cfc055949b0c2220243f887ef112e21846a384ab19461b1c30c86630f4e0ec41da871119fa30f40918353271238341bb894892a3233c4ab85a5128224d44678663071e0ec41da895b111e0acc1e283790f7e2d044a88c3e92b721843f8949b0f7e2d024abc7bf1bc12546a4d94771295233e6c48d671282233c2d2406f80de0a42467c191160a184405586190cc608441c78c071ae6233c9be4829832225023e6c62d091a29da16fc82907220ef410b82df0f9906b605b801e8357) (ReplayFast.packedGroup 6 0x28fc2a347d78fae21da4d5c5030c5a26aa530cb250f7a2c9a51fc6c7147d297e52e8ded0f7a37aa52ec7b70f6637a252dd393015e209252bca5718961ef46264a578f6e1ecc6244a5595961ecc5644a4f96be1ecc5b04a4b95f21ecc57d4a4997da1ecc5f74a4797fe1ecc5fe480b82da202c995432186920c82522c627001129062ff8009297128d651a86271bd528fe3a69322947b37343de8dce947328445f34a35801237aa519c9551bd528c62e185b9186d28be2dc85c3193928b63668cb28d8b1b1424a473f86ae1cfa513cab302ee2f6250fc0ab015a2aca50ac0ab015a2afa362c6c50719264e2dc85c3193a2ce461b829b1c3104661d98118929728544c9494586b625124a1c2ad1295141e1548942808317ec02044138826141a3ecc4ed143d1f2e1cd87ca85eb0eb417a44eb8b7a13aa00cc79d003119b633687d883930e2c0e4437b93960dea4f4c39113d1289638a95308b6f02842db46578856195a43ec66b10f91cd63358734808317e402044c78b5e131a4eec39f13b9288e3038636826b0edc09a4a218f821f0c6f44a118e160ec40d087a90dd61dba41ac7c10f7637b2191c397072a2ca205bca11106a02dc3e08322942b1f043dd8e089423140c05b4835906a02da502c3b103421eaa4f7c63711a646140698a1e93b7346c3d98d18937716e42e18b38816f26ec4e887c10f7632cc4dd83bd0f761f044e88e091bda18b424680b7189a085c14b8a7693ab16540c649bb93a2264c4e8837113a202dc4f293c513761ecc1d08c0c937718b46cc8c0f0b8626ae31b88d90fde23de056829927e123963d98c0e915f36143d98d82901f2c343d98b0a8ed30ec43b487a88df3045c66346519af21ef46bb456d8c061fac3f7889311b212ac2f286368acf35ac3de8d6c8a0f141c63a82ad17a5141e1528299181513766b582ad1805104e15982a305522f7a0e3c1c7008600fc4c241dd843a07721f6c2bb074e1fda083d30b020d0bbe9ec89ee856b285401142058076101a0e7d01b03ee3ff20d8c245037648320a1c9a50ada0212083d1e91c662752050c0a10e1e041a08cd439017a0812083c0b70142041c3c081cf056a08741d383670c52506c37441078f0202dc05083a7056a073c0838119031e0f4c1b382ef0df21a9c03a83c705b1041e10e91fd020d046605b80a1039e265442d818c820f087426e88ae8143028408381b102321bd4288873b0d56192208cc56711e202848cc82d914160a7c0d884250ace041c24b80b7074e15dc08181130a16063c1e7818b028601f4746899b025e3b042dc91771cf6117c813846b02323afc7628ebd00ba23da0d8c567020e02848cc80b7011a040c089949f08261bd40d883ed0a0e1cbc05b80a1020e159c04681030226527c8cc841303620f1c3c083a70fee06ec324c77b0e16011a283c73b27ae0f6a1f6c4f90a0e36ac3d98da883631bd40c79199092e0e9c318944b13761e043bd870b0fee0c5402381bb00b606c439784b50982382c2ec950d174a1ecc5d141b18376199416e82290e76008c33e8a05036214d440783ed11c2478476d90b7221601fc47244138c620b64505850b0a3a104c14f8ec08acf028408380b70c9247a42b346498dea0e9c8f4818d126e1fdc0a481f101764f3a0a1d42729a20c140964107828602848cc80b7057626ac1d3893711e247a40c683cd02923eb432494d1020e19420a1c0a1233202dc15d850b05b226ac149818f126e28840a180c9020601f407c818b0fda1fbc3fe88d90d4e01f42858a2329a2276c59d85a10c6e18b43c0807d141652fc50887bd1a69288e087812d066e28442e1921893b753444cd85b913b5142e27c850b1c0e1ecc7024a2185b201f450591e9031a0f340a4918d142252fc3de8a20820f1c6c08389ee94431ecc6a74a1d9a9e1ecc6a649ab816e0aec05091990c6214744d582bb05b21ad404684131dd60f34767878f04060d241aa83f500461a6c1228d090a9a353250dc3f30905283e90e933e9417283c50540a1816e02840818a1b1439287e316928a943b063c1d387810ef6159c3fb83c30e16481c0dd876e9437028405b88f10206044c1d386310576146c46787130f021aeca458651079a062c0c7920505ea3a0250ad4cf1429104e20987bd0f6601fc6e2441380fe0fd66e187b71b8d02863c083f5255e028405b84130acd18a61d393cd079d104e1d383cf0e161dbc209867f0cf60d9c93e817f27d90fd63c080b70142159c1d38631079e1c2c3b783670ef60f0c73881bb0e76016c28b8e5507ea063c314945f0319159e1d383cf0e260d9c11085669433170c2dc8dd8942f3e947e281ed1f6d285685181ed21b9284e0558f76941f1ecc3de8cb08143283c05b82bb074e18c428d88cf0f02077c38993750c9e1b049608bc7074e06341c683cd029216542ce80a104a63eb44b28487289643f4a5192e7224902860508a3b04d1284650887b71aa253746594a11995e53746a64a0f816e0aec9e8499b93361ecc3de8e1a941732cc3db8cae933738743db8e1885b30b643de87b3179d0b665e687b717a107760ee82d907190f4e15a821d074e266a16cc2d907a528260ee8994940b3994097927c93fb18b40e2c607038927e65568177177127d62948e3c93e7170c2dc8bba882719e420940e19f9e03847b549efa5561c6c18849ed890e)) (q (ReplayFast.packedGroup 6 0x40a44ba8d0d021e287c16c849b1aa113be137801b0c92169431585af0c06295c32993930fe22354277464984de233c318801b04ea16bc31586030c6e235400d83a704de180c3ea86488ca72d2c3d98b4c8c931fc4446896b0f6640a468444ed822a208a137c26f011f023c4e8426f811e006c38786031fd227944a5862d09da27ba047c01b011e09bc1d583d78f061c2c38787410e923c14513838c84df023c1eb818f0e161c3c00d826f074a168c513870f031e09bc2d786030c56140c31b88d70ffa23543f888d3109246143248a3714422a8424d8a4a8c930e943f38339031e1c3c5348a6d14424df409e83bf22cd09be2d786030c56140c31b88d50fe2234c8c28a5d146e29043d98adb0752316a047c3d70b5e18ac0c7801b06821c2c38787150c0618c43be84db0c920eac4aa81ef0b821de42e987690cf61a2409885030c6e234c8c287d9018a09bc3298a370e662854787808f10f91f660c782bb0fce481c19781030319192638584db0efa0f5c2d7818f0e1e006c2818649074a298c168894d06be1f9c9ea822701221ccc6548b07000a003404f92ab025e156c7ea464987ae16bc301862b0a0618dc46a88930fe2234c8c2818f0e1e29743ec80c9031a0cbc4148649146e29549de8ada90530e9c3f343d7831e1c3c00d86311052169406289550a06234485a85d31f0e1ccc1eb8f5e94e316bc4b64a6f98ce1ecc632499d933a325a536cd390f6634da532c29528492976534896d148b33bc3d98cf0948331648148ad887b322c40b683d8947f1d5ca0640b1876608740584a3d8ffa126a51cc8d5080a1fc4469902906ea33da51ac70b09b61bac3d6406f80de0632519c2ad181928be2d18a278136089c721818c8c6b04f431a4a21a6fa25d4386836d06de043c65989a118ce287e1d3887706be0f924fec07d2a0126763d98c9492d71fc444687b31695259685681f921fd09161d68fc1282e011c2d18741048a5142446cd0b26862d3243bc3ad05a2522c0dd84da86eb05b4290932902ee045c1ba48698eaa50322a2c38b07120c3a263c37f05cd02c605881dda36e0f0a058c2b7043a0ecc57b80b103ba0e3414880db12d5126e09e887686eb15141ba849a8467046c263401b90d208cc00d870f0acf28842b3487780fa0d240b448698142287c1198a5d10d21ef427b8ded148a25545308dd9147a44b44fe486994ba02846128a35146629846eb88cf1b9a0e7c43447a3a3a23762119c233143e233a119ca1f0c6208cc46e837a8af72c243e08b4a8adb302c3e08c4887a3187c9a483d08467287c318801b0a360284513818f018a00244aa877b0ac61de443b80ad04661b1c98487a31f123e343c2856d0b72223470c899d167115b63188f870ada16542c885d9031a15ec2414233a6461da4344867b0262008c78e8233079a0a244b2859290ef180c4ee8a3110ee1ef449f8ac6944f295c056818f0e0a18c428d8603018a3e2c53286d10dae4e4c7038e310fe218b42e19296943f1c3c00d49dd8c0630dc518893f159126ee3688d9693270d341cc82cb02363c6a324c70d0c911de63418687264508fe153823e8c7318e41aa87788c9340a49c98bee8bdf1ef46e245e3916a20ea09ac3bf0396363a05bd3c9003d006e05b801b0f02178c6478c5f0f7a1ecc6468c910e1628444aa813518a6321c42e8ad28bc702dc00d86030bde00244aa86270c9202844c98a1f0a0626ec2f18c9b0f7a32724ddcad70f7a2b62324c5ef016e0024313895507561e0400d87150e16192450885c101420314098819d0d1219ec50f81df126e1d141c693d5031a16742ca8a2f10fb3e0478f8f411ea23e3c7bc8693085607b443e45ef816e006c0508503031e17bc3d985c3192e2b6c5f1862d2726228c51145ef9966325456c8aa917c109be50f88d511b21fc43f78a2727264e0c550401b816e006c0c78a40803702dc0508781003609bc00489550c4e26ec2f78a61079228f22f8cce50f7a338a2f7c299042e002431389550c9228442e0874d13ba2c7458f8b2715e22b8450c862d09f2034c1df834d07320b2c08d883d0be217ba4eed32b0792201c6938cdd10861f2a4ddc78117ea2af46138c1f0f7a217451c8c2484df09bc3e683c9031e26ae59487b3164d1f366e887b31b9d09be9a78c28803702dc05087810f9a25540048627018a09bc4dd801b132626ac2f2cb2f0f7a2cc200dc299015a085c14d9393073e277440486c7105a4c8c11d874d27261fc446a88071086202444b87ef015a140c4c9938310ae18dc2f185e51a7a129c3e5801a9377002431389550f02192450885c102621d3451f89bb015a085c4d58b3115e62cac571834d077e0e64165811b1c6e17ba51fd3930792201c4468843127e34c43e58ce884df002431389550f020284518826f10ee24fc56487bd158d24fe28180ab0bc521de61a87bd186d178e08b81c502ee17942f18809100e225c458887684df25540508a310012189c1d585030e16192450885c104de28fc50a426f83be24dc3a2838d27aa06342ca8f871ea23c24399826f1ebd1f3605b80a10f9a24fa532c6d124e51f3614c82170f0229940c7850314960efc3e68a6996661ecc5984a658532085c28193930792277440486d70fde4e0c5da493f94ca313461780d3031e24fc52a4a658a061ecc2e18c31147f18b44f748778956) (q (ReplayFast.packedGroup 6 0x536c1ee88d3230a138c51b848b03de189405e86330e6613420e4c5af0aee18c40cb81df06d2276ca0b8245039228f48c185d3053e0bbc497412990262e5a048c0410b5e15dc3188197075e0f5c15e8b511296034c38585a301224f549e385d31f85041e03e8242808318c40cb83d704ea16dc3c08107057a2d441b48a410c5a010427c80d313b604a441d88b51132248a094c3bf244a09e40e58b548083006c1d785a1242e04a4a6880411c1529066bc8b8d29d2344251ec9790b5e233e09e84f901a616fe46783dc8b5b2bec3db802a8b5716fc2d685ab1abd090e27c80d304860f7251cc3fb0edd28d63dd8cb28c031ee45a545e38bc60f0431887c10f76237465945e38bc618043e0891d19de2ba431680d3072a0f245ce8bed23323392300c5e30f821eec68645e38bc6247447945e385460ef447983af146a16dc050862b0f821eec70484f901a609742d785a3275e085470e827b0c02178a51ac2a3077a1f043dd8c4d1c12085c27c862d01a620f4912844f0bbe20ec4b388b50f0225cc85a863694431f043dd8b4e8bc7178c31b44fd8c2613f250cc77d03460832434c3990c2221a41bf939c841b133c8da83fb0a9107de4eb8a1883eb28840fa81f7041a3ada0fad0bf03ea3bd24ebca3513ae156251ac43b088e112476f4a21a2123b540fc90b2943f3baca5184351dc12866a908ee8808b01142014a158d821552313c62726f23882501c10123e127e68bb8a031fb6055c73d49f794d61dca4f7c0030259083e4f7820e8be3187c2f849ef8b6a51ca1ebc649076228441eb49dd8de21c2c44249cf873e296a4dac19d099d211609e88448ed304540b3876909d9267e64981cb175d26262eb9494908b04542da899f0c5e1f543b4c7690ff11d8606489888d7b1c84011417987760e4c1e2817910c117862f086bd0dee1d842b1417982da05e2313c5b30c4d1b961d890788c4f16d46df4179822a0b2c0bc45e18e22221216fc4cf09a20ff4249801e847b1fc4a8d81750bc20b7a11cc6e50dee1dba117c767111d05e642087f102f205d417382eb0bc208e4117823c876f16a4a9e41c7876e189c42281c693571234446496b834e2e02494c70b110a1bac26d46498e161922150d24525420a8208ec11d22e6491208ec11d0eaa24a21e8c52907a124fe29085a71391139e2c084e69257148449548f98b924a721f5c3eb0aba1e9a446c62f262d21f61d886628adf18542b74343939e217c1de829d068521c63ab89b486870d0c1e24629843a0aec1d386f31e0a18a4a504869815e53dc9c948358c221b440579393244e1a623f3c5a71c551f660548f128ef304dc4328703a2b606322f8c3b50f5e51a4a5042f785ee52822acd113224a110c775450386d614068f9836889ef54344b88eb4894b323c3de8c8c84bb09741bac24913a10dc631383b71469097604781ef0493063c119c00905f507be41a83708013023c0f78a61046616bc00d808f06ea07bc0048955075618c42e994171f821e0c3a0874926460e34381821d049209740ef86af0ce62eac3de8ba88467006c047837503de255431885b7094a374c46885030389002600485ff12aa15643f38a190be218ac814896d100e13dc45887bd10d2375a0f7c01b011e1c3c43e834106ea255438583ab0c62174c50c83d70ab2136c0f785c115c22c7458f874d09f208ca0f7c9550e1e1c2c38a83ab0f3a15643be84db026214040f787790b82405c80e90150cf61a2480d87d91fe210ac062902f1e3e21c411c88f90c8921f659085b71b9232241e48c20903713e44b647e79bc21ef46ef47cda51204d21bac88d074a18c400d82750b5e18aca5c808f1356297c2d1870f0e160e2c3e6887d0c6e234c46a88d70fe21ff41ba87e7027a29ec064818d1c86089c414833902d2206c24d8bac9037037c9c04375874a25341af84db057632a440d8374911b18c400d82750b5e18ac047888c919f29ec469488d935621f44b68ce70f66339243ec4f90f99208e1aa84ec8fcf34bc3d98d2c8fab0cfc276c4ed205107660ec90288ed317748a1464d947a235a324c77d09b607bc3b44559876247cc1af86c309b606843b4868528a1140e3168dc88a03045408b8cde881f1034207864c89df15644014375a65630a20ecc11506ae208a047c63103b20f040478375123a0dea19bc35107220f12047c08f066d0dd647981d8866f076400d85030e1e1eec3e083c10c0638a44a58cb30c5616bc4f7426f87260ef475c41d9866e247413781d913950cde17d81d9831e07643de8501003613bc1378337018a255431890b50ba6277405683748ab322e48a841d9803613bc1378337018a255431881d90ba6140c8cf83758a363e1a19bc9550c0616dc31585af066e14043de863711a6236445c87ef06ea2ce493f8137031a03242ac8aae86eb23643f788d5080a1fc44698a3906ea39c45038c9d177602ac1529332866f16dc2d7862b12aa180c3248b4b166e140c31b88d311aa22e4202927f10d204dc09e8ae7031a00ac35383368c9316dc2d7862b12aa180c2818637015624fc46a88d911ae38643f887ef0ffa27e44ba89f713f90f6640183d9100d13be0c7826f0c06006c27785010f7a1edc32485a50c5616bc31b88d50fe2295c9c98b4e8c931edc3de85010c0618c413a862b0b5e18dc46a88d70fe21ff42d78603169e) (ReplayFast.packedGroup 6 0x83e85a820e8adb16844eb45538c1628fa27bd3e91fe907be0048c548217042c0f744ef930e04c2263c39512a110562fc841488a31b5c4dd42e98732069c174433d898e08ea174c33d05d10fd6149872d29d603da1d2caaf0f662ac217dc9c316050be62a784c4838715740e141f9a1563b240fc90e685e30fd43d985ee85b328743de87b71aa109e61cf88252a35075602881eb227a0752119c2791445089636686988387242c2af8310837b543427b8971124226320b3c433223d047e2fb92ce820f0aa45ae40c780725222037c2dd00121c3c03740b3834604d417e406f80de02cc2bb82dd0012031c1d282850b45031e318837b0dca0dd2037c06f031e2712037c2fb016615dc16e8009074a01bc14685a280df0e9416e8009079e0ce44a680b30aee06340379417026e29ac8a3923d03860c4c08780c723a216bc0b3862b0ff21ff445c88d70b121774285863680df0e2c168806e816702cc16e80b98e1e0022059c0b3003624d411940b3816602e484985a4817316dc05983a505ba002408f8107017206f430e82250e220a34145876f071a0f3c3b682f1230d0896294861d0bfa073e2488a38837b0b7400480db01b20e941478711051a0a2c3b78a29037a295c4cd82d90a160a9c2dc82b507b6436c23e86b4817302cc1d282dd001218c40e782250c3a14a40c685fd092624e44cc80b8839f0b74004818d0166041c08f818f0b6e1c4421185950ede295c4cd82d90a1601f415385b91dd2436c454808d1f920f3489c89c0820f047c059818f0b6e18c427481cf0192295c16c82a729fe194c5128106839f047c05983a5031e0b740048631039e1474112c5290b960be4a1389b9044a1d9402341cf831a05248f485b70c621654388851d08461dbc43783f114ae266c16c807d054e16e40e783cd1d8611ec38d8672839f266c2dc82d9039e11ec8458450839f16e424288a91f9248bc0e78349022e292a08fd09301670b740048631095a006c0598196817314a48c840b3823e02e429b80b3127112be4b78e92894b15b43de8c0c8843194c3db810687cb0a6491242f9a9a20be4a13435f834644aa0f2c81d03c90b6ea94824884eb0fbc8c491cf2295093656c87b315b5030e4f287c11469023e126824b099d002600480c304ea0b6c04784a485b7424c505427991464cb213ac0c30012178c6278275011e31aa13acc750f6e1b9463c40c3801210840c780c30466424c62d87b318b1030e1d283d7031e18c4119827904ea168c31585af018620a41af82db192e319c56d8b7109f212ba16dc5af0c0a1ecc64a8c6516de19341ee4279831e028413c83e5192e2b6c5f18c9f0c5a0b6a1f2c7b309de32541f28c9c81871c2c0c780c3144d13be3d98ad8884300242f18c4f07ae279216dc39f05b50f961d1862d05b713e435f41ef8e960b6a004c4210012178c1f285b70466466417d84ef03de0bbe1778d0b0f7a3432177c6310aa507be30391990b5e18ac38582bb0dea291406982ef07ba122c46988d5230a07bc3f884e5027a15cc65f8cdb026a136a2b9c7b3271a336411a8cf6895f19345114421884200242f184af0465154e3d98a251a11153666787bd199912be2579093148a13bc1e48a4889df2ba43d98aea895f2f9456e83c9198910862f1800907cb063c48e89e0875f1ef458540418bf60102122c4ef2651072e09583e4820f194c3de8b4e808318742a985728013010408380a1074a072c414835f0f061d1c39e85a3042a063c210923d05760f5c1a080090dea125c19c87150b6e18ac05082290b5e0ebc30e85fd0916091414f897905de0c865da87b317650bbe24d889d07b909162d7862b05de091427c80d3093620f43ee83bf11b2288c52542458b5e29b45da8245027a1fe4424832085df18742d784970e2a18c430287b305de175c28883ef0e7615cc23e810f1d8e01f45c2893d155d126e27c80d309c50ebe2d786311676174c177829f075e2e1c4678bb4875f16bc3d98b85155e2eec09e83a32a790bbe2d7862b1c92438c8528e4721ae43940cd86930f3e19bc32288f511f61f3c47e86b70ebe14842fa88551002234c1ee8244820f063c083800884f31c2c3b786ed074a0bbc1e787330935041e8498107075e1c4c3608fc11c16063c1d287130d860e3416483af1676295c4cd850b042e16e413c83c901520e7c53681c5077e179c405427994ae16b42f281c9877e0722083c18f020e030e38583a505a20d7c2a6894d0136030c1138733031a286413c41078e16424c0c783a50c6228bc3bd876f020e068c1e78135011a0bbc2ec93e9095e3b0c14c829f149d12be03e807f154e2e6c1e48b5685df187470585290eda0feca1592ff0ae504d628887f2820f0e943858a2f03be424c0c78293079a4dd439982ef09360b2459d84af026a28c42688107149d134661787b3186104d60b6821707920e7c9968a6d10060efc4198853026a1e5c5da44af94960efc53484f909e627cc0e48a9e8937382c3bd876f092608343b693eb017d0ebe38986c30a990bbe1c68d3b01361b0c705818d044e09e600294a8848b2ed424d8d3883df13e40698a7a8083178c02089c483971c4c11085a283930a6410b862d01a613e4912883d1076177c45a83dc8123239460640418c62065c1d783d7008215dc31585af0122252c27c80d30b46072443b8973095e)))) (q (q (ReplayFast.packedGroup 6 0x245f447dd801233823eac00919e51f3e0048cfa8f9b002466547c38012340a3e0c0091a091ef60048d068f7700245fc47b78012311a3d9c00918551e6e0048c228f330024604475f801230ca3a7c00918891d2e0048bbe8df300245bc46ed80122daa372c00916b51b0e0048b808d8300245c946bf80122f2a35bc00915891a660048b148cc30024591465380122b92328c009166919360048b468c6300245db462d80122aaa315c009174d181e0048ba08c0b00245e446038012380a300c0091bfd17ce0048b2c8bdf00246f745ed801234ca2f4c0091ae9179e0048bae8ba3002464545c380122b522dfc009192516de0048c728b5f002465545ad8012378a2d5c00919d5169e0048e008b1300246e0457b801236fa2b8c00919a90f961cf89de80570f94576802b15f61ed457c43e58012064c57a402b80120f940158af501122bb43df8af887cb2bcc1f2870f15990f960048af501122bb41de8619106e3c0c55b80d307c915b658680ab1add159e2e785708ab34a3420c847e8aaf01c4031848285df0bbc667454d85b62f445e6850b8f722e5a27cd267032d13462d489268997132c3da860089972d3c3df8b4c81871bbc06144a586ae1da21f4c67907d1126e3dc8dd088430e542ab933c87eb1c3c08143dd99da26ac67a42d985b228cc6ca43c9801250c20fbc1f70ada0f242ac843f22290f262259502875f3aec86180ed1ead0e960738fbe86f7002460493dd19950dd600494a48687039407480f11cd10cee19d8bbd0ea62dda19dc7510eaa2df2190c00919561ed465642f18012341c6a58bcb07220d0a177cd0d0f72342216dc2db0f6a294a16dcbcf0f7e2e6216cc2b30552312216bd3bd27425022000c009000109de0048001199508be004822e8467169c2d6422f92d62fe2079c00901e506b610e83ad228e28ec13041a18e9a15ca065c21d074e209c1c680bb016a0b5c29b8a09003d030e10e91b705f902e61ab8f0681430ecc0d6916280df00ac68b949b1a55006e2948e0b045e12443b74009803623cc004801b923a02e403789ca801302e4037801b0c620dec06180cb0762474400490790e22159c0d080ab0f521b1c16c932f046609dc05091cc85b301bc05c865084ef01bc25240c38ca61f0c2a6406f80de030c05c801b05dd09362af85d08173006c05c424986a21f82121d3d3180508ce30191c30cc20f720e9c0a9030d072619d8698838b299440441ab842e53da0bdc7e5178d03fe40387fd1315033e0698fce812344c40bd401b8122006c4e240cb8af61f0c1d7401b8036030e84983748037063c048850b0186033c04880cb0a16030c16c82cb0e22063c21086070c624cb40548809100e1fc43f7884311aa03fc2d2876f00360cfc3e5874d0356072451282ad1c121fd431682f1038a509c4cd41c98c0e38c4702907b07ba266c2d08529111d06ae3d987bd0b860f7470340ff8122142c061818f0c99030e0c7809108421e0406185a48197063c04884211416072416c80cb019f295c32685b681970efc165839b02da4cb405482170532200c4049259106620b42f687990f360f9413b823b0192032c067819b03a606340d5813701fd07260c7809108421e042d285af0c56142c4b640c38c5629c2048c09105b61c3c048818f018616dc31583f50186024441482dd06ce02440618829057602842db870b0e1e063c16e863109b60cbc0c68103022623c409681c9074a092414f81350bae27e20e4c1c90642045414f807d1cf5072631581c881871c3c048818f04860f24126899d018629bc30384f90c5a08cc4bb85c316dd0f261218091031e126c1e484d1148e13e4316934312da200c2e18849110e2d7a1e4c607079229b44bb8320893729541d284cb1495090e3878091031e1e042d2862b04860fd612681c91339090e04887810b4a063c1fa8a5514d20e9414c85af09f2034c03e824301f2177c3f4918509350fd63c085a50c560fd4268951f10350fd630387810b4a0f249968321100616bc41983f489971f3444343f5822a085c1cd8355052a069c411874f1225097606994848187030c5f041c989f229c2061c7b317c502464e882dd0e1e030c4a584f901a617cc0e487970c0a0e7412e80190b6e1e0404889db042e0a6416583bf0bd1097606984f904ba15dc2d785bf0b560f7409e88d311aa276c8c284050efa126c2f781a3091608d20e4c70f0186252c2f98d990b860fd42d285b70f0207221fac94b09f218b438780c30be636642e1896d0b12034c385825d0aee179c2d5877d09b6144409a83f103460fd426587e909164ad22f9c0d309f21eec3e08351077a0a8c2278337189a260c2d785b68be3034c10b82990bd317cc2f445e78c5631e46bd8d1b01a60efc27c85af027a17c22d5c5a50bce16ac20584e511421f748bc88d91ff617741ee41c99af6346c0e48c0e869f0e441a789cc8d330e443f146738732069c1aa82ec8cdf46645f24653999a1f04684464d85b2108430385af0c6517c62f88e6a8c8b1be431bc11502362c0a319c13d0fa917ee29088708be3213c42887dd118226c22f7c9e112be536ca0688ae8bcf48a43dd87c11b8d1796388876e8bc71bcc2f841d5804a075224dc62d09350b7e30e82de8b731c3c1bd42f787160bda2d6c60b12550fae30f83ea8b13288440745738c1a479209ac6ed0269) (q (ReplayFast.packedGroup 6 0x9fc10a82170f6e0e9c0bdc17b071909fe41188a1077e034c19f82cb073604541c281a50ab605d44018833116a09fa2adc0a3015602a444c87b70dea0aec02d422b800203cc11583ab05761fda253c29f0df10e669e187ca8457129c116822b031e214a116c18f0d6d08ae253823101e654a4116822a8463063c329422d831e02b2115c33f0596129c07995290756063c33080c50ab6085410b838d067a042c2f984f1091a08b4115930d0f561b7c3a2801523dd08ae1cc85ff0c3e12ac0988009112a08ac78a422d8d8e08c411693231e6e1d14003931e8ab7063c1cc833f0596156c3639323261a1d3430f8131001238d41758e37107e49642e0455b8ab654a40c78661105e1f7c2f988f70b831c3c2e1455b847e2392253c0f32a52129c42788510f760ea440487ef0bda4e5c36144a782e603cca9484a70fc21e6c1d4896f0c222024403889710861f2c3a693230d8e4eec3d944a781e654a425387dd272620243f786f9272e16aa253c39f01e654a40b980ad018a0eac1e082cb067e04542ee8175034e201c42182eb0e9a170499187ab0c3e04c478b83cd1e2a0a643e4918111d6129c38785d0894f4c2495b8f211e3a1e1427f8642847b05b41c880a904790c4e24684f1094d059e189855b02ce2514771433b867626c45e849bb8ea61d5470d49638e12258a4cfc99f06aa0d5c302499f933e1be24d8c79d06762eec3ab8b7a933f0d743e0499d823616a44c5499b8162065a056c0ad015219824ccc22912de02a4587498d9eda3cb40ab8e58930f261c0ae81531ca1261e78881571c9d14be2978a671fb6056480046459ebe3c540a98f2a848725bc12180a915fd18de322863715b924ae0ea81151255260e282896f1e3925e64bc8983204a055c74e498382b205847454979a05a41cc0aa8ea492ef43ac87a842d1d9d06668f3819892e715c42bd87530b1125c60c5824e8fab045c3ea496f815602b435b496d85261f0c45181d30dd91f0e14c87c292d735940558b0292c720ac86546f78dee258a4a8ce29145638724a5c7b91bd924e681f8ecf02ae43f2285c2db0a162f4237dc6fb127125162ad84311de124e61f8922c8ab70c4c0b38447085e3b920b3c44b0892059a1efc3ad0e821d241b488df06190c4e50f94a3089a10dc88d4129927204a2138c31305a20da20e8c4710d69072e2ad827103a20f7a0dcc3ad0372072a1a4c35906ba0d2468c493da1e2440424f8f7092730d6c1ac8345170916b61e887b11ad9156e138855b087e109c772455b9dbe10cc88743d187a235ac0c985ac87a316b41e8819116490f466f489391bd6156c2d687811a560b8c6eb885d10fa0752171c6190b9214a41e882e292731ed46f4455b9bd2377c2d685b506b605cc3da8deb0c32084443e8c25018a075405482a9022a24fc3b486db1bae04dc1de818d191a0a2c4bd8f5f0ab63c5236dc3950db524be10e93d09257075408d8b368ed31da42ed84ec9247186454e4921821e3a22489cc810546357247dd021229a063247ac7b90f7e371a07fc11501fe020235bc6b703262ae456486b70f7e1ed45638acb0e1e0f5c5598abf156a0ef415180d3066e217c4308865106621043f7827b11760dfc55d894514a22b02479c74f034e1f0219ec33d057203ca472c18f0c5909061cf92f904810cf646c88a30dda0a4c19e41f5a38a45a48e988ab03e9236615d80f2867b00040f78399034e063c2e180a9022a0d540ba8809100e20b4421833c8bbb045489a85dc91af03ec897817491ab1414a3244af91aa12bc0b0815f1ce92356747904102ba3f7242bc5130e751f8e73d85411d791f0e14f86e48dab1bb406985e68c03485430084f10b591776165811523b9024605586110a0a0242283c781095909de283835b06ae09da283c7e306a200043e043dd8cfa1a0c39d43358c0a1ed4360423b870e49aa0eac7c311ae06863e181d50c7e064457381a1267a33d42e485cf19da48dc67e8cd709ea01fc205808d1dc1068646a8d0b0476338c8cc8beb0f8634241ad819115ce186440387f1116221843b1826f1976315c3c0854b0bc233f43d381a119e908ee0ea87c31a120d6c0c88ae702da235468580ab2936184440188090fe21fbc430819f17d60aa43b1938910ae32ec1be8cd70f02173c1ee8cfc83ab1f0c684835b03222b9c1ca83c111aa342c30c864109d2067c5f580a90552177467180c52936141c9c7880901920de41de83bb0fde20b40c68241047632ec07d83330daa0cd40ea8f4a8bbb1f0c46a8d0b033e2fac154819115ce02a430c864109d20d6c1ca850f19ae33b42e2807f124e03ec67a87e90fd6006c45c87f119fa4cac317840b0bba161246bc193199923563e18193199a1ed4684400980124722313c0090c4d234e004899e90570024415450d80121432111c0090445233e0048a828a47002429148c18012384a45ac009292d22be004940a914700245ee48a1801232b244ec0091c5d22660048de6911f00245a448878012372a438c0091bc91f2600487c88f8b00243e245c78012171a437c00918c5214e0048af490a3002465c484f801234a241ec0091a3d20ee0048d14904b00246a448238012352a40ec0091b59206e0048dd4902700246bf480f801230ea405c0091b6920060048b3c8feb00246c947f3801235a23f2c0091ab51f8e0048d908fc3) (ReplayFast.packedGroup 6 0x6c6ac855b834209bc054811506ae16d41f287690ab620222b8c11d06e235543f28619034209bc2b891d10b9233046ac81990c7e21143e4854b0c0e4d14442457186e204746ab85a1034209bc34c8cc10dba14846ac87810ae2066236ec1a104de04741b88699198227240cc4699823a0dc443e87e48c0f153c4de45898a5228ac9a589f48ae321743e444fda2fa04c21b8c19306e10f263a987ca86ff02ac71c437181e60dc43e487811016068413780010ae20664313893f103a24a42c480ff0c0d0dc60d0826f000215c408a80f30e2a0c5c19f82cb04561d143ce8972852f4bdc9a3423d8f6206620d0c191023a063c3f241798a524aea08ec4fd06e2064414b819906e20f04137811d034205e41de83c91b8a4e2c15185c90f0236cc8f3842082f304740cc8179103d068608e819902f2207c151829706e20f0425681a12716168428983bd023a09bc1ca81990baa1f6c42f886110921fc411e821506fe085c34c83c913421f2450c89c701461b6c66d469998364e044d080a314321f2211ec2a3077a0474137819910be218c41987fd04f60324069818d1b5604dc1ad938101be05a20d0c779023b09bc14b819902f20dc41e09199023a12b434c83bd0dba244c60b823d10c24e241a9887d03411b7614b8371271627742ea4699852e06640bc8c8129662774628893f18f9047614b919904de06640bc87810f921a646408bd5296627740548c51023a31f234cc2a303321e043e4834702f245041378395078a21843f88699047b0a5c8cc8c170fe208f49c381a123a236ba34cc37104de0e5414b851329661bc448c89dd0e16232436e89b4852f0dc44728199052e1f2434c876307a21e043da8da3125217523b1c699052e1f241ca819929361fc44308763116a1f6e1de87da916b05e464089290f0217523b1c19902f222d234cc19902f21a643b188b5903e526c40487ef0156066415193f10f6a36aa3b1c371033e02ac0b9819902f20dc41e086b110fa01540d089131902305c1a98eb08d3305cc0cc837107a21ed43b18da2852f0e540cc83bb068e0a5c15183c510c21fc4a4d86990f6a368a34cc395077606641a3829705460f1443087f129360dc41e8869902e61d8e95e86b1105e015214bc199068e05e41b88c8118f6526c3f887b510c232143b182968d330e541dd8199068e0a8c1e288610fe2526c1b8885f109220cc1e088b51b3a17242568d9b0d32268245ac35b0841207e3da8c848af74e3c1bc89ce82f30dc4387857b04521c448b084fd03321ed46e2819110fa09bc66b84c706a636bc0bc8885116a1f2436383790a96273c1e8457b8af60dc40cf83c90e1e23d46e2457b8e1e305c27ec7bf03310f7e37a885686e306641b887b50f7e08aa1b8c0f3103e0dc42c483c98f6a0662106c70f01e506662bd92030af623ac30b81991b8623d415990792332247443e838f183209bc66c80a90db604541a88377077605d43e488070a96210c7a687a6833323ac1e0857b0e1e144c64181911b520ef406982a304de0e541e48dc709fa3364a388c190dea0eb40cc93812652028c6d88a19041a2e8c0ef836907be51543e44199877a0f0440187f11066218413d83c5042a47cc0cc43c98af623ac0c8826f0e1e320c15183bd233221f460c83c919b123ae2bd8da111d6371c30c8211123a21f460c94d904de3364154949b10121fc44168861066e0de41de894319061c3c6e148eb91d636842bd870f190636a406982a309e20644459826e91d71ee46e148e5832209ba46ed2c328c226ba45ad161079122562d4811722a64ca2434c13d068a0eda41fc5f70c8120f64c38f1e8fab1f541ac83550f991f5636083510df1002600487d50ca5128e25184a1202520be4cc935290474bc49919261032d1f6e151835b07891a661bf93b2852f4af45ea426f96321f6c58d869901122bf41ad87bf162e1c3c95e8ad10d6e09bc4308841052e1f244118b1314222b7c4c982e31621208e14b87c90d321f6c58d808915fa1efc58b92bd0d6e0d6c3878ad104de217c424863507ae2b7a14bc6990fb62c6c0448afd0f7e2c5c95e86b70e1e2b4414b87810c9224a458988c9026217542da90050e661ac23edc6990fb6064c57e47dfa6c2271a3edc7b516311f263e48d0f032620f23e4c7c91a4a1ed469147c99a461f2448e8aee8f9320f430c87bf1a423c0c5f9870f18ba085c15491410f9234749c789cf26364c523e4c83d0c321efc6908f0317e602a4154870f228252cc36d8cb68807100c73184008ef3370c3da8dc480cf0214046806708fd16de2db8019803221bc3a9818f0b86184c1cc4019831e00622dbc7b50b6d006600083c101e61e04387801903de170c2d785b501fe1bb23a8c22b0e2a03ca3a2c39b1e9d0d2e1d18751271a16f44018807124e20cc42487db0696082c3ca47038bce16ac0d387b28dbf07544dd8e310eae38620facf3923f607d43cf8f728c8741a43cf906a852b22843db888f11321afc14a81a710d11776316829f0b8517063f983910fb908be1178850865307243bc83288ab704dc38142f19f7e062c819422b85e208ac46e43c981521b6a04fc09f07190e162f480d30b6d0dd61e48374815b25bc056879a85e308ac07986030fea000438788a101a60bc213fc26d053a4634a2a422b81e608ac0c7888f00021ef438786031142))) (q (ReplayFast.packedGroup 6 0xf4e7ce81531f410f3e158829f18e90d2e08b8d82864b12bc521815302ae39f2176c6af03ed09ee13d816120890896112805483ef07dc244805482a305440ac81551d050b360ea835706a23652164c4a1291d09ee77481591d21099e30c800084434bc427e4215881601520bec17d035e0e6c08a8173015a05d440388430ffa19cc4c5874f0b6a1e04407417d835e0454372862b02fa04fc35f41dd835e181409f87530d7d06960d7839b022a05cc0568175100e1ff406280010262069479287550f0e262c31841a582e6000409881af022a031405683571e2a0e6c0ba880710861d3417681a50e1e25b209fc3ab0c3e4c3449887aa81970eac1e68f170262187c98687ab0e6e1584a5b40c3854e1eda05cc07905760e9c0d780012a521bd41e7899f01722274302861301fe032c11082bb0f02164c31340b980020e9c4cf82bb079e1bd40d781150186184ca6980cb100e08843fe80b90b260152061c1af2a52030c00c8001074e0aec1e786bf053e180c3c083410e16164c2d280c19312015200cc019114101e61d38079027e03040ee413f80f21bcc0d7811504f6549c40387fd000204dc0a585a5025a267c302807d059104b62da873e818301e437986c7035e030403e86050c56085484d86be8183087c03c86f30d8e06bc08a827b2a4e201c3fe8809112e030c09f816b018221c40558e390b4d03062d081af022a00042da85bd0182169203cc1af022a09eca9388070ffa030c15d83a7000201e409f8267059204dc065821f02d616842da85bd0182083c79a85a4818305cc49b91e902060374060812d00da0184727929d0156206a13dc5ff0c26184413d42c9835e045413e81630ff61fc4a9383a90bfe09ee794889884cf030c03c81af10e216bc1d488090fde181414f93bf0b4d04fe15d83a706720f3a03cc07f00fa01e41148317035e0e6c08a8001133e1814315861101560ea44048807112e210c458821505d60bb4166813f1f4e0c4c2f3413f873604549fd84eb151a04fc9b942158ea61d5435f8f350c61032e9da826281870aec1d381af022a00040b9821d0c52267c06580c304c608541c681a500fa0b249ce86130d7d085610e83a7104e098c1e9930725ee00fc192812d1cf906be00080f3035e09ea065c6f5019506be00091950696099c07987c1057608541b6826d0f0220a43e785ab0e1618bc2da80d30df20cbc5ce807d053e06343ee88f10b2606ba1a5c215000221441df820d03dd099e00087e10b56099c3de80f301521be403e82a722da034c13dc70f03dd099e07980010b561f8405491952a521f7430884f104ce1be210ac0010b5600048ca82150f7a03cc37c95290fba02ac308817309e2099c3f08f350c5200240f7897501a60a7c89842678d9e4caa10ac001041a07bc10a829304ce1f8444f85aa84cf23648ca4215800208340f785ab01a608543ee80ab09e2129c32d4215800208340f785ab01a650ec3f08001041a07bc8ca80f30b56034c38583a710521bd42c980550696028c133821504f61fa42b8427b81a620cc253827a86970d2c9c045938dea144439d86ab09b60d9a2b8c4a71175156e14c94e689ef015403f80fb09ea04541f288070ffa02e42d344e78d6e1b943f080ff0f6d12960c7862306e9122e8cd841b062a3a52243c53f27c1120e3848593067640421f1c18b283d0e2e814811526e10dc64798604869744bc452433f904a0cfc3e0434989ee176438481311056002480f430f81e203ac7b5430d8e2a08ac3ce85b884df196402d4129869204a211ec0e701c63962112c977264e3b2c21990e881c303840e5c0e901de3c02041c08300a9059e243816700a906f649e8f67093a3daa0d0c5fd013a06320ccc4830396015208ec1bd00a9024e1f1805586e2047402a8d61012608f46ae4093823a0dc40498d59034209bc02a8d610fca1c3c3c08c690f9206641128d53271617246ab91e706962e22112c371023a35543878c6901a6068413780551ac213c45b288b2812704741b88093034209bc02a8d610c260e8c9be80ab1012225c1868d5d044a3552186c093034209bc1b8811d00aa35841d1937d100646143878d5527f231a2049c11d06e2354c2bb8199061a04f43e4830f023a0dc409b818d0192355431781a104de01546b086130f2e1f940b687b11aba1c2c3be851309b6068c50c83fb0126028c2459381100646142738854861f066408e837100aa35843f285d50ae10c3608e83711aaa18bc0d0826f00aa35841d1830d048a355a186c11d06e2066402a8d610ab604741b881990b6a3554317857700aa35840d0826f0e1e31a438580d3094a33043198c01075a168c1c5830d23ce1e0c7448741021e0da4187430d87160eb426d88770eda0c34a078339124118ce08e83710e1e31a40d0826f00aa3584054829912fa45b22b8d38b0ab71ec46ae4055834209bc08e83710ae2354c30887e50d324744660819900aa16842e48d5906ae18cc27687c9026e067c494818d1802357406488e280ab04741b887e50d6213a434c819923a233042b88619034208441718c01105e356402a855b055a357234cc11d06e2355c34c8cc1033204741b881a10dba09ba2b8c11d06e2068413781990d3233042b88d570dbb217449f87c90f0235622b8c11d06e21f942b886b1233230049c58d5d055a1a6466084e90332) (q (ReplayFast.packedGroup 6 0x4cc4cf90231fce417401880fd06ce1f4c18b9274842f15dc02090671f5e3cdc8d2805f0571056e03484731d36085c82e815502b6408c7f3800111fd085e03484731d36116483080530082419c34782170aee105c44191eb049a0104353904b25523cfc18b826b80020d9a126ce9b004608d60738fa4844703b479b421780d211cc74d804120ce174c2af855d1fce41ac0a790230f0a088c0b7c85b255101a6020906700d23a6c21c906102de01a402090671d36112c011844520be10e48308217096212f42c5814f1fce18fc12642178082419c0348e9b088a417c82c826a80d301048338f9b00d2008a0b7c16f204501a621e843120be15948304041808248ec74d40418082008c23b807e80830104034863b0d5e19e433d8a9120d2190c38e807d179d01a60798041842e4184219847120be039c7d282bb01da3cdc03480010d56009c27480530e5241a4338849d0bb221b48f084170aee062c81185d30482187411a912b04fa19cc007800325d2010215dc69305731a9c825406980d2039c7d2827d812a3d12034c21720c210cc2e780e71f4a01a481180ed1e6e09ac13ac17f29590906925826a842f085c1208022842f18fc10b4241a482408c2328901048109ae0a78fe6842f240413a8fa5042e09aa13ac465062909ae01180e71d35090674d843f029e417c9478fe6842f1cbc07941f5837e07161e087b50f7e0f440e2889904560004a53878112521f7433084ad127e206a0e2c7bf07a21ed495e870f19220ef40c883231652374415180d306b610841e28ddb10ca29443f7807f09ea03e20dfc1bf10be21848c287f10f6a1efc61483d10f361c3c5eb891d07ae1adc60e8be7267a034c8148c1f0bbe176c52884f509c506fe3cd81bf0f6a1efc61483d10c321c2c3878bd7077a07141e2838f280507163df83d10f6a30a41a3835317ea19245f341bf8566102c38783d080cf019c0fb41ab83260042009c5b513f900460c781c503ea0e7416e8797067a032c15d8293002618b437281bf02da184c10b80a9275a09044018809100e1b1c92c87ef11621b0c27b81ab002218c43ab940d0f021d2a008c2930c5a0aec37280a903ea07149d688090fde13dc406891b0c260cf410b82410d8e0e7406582b9002209d41119513258a1b541ab83cd1f3906ae19891890261004e00981f505ba0714065952905760ae40d386b709ce01f41aa827d026e06ac2a881310c3a09ac4078529031a0a560d080dc84d716d43a741ab85761adc0fa807d038a0d5413e813705ba032ca9484e70b4206ac1e68150835707d40e282bb0d6e534c406891b019654a48cb82dd09ce0e74135808d04ea1d7c2de874e802707140fa839d05ba0cf406582bb05720a4c0098c99004606ac14a826b29c20234a5e83cb06aa385c00494d111e200a21e5c62d0dca06fc3ec41ab81da01f431686e503564eb214ac1f505760a4c5268e9d06aa0b7431686e5037e02a473b83311ca5004e0fa82dd038a0cf406582bb0572144439c808d00fe0f340098e9d06aa18b437286d50ab506fe08a862c802738fc8fd81bf0012004c74341f5800208c20e2c2bb019654a43db86bf067a063c44780a90389032e15d82b905261a640c780c512de064c19e83cb079a000411881f5052a20844cf8f390d3623cc0d380cb0d3b0454116469b8002267c3168605022a032a0fac23112de183c0fa862d0dca045410b86d7048107d6118807d06aa07d472c81a729c252f44ac822c852b1afc3de8355052908c60d782308d33063c34c81930c5508ce08b82328d330aec34c81930f3602b433081c5873e06bc08a81a7038a0f9234cc193067912be2578083124d1a5e1cd88d4815f02bc36b84aa8adf49b40ce856e8ce71d04023465b876a251c9d24659a1a6436421490e0879f434421a90cc854b19641e782a516c519661e78b948c6731bc14f8b8e8c5342e486981e72101187e88390f3085243ea212c4250d3d182e21286a28503109414043e7884a0f9a2ecc42523c5171e21285c6882f109420b4453884a47e2208c42508210156229805488ab115402a4443888601522e2c69b00a9111622280548883110402a44ff89fe015227ac4f500a916ee2e280548a13142402a443f887e015221ec43d00a9112622480548b6716cc02a45b18b62015221cc43900a910de21b8054886b10d402a443388660152218c43100a910be2178054885b10b402a442b88560152214c42900a9109e2138054889b113402a444b88960152223c44700a9162634e805489431a5c02a4249872209221f4c4a107d1142e2e48588869f1c54285429d853a0d3a17bc38705ed166e23088fa87d31ca41f4426784ce2812084c59b021115c6491800087b321f400042758a2209d2128c60907b106c612881b0898f0aa4263456186a20d145b944a3a032128c78e4551801e27ba021c04322e222da27ec4ad0112169221dc43b00a913ae30586130ca109ee13d893889cb430c8648719218d12be2dd8054894f1eb44fd87a6875f185c2fe43a58d8a17f21a1c42302cd01fe03f805485a7139402a4145828a0b4a192d043220a055c769415182a20c92072c34301ca0e9475d430f875e0c3ca6a415182a212ba250d309076a251c3a187aa8913186454885cf0d5a1ca43d388850aa24d1211ec917047a5234780440b855253ca1e7c2af079d) (ReplayFast.packedGroup 6 0x1040ab9064804f00b474d804120ca05740b08fe720ba009c0298050804f00b474d802720c2017482f804120ca15dc132906b254e21cc47e81c10f061cf433a82dd13ee063c1994053804e418442d904b0d2600b474d80530082419402e905f0886105c43d887f22f6231495385c720d614d4182857c80a300b474d808b00d1009e0209065005a3a6c02e905f08860144833807108c2008c0ae81611fce41740458f37093e009a045c101007a1bfc00f809725fd009e0168e9b0082419402e905f08860144833846100e24cc40168e9b008241940b0905d02ba3f9c02e905f088601448338461004e15dc2cc819b0a6a14e44e9906b0cf60c14176836705c204c43848327030652741d2405d805a3a6c020906500ba00b474d805120ce11b401180e70481017621b914d20c1014602e8051005a3a6c0209065089a0fbc0ae8fe70202280c8d9817f0002143c4b8405180a20172034c18b1e6e037c7d2405d8d2a00b40208e9b20ca1134211848480a300b474d804120ca014418c815d1fcd01460168e9b00824194835866900a2058482e405180ba4184038802d1d360104832844d08ae1a5442d904b2552014434886a511ce23b447088c50eb6057418b8fe7235a15dc2e3853503164a1c127405d805a3a6c0209065089a1a54029868f02ba05847f3905d02de1a9447388e123c2114c20b85770316232c7d2904b01a61352016c159044601a4126805d011a00b422e906108ea419c34780fd0116008c02090651f56054c43f88811fce231447783190b8e41ac29a8669040a1094341871920d101760af808d005a125c22e906108ea419c01d808b0046408c02e82970a1a13640ad4297811a00b423a906701161af2111c02d0076010483282231fce054ca3d424d811a00b402084751689088e0ac808d005a11d4833804120ca088c11ac78b0469088e0ac802d0076088c1268773031e0d92126c223011a00b422e906108ea419c34780fd0116008c020906520463eac43f88c50b8e14d41094235a58e41aa111c159011a00b422e906108ea419c347808b00460104832830520d619a40af90231f56220447787210849057e9ff802c82b30234016845d20c211d4833868f007603f4020906520ba05643c9815f20463f9c126810110fe23142e3853523e248440f1c191000100b60468041044600b42348b44805b088c830802d00824194349904b03c649c2016c041011a022c830822320be008c83282351e6e00b424f82b920460a5c7d542b9a0be022c0118f37093e00b4111808d00824194126829790f645ec2de83e6849b03f40458023011a09342084235806a51ec045804120ca054c7f392a505723ebc4d280288447417c07e808d008241941118f37135a418411a829710fe23142e385350a763f9c15cc17f1f910a5e07e808b0046023402090651f561044811824d89b209060c58fa4846b088c79b89ad20c200d434992392095088e82f80fd0116008c046804120ca00b424f82231f4a01840cd853b25563f9a0cdc19b0b8d088e0458023014642120cdc8c307cd03f60458577005203f494c906081fb022c2bb8029008203f4832408b811a0104832846320c2022c82e815f1fce066c2bf948083370104832808d08f6419c045905d08de417c0cd8fb12096057c9248fe683370234020906508f6419c045905d02be3f9c01b846320c21a3c47391e1082e01640adc8cd1f49022e046846320c211ec020819b168a0234231906101163f9c01b92392096017c23d90670d1e105c43f88c508de417c020815b20c9022e046847b20ce118c830846f20be0104832853b011621cc4628b450336171a0adc5c70a6a14e40ad419b808241942bb857f0336070602090650afe01a20cdc53f2045056e8358305042503f62bf815a80d30cbc811404182aa01a407e845f20c211ac82f804120ce066c0e08241046907060cd806901fa11e474d804120ce11ac82f845f20c20554013866b0d1e176424b81c11102088a0e0c06901fa11ac82f84791d36010483381c10a6a066c22f906100a61a3c20b85770ba5088e47782228483144407942358cd61a3c8bd88e9044724ec305421782fe0a5a0cdc63f01f9055603480fd08f245ba07ec04120ce008c390819b1d36008c11a819b22de0ae40cd8e9b0046088c0cd8e9b0082419c3488069004603f4830845920be009c39a84970482056a07ec19b0082419c348815500d203f42e784090332132483486670c16239c4708f3f062e064c1b4419b8082419c034846720c21a3c07e85cd005211cc82f815500463ebc79b890f10da2384353904b00be23c4136819325da076a0aac06901fa173402081550052066c353849883370104833806902aa119c830868f08e6417c07e85cd0052008c39086470575055682e80231d3608d474d815502b7062c81140fd82b603f483085912531056e03480fd20c2119c12640fd82b6417c01180410812066407e80290336085c15dcfaf1e6d085e353804120ce243c43688e10d1e412c24c805f11e20004136946706cd066e011815b20be0104204819901fa00a4833868f03363cdc48786470e2a1a9c32b904a833703f40ad8041081206647d7802881fb01a42e5857702b60104204819920ce1a3c82f8023042e3e9402c82cf234a21ec4418f3723d600d491c904b03360214a70800100c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3f428a850f0526070400f8151005e4b6c055898c805f2a941588b08803f145423d871b272a12641a78b94800f000401788c106ea087400e8293032e036c1d9801f000e049c05084ef28721cac28d401f86ea065c1d9802f1182036406d821d003e20541ba819711820074a1c870f0a3500be46082b906e9007600e88c106ea0874152801d057600e47d7801d005e0004074818b042e3a0201cc01d0a460dd446082930072233415d830e80730874291800500060c8c38d897f04c100761b48039005e0074080804b04ca067c38781291d9e505c35786a712ca1532025c03904ca03f42e68369005e062c13d4039803a1c3c080821d0526511c466819f0d523cbc1b091fd0e363ebc02d92b90932153200ec1010526022c00e88f11152063401a80390a7e1b8c02d401d811603f452882650206044c0c88369003a04bc0c58e80803b04a41b4801d005f012c01788c101d20c34300402f89d209940258095005e03f42e780bb01de062c03140ef8b9e0fbc240806d04f902ee274826501fa00bc2e7804b012a017407783ef017612040fb806d003e14ac8dc890881df03f401785cf09d2099408c804a80c74b6c0a8402f805e012e14984e902520c3a017c02f01d2018c09480f1005e13a476880ef00963b2c0fb870f00a246e4a9a40ef81be16f4126404b897203f41f884e90096099404a80ef003e0ebc298856281df13a406d826480c700bc07e8293025203bc07484710992215c031808a81df00bc274826501e203f476580e90b9a03bc0368275033239f4a0b810123321abca2b870f1dae150406f40ef81d213a40258265012a007c031811281d34f7c1ba406389d2099407e85cd0e1e01748cc854d051e539418d404b8176040200ec02f092e03bc07e829300c611f4239846700963dbc7b38f6903961c9434788cd00c21c6c0108f3911e20a3c00e873480c703a40d98faf00c63f420d9c0ef00c63db2017c12909d20a4c01785a100c609941878119a496088a031c0e901de018c0e588cd006e3c5c0a9818b1e59018e7d792a500c609d41e9402f81d203bc07e802f02323f447d78f6c823303bc23e847308ce012c0e58f671ed23dbc46680610e3619ac01080371e723c5c24788e922f62044140811b0cd9012e233847308fa03a47d78035254a3f2c7e68fd32472012c13a868f0e4a19ac7dc8f9d03e600c42b4860a805f03c427480fd052609941878ed1249639f408c847108b241fc2648ed31d9a3a7476a802f03fe123c8d381b2823303c4274826505260c3c9258e7d01fa3b2c01881191da60664392866b0aea3ab49f986910c161cd4474849d22f6204476a828104be046c0da8e9c82330a4c274830f04ca03f408c88c106ea00040cb821d039a061413187290c01046604a85cd0c76505c7e08495058103f6149808d025203f403f811904ca08d41b4830f1d9e420c7658427040909066c28b0312d60e8c433937c846b08d412082bb80020d82120c11901fa01fc094823b811a3b3c27f84f5110d08d6046811904ca03f403f812905260da41878ecf012a142427f92db07a208d42e4823b1d962a042138ecc84770f74a84423586d2088e0c58150840b0c54766411986d204620e0c3d105622e2a08cc119011a03f431f812900fe3b442dd85190e1e093208cc51701fb04a4046829301fa23041ba821d032e129428e811881fb04a404682930c2e0c6402e808b0d6a0da407e82bb061e02ec245853702ce066425c92f327921dc207ec63f06321ad4045805d0c2e023414980fd038202ec25a84c305ee08744d79147052e17f4384852b0a6d070624582230382081207ec36906321ad402e808b043a185c094808d0526122c14b80d901b603f40d6822304e6081207ec7d10176130425a85370c3e17f49fe852b01f9088e111823504760902191c30f035a0d8208cc119017a0c3a18cc101052604a4046851306320d8418786f51346099418a807f1d9e3b342178431084e3b447698ecb25be53ba18cc29307be1acc1b4899085db255c157856084cb0a4c13242bb8116017415cc21d054b0a4c14bc3e3031909961b4812901c909369bb82af053e31da120c223046a3b742158ee28447088c120824c844710d42148222849b3b642208ee4848303ac22184371ee908ee07584451ef108d67c780eb1de1088e76f80eb1ef50816149805d0a3212fc02d41c18526242c40b827326da144c7f2808a83372e341588d768307060c7c78f8308523dea0c1c1831ef210ac7c04183886a11047ba416f8f861bb415388a282c31adc153862c82bf1c2c26d415d8b6e16ba0adcaa5053e2b3a0abcb7505660aa40ea92bd16a5041e60692bd1b29040602e870f16a103f619d82af12bd039e01a80390475037e31982a3055e2d9a04bc09705520a8c5ec4097980a0a64637408b936e0a92034c5af003207ba02ec05d055e0ac41538c0a80bb017415682b316a901760838b9480a7331c1578b7680a3014415982af177101466c082b1171d0106020844908763af2020cec10886433a013c04120ca009c2dd8053005a3a6c020906502c241740ae8fe7004e01448338235090901460168e9b008241940b0905d02ae408c0ae8fe700a241ac182877480a70104832802d1d36055c811815d1fce04040b0905d0b3a0cbca104051804e01043c39064804f00b474d80272046) (ReplayFast.packedGroup 6 0x2e444740d9831e014a068c1a7004d02868b491fb11563b1a028c001018a02b411880650c5618b4028922707510196118807d1cae5384a5e88ab1e2a061c34e40538e1e1ccc029405b866e0f141cb87bc80a71454000851100a61f5401c805b09d2028444385ab0b7e179c14e807d10ca218c3f787fd270603e407d87b30192028c1d9806523d212b44ce85ef0c424e6a032c5e706c217b413f8ebb00ca0c2a050c5150a22014c01c805b014201f448e86bf0f6a1812050c51500021f5401c80a101630dac75d40a18a2a1444029803900b623c405080d30e564bc419040a180021f541b58fbe80b71b043f980010f9a0d5403e80a1070a1ccc1b5805b031a23c475d40a1800217a4050836b016102861ea82b7014102c6360807d0f9a0d5475d80d1076602c410e9447071a039c46640d18f9a1b043cc88ab0b0d02863cc837b05ae1fd2036c89911ee180a031c5ed109e4ef43dd405b826e0ccc17840538a2a065a028c6e50c56179c9de86be8073145401c870f02de20a4135816f031e012e05c85dc8087063c2e18299045900e63878515118100be0c78001026100862aa9442803b040402182af0042007c0c8801d0e1e00ba00ec04300fa0ac41578021003a007c0038293009600e48a480511b2e18644d783b500a5014695e8cd106aa0e6c49385bd1b3100e60258021003e064402182af000e00e495e8d7b229203bc4f48cd080731b1c025804305620abc00f80071b2e1bf48a483d103aa0ea440480390335012e00f821d000e271c031801d271a201c45880430562001c0ea85530a0d010e010801d003e001c149804b020201445cc870f008501460c88aa50c3226bc1da914916ea5314404889700a2014e17b87ae80a308748a4931917161b1c1bf8b8c8097040400f8007043a271c010801f03220acc00e870f155a07541a8804311ba2f3a021c79d0a9900861ba801f0096001a00ec01f000e016c03682af003e001c07e879d0202064400e8051160601f46b8914900a618dc1aa80ff2462168409b818d01924e2c6b284f10481007608080fd00da001c00e848b0042052c47c4021800e007c8a4808d00fa064415784ad0b66041c58080ff19890076036807d0c2a007c0c880fd0f3a001c14985cf003a47a40a5929d0142036c06c863906d64aac02180df12f21b640ff89e31da50076003801f01fa04042e7806d00fa185415882af095a042c3178a511402007401086410c2605b42e781910f2e13a428783d101561c342468803101221543f788970a3e03d418980c907c2063493691490ee50086309816d0c5e1e5c01089eb09d2143c1e880ab0e1a1234401880910aa1fbc44b852701ea0dfc18980d1019a1b4c3eb828082170abc528819a820f085427a841b1dc218fc77140fd80da0a9c15882af052603f402e8c05181e474403e819117ca041c31c836b14a21adc08a808d0b7639f4768841f0c7e0c3a07ec06d05620abc00f80070526067c6cb91491af601f40c88b0d19a20d544f4811501de03f49be81751ade028c289826f099d03f60c88b0d1af6334408a8809100e1fbc3fe816b02c6168409b818d01924e2c6b7856d09e203d2077c6c70dea35bc074d37d244e0dfa036c06d01d203bc5c78b9903222a940cf805d16aa474431c8157172e294408a807f0b764dc41f240ef803e1c3c15980e900da01740cf8bce81d301b400f829306ea18c435f821d0bc603ca06fc45707ee0fbc902830e81b31854507913a817704c424140a1829647a406c80db0c2a172494e8145062a197c29b812b267d01b63ce854d00c71c3c00f405b86ea012e4cd80f2803f007c15788c116a2022c95e82a316e21ed4126401f800e141c00f85b50499007e4608b5101164af402d8b990322056c126801f01d601fc9c08807116208cc52880de803f0934460800716a206440ad808b257a016c5cc86130746012c0c68137003e22540ec8b8b01be2dd43868615100e1ff40b4833903721f7a025c8c116a2022c95e805b173206440ad80c900962e2c055870d10121fbc07a84f11719012e460800716a2022c02d82930a2615dc1ef929902be2e3447886ab0095016e460800716a206440ad808b257a0a7c03e8c7900b631ac055870d1012201c3f787fd00da12b403180df014203d4064818d026e004c12640a18116230452884fe80c70e8c44a813700c60632036d1e9019203d42788c6c80b723045a8819102b6022c95e829f18f20e8c03e851300b612b4126835d1456037c2de892680b72d4404586f51182144c003819102b64af414f8c79074601f400f818d00c6037c4d9805a80c70e8c2d484d10bf60ce4a6f8c4e80b723040038b510322056c03e808b257a0a7c63c83a3003e06344668513049a044c63685b501fe313c4e3895300da256c025c21509ea3b8200fcb5101161bd44608513000e04dc0a38141112a037c4d982df0caa02540f8401d832200ba003c0fd003a001c28a808b00ba0874149829706d203f400e80070a2a022c02e850f0526007c02580db01b206b47d79205007a062c31f815080970644003401f81fa0074003851500ba022c28780d90c7a007c4d783b50f5a1b9c08591ee803f03f400e80070a2a0bb4045819101b603640c5850f003e0acc1578bb1179e0f440ea8b83155a183c386839910121e7c01cc89706fd007e003801d0c7e)) (q (ReplayFast.packedGroup 6 0x1c2441580692011030e1c887fb0ffa210443189f0817b01fc0b5409f842a447a036c82b0ba6083c07f406580a2065a031c6150b9e157c2a7855d2985016e04f83a480a30644024c001031e019410d8051009205fc02d80651932018c0c78191003a189401387d5039a1974381836b00da430c80083ef267e0d0486084d91f7e0bc47d7934c80db0dac4b1404980da063c0c8801d00b601243ea836b01633d5c86180e31f7d01b60c780510c4a064402d806300ca02c40c48387253e02f2024c19100a2019402d8c9900c601b41f980b100920834478406d80a20644466818f0c4a016c0318065016206241c380bd253e01b205ed19d023e133c1f980c3057a02f40c5810d0a6d02f60c686551c8202f2061c4cf07e6030c454824e8187133c1f988cd00d902c6028806301620fbc2be82e104260fcc90881330302019402d818f0186093c06e828d1029030e15e88150506063205ec8cf06c208f2058c05b032201440c784cf039a02c4109872d00db09dc03640b1831e01440c881cd0c4a016c2668493099e048413b836b0e5a4f64187406d86d60c3a032c05b0322014405e8065099e1bd4079406580a2018ca1c83f307de48448d981cd0c4651b2031c191031e014403187d52872043c03f806509ea03cc2f485ab0bce188c2df829d10c61ff40b585bb0b4d01960c8818f0faa01fc046805b06d63b3a031c18f0436014402d8c99032201fc046818f003a3b0401384f50e05016e0c8818f00b601fc046801d0faa02c439981910a3a016e0c880d901e501460f180510f0206440c787d5126a016c03e836b00ca018c04685b30bae3b42032c18f06d6064402d807d003a1f543ee80c30452069c0328ebb1d3a0af40e385b880cb016c0c887dd031e030c0d3822906d600749ec92331156056495582bd130a16e2031c18f06d6064402d80510faa03cc06c870f0682057c35580630332504c0b34063a7b2018c0f092a50e361264396810a80c74f645cf405b8322016c48e86be80b706440c7833480a3063c0c881cd0e2a08ac19a8191039a063c1b0801d0faa01f402880630476016c06d806500da072442f884902ba072c27888d303be3ab20e5c5d103be52fa0aec8f127ce0574443825d0ba105761dd82cb09e2234c18e40db8faa0d8403e805100c61c541158ecf27ce13cc067c15d03dd016e0c78191019e1fcc3ea801d06c2073403e805b00c61f740e4886110820b2c2e087150456036c3cd81a705d20b9c3a68757021e216440d40db832201f40e6818f06c200743ea83b3056e087475d94e12419033e0c8818f06c2073438a822b019e01b427887b50b4d033e028807d003a1f548618ecf056e072c45580230f6a0dc2031c0510e2a08ac42785ed09e2430c76780cf00c60adc44d87bb045e20c4a0440cf8bda21bc47880ce80b7064403e81cd0e2a08ac3ce818f06c200743ea893500a21c3c06d88af00b621943f781d9109e17b49df886e83b3014403e813d03b2265c03241d99d9e14fc81f40db90760e14036813d1f9e062c81f40638e2a08ac42785ed00c613c406d41cd832203ca0e5c79906f617a416b87f280a7014c02141c5a4d2114a0e0c50909fe0f420decded038a35ba0dcc1d51a1a1efc668417d82fa433a0dacd511a321ee46a641b39b0638743dc8e188337066c8888edb086e442a0cdc19b088610b488c419b9dc210a477440df81be435a0c3c597083505f6760842d21a905860b08e1a824f049c601417b89962c220b1ce050f6a35da0b0ce190f6a3602068d2990331013e2108c36808b011402780d1001a466a0adce090f7235e20abc27106d5054662688351c11051e3dc8c4c828b1d342b84141a70253f43068c9e827f2464378870b1369027e04f85fc82570d642574127837e309a08cc7bf1295042e49e82c9037903f61a2835b17f9034632783fb092903061ca83930d6d02861a58b0a8083010486890db087e3b0a029c115035d010e0218196809701fc0b44043841a00bc3a880f3000200bc1f685c30002194c35b804303560e743cb802f10a60efc16585f30e160e842f880d3244a198427a8837026a21343b78635100100be02980fd009600ba029c20d0bb900be0798053005d012e849888f0096058435b862d00fa03f44a680a101a2194a025c5f30c9a03f4079878110521c3c4a6870b00960d042c980c1100102be3089393244e02ba083c357067d03fe38480090262407a07ec1ab01e503e630b93050bfa16343a38113256214cc31f860681df0ee40bd40e788ce119482b40df9d8610b486840cb886e10a475e40ad8cb20f3c215844121ad01b63f984f10bd1014601c8516803305bc00080ad0462032c38a8115073605d440487ef00a200642d788710b4e23dc3a7405184561e740284019800208c41cd811502ea20243f780cb034a05f409f8753003201b43db40db856e430a061c7f303ea21c2034c7150456223c35f80b9018501962d584f10fb9014e000879d00a21c3c03240398a2a144401c80530356000406c870f005e1e74028806580d20e9c3fb879d017218b42f9866100fa4efc3f491850f024fe42d2402f8e1e000438a822b01b60eac118802f0c9a18b42f986610b8601f49df87eb080a1c2c49487812806002432888010bfe4fea017c23100f2045406280ad1e2a019401781dd02f9036e38a822b00a2) (q (ReplayFast.packedGroup 6 0x2a40a0413d9b0a51fc6374081827a346c68980a90c26020209ec079089e3182076c6b701da2bec3da8aec81db04f415c8b0d05f6411c79980ed1d2d0ae622787b515b50ade35b8b0b089e2b62157c3b7015230da0f5caf901522ff20f2c13b00b5008601c873b03560abc3c0836900721cec0d5815d0e1e0abc49b878103d607943bd870b0ede04cc2fc81a70396074c09482bd03620adc010868d12820fe405d93e320ad0ade492930706860632010c70900424e9c0fb803700cd0abe01c943306824f8c0b342a786b60d4457442a5a86621e494642a387761b2a14fd2ff026100be4c3883d005e397a14ec18f10e90a6614c829d1efe10dc72e429d889210bc72d42999f0e3e042198e5e851f13fc0498a1284a3085c94e91a100c908ce2d48250845f13a40e0828f046608bc0e58193032238146f88df900a22cbc1ec893f03a908be282822e852f1dac08781c8845f08cc0c4822f0f7e373a119c4f104650a3e0c4828f09e20a5c0b18e06852f1414147c28f031208ba147c3d109f6126a146c521022e05dc306881885070e8c493427f827617f213ac21500fe13d404e8ee083d33a0c74284351cfd032e2dd8ef10f1e3b42038c19503ee05bc032821703d209d42a8807100921e044b08365019509ee02e811c84eb06548cd806483d307343b28529032a063c4dc85490bf9070e0c8815c82fb018c2ea412580c616542ea4063831206540c9841b0326070c35a809d00c602343988125003a07a2092c01d02f901ce039914d0249070e0c9809d011a018c91b819880c7062404e8275032a064c046806306d618e41a0827680c7157c2ae819500c60da40e18545117d018e03183fb0a9e09ea13ec877121509ee0c7934509b5018e2a7818f00c64c042fe897b0319018e031827504f509de03f827684f7064c046863900fe48dc13bcecf1d9a10c4769427583264b2a138c1e902f909ae0908a90840f081c0fd8e9e83d307a4213843f1d7d07a675e8433219901162fe934512f6136c1f881968007106c022919b000607a20c3c11f0962061a022c0451179006600c8d79069a3442120c529020903fe120826b086e03fa135cebf086a3b12132c5550f4d098e8018721200d0886090822084834384761843921ad08d61208234823b047486990e108863b12130c25d0216106a12ec875107210044818166810f063c04340958b66085488c406d80da02520cdc08d00d3066c034819b04ba3b742138ee284bb066c219843f221909061209105085243ba120c4090856090211ad0f921d2110487b4099817e031404c820c80db08d4223806c846b08d4217843b221d08d611a9112849f302c0548b08848343b421a90e8847708ec3c894b684773e3c3c78f6c846b10a488d406d812a10d4220910a808301041ed806d298d08ce27d83d08463047c8af422f845e0f4427d8d62845f14142788d76845b1a048c142178a52085a0bcc18f02f1025604a9111221a10c488a4095812a44642159124812b109c21e911e80030254000422b915a0002114d17f0001018e0318000844715bc0004217a4da000207cc0f90001084e2448000841f211c000420da4a20002102d2bf000107d6285800083e7269c00041f187be00020f7c4fd000107ae41f800083d3100c00041e792a200020f1c2e30001078637d800083bb159c00041d98cc60002019c0330001074e5288000839b1b6400041cb8d6200020e4d13b0001071e8eb8000835f0cac000405780ae00020d3d38b0001069695e8000833f067c0004197a45a0002044c089000106562e480008327173c00041918b9a00020c7c615000106260c980008303144c000416f8a1e00020aec6410001056631e8000827718ec00041338c360002090c6190001047e30b8000823b047486884451d85047622684411d79043635d84da821728ac000410785f24b4a079cebf1d56038602f869303b5037e0008617255e44ac389405380a60002065c32500fe3b442208eca813b18fc0004065890a0472024c1950001010e06f804901964332005c00b004e010c380400b9266081c005404981be032c2218ebe808707a41008eaa8023126409d93f2801342840f58ebc80030834070800101e601940088107021600240c78043013a184c0d781152052201c421810d06ce0122086c74f07921eea085c0f30e2a0024115410782de0386004810681630384058410781e6019400083ec81ff113486c40db80fe142407d409d820e0cfc1a68850812b027404a918a81b3067c40940cf81a631ba05cc07f01a613d4169939901e9020608b817725421f9a03cc5210b522832036c44908763a7c0f38eae80d31124217843b1db1014e31f8198805f053c7984019868a0d6c69b400980121e04032818f12aa00bc02981af00020e6c106806901e606ac05c815f003204d403f862700da1edc30180a9053213d446b406d835e534c40387fd02ca05ac09b8357031a1d3c064855a80d3033c4504049815208a4988400981e601a43ce8049008613ac1d18001001204c403281ab0102203448d8709105601b41a490090f421dfc01c80b90d8e1cec35582fd02dd01a6032818f005e01a403c80b90f6d01e6032818f005e0044a948079034a1d3a034c065002200040c7802f045201a41d59529018a0694302882103a606ba034c065002200040c781310012) (ReplayFast.packedGroup 6 0x11c3428197013206448c7825b041a124c08582271932544c0248500821706ec0c4836a813315640854041823e0102045c16f023e116c33f804700831244895825f041d00fe01f81f3001d00fe01f800f08ce11640c8909127e6010400282c6807f003c0f9846708b2064484893f30082012401f8685046d00fe0b7803f032d010612a8253032d00fe01f8098801f062491b812500820474095841b24aa51649f981f70116000c16385e50f0206c4007919a82570aac20d411da46e02340c481250082106c92a9057011607dc08f8597092212cc023868d0f0207dc001836305e60bfc8ec924d04f5022e0fb8003058a022c08e40418d6619fc47d812523ee240492a9237008104960c3811f022748dc0ae410ba54a07da013c10b0412009c10082031d89042e0858e9d004e082c83a410b82163b4c0ff8eba821707f40b8404b8b76012a034c48100d101ae03587270e463baa01cc18f007104160c480ef821603bc3878005020a01fc398800d09ea023400f8ec0821703bc00281050216263c3878005022601440c683f512f621ac20081670a9e13e2089c1990e1e0014435818c8217001421181130b2a042c12e806c82270014092809a821313d4006410580060624077410382061c7c3919048820740ec38b903881df0f4408c85ad1add037660288351ae1032e3408672812f208c114894e801b06240658063001a025c0288b00812f003406580050baa1e0400c8d7101ba01fc2d08927071e0e8ca4e8d7a801b014406e80050196000c3859237001a24640d2813f0ce6067433d929b03310036002800d06b6025c09e807f01dd037602880dc81fb18441c540dd812e032c2d0800d01ba00142ea807f0f02006409e80ef1ae20a0c6bd40ef8196168400687b5072a249c6fa40dd800a048406585d50e1616542c681a104fd03561ad83571989032e00280030196042c068c1a704ba122c0cd40cb8006106c0cd809b000605740d3829c8137000c0ae81a7031e020412e913300d9003600681891af100360068df3012f063c001803980c60572006c05116620e54002812b1765000e01c807f0e6600e40018097013a00340c4801d01fd003601c818126a1000e01c80d500720604001859b007205640c4809b0b6612b40068596813700e404e811d24aa06247788edd0cd6106c18a8ef11d661a44a7880390e2a39b48f4902b11c2239c3508369019500360c08039233600344884087832a021a04bc039011902060fb826102cd01c6045826f0201011635a807080571e14390875d0c96109200ac14f04c5001600287290e5a014400a818903a600e4015842302120afc02281350dd61a0c37783b903ca11fa022c1d30056042421180050e521c2c01c815f0ede29ac0408487033100ae00287290e1600540c481d30e1e00e40c681030056011c3b7874701024a34068813b27b20a52015c72900a21c3c37586830dde026c077878111e2034200ac00503a61c3c01c804503221cb41eb83410e5208b4015815f026a1a0c3428199002a0c4419788f1031900563858051006e4dac082801504fd00ae08981d3000a0f5c1168729008a06441a080510b420624363870f0072505c3c1920f05aa1d1c08f85fd098a08c40f789d91a7606641c7807727b203740c68137005602ec00c862f012e033c1a2896718ca51f457c40cf9b060914585409786b603f2015c1690ff61fc401580ed055e54f49c08e1c805705a43fd87f10ff222e43fe802b025e033c5818d85180a025ca73412f951a4544317813c8057218c097802b12d22fdc9d68d40825f1ed4151812f0c5e454404b412f827a25a46fa4113800a1c2c02281910dea0eb41e185a30e8e087c13f4081898a101a022c03902ba00140e980450dc61ca41524045834e00e40e5800503a61c1c0ae813303121c3c3968729241e0a941ee86850f0224dc0fb936b06d20c42010cf210f0a3c92002c70f000a1aac0af81df03a600e402887310e1619cc4f3876f104606241b48129004206340898103119a04bca579391003a002c19d90ca804314fc0c580e4800b0adc01c873b004206ac0e9870f000a0114094808081fb0d343c7878915da02a47cb40bb81fa30341a68bf081030adc01c8005031a1c2c010813b03221c3c0e9873b008a505c160897b032e0f8408993030342037403087830e82208c3a4805103de06ac14980bb1a760e3c0c680c9010203b40a08d1913fe360a0a0c0791a7e38744028c36817700140c680390e761c3c010813b0322074c08993030342037403082b7008a1e0c3a088230e92040c028812f2616050446f93a720ae02ea002c2b70282008401c873b03561c2c15c800503c2065c0c584db08e604a411e400580721cec15c81d3021200840c881ab0e1609fc0028e43043e0b244e3863884ff125413f42c98072050415b818b1c8208f215dcf19093a3c8a15cc0390e7606aca1642b780721cec0d5870f057a014401c873b048e095c12981a50042064438581d324f6168c3a48709178e011c3e393ab1d5105060a080390e761c3c0d5836925ea0af20a0c0390e7600840d581d30e1e0da419780458322063409d81132606011209ecb330f6a2c02076c2b715b2034c59840cf819e35c2040c0ed010204f45ff87b517e104f64ff8c050f6a30e2040c08113fe04f41dd82a310be218441987f1244a)))) (q (q (ReplayFast.packedGroup 6 0x34200fc18900a2000c00f806d034a072c15e8063000a0694001808d007a020c0848ec0807b02345578b5f177601fc05481171cae00f473d406d80da069c08f8189003e000c002808d02fa044c0068781001613d41b481290e62430a036c18900060414002808d00fe13fc006806d0f020da40948ece80e3063c294814280db12b40be841b012901ae28c808080d3065403f85bb0942021c35a8ef080cf09042cf4029872a00a202fc00d1aed0176398828b01bd00f601e951d017d016628484f51c09014e3438a150ce500ee01d81b68033132c5854007800e1e040c48128800f001c00c805301120d741a68b830f622e1a029c01912c20f64003835b069a346c3d88d1680330624003801907b20d742a6402b9af6303c41a80ee80330d5c0c48007003212b40ec838f123a067c3c887890f1e07543df8be515ba02a402981cb00ae331c0c985090836084c01583eb1f11015e4df857280a7247456e819f17ca048404e805300ae2a4409886372035015e54c87672251014e054877d0ac603546278835017205bc6614019800e0d6c1ab82cd0f623342003c1890f1e1e243c88053282e3f040018005000e19cc20d801909ea4472029c005000e106c029809b005a4b348914053867218e4002800702be01cc33d817d2241011e8ea86870bfa15540a640418f7e35ea01fc6bb019500b6015808d00c900ae04e802382fa01b200bc01707a225bc055819f02f5005e00880151352067c08c80ab099500563df87b1042215b2008c2430f7e46ba007c3d101fa0752003c08d001e1024001800702fa01a2003c01110ea005c2ae80070029005e008867d2a1210240018299000e24d42d281a511a1005625681af0b490046204800302fa059a007c02b000f08540064001800e07cc00886b500a2001c00881890002003c0b38065097e13042588015002e020c01185c50b1200b470584ac805b16cc77182151c09008e041800f0002001c0c4801100a2059c03284bf0982005400b84b11de2382c2d984ac802b01941638014802f01940b38057274a0eb41da8131010607a431b892b0b8a005c3bb8ef6802f3bc4032816700ae3a9c172853d0f7233e200ac07101fd004600381a6801305bc00840078002003c0048053013a062400a8005002a0004004800f1436001c00b836906d6008c0c6827d0d4e0f1a011c0630b1e08c432a401580020024007818902fa1e04005c12906d209da004c189001200540be8003005a00040078731259609c415582250016081c0fd8023084e3a82004c6b503a206240038369065a0022016d08b0cfe1acc00ac00308e20052004c16f001e00040cc80df02de005c000800706d60da41689147001e066401684cf1fb209b40348317092e01740aa8009285e21b4470807d01e500b6000816f001e01d40cc40179d46001a005c1fd01e2008a003c07d000e18e40b78001001e27b40c8801728b6002a00bc2c5058e0a141d68a62800f001c18b8001001e05bc7668ecf002e002c35380e480174fcc845800a802f0b14145828904da005c7348ead09b21a4c0e281da800f001c16282c702de000400789ed03220a240169057282e4b02016c25303c2158a00bc05f00b23ab41438e68800f04a4003800100fa3aea000c00111e206340468005011a005c0008e4107e63eb4982820e805712b4a9485a480530e8c6cb40278b6a16a470c40158d56011a000c017023e02340e18001011a005c00a8189290e063429f8e4107e6133c38782c703c2043200ac28b0001004608f81c28003000404683f10ac500060c480170a8602340078017002a09b4a2d801105ba00a47d7806100021c6c95581ad09320ad41b4831700820ec417f80b3092e45ac02e8665005a009ca17886d10e645ec47088fd11d200fc0f690ab1ff21504015403f807e4362020c017002a516c01480610e3612647d7820f2556231c0ab4029802a516c00892a300ce0da41688029010a031c34085628053005c046800f002a11fc0c8945b00ce0a4410e8fef00520ad435d84970196068c02e8041004e285ca17886d23c2038c7ad82cf1ec1019ea2d801509321a142b1401186d6004201fc0e1214d009e0358628802f05bc0464015811a11f40f9400f801e005c0078027032e00fc03380150dd202640f9846701ce022c047409982de047c0e1909080d707b4850406788b64ae40cb403f800a003a013c00f000a003c00a803f00d6062403382c7004e064484883c6804f003c0b7806b002a00fc0c4806703ee12e435c82c7004e047c047909126ca216c9e48980811f0b1c08092a880cf05bc22e8467006a019a045c3cd078d011e08f804706be1aba035c00f08ca07ca020d51302fe06140ab403f801e05bc01f8465038d00fe4d6803f002a003c0b781f70322424482b83c7079a091c12b8502807f003c00bc45903e50056007811f002a0fcc4858041097202d400b8419016d005e00a890b0082092ca9c800f011600fc00b82730d163e8c94c806b03e230444ca927680d7271c1b44041802a242c00783f102de047c02386e92a750056007816f0082022c01f80470d0a065c12d809908ce06448c792990216424400a808f132a140a00ac685032e05bc2ab868904b61ea41158c990602544c024800500ba0b1c0fc811d02060054035411d82c201f43f1410b801e05bc045803f0082) (q (ReplayFast.packedGroup 6 0x531452c8079017645ec1be843f00f608cc3ac85d8819f067c0ec838f018205b40a183d90036033c6178bed186e0d44a6289970c1a015c210880317fa1d341be89ab0efa208c37b8126819f07641c783d901ba13ec06740dd8152006c6778df30db6183402b837904f21d343638822819f02a40ec838f07b2006c31780bb19ee06a45dd40bb8c1a02ec12240c18286014400d8d790206360c606862f09f6033c30680bb8606236a056c19303e5025600d8577042a01fc06e401b8312006c04a80510031025600d85a50f0205a4056802902060254082937d00671fc4430801d006502563bd8001012902b600d85a5015a02ec15987b9003616943c081690776002406f842102e2079c05984b1008902ee056877b00022e5a056c78102d204140568d990d9a0e8c0748d78815b0414159949b0fe2218401940a1820a013c3dc81508037022400d84ac809f35e40818d6d106a3032019c3950545006e019801b00a21e041ec819f03c60d940988961235e031478b8117022a33da019c01b00a22c9c3c083d9033e078c1b2813112c22ba44b780c51672046c78b401b814200240278121010205748cc814300360c54019909d015902860279199025e050c004878107b2020407c809d06ca2584145823909c9013e05089d5009d028600480592332050c0288b0b181a01fc1cf80a911ae043c0fa80a0809f466402880c123d2050c0c380fb015207ac05d801b0776013a07dc00900fe016407d88d70fde043c08b886503ea0a8c69f4187824205748f4800900a22be400d83d9010206341a2803306ca108c11a412f801201648cc8143020603f403f8393025e03ec054805101e104be08187ef10ca0a8c3c0812e830b067c1ec8bec83033e4438b8f8e82830e7c15688d481b303bc0a080fe80d70204035402181b23012002c00500410136002804c804b0014012417f800a3a8a035c00500d501a6002806882c300140b04019800a0062007c005001d005e0028016805300140144059800a0162013c005004d035600280d482fb0014127417b800a06e20bcc00505dd05c600281b282d300140da4167800a05ea0b1c00502c5057e002930481f3001407c4159800a196a0abc0050599055600286de829f0014495414d800a24ba0a2c0050995050e00282d882830014228413f800a1c4a09ec00509b904ee002908e826b0014a294133800a2802097c0051a9904ae0028e30824b0014545411f800a353a08ec0051a2d04660028d808227001461a410b800a34f2084c005166d041e0028e18820700146ca4101800a075207fc005181503f60028c4881e7001458440f1800a2d2a077c00507a1039e0028d96819728b4647401f803e019205ac0cb0059011600280870089010e08f81cb008612fc25882648087023407280e7083602d402140e788360192072c0050089010e00284130586010a071c3e108a903860028193032a0d0435a802d07fa4b340838822813f16c420d809e81bf0d6c4b340dd88363b8a06bc18f154503560ca817881a3048425340cb832a0942063c0050a9902fe2fb83e881730e5443440b7800a0b6a00dc195003502d638786b48167063c8d5409b800a2f3a04cc005172902560028bcc801b00346f84093801a30b2047c00d165d022e0068e06810b00347024083832a085a040c0050d6901f608f84d280eb045c18f407382120702036c1c9039a06541fb84570ee6019a031c07d05621a5a01ec3050ae1008e57f86c70ae2081466183b5022a300c12183e5101220b411f8b8a80430314382802500c61efc01e802101123594008819300fe008a010c02500c61c1404485350f7e1c140088020807b009403187bf0e0a25bc01e85350112008606281d907b21e9498481310c6e008201ec02500c61efc382803d0326022406e8b02807b25bc01280630f7e1c14062807f007a008c0448c0480c700940038705018a16841e8896f00c6070403f806d00462cdc00786bb04cd008e48a81c1032a027472e89072266008a036c53501260ffc04e8f7680c70f444b78705018a064c1ec822f026224ac04e8f1c809b310c2a3814503a90096363802507a22d2c62493931012225c1bf8e04804b46bc3828025038201fc0268c27164e0ab41cf88d7022a045c3d18ce4809b0094062803d0d6e018c1ff8c37013a0a3a012d1af0e0a1b1c06285a10322064c0368505004a1adc61f8c370c220a34290817707c2201c4588072804b1b1c3828191032601b48d780c5004a2d040268b390c12148428291af0d8e12ac448889b112e20c4598862f06e6250c1c0838310a901362468b30804b0ab428281930c220e7c9c9829b1c5a20d44e7938511aa202440380250432013444b88b1095212ac1f086770bd601cc14080d710d901ce2d081170a8e1d342b88131013a1b82036d1af184e2c9c6f08dd9055a0e7c02b860d0e9a09e42b881af06f2339436d8d6c807b01fc4b78497018a141438a86d1055a01b448a803d0942036c3f587f111264e4c25483e101262ce40ca806f883600b2036c09d1f1500f60468e608007000c0c483d11a2e01bc1ca880710860f640ea819f06a204545fd82a90af64e3c36383771e9a208a01ccf8f0f0a3e4a00fc56b03ba14aca5e400b845e0016387801f000e000c01c8189000a023401e817d0b221e041b4800b2596089201ec0050006) (ReplayFast.packedGroup 6 0x640018509094216ec03f80810002106c016803b003d000600c8003001e00ac2dd807f000e128428480690f021dec6c28d1b022e249c009836d06de1fe43fd87ff00ea21243f8888b02720c744ba817708aa015408280a3014a029c1f086e9000201f40eb826d02bd00ae00c87b1000500a60c9852901aa02cc1d6818f00b641f49a282f50445003e00c800f001a000c3d88c0f01520ab401480ad0a1212842dd807f01b601a4040841b0fda02d444480e28053006400680030f6200aa007c003001e13ec00d400f80320034a828003000e1ec40188a8d181e183409b94632709003600c87bf0007000c0068029005e0064014800e805f00c400c85bd022e48643da809a8053003401480030ff61fc49948030801f000c08c81170b7a486404c400d833e0064090800302e6001c006811902fa03fc30685bd022e05dc1cf8927100e2a3403b807f116204dc026851f0a4217f425681910b3e00240e1859b018a105411d802f07120a7a006c3d900320e5400380030202003405481130c1a4cf42de894907161fc41bb80eb26c5003600c81730006053c080800f01de00341ca800702ea201c3f887fd108621840098009095a0a84422811302164e241bb82eb0e9a152c4114013803216ec05e400f803200341ca8173092e1844055949b018a002c404889701d20c4c36383e1104608a41109077029e128c339809d04d63c7c3c68f20801b0064049800d07b2131c0804003803205cc0b6818f001e0d6c021819300060c5c05680ef002e1844a4d8807101a1ff400991d1020204540cf80c503c612b41a085b5025a3e044c58f6d1c7616042c1832d0bea3d44246884a802700640078043015a03bca4d88070ffa200c8c2800b0006006c3c0848d095a18bc27180c9031a04dc00980b680070064007800300660f643da811e8067003c02280ef0066526a022c0ad0085000e021819303e6006400781010f6a05cc0218193031e03bca4d8803100e2124421815d000654dc3e584ad0e9a01b2001c003023d010e00c800f06b601fc021807301de02aca4d8809100e1fbc3fe80f50606012a021c0450086018c070801a80870114021804507fa06dc00c807f0b76063c0ae84b1008e3bcc04087851de1011670581cf0089003e00c800f0b7601fc027805900be018e0319133010200ec0164063895a0d0413a40598032003c2dd807f009e006403f85bb011a12b402f821506823b8a027c18f010e065429485fd009e039402f84b109ea3ba2027c19500d5003e0c78193015a0574077805f0c2202ac0078529009e202444b831306fe0f843638083039a1d343c0811d073204048e883070612036449682691caa02ca007c019015a03bc02f848d0156184400581330a6a05b425685b50c5e01640ab8101001e0e6c1d484ed00f603a44018809026e461444b818d06260324338828109c221b420685810222215202cc05f01de474401480e901b2014e1d6814d0b45013e38683a912ea039c14b810080931efc00c4043810201ba012c5bb00fe128401240278032023c3df87b1004e2c02020c01902ce05144ae4031803205843df87b11b09009e024808916650096040808d003f007c775400f8032003c1ab8100803f0274778401b8036058c045401b80321ec402040198312006c029862f00a2007c00c816d0086040c09580290f2e184c018802503e602b401385a102e2055429080b9267a09140b48803026e0b4445c888d031a04d42c280c9028603f426b88da804b014400f8019008604ac029800b020a009424680af01f9010e029803100b202b4031814d0086013a031c01f00a2014c0188059015a05c427d801b0c5e00640a19505018202ec0a3405980a2007c00c80250141014e00f815b0109013e028801f0032006c0bc8171298a201c3fe899d018d010e00d8577117d00c600d85770682020401685b3007609d404a4027803e014400c8029010a006c2bb834100ae05c40568081042a00b403f805300763b9a012c01f00a200640b6801b0016041430880ab004a02140928103025600a4317848d29361e5c0748b9d1006202440388550d921b4c06480cd230a225c3fe85250a4e063426f8313026e15e4207807b00620592012c01f020a05340288019003615dc0ad8025049a04fc7e089c702f202444f480d3019603a2012c01b003e05342bb802502d21e0ca0b8749140e0e340bc838f003e056c0288019020a02ac00580e90d9a1c7c1948d98804b007c082814d00a200644e3817900c6031a00fc3d9003e009c0128cef030a040441a8ce4804f009c0cf80e103e6010a012c01f004e07641c7819f0286014408a802500b201fc46b91af01c2010a012c01f022a009c0ec838f033e050c1ec801b0aee0d040288121032605740f984e9225a013c36d817511ae0d441bb8809100e01dc3f7884301ee513c064874d031a208c06b92b7017e1a0c032401f804e067c0a183d9003615dc1a0805102422c2c0788ae9054e265c0768af90e22178426d88850246004406293090d06009400f8182804f067c0a183d900360144098802716162ce4574811b132e2be43be807900022aba03cc01b0a4201440788b3109f618bc35b8011018a2c9c71b8e35091a1824368904e804f07641c7819f02860f643ce801b0182033c04287c501fa055c0808027020e18bc48f8421124e))) (q (ReplayFast.packedGroup 5 0x243c084a101022412001c0190f7e00640009199000616f448e86b705520d6c1ec8101029e1d5412480c3121a004c0b58795001201dc34a801c80070064000891d0f7e0422000c01900061efc00c800d000a01dc00d800b095a16d40008023002a0d5c08a893f02d61fec3f883e5015a0082011c3d900010056006801b0002008c00a80a90cdd008e0b781930395005600c8005002a00d40068077001612b42da800102e6331c31b8177100e1ff445881650ae604dc3a6818d0fa2488200ac019003600340b78005001612b42da80010006331427d8f87000e11cc7b581970a960d92006c019000a01dc00584ad0b6a0004001802b001a00543088141000e0e2c1ec8be4802b003401180151ac9008e00c802b024e0e7c006800b095a00040b9893f00ae330c3a683b100461ea200ac0190056003409e802d02e6031400d800b095a16d4000819323a23d7c661817f06ae3db2002c01902e60004005801b002a007425685b50006067c062802d000a00940c98180804b067c0168173018a025c012809d030100961a08198800b00640b980c5007e001401c401d824205bc05683410332025c25b83f10d760b0200ac0190036002c25685b50002048413580150396064c238819f07b2007408686bb26120d944b082c1097608f402e830e803b208c3a080d0802b00640b9816f08ee067c1ec80c5005a001c008c36b1ed9003e00c807f0b6a085413a8ee28017002c04680190006002c03f85bb09421424007400b8022002c0a58368801700bc0c8800b002a00744fc40158022000401e836a801706440008173001600dc03384630395002e017819100520054231800b003a436c8018153206900560b9802f032200a4000859f0a5a0074983818d0c8a0184016871b02b1004600c8015005e064400e8011029604a4863878d218900460b9801d005e0644008401582e600bc0c88001003a0054008c0110a5e01c47e44015803a06440c58149029604a400a847b004900564538259250e474437f40118322006401480010242000c0b98211000e0044062898c8023006400a8010805f00ac10d402d803205cc05580a9037e090a015c19f000100a6004801a804b4a941b481290161006e00c80030a120092007c081003d000600c80030f7e0004015800f02e6006c6bd802d016614a40c7819100124d144bd80291222088c722818c805b00640158d85022e16f400d8001000605cc27d801d000e00242b681771012201c3f787fd0ec203da00dc019095a00ac007801b1b0a24fc029817a803700640158007095a16d4000800f015a006c0a681bd0c5e184445f8cd1073613b41818b9c8003) (q (ReplayFast.packedGroup 3 0xc0028193031e0004003804107b202b40f1819f018a12b42da80170021001600c8003000216ec03f8081000a002400580f30942142400f400b8032000c0028009095a00043df841b001e023a004c08100764f6420e80b4800b000c00081e30081000e001800100a20102001c3d900a2006400180010262067c0628005009204240a7810101de16f43aa896f1e4a3c7c4a7813b013a0aec251400580320314098800101e62c0c31b8aff048616f44c1809d1e3d000e028801900060004002835707b22b72002c003000203cc1ec86370262009c27d8005095a00240b7836b2015002600c84a10baa020404f40058032) (ReplayFast.packedGroup 0 0xc480510032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37452 : (runProg 6 (evenMask 217) (s37452,get4 s37452 0) p37452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h79 h80 h84 h103 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s37452 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3439,Z7227,(R u1 Z18 1)⟩,⟨Z1003,Z4537,Z1003,Z1003⟩,⟨Z1760,Z5454,Z1760,Z1760⟩,⟨(R u45 Z2330 45),(R (R Z5829 u103 103) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u8 Z160 8),Z3649,Z7525,(R u8 Z160 8)⟩,⟨Z1175,(R Z4700 u124 124),Z1175,Z1175⟩,⟨Z1866,Z5547,Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z6756,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3839,Z7707,(R u65 Z434 65)⟩,⟨Z1347,(R Z5140 u103 103),Z1347,Z1347⟩,⟨Z2044,Z5641,Z2044,Z2044⟩,⟨Z2782,Z6890,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z709 80),Z4314,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1480 29),(R Z5358 u84 84),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2204,Z5734,Z2204,Z2204⟩,⟨(R u127 (R u123 Z3044 123) 127),Z7002,(R u127 (R u123 Z3044 123) 127),(R u127 (R u123 Z3044 123) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3510,Z7307,Z35⟩,⟨(R u93 Z1077 93),Z4571,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1815 u115 115),Z5475,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u109 Z2362 109),(R Z5854 u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z244 u77 77),Z3683,Z7568,(R Z244 u77 77)⟩,⟨Z1208,(R Z5074 u84 84),Z1208,Z1208⟩,⟨Z1940,Z5572,Z1940,Z1940⟩,⟨Z2650,Z6797,Z2650,Z2650⟩⟩,⟨⟨Z492,Z3889,Z7779,Z492⟩,⟨(R Z1384 u59 59),Z5159,(R Z1384 u59 59),(R Z1384 u59 59)⟩,⟨(R u45 Z2084 45),Z5668,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2857 64),Z6911,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4358 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5377 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2242,(R Z5758 u124 124),Z2242,Z2242⟩,⟨Z3183,Z7057,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,Z7346,(R u65 Z68 65)⟩,⟨Z1119,(R Z4611 u124 124),Z1119,Z1119⟩,⟨Z1832,Z5497,Z1832,Z1832⟩,⟨(R (R Z2482 u111 111) u128 128),Z6371,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨(R Z295 u72 72),Z3722,Z7634,(R Z295 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5095,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1963,Z5598,Z1963,Z1963⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6821,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4159 u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1417,(R Z5180 u124 124),Z1417,Z1417⟩,⟨Z2156,Z5691,Z2156,Z2156⟩,⟨(R u123 (R u113 Z2921 113) 123),Z6952,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R Z931 u84 84),Z4427,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1606,(R Z5404 u84 84),Z1606,Z1606⟩,⟨(R u12 Z2260 12),Z5781,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u64 Z3283 64),Z7110,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7503,(R u65 Z115 65)⟩,⟨Z1142,Z4655,Z1142,Z1142⟩,⟨Z1850,Z5525,Z1850,Z1850⟩,⟨(R u113 Z2520 113),Z6725,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3765,Z7667,(R u8 Z356 8)⟩,⟨Z1316,Z5118,Z1316,Z1316⟩,⟨Z1999,Z5620,Z1999,Z1999⟩,⟨Z2763,Z6848,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z585 12),(R Z4256 u84 84),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5325 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2178,Z5715,Z2178,Z2178⟩,⟨Z2978,Z6976,Z2978,Z2978⟩⟩,⟨⟨(R (R Z985 u84 84) u115 115),(R Z4503 u124 124),(R (R Z985 u84 84) u115 115),(R (R Z985 u84 84) u115 115)⟩,⟨Z1712,(R Z5428 u124 124),Z1712,Z1712⟩,⟨(R u45 Z2300 45),(R Z5804 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3339,Z7181,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z7235,(R u65 Z22 65)⟩,⟨Z1007,(R Z4542 u124 124),Z1007,Z1007⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u45 Z2334 45),(R (R Z5835 u103 103) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3654,Z7533,(R (R Z190 u72 72) u84 84)⟩,⟨(R u119 Z1181 119),Z4704,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1870,Z5553,Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z6761,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,Z7718,(R u65 Z447 65)⟩,⟨Z1353,Z5144,Z1353,Z1353⟩,⟨(R u8 Z2049 8),(R Z5647 u124 124),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2786,Z6894,Z2786,Z2786⟩⟩,⟨⟨(R Z722 u77 77),Z4327,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1486 93),(R Z5363 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2212 u59 59),Z5739,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u64 Z3065 64),Z7010,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,Z7311,(R u1 Z40 1)⟩,⟨Z1095,(R Z4580 u124 124),Z1095,Z1095⟩,⟨Z1820,Z5479,Z1820,Z1820⟩,⟨Z2381,(R Z5860 u124 124),Z2381,Z2381⟩⟩,⟨⟨(R u8 Z261 8),Z3689,Z7573,(R u8 Z261 8)⟩,⟨(R u8 Z1215 8),(R Z5081 u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1947,Z5577,Z1947,Z1947⟩,⟨Z2654,Z6803,Z2654,Z2654⟩⟩,⟨⟨Z504,Z4130,Z7820,Z504⟩,⟨(R u123 Z1390 123),Z5163,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u109 Z2110 109),Z5675,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u119 Z2867 119),Z6919,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z898,Z4380,Z898,Z898⟩,⟨(R u93 Z1529 93),(R Z5386 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u12 Z2246 12),(R (R Z5765 u103 103) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7085,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3572,Z7383,Z87⟩,⟨Z1125,(R Z4627 u103 103),Z1125,Z1125⟩,⟨Z1836,(R Z5503 u124 124),Z1836,Z1836⟩,⟨(R u49 Z2494 49),Z6467,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z300,Z3735,Z7638,Z300⟩,⟨Z1254,(R Z5099 u124 124),Z1254,Z1254⟩,⟨Z1969,Z5602,Z1969,Z1969⟩,⟨Z2742,Z6826,Z2742,Z2742⟩⟩,⟨⟨(R u79 Z556 79),Z4170,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u12 Z1421 12),Z5185,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2160,(R Z5699 u124 124),Z2160,Z2160⟩,⟨(R u123 (R u113 Z2934 113) 123),Z6959,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨Z936,Z4443,Z936,Z936⟩,⟨(R u80 Z1644 80),(R (R Z5409 u84 84) u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2269,(R Z5790 u103 103),Z2269,Z2269⟩,⟨(R u64 (R Z3288 u63 63) 64),Z7115,(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,Z7507,(R u65 Z125 65)⟩,⟨Z1146,(R Z4663 u124 124),Z1146,Z1146⟩,⟨Z1854,Z5532,Z1854,Z1854⟩,⟨(R u49 Z2524 49),Z6737,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3794,Z7688,(R u8 Z363 8)⟩,⟨Z1329,(R Z5124 u124 124),Z1329,Z1329⟩,⟨Z2030,(R Z5625 u103 103),Z2030,Z2030⟩,⟨Z2770,Z6856,Z2770,Z2770⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4272 u84 84),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5334 u84 84),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2182,Z5720,Z2182,Z2182⟩,⟨Z2990,Z6983,Z2990,Z2990⟩⟩,⟨⟨Z991,Z4519,Z991,Z991⟩,⟨Z1735,Z5438,Z1735,Z1735⟩,⟨(R u45 Z2305 45),(R Z5811 u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3392,Z7204,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,Z7245,(R u65 Z26 65)⟩,⟨Z1014,Z4547,Z1014,Z1014⟩,⟨Z1786,Z5464,Z1786,Z1786⟩,⟨(R u45 Z2338 45),Z5841,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,Z7540,(R u1 Z195 1)⟩,⟨(R Z1195 u95 95),(R Z4712 u124 124),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u109 Z1905 109),Z5557,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z6771,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3868,Z7741,(R u12 Z460 12)⟩,⟨Z1357,Z5150,Z1357,Z1357⟩,⟨Z2068,(R Z5655 u103 103),Z2068,Z2068⟩,⟨(R u127 (R u119 Z2828 119) 127),Z6901,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),Z4334,(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u29 Z1501 29),(R Z5367 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u123 Z2223 123),(R Z5744 u124 124),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u64 Z3071 64),Z7017,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3534,Z7315,(R u1 Z44 1)⟩,⟨Z1102,(R Z4592 u103 103),Z1102,Z1102⟩,⟨Z1824,(R Z5486 u103 103),Z1824,Z1824⟩,⟨Z2435,(R Z5869 u124 124),Z2435,Z2435⟩⟩,⟨⟨Z281,Z3710,Z7582,Z281⟩,⟨(R u8 Z1220 8),(R Z5086 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1951,Z5582,Z1951,Z1951⟩,⟨(R (R Z2677 u84 84) u115 115),Z6810,(R (R Z2677 u84 84) u115 115),(R (R Z2677 u84 84) u115 115)⟩⟩,⟨⟨(R Z508 u76 76),Z4139,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1400,(R (R Z5169 u103 103) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2128 109),(R Z5680 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u119 Z2873 119),Z6925,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z905,Z4402,Z905,Z905⟩,⟨(R u93 Z1533 93),(R (R Z5393 u84 84) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2250,(R Z5771 u124 124),Z2250,Z2250⟩,⟨(R u64 Z3275 64),Z7089,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,Z7492,(R u1 Z91 1)⟩,⟨Z1132,(R Z4636 u103 103),Z1132,Z1132⟩,⟨Z1841,Z5511,Z1841,Z1841⟩,⟨(R u113 Z2508 113),Z6715,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3756,Z7645,(R u8 Z307 8)⟩,⟨(R u93 Z1281 93),Z5105,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5606,Z1974,Z1974⟩,⟨Z2750,Z6832,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z568 12),Z4175,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1425 12),(R Z5313 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2165,(R Z5705 u124 124),Z2165,Z2165⟩,⟨Z2958,Z6964,Z2958,Z2958⟩⟩,⟨⟨Z953,Z4455,Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5415 u84 84) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2290 u76 76),(R Z5794 u103 103),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3319,Z7121,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,Z7514,(R u65 Z129 65)⟩,⟨Z1160,(R Z4683 u124 124),Z1160,Z1160⟩,⟨Z1858,Z5536,Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z6743,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3800,Z7692,(R u8 Z372 8)⟩,⟨Z1336,Z5129,Z1336,Z1336⟩,⟨(R u8 Z2034 8),(R Z5630 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2774,Z6863,Z2774,Z2774⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4293 u84 84),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1470 29),(R Z5338 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2186,(R Z5725 u103 103),Z2186,Z2186⟩,⟨(R Z2994 u124 124),Z6987,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z995,(R Z4524 u103 103),Z995,Z995⟩,⟨Z1750,Z5443,Z1750,Z1750⟩,⟨(R u45 Z2309 45),(R Z5819 u103 103),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3397,Z7208,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3500,Z7267,(R u65 Z30 65)⟩,⟨(R u29 Z1050 29),(R Z4559 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1800,(R Z5470 u124 124),Z1800,Z1800⟩,⟨(R u109 Z2358 109),(R Z5847 u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3677,Z7547,(R u65 Z227 65)⟩,⟨(R u8 Z1204 8),(R Z4722 u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1925,Z5567,Z1925,Z1925⟩,⟨Z2646,Z6793,Z2646,Z2646⟩⟩,⟨⟨(R u12 Z474 12),Z3878,Z7769,(R u12 Z474 12)⟩,⟨Z1368,(R Z5154 u124 124),Z1368,Z1368⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5660 u124 124),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2852,Z6907,Z2852,Z2852⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4350,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),(R Z5371 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2230,(R Z5750 u124 124),Z2230,Z2230⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7028,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,Z7337,(R u65 Z64 65)⟩,⟨Z1114,Z4603,Z1114,Z1114⟩,⟨Z1828,Z5492,Z1828,Z1828⟩,⟨Z2472,Z6055,Z2472,Z2472⟩⟩,⟨⟨Z291,Z3716,Z7591,Z291⟩,⟨Z1236,Z5091,Z1236,Z1236⟩,⟨Z1957,Z5593,Z1957,Z1957⟩,⟨(R Z2705 u55 55),Z6815,(R Z2705 u55 55),(R Z2705 u55 55)⟩⟩,⟨⟨(R u12 Z515 12),Z4151,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1413,(R Z5175 u124 124),Z1413,Z1413⟩,⟨Z2150,(R Z5685 u103 103),Z2150,Z2150⟩,⟨Z2882,Z6948,Z2882,Z2882⟩⟩,⟨⟨Z926,(R Z4411 u124 124),Z926,Z926⟩,⟨Z1552,(R Z5399 u84 84),Z1552,Z1552⟩,⟨(R u12 Z2255 12),(R Z5776 u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 Z3279 64),Z7096,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3594,Z7496,(R u1 Z101 1)⟩,⟨Z1137,(R Z4642 u103 103),Z1137,Z1137⟩,⟨Z1846,(R Z5518 u124 124),Z1846,Z1846⟩,⟨(R u113 Z2516 113),Z6720,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3761,Z7654,(R u79 Z340 79)⟩,⟨(R u93 Z1293 93),(R Z5112 u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1984,(R Z5614 u124 124),Z1984,Z1984⟩,⟨Z2755,Z6839,Z2755,Z2755⟩⟩,⟨⟨(R u12 Z575 12),Z4182,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u12 Z1430 12),(R Z5321 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2174,Z5711,Z2174,Z2174⟩,⟨Z2966,Z6972,Z2966,Z2966⟩⟩,⟨⟨Z960,Z4470,Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5424,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5799 u124 124),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3328,Z7174,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3642,Z7519,(R u12 (R u8 Z146 8) 12)⟩,⟨(R Z1171 u55 55),Z4695,(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨Z1862,Z5540,Z1862,Z1862⟩,⟨(R u113 Z2549 113),Z6751,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3813,Z7699,(R (R u8 Z378 8) u16 16)⟩,⟨Z1343,(R Z5135 u124 124),Z1343,Z1343⟩,⟨(R u8 Z2039 8),Z5636,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2778,Z6885,Z2778,Z2778⟩⟩,⟨⟨(R Z694 u16 16),(R Z4298 u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),(R Z5347 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2191,(R (R Z5729 u103 103) u124 124),Z2191,Z2191⟩,⟨(R Z2998 u124 124),Z6994,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z999,Z4531,Z999,Z999⟩,⟨Z1754,Z5449,Z1754,Z1754⟩,⟨(R u109 Z2315 109),(R Z5824 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3432,Z7215,Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3451,Z7230,(R u65 Z19 65)⟩,⟨Z1004,Z4538,Z1004,Z1004⟩,⟨Z1761,Z5455,Z1761,Z1761⟩,⟨(R u45 Z2331 45),(R Z5830 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u12 Z161 12),Z3651,Z7526,(R u12 Z161 12)⟩,⟨Z1177,Z4701,Z1177,Z1177⟩,⟨Z1867,(R Z5548 u124 124),Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z6757,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3843,Z7709,(R u65 Z440 65)⟩,⟨Z1348,Z5141,Z1348,Z1348⟩,⟨(R u8 Z2045 8),Z5643,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2783,Z6891,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z710 80),Z4316,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1481 29),(R Z5359 u84 84),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2207,(R Z5735 u124 124),Z2207,Z2207⟩,⟨(R (R u123 (R Z3049 u115 115) 123) u124 124),Z7003,(R (R u123 (R Z3049 u115 115) 123) u124 124),(R (R u123 (R Z3049 u115 115) 123) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3512,Z7308,(R u1 Z37 1)⟩,⟨(R u93 Z1082 93),Z4575,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1817 u103 103) u115 115),Z5476,(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u109 Z2363 109),Z5855,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z247,Z3684,Z7570,Z247⟩,⟨(R u8 Z1209 8),(R Z5075 u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1943,Z5573,Z1943,Z1943⟩,⟨Z2651,Z6798,Z2651,Z2651⟩⟩,⟨⟨Z495,(R Z4126 u84 84),Z7784,Z495⟩,⟨(R Z1385 u59 59),Z5160,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u45 Z2090 45),(R Z5669 u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z2858 64),Z6912,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4359 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),(R (R Z5379 u84 84) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2243,Z5759,Z2243,Z2243⟩,⟨Z3201,Z7082,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,Z7347,(R u65 Z69 65)⟩,⟨Z1121,Z4614,Z1121,Z1121⟩,⟨Z1833,Z5499,Z1833,Z1833⟩,⟨(R u49 Z2490 49),Z6401,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3726,Z7635,(R Z296 u72 72)⟩,⟨(R Z1251 u72 72),Z5096,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1966,Z5599,Z1966,Z1966⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6822,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R u79 Z551 79),Z4162,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1418,Z5181,Z1418,Z1418⟩,⟨Z2157,(R Z5695 u124 124),Z2157,Z2157⟩,⟨(R u113 Z2927 113),Z6953,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z932 u84 84),Z4431,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u64 Z1624 64),(R (R Z5405 u84 84) u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u12 Z2261 12),(R Z5783 u124 124),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u64 Z3284 64),Z7111,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7504,(R u65 Z116 65)⟩,⟨Z1143,Z4656,Z1143,Z1143⟩,⟨Z1851,Z5527,Z1851,Z1851⟩,⟨(R (R u113 Z2521 113) u115 115),Z6726,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨(R u8 Z357 8),Z3767,Z7668,(R u8 Z357 8)⟩,⟨Z1322,(R Z5119 u103 103),Z1322,Z1322⟩,⟨(R Z2001 u55 55),Z5621,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2764,Z6849,Z2764,Z2764⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4260 u84 84),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5329 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2179,(R Z5717 u103 103),Z2179,Z2179⟩,⟨Z2979,Z6977,Z2979,Z2979⟩⟩,⟨⟨(R (R Z986 u84 84) u115 115),Z4506,(R (R Z986 u84 84) u115 115),(R (R Z986 u84 84) u115 115)⟩,⟨Z1723,Z5429,Z1723,Z1723⟩,⟨(R u45 Z2302 45),Z5807,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3341,Z7185,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7240,(R u65 Z23 65)⟩,⟨Z1008,(R Z4543 u124 124),Z1008,Z1008⟩,⟨Z1770,Z5460,Z1770,Z1770⟩,⟨(R u45 Z2335 45),Z5838,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3656,Z7534,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u119 Z1184 119),(R Z4709 u124 124),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1871,Z5554,Z1871,Z1871⟩,⟨(R u113 Z2558 113),Z6765,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,Z7733,(R u65 Z452 65)⟩,⟨Z1354,(R Z5145 u124 124),Z1354,Z1354⟩,⟨(R u8 Z2050 8),Z5648,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u127 (R u119 Z2815 119) 127),Z6895,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4328,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1493 93),(R Z5364 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2217,(R Z5740 u124 124),Z2217,Z2217⟩,⟨Z3066,Z7011,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3530,Z7312,(R u1 Z41 1)⟩,⟨Z1096,Z4582,Z1096,Z1096⟩,⟨Z1821,(R Z5483 u103 103),Z1821,Z1821⟩,⟨(R u45 Z2383 45),(R Z5863 u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3691,Z7575,(R u8 Z262 8)⟩,⟨Z1216,(R Z5083 u84 84),Z1216,Z1216⟩,⟨Z1948,(R Z5578 u124 124),Z1948,Z1948⟩,⟨Z2666,Z6806,Z2666,Z2666⟩⟩,⟨⟨Z505,Z4131,Z505,Z505⟩,⟨Z1394,(R Z5165 u103 103),Z1394,Z1394⟩,⟨(R u109 Z2116 109),Z5676,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u119 Z2869 119),Z6920,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z900,Z4383,Z900,Z900⟩,⟨(R u93 Z1530 93),(R (R Z5387 u84 84) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2247,(R Z5766 u103 103),Z2247,Z2247⟩,⟨(R (R Z3207 u125 125) u128 128),Z7086,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z7489,Z88⟩,⟨Z1127,(R Z4631 u103 103),Z1127,Z1127⟩,⟨Z1837,Z5504,Z1837,Z1837⟩,⟨(R u49 Z2496 49),Z6571,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z303 8),Z3737,Z7640,(R u8 Z303 8)⟩,⟨(R u29 Z1255 29),Z5100,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z5603,Z1971,Z1971⟩,⟨Z2747,Z6829,Z2747,Z2747⟩⟩,⟨⟨(R u79 Z557 79),Z4171,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1422,(R Z5187 u124 124),Z1422,Z1422⟩,⟨Z2161,Z5700,Z2161,Z2161⟩,⟨(R u113 Z2939 113),Z6960,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z941,Z4451,Z941,Z941⟩,⟨(R u80 Z1646 80),(R Z5410 u84 84),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2270,(R Z5791 u103 103),Z2270,Z2270⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7118,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z7509,(R u65 Z126 65)⟩,⟨Z1147,Z4666,Z1147,Z1147⟩,⟨Z1855,Z5533,Z1855,Z1855⟩,⟨(R u49 Z2525 49),Z6740,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3795,Z7689,(R u8 Z365 8)⟩,⟨Z1330,Z5125,Z1330,Z1330⟩,⟨Z2031,(R Z5627 u103 103),Z2031,Z2031⟩,⟨Z2771,Z6857,Z2771,Z2771⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4274 u84 84),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5335 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2183,Z5721,Z2183,Z2183⟩,⟨Z2991,Z6984,Z2991,Z2991⟩⟩,⟨⟨Z992,Z4520,Z992,Z992⟩,⟨Z1736,Z5439,Z1736,Z1736⟩,⟨(R u45 Z2306 45),Z5812,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3393,Z7205,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,Z7249,(R u65 Z27 65)⟩,⟨Z1015,Z4548,Z1015,Z1015⟩,⟨Z1787,(R Z5465 u103 103),Z1787,Z1787⟩,⟨(R u45 Z2339 45),Z5843,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z218,Z3672,Z7541,Z218⟩,⟨Z1201,Z4714,Z1201,Z1201⟩,⟨(R u109 Z1906 109),(R Z5561 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z6772,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z465,Z3874,Z7742,Z465⟩,⟨Z1358,Z5151,Z1358,Z1358⟩,⟨Z2070,Z5656,Z2070,Z2070⟩,⟨(R u119 (R (R Z2836 u103 103) u115 115) 119),Z6903,(R u119 (R (R Z2836 u103 103) u115 115) 119),(R u119 (R (R Z2836 u103 103) u115 115) 119)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4339 u103 103),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1502 29),(R Z5368 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2224,Z5745,Z2224,Z2224⟩,⟨Z3072,Z7019,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,Z7332,(R u1 Z45 1)⟩,⟨Z1107,Z4595,Z1107,Z1107⟩,⟨Z1825,Z5489,Z1825,Z1825⟩,⟨(R u64 Z2441 64),Z5981,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z282,Z3712,Z7583,Z282⟩,⟨(R u8 Z1221 8),Z5088,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1953,(R Z5584 u124 124),Z1953,Z1953⟩,⟨(R (R (R Z2678 u84 84) u115 115) u124 124),Z6811,(R (R (R Z2678 u84 84) u115 115) u124 124),(R (R (R Z2678 u84 84) u115 115) u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4146,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u123 Z1402 123),(R Z5170 u103 103),(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2133,(R Z5682 u103 103),Z2133,Z2133⟩,⟨(R u119 Z2876 119),Z6929,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z906,Z4403,Z906,Z906⟩,⟨(R u93 Z1534 93),(R (R (R Z5394 u84 84) u103 103) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u12 Z2251 12),Z5772,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u64 Z3276 64),Z7090,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z7493,(R u1 Z92 1)⟩,⟨Z1133,(R (R Z4638 u103 103) u124 124),Z1133,Z1133⟩,⟨Z1843,Z5512,Z1843,Z1843⟩,⟨(R u113 Z2509 113),Z6717,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3758,Z7646,(R u8 Z310 8)⟩,⟨(R u93 Z1286 93),Z5106,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5610,Z1975,Z1975⟩,⟨Z2751,Z6833,Z2751,Z2751⟩⟩,⟨⟨(R u12 Z569 12),Z4176,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1426,(R Z5314 u84 84),Z1426,Z1426⟩,⟨Z2166,Z5708,Z2166,Z2166⟩,⟨Z2959,Z6965,Z2959,Z2959⟩⟩,⟨⟨Z954,(R Z4458 u124 124),Z954,Z954⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5420,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5796,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3320,Z7122,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,Z7515,(R u65 Z130 65)⟩,⟨Z1165,Z4686,Z1165,Z1165⟩,⟨Z1859,Z5537,Z1859,Z1859⟩,⟨(R u49 Z2529 49),Z6745,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3809,Z7694,(R (R u8 Z374 8) u16 16)⟩,⟨Z1337,(R Z5130 u103 103),Z1337,Z1337⟩,⟨Z2036,Z5633,Z2036,Z2036⟩,⟨Z2775,Z6866,Z2775,Z2775⟩⟩,⟨⟨Z671,(R Z4294 u84 84),Z671,Z671⟩,⟨(R u29 Z1471 29),(R Z5340 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2187,(R Z5726 u103 103),Z2187,Z2187⟩,⟨(R Z2995 u124 124),Z6989,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z996,Z4526,Z996,Z996⟩,⟨Z1751,Z5444,Z1751,Z1751⟩,⟨(R u45 Z2310 45),(R (R Z5820 u103 103) u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3399,Z7209,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3505,Z7272,(R u65 Z31 65)⟩,⟨(R u29 Z1057 29),(R Z4560 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1812 u103 103) u115 115),Z5471,(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R u109 Z2359 109),Z5848,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3679,Z7549,(R u65 Z232 65)⟩,⟨Z1205,(R Z4723 u124 124),Z1205,Z1205⟩,⟨Z1931,Z5568,Z1931,Z1931⟩,⟨Z2647,Z6794,Z2647,Z2647⟩⟩,⟨⟨(R u12 Z475 12),Z3879,Z7770,(R u12 Z475 12)⟩,⟨Z1374,Z5155,Z1374,Z1374⟩,⟨(R (R Z2080 u72 72) u103 103),Z5661,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2853,Z6908,Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4351,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),(R (R Z5374 u84 84) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u123 Z2231 123),(R Z5753 u103 103),(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7039,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3542,Z7338,(R u65 Z65 65)⟩,⟨Z1116,Z4604,Z1116,Z1116⟩,⟨Z1829,Z5494,Z1829,Z1829⟩,⟨(R u80 Z2474 80),Z6075,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z292,Z3718,Z7606,Z292⟩,⟨Z1242,Z5092,Z1242,Z1242⟩,⟨Z1960,Z5594,Z1960,Z1960⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6818,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R u12 Z516 12),Z4152,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1414,Z5176,Z1414,Z1414⟩,⟨Z2151,Z5688,Z2151,Z2151⟩,⟨(R Z2892 u128 128),Z6949,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z927,Z4414,Z927,Z927⟩,⟨(R u29 Z1554 29),(R (R Z5400 u84 84) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u12 Z2257 12),Z5777,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u64 Z3280 64),Z7101,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3595,Z7498,(R u1 Z102 1)⟩,⟨Z1138,(R Z4643 u103 103),Z1138,Z1138⟩,⟨Z1847,Z5519,Z1847,Z1847⟩,⟨(R u113 Z2517 113),Z6722,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3762,Z7660,(R u79 Z343 79)⟩,⟨Z1304,Z5113,Z1304,Z1304⟩,⟨Z1990,Z5615,Z1990,Z1990⟩,⟨Z2758,Z6840,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z579 12),Z4183,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1432 12),(R Z5322 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2175,Z5712,Z2175,Z2175⟩,⟨Z2968,Z6973,Z2968,Z2968⟩⟩,⟨⟨Z962,Z4495,Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5425,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2297 45),Z5800,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3333,Z7176,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3644,Z7522,(R u12 (R u8 Z152 8) 12)⟩,⟨(R Z1172 u55 55),Z4696,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1863,Z5542,Z1863,Z1863⟩,⟨(R u113 Z2550 113),Z6752,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3814,Z7702,(R (R u8 Z379 8) u16 16)⟩,⟨Z1344,Z5136,Z1344,Z1344⟩,⟨(R u8 Z2040 8),Z5638,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2779,Z6887,Z2779,Z2779⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4302 u84 84) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1475 29),(R (R Z5349 u84 84) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2193,(R Z5730 u103 103),Z2193,Z2193⟩,⟨(R u127 (R u123 Z3037 123) 127),Z6995,(R u127 (R u123 Z3037 123) 127),(R u127 (R u123 Z3037 123) 127)⟩⟩,⟨⟨Z1000,Z4534,Z1000,Z1000⟩,⟨Z1755,Z5450,Z1755,Z1755⟩,⟨(R u109 Z2322 109),(R (R Z5825 u103 103) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3433,Z7216,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3452,Z7231,(R u65 Z20 65)⟩,⟨Z1005,Z4539,Z1005,Z1005⟩,⟨Z1762,Z5457,Z1762,Z1762⟩,⟨(R u45 Z2332 45),(R (R Z5832 u103 103) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3652,Z7531,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u119 Z1178 119),Z4702,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1868,Z5549,Z1868,Z1868⟩,⟨(R u113 Z2555 113),Z6758,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,Z7712,(R u65 Z441 65)⟩,⟨Z1349,Z5142,Z1349,Z1349⟩,⟨(R u8 Z2046 8),(R Z5644 u124 124),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2784,Z6892,Z2784,Z2784⟩⟩,⟨⟨(R u80 Z711 80),Z4318,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1483 29),(R (R Z5360 u84 84) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2210 u59 59),Z5736,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u64 Z3063 64),Z7004,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3514,Z7309,(R u1 Z38 1)⟩,⟨(R u93 Z1083 93),Z4576,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,Z5477,Z1818,Z1818⟩,⟨(R u109 Z2364 109),(R Z5857 u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z249 8),Z3686,Z7571,(R u8 Z249 8)⟩,⟨(R u8 Z1211 8),(R Z5077 u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1945,(R Z5574 u124 124),Z1945,Z1945⟩,⟨Z2652,Z6799,Z2652,Z2652⟩⟩,⟨⟨Z502,(R Z4127 u84 84),Z7797,Z502⟩,⟨Z1388,Z5161,Z1388,Z1388⟩,⟨(R u45 Z2095 45),Z5670,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2859,Z6914,Z2859,Z2859⟩⟩,⟨⟨Z883,Z4362,Z883,Z883⟩,⟨(R u93 Z1527 93),(R Z5380 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2244,(R Z5762 u103 103),Z2244,Z2244⟩,⟨Z3202,Z7083,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3569,Z7370,(R u65 Z70 65)⟩,⟨Z1122,Z4615,Z1122,Z1122⟩,⟨Z1834,(R Z5500 u124 124),Z1834,Z1834⟩,⟨(R u49 Z2491 49),Z6405,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3729,Z7636,(R Z297 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5097,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1967,(R Z5600 u103 103),Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z6823,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z554,Z4163,Z554,Z554⟩,⟨(R u12 Z1419 12),Z5183,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2158,Z5696,Z2158,Z2158⟩,⟨(R u113 Z2928 113),Z6954,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4439 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1627 u16 16),(R Z5406 u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u12 Z2262 12),Z5784,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u64 (R Z3285 u63 63) 64),Z7112,(R u64 (R Z3285 u63 63) 64),(R u64 (R Z3285 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z7505,(R u65 Z117 65)⟩,⟨Z1144,Z4659,Z1144,Z1144⟩,⟨Z1852,(R Z5529 u124 124),Z1852,Z1852⟩,⟨Z2522,Z6735,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z359 8),Z3773,Z7670,(R u8 Z359 8)⟩,⟨Z1327,Z5122,Z1327,Z1327⟩,⟨(R Z2002 u55 55),(R Z5622 u124 124),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2768,Z6850,Z2768,Z2768⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4262 u84 84),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5330 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2180,Z5718,Z2180,Z2180⟩,⟨Z2982,Z6979,Z2982,Z2982⟩⟩,⟨⟨(R Z988 u115 115),Z4515,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨Z1733,Z5432,Z1733,Z1733⟩,⟨(R u45 Z2303 45),(R Z5808 u124 124),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3361,Z7202,Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7241,(R u65 Z24 65)⟩,⟨Z1009,(R Z4544 u124 124),Z1009,Z1009⟩,⟨Z1782,(R Z5461 u124 124),Z1782,Z1782⟩,⟨(R u45 Z2336 45),Z5839,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3658,Z7536,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u119 Z1190 119),(R Z4710 u124 124),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u45 Z1873 45),Z5555,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2574,Z6767,Z2574,Z2574⟩⟩,⟨⟨(R Z455 u77 77),Z3864,Z7734,(R Z455 u77 77)⟩,⟨Z1355,Z5146,Z1355,Z1355⟩,⟨Z2051,(R Z5650 u124 124),Z2051,Z2051⟩,⟨(R u119 Z2817 119),Z6896,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),Z4329,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R Z5365 u84 84) u103 103),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u123 Z2218 123),Z5741,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u64 Z3069 64),Z7013,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,Z7313,(R u1 Z42 1)⟩,⟨Z1099,Z4583,Z1099,Z1099⟩,⟨Z1822,(R Z5484 u103 103),Z1822,Z1822⟩,⟨(R u45 Z2384 45),Z5864,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3707,Z7580,(R u8 Z263 8)⟩,⟨(R u8 Z1217 8),(R Z5084 u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1949,Z5579,Z1949,Z1949⟩,⟨(R (R Z2675 u115 115) u124 124),Z6807,(R (R Z2675 u115 115) u124 124),(R (R Z2675 u115 115) u124 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4135,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u123 Z1395 123),(R Z5167 u103 103),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u109 Z2121 109),(R Z5677 u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u119 Z2870 119),Z6921,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z901,Z4384,Z901,Z901⟩,⟨(R u93 Z1531 93),(R Z5388 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2248,Z5769,Z2248,Z2248⟩,⟨(R (R Z3208 u125 125) u128 128),Z7087,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,Z7490,(R u1 Z89 1)⟩,⟨Z1128,(R Z4632 u103 103),Z1128,Z1128⟩,⟨Z1838,(R Z5506 u124 124),Z1838,Z1838⟩,⟨(R u49 Z2505 49),Z6713,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3738,Z7643,(R u8 Z304 8)⟩,⟨(R u29 Z1260 29),Z5103,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1972,Z5604,Z1972,Z1972⟩,⟨Z2748,Z6830,Z2748,Z2748⟩⟩,⟨⟨(R Z562 u76 76),Z4172,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1423 12),Z5188,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2162,(R Z5702 u124 124),Z2162,Z2162⟩,⟨Z2946,Z6961,Z2946,Z2946⟩⟩,⟨⟨Z942,Z4452,Z942,Z942⟩,⟨(R u80 Z1649 80),(R (R Z5412 u84 84) u124 124),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2273,(R Z5792 u103 103),Z2273,Z2273⟩,⟨Z3317,Z7119,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,Z7512,(R u65 Z127 65)⟩,⟨Z1148,Z4667,Z1148,Z1148⟩,⟨Z1856,(R Z5534 u103 103),Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z6741,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3797,Z7690,(R u8 Z366 8)⟩,⟨Z1333,Z5127,Z1333,Z1333⟩,⟨Z2032,(R Z5628 u103 103),Z2032,Z2032⟩,⟨Z2772,Z6858,Z2772,Z2772⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4276 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),(R Z5336 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2184,(R Z5722 u124 124),Z2184,Z2184⟩,⟨Z2992,Z6985,Z2992,Z2992⟩⟩,⟨⟨Z993,(R Z4522 u103 103),Z993,Z993⟩,⟨Z1737,(R Z5440 u124 124),Z1737,Z1737⟩,⟨(R u45 Z2307 45),(R Z5814 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3394,Z7206,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,Z7250,(R u65 Z28 65)⟩,⟨Z1042,Z4555,Z1042,Z1042⟩,⟨Z1788,Z5467,Z1788,Z1788⟩,⟨(R u109 Z2356 109),(R Z5844 u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3674,Z7543,(R u65 Z221 65)⟩,⟨Z1202,Z4715,Z1202,Z1202⟩,⟨(R Z1920 u103 103),(R (R Z5563 u103 103) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2628,Z6774,Z2628,Z2628⟩⟩,⟨⟨(R u12 Z471 12),Z3875,Z7748,(R u12 Z471 12)⟩,⟨Z1359,Z5152,Z1359,Z1359⟩,⟨Z2073,Z5658,Z2073,Z2073⟩,⟨Z2840,Z6905,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z819 80),(R Z4340 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1503 29),(R Z5369 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u123 Z2225 123),(R Z5747 u124 124),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R Z3076 u59 59),Z7022,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3538,Z7335,(R u65 Z62 65)⟩,⟨Z1108,Z4599,Z1108,Z1108⟩,⟨Z1826,Z5490,Z1826,Z1826⟩,⟨(R u64 Z2452 64),Z6033,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z283,Z3713,Z7585,Z283⟩,⟨Z1229,Z5089,Z1229,Z1229⟩,⟨Z1954,Z5587,Z1954,Z1954⟩,⟨(R (R (R Z2679 u84 84) u115 115) u124 124),Z6812,(R (R (R Z2679 u84 84) u115 115) u124 124),(R (R (R Z2679 u84 84) u115 115) u124 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4147,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u123 Z1406 123),Z5173,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2136,(R Z5683 u103 103),Z2136,Z2136⟩,⟨Z2878,Z6946,Z2878,Z2878⟩⟩,⟨⟨Z907,Z4404,Z907,Z907⟩,⟨(R u93 Z1535 93),(R (R Z5395 u84 84) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u12 Z2252 12),Z5774,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u64 Z3277 64),Z7092,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3591,Z7494,(R u1 Z99 1)⟩,⟨Z1134,(R (R Z4639 u103 103) u124 124),Z1134,Z1134⟩,⟨Z1844,Z5516,Z1844,Z1844⟩,⟨(R u113 Z2510 113),Z6718,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z316,Z3759,Z7652,Z316⟩,⟨(R u93 Z1287 93),Z5110,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z5612,Z1976,Z1976⟩,⟨Z2753,Z6834,Z2753,Z2753⟩⟩,⟨⟨(R u12 Z573 12),(R Z4178 u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1427 12),(R Z5316 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2170,(R Z5709 u103 103),Z2170,Z2170⟩,⟨Z2962,Z6966,Z2962,Z2962⟩⟩,⟨⟨Z957,(R Z4459 u124 124),Z957,Z957⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5421,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5797,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3325,Z7145,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3639,Z7516,Z139⟩,⟨Z1169,Z4687,Z1169,Z1169⟩,⟨Z1860,Z5538,Z1860,Z1860⟩,⟨(R u49 Z2530 49),Z6748,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3810,Z7697,(R (R u8 Z375 8) u16 16)⟩,⟨Z1341,Z5133,Z1341,Z1341⟩,⟨(R u8 Z2037 8),Z5634,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2776,Z6869,Z2776,Z2776⟩⟩,⟨⟨(R Z692 u16 16),(R Z4295 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1472 29),(R Z5341 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2188,(R Z5727 u103 103),Z2188,Z2188⟩,⟨(R Z2996 u124 124),Z6992,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z997,Z4527,Z997,Z997⟩,⟨Z1752,Z5445,Z1752,Z1752⟩,⟨(R u45 Z2312 45),(R Z5821 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3401,Z7210,Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3506,Z7273,(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z4563,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1813 u103 103),(R Z5473 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2360 109),(R Z5850 u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3680,Z7552,(R u65 Z233 65)⟩,⟨Z1206,(R Z4724 u124 124),Z1206,Z1206⟩,⟨Z1936,(R Z5569 u124 124),Z1936,Z1936⟩,⟨Z2648,Z6795,Z2648,Z2648⟩⟩,⟨⟨Z478,Z3881,Z7773,Z478⟩,⟨(R Z1382 u59 59),(R Z5157 u103 103),(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5663,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u64 Z2854 64),Z6909,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4352,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5375 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u123 Z2235 123),Z5754,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3158,Z7042,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3543,Z7340,(R u65 Z66 65)⟩,⟨Z1117,Z4607,Z1117,Z1117⟩,⟨Z1830,Z5495,Z1830,Z1830⟩,⟨(R u80 Z2476 80),Z6081,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z293,Z3719,Z7612,Z293⟩,⟨(R (R Z1248 u72 72) u84 84),Z5093,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1961,(R Z5595 u124 124),Z1961,Z1961⟩,⟨(R u113 Z2713 113),Z6819,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4154,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1415,Z5178,Z1415,Z1415⟩,⟨Z2152,Z5689,Z2152,Z2152⟩,⟨Z2893,Z6950,Z2893,Z2893⟩⟩,⟨⟨Z929,Z4422,Z929,Z929⟩,⟨(R u29 Z1555 29),(R Z5401 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u12 Z2258 12),Z5779,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u64 Z3281 64),Z7104,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,Z7501,(R u1 Z103 1)⟩,⟨Z1139,(R Z4644 u103 103),Z1139,Z1139⟩,⟨Z1848,Z5522,Z1848,Z1848⟩,⟨(R u113 Z2518 113),Z6723,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3763,Z7661,(R (R Z349 u72 72) u103 103)⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨Z1995,(R Z5617 u103 103),Z1995,Z1995⟩,⟨Z2760,Z6841,Z2760,Z2760⟩⟩,⟨⟨(R u12 Z580 12),(R Z4254 u84 84),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u12 Z1433 12),(R Z5323 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2176,Z5713,Z2176,Z2176⟩,⟨Z2970,Z6974,Z2970,Z2970⟩⟩,⟨⟨Z979,Z4498,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5426,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2298 45),Z5802,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3335,Z7177,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3645,Z7523,(R u12 (R u8 Z158 8) 12)⟩,⟨(R Z1173 u55 55),(R Z4698 u124 124),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1864,Z5544,Z1864,Z1864⟩,⟨(R u113 Z2551 113),Z6753,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,Z7705,(R u1 Z408 1)⟩,⟨Z1345,Z5138,Z1345,Z1345⟩,⟨Z2042,Z5639,Z2042,Z2042⟩,⟨Z2780,Z6888,Z2780,Z2780⟩⟩,⟨⟨Z696,(R (R Z4303 u84 84) u124 124),Z696,Z696⟩,⟨(R u29 Z1476 29),(R Z5350 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2196,Z5732,Z2196,Z2196⟩,⟨(R u127 (R u123 Z3038 123) 127),Z6996,(R u127 (R u123 Z3038 123) 127),(R u127 (R u123 Z3038 123) 127)⟩⟩,⟨⟨Z1001,Z4535,Z1001,Z1001⟩,⟨Z1756,(R Z5451 u124 124),Z1756,Z1756⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z5826 u103 103),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,⟨Z3434,Z7220,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z7232,(R u65 Z21 65)⟩,⟨Z1006,Z4540,Z1006,Z1006⟩,⟨Z1763,Z5458,Z1763,Z1763⟩,⟨(R u45 Z2333 45),(R Z5833 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3653,Z7532,(R (R Z189 u72 72) u76 76)⟩,⟨Z1180,Z4703,Z1180,Z1180⟩,⟨Z1869,Z5552,Z1869,Z1869⟩,⟨(R u113 Z2556 113),Z6759,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,Z7715,(R u65 Z446 65)⟩,⟨Z1352,Z5143,Z1352,Z1352⟩,⟨(R u8 Z2048 8),Z5645,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2785,Z6893,Z2785,Z2785⟩⟩,⟨⟨(R u80 Z712 80),Z4326,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1485 93),(R Z5361 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2211,Z5738,Z2211,Z2211⟩,⟨(R u64 Z3064 64),Z7009,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3527,Z7310,(R u1 Z39 1)⟩,⟨Z1091,(R Z4579 u124 124),Z1091,Z1091⟩,⟨Z1819,(R Z5478 u124 124),Z1819,Z1819⟩,⟨(R u109 Z2365 109),Z5858,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u8 Z258 8),Z3688,Z7572,(R u8 Z258 8)⟩,⟨(R u8 Z1213 8),(R Z5078 u84 84),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1946,Z5575,Z1946,Z1946⟩,⟨Z2653,Z6800,Z2653,Z2653⟩⟩,⟨⟨Z503,(R Z4128 u84 84),Z7798,Z503⟩,⟨Z1389,(R Z5162 u124 124),Z1389,Z1389⟩,⟨(R u45 Z2096 45),(R Z5672 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u64 Z2860 64),Z6918,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z894,Z4378,Z894,Z894⟩,⟨(R u93 Z1528 93),(R Z5385 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2245,(R Z5764 u103 103),Z2245,Z2245⟩,⟨(R (R Z3205 u125 125) u128 128),Z7084,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,Z7374,(R u65 Z71 65)⟩,⟨Z1124,(R Z4623 u103 103),Z1124,Z1124⟩,⟨Z1835,Z5501,Z1835,Z1835⟩,⟨(R u49 Z2493 49),Z6465,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3733,Z7637,(R Z299 u72 72)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5098,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1968,Z5601,Z1968,Z1968⟩,⟨Z2734,Z6824,Z2734,Z2734⟩⟩,⟨⟨(R u79 Z555 79),Z4167,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1420,(R Z5184 u124 124),Z1420,Z1420⟩,⟨Z2159,Z5698,Z2159,Z2159⟩,⟨(R u123 (R u113 Z2933 113) 123),Z6956,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨Z934,Z4442,Z934,Z934⟩,⟨Z1643,(R Z5408 u84 84),Z1643,Z1643⟩,⟨Z2263,(R Z5786 u124 124),Z2263,Z2263⟩,⟨(R u64 (R Z3286 u63 63) 64),Z7113,(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7506,(R u65 Z118 65)⟩,⟨Z1145,(R Z4662 u124 124),Z1145,Z1145⟩,⟨Z1853,Z5530,Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z6736,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3793,Z7675,(R u8 Z360 8)⟩,⟨Z1328,Z5123,Z1328,Z1328⟩,⟨(R Z2003 u55 55),Z5623,(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨Z2769,Z6853,Z2769,Z2769⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4270 u84 84),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5333 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2181,Z5719,Z2181,Z2181⟩,⟨Z2989,Z6982,Z2989,Z2989⟩⟩,⟨⟨Z990,Z4518,Z990,Z990⟩,⟨Z1734,Z5434,Z1734,Z1734⟩,⟨(R u45 Z2304 45),Z5809,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3382,Z7203,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,Z7242,(R u65 Z25 65)⟩,⟨Z1010,Z4546,Z1010,Z1010⟩,⟨Z1783,Z5462,Z1783,Z1783⟩,⟨(R u45 Z2337 45),(R Z5840 u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z194,Z3660,Z7539,Z194⟩,⟨(R u119 Z1193 119),(R Z4711 u124 124),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u45 Z1885 45),(R Z5556 u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2578 49),Z6768,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z459,Z3866,Z7735,Z459⟩,⟨Z1356,Z5148,Z1356,Z1356⟩,⟨Z2067,Z5653,Z2067,Z2067⟩,⟨(R u127 (R u119 Z2822 119) 127),Z6898,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),Z4331,(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1500,(R Z5366 u84 84),Z1500,Z1500⟩,⟨Z2219,Z5743,Z2219,Z2219⟩,⟨(R u64 Z3070 64),Z7016,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,Z7314,(R u1 Z43 1)⟩,⟨Z1101,(R Z4591 u103 103),Z1101,Z1101⟩,⟨Z1823,(R (R Z5485 u103 103) u124 124),Z1823,Z1823⟩,⟨(R u45 Z2393 45),(R Z5866 u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z267,Z3708,Z7581,Z267⟩,⟨(R u8 Z1218 8),(R (R Z5085 u84 84) u124 124),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1950,(R Z5581 u124 124),Z1950,Z1950⟩,⟨(R (R (R Z2676 u84 84) u115 115) u124 124),Z6808,(R (R (R Z2676 u84 84) u115 115) u124 124),(R (R (R Z2676 u84 84) u115 115) u124 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4138,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u123 Z1396 123),(R Z5168 u103 103),(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u109 Z2122 109),Z5678,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u119 Z2872 119),Z6924,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z904,Z4387,Z904,Z904⟩,⟨(R u93 Z1532 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u12 Z2249 12),Z5770,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3209 u125 125),Z7088,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3577,Z7491,(R u1 Z90 1)⟩,⟨Z1131,(R Z4635 u103 103),Z1131,Z1131⟩,⟨Z1840,Z5510,Z1840,Z1840⟩,⟨(R u113 Z2507 113),Z6714,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3741,Z7644,(R u8 Z306 8)⟩,⟨(R u29 Z1267 29),Z5104,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1973,(R Z5605 u124 124),Z1973,Z1973⟩,⟨Z2749,Z6831,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z567 12),Z4174,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1424,(R Z5190 u124 124),Z1424,Z1424⟩,⟨Z2164,Z5703,Z2164,Z2164⟩,⟨Z2950,Z6962,Z2950,Z2950⟩⟩,⟨⟨Z943,Z4454,Z943,Z943⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z5413 u84 84),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2279,(R (R Z5793 u103 103) u124 124),Z2279,Z2279⟩,⟨Z3318,Z7120,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z7513,(R u65 Z128 65)⟩,⟨Z1154,Z4675,Z1154,Z1154⟩,⟨Z1857,Z5535,Z1857,Z1857⟩,⟨(R u49 Z2527 49),Z6742,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3799,Z7691,(R u8 Z369 8)⟩,⟨Z1335,Z5128,Z1335,Z1335⟩,⟨Z2033,(R (R Z5629 u103 103) u124 124),Z2033,Z2033⟩,⟨Z2773,Z6860,Z2773,Z2773⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4284 u84 84) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1469 29),(R (R Z5337 u84 84) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2185,Z5723,Z2185,Z2185⟩,⟨(R Z2993 u124 124),Z6986,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z994,(R Z4523 u103 103),Z994,Z994⟩,⟨Z1749,Z5441,Z1749,Z1749⟩,⟨(R u45 Z2308 45),(R Z5818 u103 103),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3395,Z7207,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,Z7258,(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),Z4556,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,Z5469,Z1789,Z1789⟩,⟨(R u109 Z2357 109),Z5845,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3675,Z7546,(R u65 Z226 65)⟩,⟨Z1203,Z4716,Z1203,Z1203⟩,⟨Z1924,(R Z5564 u103 103),Z1924,Z1924⟩,⟨Z2645,Z6776,Z2645,Z2645⟩⟩,⟨⟨(R u12 Z472 12),Z3877,Z7749,(R u12 Z472 12)⟩,⟨Z1360,Z5153,Z1360,Z1360⟩,⟨(R (R Z2078 u72 72) u103 103),Z5659,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u64 Z2851 64),Z6906,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4343,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z5370 u84 84) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u123 Z2229 123),Z5748,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7024,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3539,Z7336,(R u65 Z63 65)⟩,⟨Z1111,Z4602,Z1111,Z1111⟩,⟨Z1827,(R Z5491 u124 124),Z1827,Z1827⟩,⟨(R Z2457 u16 16),Z6035,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z290,Z3715,Z7589,Z290⟩,⟨Z1231,Z5090,Z1231,Z1231⟩,⟨Z1956,Z5588,Z1956,Z1956⟩,⟨(R u49 Z2687 49),Z6813,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,⟨(R Z1407 u95 95),Z5174,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨Z2145,(R (R Z5684 u103 103) u124 124),Z2145,Z2145⟩,⟨Z2879,Z6947,Z2879,Z2879⟩⟩,⟨⟨Z908,(R Z4410 u124 124),Z908,Z908⟩,⟨(R u93 Z1536 93),(R Z5398 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2254,Z5775,Z2254,Z2254⟩,⟨(R u64 Z3278 64),Z7095,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3593,Z7495,(R u1 Z100 1)⟩,⟨Z1135,(R (R Z4640 u103 103) u124 124),Z1135,Z1135⟩,⟨Z1845,Z5517,Z1845,Z1845⟩,⟨(R u113 Z2515 113),Z6719,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z326 u15 15),Z3760,Z7653,(R Z326 u15 15)⟩,⟨(R u93 Z1292 93),Z5111,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1978,Z5613,Z1978,Z1978⟩,⟨Z2754,Z6836,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z574 12),(R Z4179 u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u12 Z1429 12),(R Z5317 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2171,Z5710,Z2171,Z2171⟩,⟨Z2965,Z6971,Z2965,Z2965⟩⟩,⟨⟨Z959,Z4462,Z959,Z959⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5798,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3327,Z7160,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7517,Z141⟩,⟨(R Z1170 u55 55),Z4694,(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1861,(R Z5539 u124 124),Z1861,Z1861⟩,⟨(R u49 Z2532 49),Z6750,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3811,Z7698,(R (R u8 Z377 8) u16 16)⟩,⟨Z1342,Z5134,Z1342,Z1342⟩,⟨Z2038,(R Z5635 u124 124),Z2038,Z2038⟩,⟨Z2777,Z6871,Z2777,Z2777⟩⟩,⟨⟨(R Z693 u16 16),(R Z4296 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5345 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2189,(R Z5728 u103 103),Z2189,Z2189⟩,⟨Z2997,Z6993,Z2997,Z2997⟩⟩,⟨⟨Z998,Z4528,Z998,Z998⟩,⟨Z1753,Z5447,Z1753,Z1753⟩,⟨(R u109 Z2314 109),(R Z5823 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3422,Z7212,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3508,Z7275,(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z4567,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1814 u103 103) u115 115),Z5474,(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨(R u109 Z2361 109),Z5853,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,Z7567,(R u65 Z239 65)⟩,⟨(R u8 Z1207 8),(R Z5073 u84 84),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1937,Z5570,Z1937,Z1937⟩,⟨Z2649,Z6796,Z2649,Z2649⟩⟩,⟨⟨Z491,Z3888,Z7776,Z491⟩,⟨(R Z1383 u59 59),Z5158,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2083,Z5667,Z2083,Z2083⟩,⟨(R u64 Z2855 64),Z6910,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4354,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5376 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2237 u111 111),Z5755,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u64 Z3169 64),Z7054,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z7345,(R u65 Z67 65)⟩,⟨Z1118,Z4608,Z1118,Z1118⟩,⟨Z1831,(R Z5496 u124 124),Z1831,Z1831⟩,⟨(R u80 Z2479 80),Z6369,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z294 u72 72),Z3721,Z7618,(R Z294 u72 72)⟩,⟨(R Z1249 u84 84),(R Z5094 u103 103),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1962,Z5596,Z1962,Z1962⟩,⟨(R u113 Z2714 113),Z6820,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z538 u15 15),Z4155,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u12 Z1416 12),Z5179,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2154,(R Z5690 u124 124),Z2154,Z2154⟩,⟨(R Z2916 u59 59),Z6951,(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R Z930 u84 84),Z4426,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1564 29),(R Z5403 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2259,(R Z5780 u124 124),Z2259,Z2259⟩,⟨(R u64 Z3282 64),Z7107,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z7502,(R u1 Z104 1)⟩,⟨Z1140,Z4651,Z1140,Z1140⟩,⟨Z1849,Z5523,Z1849,Z1849⟩,⟨(R u113 Z2519 113),Z6724,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3764,Z7662,(R u8 Z354 8)⟩,⟨Z1315,Z5117,Z1315,Z1315⟩,⟨(R Z1998 u55 55),Z5618,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2762,Z6842,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z581 12),(R Z4255 u84 84),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1440,(R (R Z5324 u84 84) u124 124),Z1440,Z1440⟩,⟨Z2177,(R Z5714 u124 124),Z2177,Z2177⟩,⟨Z2971,Z6975,Z2971,Z2971⟩⟩,⟨⟨(R (R Z984 u84 84) u115 115),(R Z4502 u124 124),(R (R Z984 u84 84) u115 115),(R (R Z984 u84 84) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5427,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2299 45),Z5803,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3337,Z7180,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3647,Z7524,(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1174 u55 55),(R Z4699 u124 124),(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨Z1865,Z5545,Z1865,Z1865⟩,⟨(R u113 Z2552 113),Z6755,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z429,Z3830,Z7706,Z429⟩,⟨Z1346,Z5139,Z1346,Z1346⟩,⟨(R u8 Z2043 8),(R Z5640 u124 124),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2781,Z6889,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z708 80),(R Z4306 u84 84),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1477 29),(R Z5352 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2198,Z5733,Z2198,Z2198⟩,⟨(R u123 Z3041 123),Z7001,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z1002,Z4536,Z1002,Z1002⟩,⟨Z1759,Z5452,Z1759,Z1759⟩,⟨Z2329,(R Z5828 u103 103),Z2329,Z2329⟩,⟨Z3436,Z7224,Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37452 ok37452)
