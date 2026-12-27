import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s33647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 140750776631366) (lf 57349)) (node (lf 385069) (lf 105563586428992) (lf 385069) (lf 385069)) (node (lf 6510223433) (lf 7527172394363048755240) (lf 6510223433) (lf 6510223433)) (node (lf 16040911023) (lf 1107994370387132486) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206988890263601156) (lf 109960827043875) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1548467) (lf 1008905282241953844) (lf 1548467) (lf 1548467)) (node (lf 12691900407449987498068) (lf 7896161332227578953792) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775538359) (lf 1071934784021839880) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10256777044239291965458) (lf 783713201077731358) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1663171) (lf 819747501627588648) (lf 1663171) (lf 1663171)) (node (lf 17248821471) (lf 1062934733606715404) (lf 17248821471) (lf 17248821471)) (node (lf 141304358953199) (lf 7674584201973245181964) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 96218610196615) (lf 900827140743299136) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147973) (lf 1117004868243882060) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1130517866685792292) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 1153029267752779812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204363) (lf 3285391) (lf 8781713142954398154832) (lf 1204363)) (node (lf 8929043885775664726162) (lf 918821195066474526) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 7822230229749414133804) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 127553751547992) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293049477) (lf 139648916652158) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362575917) (lf 963875883037933632) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 9372081013107238862932) (lf 2056415) (lf 2056415)) (node (lf 9372063017957162926262) (lf 1062939679260966920) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10671595665) (lf 774711505823563816) (lf 10671595665) (lf 10671595665)) (node (lf 117111478853765) (lf 954857689472204844) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 85221681332238) (lf 1876131) (lf 1876131)) (node (lf 1157564759124410592) (lf 891790797451083790) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 57727112241161) (lf 963880284506996808) (lf 57727112241161) (lf 57727112241161)) (node (lf 1925323) (lf 6420241643651337650206) (lf 1925323) (lf 1925323)) (node (lf 1117020816129425608) (lf 1130517866820010022) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391803) (lf 9003056033251550101540) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 140753863868504) (lf 11074117765)) (node (lf 16577388711) (lf 1116985076229275688) (lf 16577388711) (lf 16577388711)) (node (lf 134155184283858) (lf 9150449847353957941294) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905641320629) (lf 1099005862830047336) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 96216999387275) (lf 107214464581684) (lf 96216999387275) (lf 96216999387275)) (node (lf 4362592311) (lf 1135019265948090444) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 138001997414408) (lf 15101305037) (lf 15101305037)) (node (lf 17249018103) (lf 1107993268392067080) (lf 17249018103) (lf 17249018103))) (node (node (lf 352291) (lf 810742501865848876) (lf 352291) (lf 352291)) (node (lf 14430052551) (lf 819754098697355316) (lf 14430052551) (lf 14430052551)) (node (lf 7315693637) (lf 138001863180308) (lf 7315693637) (lf 7315693637)) (node (lf 3375365) (lf 1108015258624950292) (lf 3375365) (lf 3375365))) (node (node (lf 15772016811) (lf 1135019269370642508) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 7896071241543333707806) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 891820486613844036) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 1153049059096592422) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355835527) (lf 86871082819614) (lf 13355835527) (lf 13355835527)) (node (lf 16711688373) (lf 819750799357165614) (lf 16711688373) (lf 16711688373)) (node (lf 1108007568553951430) (lf 9298077846437966217268) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150688575524852891828) (lf 1108016360619688046) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 114358941237388) (lf 117658213859395) (lf 114358941237388) (lf 114358941237388)) (node (lf 17114325175) (lf 756691609286148126) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 138005219033096) (lf 17114603743) (lf 17114603743)) (node (lf 14020088513050675347516) (lf 127550328864776) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413499013) (lf 900815587817930787) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 900825489059938368) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 138001863180310) (lf 7449944167) (lf 7449944167)) (node (lf 3162383) (lf 135247849783318) (lf 3162383) (lf 3162383))) (node (node (lf 1433647) (lf 1135024762163740739) (lf 1433647) (lf 1433647)) (node (lf 16040681671) (lf 7895981175048344272936) (lf 16040681671) (lf 16040681671)) (node (lf 1135037413930598604) (lf 140750642249755) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359063) (lf 1153049061109858372) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3162467) (lf 9076897071433748742214) (lf 155655)) (node (lf 4362444841) (lf 117658214334550) (lf 4362444841) (lf 4362444841)) (node (lf 14027432081) (lf 9371846801737359360040) (lf 14027432081) (lf 14027432081)) (node (lf 7449976913) (lf 114359611883600) (lf 7449976913) (lf 7449976913))) (node (node (lf 86321394720907) (lf 116557896908867) (lf 86321394720907) (lf 86321394720907)) (node (lf 1564851) (lf 864791193677463606) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 9371909865326282195008) (lf 761939) (lf 761939)) (node (lf 136905775440087) (lf 129749619998728) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1286299) (lf 900827138461597726) (lf 1286299) (lf 1286299)) (node (lf 55531042086981) (lf 954855490448949288) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564942032) (lf 1098963530625744908) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445881521099734106302) (lf 8560226075896518934540) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005875364007) (lf 963875879145463872) (lf 127005875364007) (lf 127005875364007)) (node (lf 114362699792580) (lf 1117009266290393172) (lf 114362699792580) (lf 114362699792580)) (node (lf 15503777959) (lf 1062939682415673380) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 936838888352776228) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3277173) (lf 1153052360450097232) (lf 1089541)) (node (lf 64324987297813) (lf 1116979578671136798) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 7896107278036934131756) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 130852286480472) (lf 16309182643) (lf 16309182643))) (node (node (lf 6346382602072256233604) (lf 86871888125982) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8389107757) (lf 1144019868133081152) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 85221546491912) (lf 1728667) (lf 1728667)) (node (lf 66528440393817) (lf 891803990382395400) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1843359) (lf 819747502097350696) (lf 1843359) (lf 1843359)) (node (lf 125907840311429) (lf 1135001674567352364) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892515) (lf 1062934733740933134) (lf 1892515) (lf 1892515)) (node (lf 1157564758855778496) (lf 140747018534926) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 7046766601) (lf 1135017065582231619) (lf 7046766601) (lf 7046766601)) (node (lf 44535388872717) (lf 7379472335485979164702) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020816129196200) (lf 1130531060959739942) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3408193) (lf 8707745999584586399782) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3539325) (lf 9076861061328427384936) (lf 1105927)) (node (lf 12953510069) (lf 810742500590780460) (lf 12953510069) (lf 12953510069)) (node (lf 1761367) (lf 9150485876150976970798) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 140753058881640) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 96217938927759) (lf 105563585773603) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228309039) (lf 1135023663994601556) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 10402594824) (lf 14832803997) (lf 14832803997)) (node (lf 16712114409) (lf 1044943972181000200) (lf 16712114409) (lf 16712114409))) (node (node (lf 1400995) (lf 918828892922937388) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 1008905283047260212) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 138002668584980) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 1044925280483049494) (lf 3547567) (lf 3547567))) (node (node (lf 7315234853) (lf 963886881576763476) (lf 7315234853) (lf 7315234853)) (node (lf 130305886822541) (lf 8265096195010743402526) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 107762542116932) (lf 7315693645) (lf 7315693645)) (node (lf 3342663) (lf 891820484265033796) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188989884648439812) (lf 94568939913260) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1581225) (lf 954858788178526254) (lf 1581225) (lf 1581225)) (node (lf 135254830145734) (lf 7896071254737473241142) (lf 135254830145734) (lf 135254830145734)) (node (lf 69827109511283) (lf 1130538762775740532) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 46732801122323) (lf 123158389817440) (lf 46732801122323) (lf 46732801122323)) (node (lf 1581121) (lf 819742004069449758) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 85221546557452) (lf 2089183) (lf 2089183)) (node (lf 141304224653501) (lf 135247849783304) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8412526040113757855906) (lf 954858789453594670) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852101) (lf 1008911880117026880) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 127553751547926) (lf 7986864231) (lf 7986864231)) (node (lf 3178773) (lf 1108015258624950294) (lf 3178773) (lf 3178773))) (node (node (lf 7449468943) (lf 1135030264486920288) (lf 7449468943) (lf 7449468943)) (node (lf 16040648847) (lf 7379481348182792060968) (lf 16040648847) (lf 16040648847)) (node (lf 9298226494919463764140) (lf 936857584546742342) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3178841) (lf 1153055658179723332) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1062963868517204048) (lf 1138821)) (node (lf 1466419) (lf 139648446890110) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 9371864816135868874792) (lf 123709085556937) (lf 123709085556937)) (node (lf 909393) (lf 1062963871671484496) (lf 909393) (lf 909393))) (node (node (lf 112710479093899) (lf 123156242235488) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466539) (lf 963870385479794742) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 9372081002112122585152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310323415) (lf 108856348950536) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14832345229) (lf 963857187447791646) (lf 14832345229) (lf 14832345229)) (node (lf 97926090784102505085681668) (lf 1134999475544096808) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 827427) (lf 140754333827084) (lf 827427) (lf 827427)) (node (lf 141304359002361) (lf 8707908114877520871436) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8486322021408760414342) (lf 1116998268757762112) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127557309112516) (lf 1144031963566293078) (lf 127557309112516) (lf 127557309112516)) (node (lf 8121032745) (lf 1107975678689460260) (lf 8121032745) (lf 8121032745)) (node (lf 3260711) (lf 9002947946860493013028) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630585349) (lf 3277175) (lf 1071984262045827160) (lf 4630585349)) (node (lf 16443154597) (lf 783718703803252776) (lf 16443154597) (lf 16443154597)) (node (lf 64327403610133) (lf 7084369475098456277038) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415221) (lf 138005219033176) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7527046286980775231620) (lf 94568940011564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12685058221) (lf 1008916277358231624) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 16844488712) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583272) (lf 1062940778772611080) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12953297041) (lf 918841537642201128) (lf 12953297041) (lf 12953297041)) (node (lf 8412670170696942895236) (lf 864786796436258862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1130537656418992142) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 90165859352596) (lf 3195139) (lf 3195139))) (node (node (lf 15637749925) (lf 1144024269602144328) (lf 15637749925) (lf 15637749925)) (node (lf 100344237589254090412032012) (lf 7379481342685233922078) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315742795) (lf 1130534359494672422) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 936839987864404006) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 9076897092324469669996) (lf 4764803079)) (node (lf 12953510057) (lf 918828891647868972) (lf 12953510057) (lf 12953510057)) (node (lf 65426915254295) (lf 9298077843139431333934) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641074869) (lf 1099008061853302892) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10671480967) (lf 109964250284104) (lf 10671480967) (lf 10671480967)) (node (lf 8523341871) (lf 1135024763506229334) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 138004279394312) (lf 6510338135) (lf 6510338135)) (node (lf 1024123) (lf 140750776483848) (lf 1024123) (lf 1024123))) (node (node (lf 88253503491431971867082756) (lf 963864884029186092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 864791194482769974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 129752774836244) (lf 15638241445) (lf 15638241445)) (node (lf 3227913) (lf 140750642249750) (lf 3227913) (lf 3227913))) (node (node (lf 130303739125901) (lf 1117009268907638868) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 9371909846634584522782) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 1062957274601717828) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342667) (lf 8560226106682844512324) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1188989886728839172) (lf 95668451541038) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1116998272919437480) (lf 1135002773273673774) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 66526426882133) (lf 7896107283534492270646) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826975260759) (lf 882782497342062600) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1243039680132456452) (lf 138549405122684) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 2105537) (lf 963857192145567774) (lf 2105537) (lf 2105537)) (node (lf 53332555800657) (lf 747682759690207244) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872513900345000124) (lf 140753058463752) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 918833285130903604) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 918844285615964232) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 17181138966) (lf 7986798631) (lf 7986798631)) (node (lf 3277079) (lf 7231871364596804927524) (lf 3277079) (lf 3277079))) (node (node (lf 131403384938639) (lf 1144052852273938499) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074081079438) (lf 7822230227550390878248) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523735143) (lf 1044943975603830854) (lf 8523735143) (lf 8523735143)) (node (lf 3359067) (lf 8707800060372300988486) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 140751447720016) (lf 1138823)) (node (lf 16308936883) (lf 810734804009386014) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 9298275998224501112872) (lf 5839167571) (lf 5839167571)) (node (lf 860241) (lf 1098992668690514000) (lf 860241) (lf 860241))) (node (node (lf 112709673787525) (lf 136349106503747) (lf 112709673787525) (lf 112709673787525)) (node (lf 2056363) (lf 1144014370574942262) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 9150548947436481200212) (lf 2056413) (lf 2056413)) (node (lf 9372063017957968363734) (lf 891802890870751240) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10551960982613777399830) (lf 1134993975838007326) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 819749700650844204) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 1130511268139532302) (lf 1892581) (lf 1892581)) (node (lf 141304358969537) (lf 7231871352502177021966) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 22542605918217) (lf 918844280247222339) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328511995280900106) (lf 6346436652957855711262) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 136904835915977) (lf 1130511269750145062) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391797) (lf 1062939679261392932) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3539321) (lf 1108015258624950360) (lf 2483200005)) (node (lf 11437512784544503578662) (lf 918826692624613416) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134704470319301) (lf 9150404811357684154414) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329169461) (lf 1062977065811017832) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961448981879698046982) (lf 95667981148206) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16980091053) (lf 954875280852942924) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 137999849668616) (lf 6241820749) (lf 6241820749)) (node (lf 141303956300021) (lf 107758045659144) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1843393) (lf 1134999476013858856) (lf 1843393) (lf 1843393)) (node (lf 12027664485213765386246) (lf 1008901984512376878) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 90170355646484) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 129749620555796) (lf 3285391) (lf 3285391))) (node (node (lf 11745468587) (lf 963882483530252364) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 9150404802561591132190) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 140748629696550) (lf 15906726091) (lf 15906726091)) (node (lf 3260741) (lf 1062940778773020710) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617434119) (lf 10940022928) (lf 2617434119) (lf 2617434119)) (node (lf 16711606441) (lf 1116987275252531244) (lf 16711606441) (lf 16711606441)) (node (lf 103367511432038939215151126) (lf 9298122879135705120814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 140753327317100) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731956877) (lf 116559172567124) (lf 9731956877) (lf 9731956877)) (node (lf 12953575583) (lf 1144037460319125600) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 138004682096648) (lf 6376054815) (lf 6376054815)) (node (lf 2089211) (lf 1071971067906097160) (lf 2089211) (lf 2089211))) (node (node (lf 99517413531813) (lf 1135014320024813612) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259987013) (lf 1008906382558887990) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 17181925396) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 114355115524118) (lf 3178765) (lf 3178765))) (node (node (lf 1062952877763674276) (lf 1008923970718318659) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040730823) (lf 6715389554328785485864) (lf 16040730823) (lf 16040730823)) (node (lf 139104127590605) (lf 1098986071620747332) (lf 139104127590605) (lf 139104127590605)) (node (lf 3244369) (lf 1044942872669519940) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11476787339) (lf 107214598701110) (lf 11476787339) (lf 11476787339)) (node (lf 516123) (lf 900818891184865332) (lf 516123) (lf 516123)) (node (lf 53332287332425) (lf 9298167919530025418806) (lf 53332287332425) (lf 53332287332425)) (node (lf 113039213253971786519593014) (lf 882783596853706760) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 30238650327047) (lf 139648446742595) (lf 30238650327047) (lf 30238650327047)) (node (lf 614467) (lf 1144001177240715294) (lf 614467) (lf 614467)) (node (lf 1585320401457348688) (lf 936833944040112140) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902529086) (lf 1099009158747635720) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811084653856798556166) (lf 963877534721294388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 1135017067730141256) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 891802896575283236) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 8707610890496253411364) (lf 3440927) (lf 3440927))) (node (node (lf 1071961176664260750) (lf 94568470151212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 7822284270745919422504) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 1071965573368102982) (lf 140203773485231) (lf 140203773485231)) (node (lf 3318163) (lf 1062958370959065158) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 1153049061244076102) (lf 90117)) (node (lf 4362461225) (lf 109961632940104) (lf 4362461225) (lf 4362461225)) (node (lf 1513262256791060552) (lf 7822320299542938452008) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718383) (lf 1130538759688732742) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797121270128132100) (lf 109960827043907) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1548459) (lf 1116991673299042356) (lf 1548459) (lf 1548459)) (node (lf 12691900403601495457864) (lf 9150539929242110165056) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204444672231) (lf 140747017928712) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10256777044238822162438) (lf 819744752982736926) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1728707) (lf 864783497901375528) (lf 1728707) (lf 1728707)) (node (lf 15101305041) (lf 1130533258238197772) (lf 15101305041) (lf 15101305041)) (node (lf 141304358953151) (lf 738667310608580620) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 100616656707719) (lf 918839888039215168) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035271) (lf 1135019266753396812) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 90170356072484) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 7674737337554715590692) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3457393) (lf 9003074071839315427408) (lf 1335435)) (node (lf 1482805) (lf 954849992085504030) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 7084369473998944649260) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 138004279394392) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093893) (lf 139647641436227) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389140541) (lf 1008911879311720512) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 9372062999808240975958) (lf 1826971) (lf 1826971)) (node (lf 9372058511608756486326) (lf 1107975676205760520) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12953313437) (lf 783718705078321192) (lf 12953313437) (lf 12953313437)) (node (lf 125907571875973) (lf 963864888726962220) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 137998239465486) (lf 1925351) (lf 1925351)) (node (lf 1157564759124410560) (lf 936826793724870670) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 2751766537) (lf 1008916280780783688) (lf 2751766537) (lf 2751766537)) (node (lf 1663115) (lf 6641602572536254922782) (lf 1663115) (lf 1663115)) (node (lf 1117020816129425576) (lf 91269867700262) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522875) (lf 1153049058962374692) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 140753998102616) (lf 13221601413)) (node (lf 135801968418983) (lf 1134999474738790440) (lf 135801968418983) (lf 135801968418983)) (node (lf 134154714497220) (lf 9298023799943902789678) (lf 134154714497220) (lf 134154714497220)) (node (lf 139104664576213) (lf 1130537662458789992) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956875) (lf 100066498150454) (lf 9731956875) (lf 9731956875)) (node (lf 4362592303) (lf 1144026465202847820) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 114359611817992) (lf 16980386013) (lf 16980386013)) (node (lf 16712130793) (lf 140750642249736) (lf 16712130793) (lf 16712130793))) (node (node (lf 417827) (lf 878300894926897196) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 864790094971142196) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 108862053597204) (lf 7315693605) (lf 7315693605)) (node (lf 3416479) (lf 140753326931988) (lf 3416479) (lf 3416479))) (node (node (lf 1417261) (lf 1144026463994478659) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 9371810767442782191646) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501035) (lf 1130512371275055172) (lf 8389501035) (lf 8389501035)) (node (lf 3227975) (lf 8781713119864653971494) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 107212988088350) (lf 13356032135) (lf 13356032135)) (node (lf 1482921) (lf 864786795630952494) (lf 1482921) (lf 1482921)) (node (lf 122060220809414) (lf 9298113875234985246772) (lf 122060220809414) (lf 122060220809414)) (node (lf 9298262528114529304756) (lf 1130538762373087342) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1543675923) (lf 117660831678550) (lf 1543675923) (lf 1543675923)) (node (lf 12819226783) (lf 774706007795662878) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 17181138952) (lf 1827031) (lf 1827031)) (node (lf 14020088513050675216444) (lf 129749620555784) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229502117) (lf 900815593925050414) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745223) (lf 918839887569453120) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 108862053597206) (lf 7986815079) (lf 7986815079)) (node (lf 3211535) (lf 17180590102) (lf 3211535) (lf 3211535))) (node (node (lf 3154468903) (lf 1135024766928781398) (lf 3154468903) (lf 3154468903)) (node (lf 13624729743) (lf 9297933724652820332584) (lf 13624729743) (lf 13624729743)) (node (lf 1135037413930598572) (lf 140750642962500) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424599) (lf 9076861041537218084932) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 155659) (lf 3195235) (lf 1153055658313941062) (lf 155659)) (node (lf 368681) (lf 123155772473440) (lf 368681) (lf 368681)) (node (lf 15101206729) (lf 7822338313941447966760) (lf 15101206729) (lf 15101206729)) (node (lf 909421) (lf 138002668650576) (lf 909421) (lf 909421))) (node (node (lf 95117487743115) (lf 116561319952468) (lf 95117487743115) (lf 95117487743115)) (node (lf 1564843) (lf 900819990696493110) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 9298167925027583557696) (lf 761931) (lf 761931)) (node (lf 136905775308983) (lf 17180033032) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302683) (lf 918821190502998046) (lf 1302683) (lf 1302683)) (node (lf 46734412128261) (lf 963862689703706664) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 1130537656284774412) (lf 843877) (lf 843877)) (node (lf 9445881521099733975230) (lf 8707800028486463782924) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127005338427527) (lf 963877535526600768) (lf 127005338427527) (lf 127005338427527)) (node (lf 1044949476249747652) (lf 1135023664799907924) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 1130533259848810532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 8560226089090658467876) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3342709) (lf 9076897076931306881104) (lf 872488965)) (node (lf 11363716799950764785700) (lf 1134993977180651550) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 64327135158341) (lf 7822338316140471222316) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 138004682096728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7526974222789667537028) (lf 107212988186654) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953559221) (lf 918844284810657864) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 85221680726024) (lf 2056395) (lf 2056395)) (node (lf 66528440295513) (lf 936839987327189000) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1286289) (lf 864783498371137576) (lf 1286289) (lf 1286289)) (node (lf 8412670172896167502018) (lf 1144008873822109740) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 1071941932995690510) (lf 1990891) (lf 1990891)) (node (lf 1157563659344150720) (lf 8707908115977032499214) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 11342766245) (lf 1135017070347386952) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162573) (lf 7527046288075924013086) (lf 59928820162573) (lf 59928820162573)) (node (lf 1117020815994978472) (lf 1062940781927301158) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3440961) (lf 8781532975879558823974) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1153055660595642472) (lf 1006706695)) (node (lf 12282405033) (lf 819749699845537836) (lf 12282405033) (lf 12282405033)) (node (lf 48934106587159) (lf 7822338317239982850094) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028053) (lf 140754334580840) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11745239183) (lf 105564056289344) (lf 11745239183) (lf 11745239183)) (node (lf 4228309023) (lf 1144030863249358932) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 8255111176) (lf 16980353229) (lf 16980353229)) (node (lf 17249018089) (lf 1062958370958917640) (lf 17249018089) (lf 17249018089))) (node (node (lf 1466531) (lf 918841537910636588) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 1116991674104348724) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 16845045780) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 140748494503958) (lf 3383707) (lf 3383707))) (node (node (lf 7315234829) (lf 1008922871206674499) (lf 7315234829) (lf 7315234829)) (node (lf 8707854109071898132676) (lf 9150539910550412492830) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389501005) (lf 138001863344196) (lf 8389501005) (lf 8389501005)) (node (lf 3457353) (lf 8560181070686570725444) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205152082650513412) (lf 94567664214060) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16711688361) (lf 963865987433283630) (lf 16711688361) (lf 16711688361)) (node (lf 1108007568553951430) (lf 9150449851752004452406) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827109511255) (lf 140754334679156) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1243022085866012676) (lf 136350381867128) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 175926223028284) (lf 864778000343236638) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826975) (lf 137998104690700) (lf 1826975) (lf 1826975)) (node (lf 139104664527069) (lf 17180590088) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412490009117514285188) (lf 954858784151855150) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 1116998271174115392) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 138004279394326) (lf 7449927751) (lf 7449927751)) (node (lf 3195157) (lf 140753326931990) (lf 3195157) (lf 3195157))) (node (node (lf 25841409253391) (lf 1144037459110920259) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040845455) (lf 7895990182247599030312) (lf 16040845455) (lf 16040845455)) (node (lf 1135037413527748780) (lf 1130517868967493702) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3211609) (lf 1153056757691367492) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1071971067906162768) (lf 1204357)) (node (lf 3691421747) (lf 756691608480841758) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 9150539916047970631720) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315726417) (lf 1130533262801600592) (lf 7315726417) (lf 7315726417))) (node (node (lf 112711552835723) (lf 123154966773827) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466523) (lf 1008906381753581622) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 7896161336625625464904) (lf 1827037) (lf 1827037)) (node (lf 140204310323383) (lf 114354578178056) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14832607389) (lf 963877533244899358) (lf 14832607389) (lf 14832607389)) (node (lf 97926681079912863791333380) (lf 1144006674798854184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843843) (lf 738675560569667598) (lf 843843) (lf 843843)) (node (lf 141304359002337) (lf 1153049057351761932) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8486322024707295297670) (lf 1135012667535679552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1117015863360159840) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 140748495478820) (lf 7047028777) (lf 7047028777)) (node (lf 3309863) (lf 9076734923155465437220) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3342711) (lf 140753058463832) (lf 1409392645)) (node (lf 1098981675319574692) (lf 819747500822282280) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 64327135043605) (lf 7379517380278345973806) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 17181139032) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7527046286980976582788) (lf 94568469520428) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685058205) (lf 1117002668415320136) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 10402054152) (lf 6510321749) (lf 6510321749)) (node (lf 1693419988264583256) (lf 140748628738056) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 15101075613) (lf 954870334661230632) (lf 15101075613) (lf 15101075613)) (node (lf 8412670172895966150788) (lf 918829991964803118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1107970730014720014) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 140750642249748) (lf 3219847) (lf 3219847))) (node (node (lf 127554691580068) (lf 954875276826345539) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827885064449117683724) (lf 9297942726354516951070) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960523) (lf 1098969578946330662) (lf 7449960523) (lf 7449960523)) (node (lf 3178821) (lf 8560226090190170095654) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 3506559) (lf 1153056760375722092) (lf 1543626759)) (node (lf 1581239) (lf 954857688666898476) (lf 1581239) (lf 1581239)) (node (lf 65426781003799) (lf 7896161322331974303790) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461525) (lf 1130537662727225452) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222791) (lf 112161126056012) (lf 11745222791) (lf 11745222791)) (node (lf 8523341855) (lf 1144031962760986710) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 129752774836232) (lf 8523620447) (lf 8523620447)) (node (lf 1040507) (lf 114355115524104) (lf 1040507) (lf 1040507))) (node (node (lf 88255274378863047984037892) (lf 1008900880973979692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 918834390011314230) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 138004547862548) (lf 16443613413) (lf 16443613413)) (node (lf 3260681) (lf 936857579513495574) (lf 3260681) (lf 3260681))) (node (node (lf 130303739076749) (lf 1135023662652096579) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 9298167906335885885470) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 1130533261996294212) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391821) (lf 8707800059272789360708) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1006739467) (lf 107214061830190) (lf 1006739467) (lf 1006739467)) (node (lf 499763) (lf 1144009972528431150) (lf 499763) (lf 499763)) (node (lf 53332287348809) (lf 9150485880549023481910) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975260727) (lf 936825693675814920) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30238650327059) (lf 138548935098435) (lf 30238650327059) (lf 30238650327059)) (node (lf 1597507) (lf 1008893188419354654) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 882790748511567884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445872513899808129212) (lf 1099008059235991560) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 56628003282983) (lf 918841538447507508) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729259970569) (lf 954873082634993736) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 17181925398) (lf 6912794663) (lf 6912794663)) (node (lf 3326231) (lf 7674593222366639472676) (lf 3326231) (lf 3326231))) (node (node (lf 855780147877691534) (lf 1144052856904466556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1071978771065159822) (lf 9150395800859894513704) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8523735087) (lf 1130531063107223622) (lf 8523735087) (lf 8523735087)) (node (lf 3391835) (lf 9076734941847163109446) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 8707908152260916215888) (lf 1204359)) (node (lf 12282388627) (lf 819742003264143390) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 6715398563727063498796) (lf 14430150867) (lf 14430150867)) (node (lf 1657385143260479568) (lf 1130537660848177232) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 95118293082253) (lf 136352529252472) (lf 95118293082253) (lf 95118293082253)) (node (lf 2056347) (lf 900825488254632000) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 9371909876321398472788) (lf 1810587) (lf 1810587)) (node (lf 9372063017957968363702) (lf 936838887815544840) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551960982613777399822) (lf 1135014319085289502) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 864785696924631084) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 891797947900542990) (lf 1925349) (lf 1925349)) (node (lf 141304224751841) (lf 747675609374965774) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 57727112241189) (lf 918844288233209928) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679563) (lf 6420223629252828135454) (lf 1679563) (lf 1679563)) (node (lf 136904835899561) (lf 891803996086911014) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359031) (lf 1098968476817227812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 140753326932056) (lf 4630683653)) (node (lf 11437512784544503578646) (lf 954855489643642920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134705007206597) (lf 7379562416274619760686) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434528969722038816768052) (lf 1130533264412213352) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1215988393071165446) (lf 107214061928494) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 16980091037) (lf 963882480107700300) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 107762541953032) (lf 8389369941) (lf 8389369941)) (node (lf 136905775554793) (lf 1044942872669356040) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1008911880251736208) (lf 1144006675268616232) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12027736542807803314182) (lf 1116988375569465390) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 91269867290644) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 17180590100) (lf 3293443) (lf 3293443))) (node (node (lf 11611234443) (lf 1008918473160097859) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 9371765731446508404766) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 140754334040102) (lf 15906726059) (lf 15906726059)) (node (lf 3293509) (lf 1071947978161979430) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764917767) (lf 10470162499) (lf 4764917767) (lf 4764917767)) (node (lf 2039991) (lf 1135001673762045996) (lf 2039991) (lf 2039991)) (node (lf 103367511432038389123694614) (lf 9298276001523035996206) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298276040563618513108) (lf 140754334613612) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 114908697059469) (lf 116558702215235) (lf 114908697059469) (lf 114908697059469)) (node (lf 17114341567) (lf 1135043455203901560) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 134150821412872) (lf 8523603999) (lf 8523603999)) (node (lf 2056435) (lf 1098992666072973320) (lf 2056435) (lf 2056435))) (node (node (lf 95119098552453) (lf 1144008871808360492) (lf 95119098552453) (lf 95119098552453)) (node (lf 40136939708425) (lf 1116992773615976502) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 90170355646486) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 1107999865461932054) (lf 3195149) (lf 3195149))) (node (node (lf 1062944631225090188) (lf 1008923977362178134) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027382927) (lf 7084324435803647606824) (lf 14027382927) (lf 14027382927)) (node (lf 139104127590573) (lf 1130537660042870852) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391829) (lf 1062957271447437380) (lf 3391829) (lf 3391829)))) (node (node (node (lf 7453250302387237781643) (lf 105564056191040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1007679) (lf 918833289694380084) (lf 1007679) (lf 1007679)) (node (lf 66526963769429) (lf 7822320312737077985344) (lf 66526963769429) (lf 66526963769429)) (node (lf 113038991888536552793096246) (lf 891790796242665480) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 47830836371463) (lf 139651064234110) (lf 47830836371463) (lf 47830836371463)) (node (lf 680003) (lf 774711505353801768) (lf 680003) (lf 680003)) (node (lf 1585320401457315920) (lf 85221547114508) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902398014) (lf 140753461166088) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811120682653817520134) (lf 1008913530995081268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745161) (lf 1144024266984898632) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 1130512369127571492) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 9076545771971115532324) (lf 3490079) (lf 3490079))) (node (node (lf 1071961176664227982) (lf 95667981778990) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 7896071247040891846696) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 1130534361642156102) (lf 16040943791) (lf 16040943791)) (node (lf 3375457) (lf 1071965570348023878) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 9076861042636729712710) (lf 155653)) (node (lf 385065) (lf 112160656195660) (lf 385065) (lf 385065)) (node (lf 14027432137) (lf 7896107275837910876200) (lf 14027432137) (lf 14027432137)) (node (lf 1144045712696983726) (lf 140750777180230) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1207006484530044938) (lf 109964250185800) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1548443) (lf 1135006071808557108) (lf 1548443) (lf 1548443)) (node (lf 12691900407449987498056) (lf 9371900858127027437632) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204444672215) (lf 107756703088648) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10256777044239291965446) (lf 864780749256523806) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1613893) (lf 900812294920405032) (lf 1613893) (lf 1613893)) (node (lf 17248821469) (lf 1071941932861472780) (lf 17248821469) (lf 17248821469)) (node (lf 141304358887647) (lf 882782498684698636) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127004935774343) (lf 918839882200670272) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035269) (lf 1144026466008154188) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781959) (lf 1044925283906158628) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 891802892078989348) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3482023) (lf 9076861048134287851600) (lf 1597579)) (node (lf 64324987412517) (lf 963857191340261406) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309182611) (lf 7896071249239915102252) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 129752774836312) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552835717) (lf 139651064135806) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094074925) (lf 1116998270368809024) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 9372081019704308629600) (lf 1728715) (lf 1728715)) (node (lf 2039929) (lf 140748494503944) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 810740302842593320) (lf 1302673) (lf 1302673)) (node (lf 125908377247941) (lf 1008900885000749100) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 1044920335231418382) (lf 1990887) (lf 1990887)) (node (lf 9482770506747171569856) (lf 1062927584633487374) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 7046766629) (lf 1117002669690388552) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 6715389548831227346974) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 137999850078246) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3350935) (lf 9076861023945032040484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3441021) (lf 8781713156148537688168) (lf 13221798021)) (node (lf 135802505322663) (lf 1144006673993547816) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364932) (lf 9371810776238875213870) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576181) (lf 1108013062084804712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96216999387271) (lf 100066027659318) (lf 96216999387271) (lf 96216999387271)) (node (lf 4362592287) (lf 1008922874427998292) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 138002668584968) (lf 14832804045) (lf 14832804045)) (node (lf 141303956283625) (lf 936857579513495560) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351843) (lf 864785697394393132) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 918833290499686452) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 138001997414420) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 747687700647411734) (lf 3449251) (lf 3449251))) (node (node (lf 3020251173) (lf 1144026468625399884) (lf 3020251173) (lf 3020251173)) (node (lf 130306960629957) (lf 9298077834343338311710) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 936856485035114564) (lf 68726792478797) (lf 68726792478797)) (node (lf 3260743) (lf 9076861025044543668262) (lf 3260743) (lf 3260743)))) (node (node (node (lf 108862792384647) (lf 92369916657704) (lf 108862792384647) (lf 108862792384647)) (node (lf 16711590057) (lf 900815592649981998) (lf 16711590057) (lf 16711590057)) (node (lf 135254830145746) (lf 9372080995515052818484) (lf 135254830145746) (lf 135254830145746)) (node (lf 9298276040562678857908) (lf 140753461534830) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14161436819) (lf 123156242333792) (lf 14161436819) (lf 14161436819)) (node (lf 17114325167) (lf 783713207050420254) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 17181925384) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050138345532) (lf 130849266401288) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125905692565637) (lf 900815587818102830) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 954868684588482624) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 114359611818006) (lf 7047274567) (lf 7047274567)) (node (lf 3244303) (lf 1062977062656868374) (lf 3244303) (lf 3244303))) (node (node (lf 3154436111) (lf 1144031966183538774) (lf 3154436111) (lf 3154436111)) (node (lf 16040681615) (lf 9371720700947792756776) (lf 16040681615) (lf 16040681615)) (node (lf 1067481769849749676) (lf 140750642700356) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3490135) (lf 1153051260133146692) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 1153056757825585222) (lf 77978150488493595035746308)) (node (lf 532525) (lf 136349912006776) (lf 532525) (lf 532525)) (node (lf 14027399313) (lf 9150503887250951602216) (lf 14027399313) (lf 14027399313)) (node (lf 7449944145) (lf 1044949473161969744) (lf 7449944145) (lf 7449944145))) (node (node (lf 112709673787531) (lf 117657408553027) (lf 112709673787531) (lf 112709673787531)) (node (lf 1564827) (lf 918834389206007862) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 9371954901322555981888) (lf 1007709) (lf 1007709)) (node (lf 140204310421719) (lf 90162369576968) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269907) (lf 918841536971112478) (lf 1269907) (lf 1269907)) (node (lf 55530505150469) (lf 1008898685977493544) (lf 55530505150469) (lf 55530505150469)) (node (lf 942181) (lf 1107970729880502284) (lf 942181) (lf 942181)) (node (lf 9445881521099197104318) (lf 1062926485121859596) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486322024707362447522) (lf 1008911880586788928) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127556839325892) (lf 1117010365802020950) (lf 127556839325892) (lf 127556839325892)) (node (lf 1908841) (lf 1071946881670430756) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 8707800041680603316260) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3162487) (lf 1153055658985029712) (lf 1409359877)) (node (lf 12148170917) (lf 1144001176435408926) (lf 12148170917) (lf 12148170917)) (node (lf 64327403610181) (lf 9150548925446248644652) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 138005084799064) (lf 2007157) (lf 2007157))) (node (node (lf 7527046280383705464964) (lf 92369916756008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953559213) (lf 954873081829687368) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 137998238859272) (lf 1663131) (lf 1663131)) (node (lf 66528306077785) (lf 91265370996744) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1581213) (lf 900827139132686376) (lf 1581213) (lf 1581213)) (node (lf 7822338331541218279556) (lf 810743600907714606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 1130534357884059662) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 9076861011850404134926) (lf 3162371) (lf 3162371))) (node (node (lf 128104447402149) (lf 1144024267454660680) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 9371720695450234617886) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1130533259983028262) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 1153029267886997542) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1153056760107286632) (lf 1543577607)) (node (lf 1499317) (lf 864785696119324716) (lf 1499317) (lf 1499317)) (node (lf 65426915254343) (lf 8265060175009817395246) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028021) (lf 1071986464089030764) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10671480971) (lf 105563585798208) (lf 10671480971) (lf 10671480971)) (node (lf 8523341879) (lf 1008923973939626070) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 16845045768) (lf 14832738461) (lf 14832738461)) (node (lf 1153058410315284712) (lf 1071965570347876360) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1351717) (lf 954857689941966892) (lf 1351717) (lf 1351717)) (node (lf 14430036103) (lf 1135006072613863476) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 127553751547924) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 891803990382395414) (lf 3178761) (lf 3178761))) (node (node (lf 59926403915789) (lf 1008922877850550356) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 9371900839435329765406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389500973) (lf 1044942876092203076) (lf 8389500973) (lf 8389500973)) (node (lf 3244363) (lf 1153030369411907652) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205152082650513412) (lf 107213927612460) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2040001) (lf 1008901983707070510) (lf 2040001) (lf 2040001)) (node (lf 53332287348821) (lf 9298023804341949300790) (lf 53332287348821) (lf 53332287348821)) (node (lf 69827109511223) (lf 140753998405750) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1243039680132456466) (lf 136349911810115) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1581247) (lf 900806797362266142) (lf 1581247) (lf 1581247)) (node (lf 17114587295) (lf 738675560435449868) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513900345131228) (lf 1062977062656868360) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526037914533249156) (lf 1008901980485607470) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 1135012669683630144) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 129752774836246) (lf 7449927719) (lf 7449927719)) (node (lf 3277077) (lf 140753461166102) (lf 3277077) (lf 3277077))) (node (node (lf 61026049777679) (lf 1135043453861691459) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065159878) (lf 9150368779262130241576) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1957999) (lf 108862053744710) (lf 1957999) (lf 1957999)) (node (lf 3277145) (lf 936857580050448454) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1098992666073038928) (lf 1335429)) (node (lf 12282405043) (lf 774706006990356510) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229187940496) (lf 9298113868637915480104) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 893033) (lf 1071971070926241872) (lf 893033) (lf 893033))) (node (node (lf 86321394720901) (lf 123158389719136) (lf 86321394720901) (lf 86321394720901)) (node (lf 2056371) (lf 1116992772810670134) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 9372062992111659581512) (lf 1810643) (lf 1810643)) (node (lf 140204310192311) (lf 129749620015112) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 990895282651873420) (lf 1116979577060089886) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97926681115941660810297348) (lf 783720903631814700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843811) (lf 747682759824424974) (lf 843811) (lf 843811)) (node (lf 141304359002305) (lf 9076861010750892507148) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1384489) (lf 1135014321366990912) (lf 1384489) (lf 1384489)) (node (lf 7181279307) (lf 1144037461124431968) (lf 7181279307) (lf 7181279307)) (node (lf 66527500509225) (lf 140754334023716) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 1153035864822644772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 1071986461069115480) (lf 2483134469)) (node (lf 1499191) (lf 864783497096069160) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 7527091332868290822190) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867061) (lf 17180876888) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171471) (lf 107213927710764) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 1135017066924834888) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 90170355646472) (lf 6510321741) (lf 6510321741)) (node (lf 1693419988264484952) (lf 891820483057057800) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1581201) (lf 963877533915988008) (lf 1581201) (lf 1581201)) (node (lf 1630279) (lf 954858788983832622) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 140747891392526) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 140750776483860) (lf 3227907) (lf 3227907))) (node (node (lf 1400875) (lf 954875284275494988) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 7527082316872943042590) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261412394) (lf 1107976778201088038) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3195205) (lf 1153035864956862502) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 3539327) (lf 1153056760912593012) (lf 2617368583)) (node (lf 16711688375) (lf 963864887921655852) (lf 16711688375) (lf 16711688375)) (node (lf 65426780905495) (lf 9150539919346505515054) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 1108015261108060268) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745353871) (lf 112160655638595) (lf 11745353871) (lf 11745353871)) (node (lf 12953575607) (lf 1117015862554853472) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 138004547862536) (lf 6510338079) (lf 6510338079)) (node (lf 1007723) (lf 1044949469739221000) (lf 1007723) (lf 1007723))) (node (node (lf 88255274414891845003001860) (lf 1116987276527599660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 954863187030343734) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 130852286480404) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 1098987168514752534) (lf 3293449) (lf 3293449))) (node (node (lf 130304812884109) (lf 1144030862041055299) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 9372062969021915398174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 1071964473856475204) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457357) (lf 8781587035567761784900) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2885804043) (lf 98966986424372) (lf 2885804043) (lf 2885804043)) (node (lf 499739) (lf 819754097892048948) (lf 499739) (lf 499739)) (node (lf 66526963769431) (lf 9150539923744552026166) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826975162455) (lf 1062926485121237000) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47830836371475) (lf 138551552606332) (lf 47830836371475) (lf 47830836371475)) (node (lf 565315) (lf 1116979579476443166) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 891797947766325260) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 1108015258624950280) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88858040197222780681601030) (lf 954862087988478004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333810761) (lf 1008916278163537992) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563847118569510) (lf 747687708499165220) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359007) (lf 747687704002871332) (lf 3359007) (lf 3359007))) (node (node (lf 1071961176664260774) (lf 86871888756766) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1071978771065127054) (lf 9297969753449839362088) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13503584176538450182190) (lf 1062958374113345606) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3490139) (lf 1153035867104346182) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 8781695128555888640080) (lf 1335431)) (node (lf 16308953267) (lf 864777999537930270) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 7822203208151649861676) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 1130538760359821392) (lf 7986913395) (lf 7986913395))) (node (node (lf 112710479126669) (lf 138549405024380) (lf 112710479126669) (lf 112710479126669)) (node (lf 9224227824150015983770) (lf 918839886764146752) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 9298276022413756923988) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968232630) (lf 90165859352584) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 999903581552459918) (lf 1144001175226966046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 112713432342661) (lf 900814493943660588) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 1130512367651176462) (lf 1990885) (lf 1990885)) (node (lf 141304224751809) (lf 7674728318260832927758) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 2751782921) (lf 954873085252239432) (lf 2751782921) (lf 2751782921)) (node (lf 15772262603) (lf 7084306415907579953182) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 1130512369261789222) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424567) (lf 140748494929956) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 140753461166168) (lf 4630814725)) (node (lf 12282388647) (lf 963862688898400296) (lf 12282388647) (lf 12282388647)) (node (lf 1098999269653364932) (lf 7527136368864564609070) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028083) (lf 1071984265065775208) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1215997189164187654) (lf 98966986522676) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9298023808193998979228) (lf 1008918476381487180) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369933) (lf 138001863180296) (lf 8389369933) (lf 8389369933)) (node (lf 16712130805) (lf 1062957271447273480) (lf 16712130805) (lf 16712130805))) (node (node (lf 303139) (lf 783720904101576748) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 1135002774078980142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 137999849668628) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 1062977062656868372) (lf 3326211) (lf 3326211))) (node (node (lf 15772000427) (lf 1008918479804039244) (lf 15772000427) (lf 15772000427)) (node (lf 112713566560397) (lf 7379562407478526738462) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 891820483057057819) (lf 16040943819) (lf 16040943819)) (node (lf 3342661) (lf 140748629147686) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 13087506576) (lf 4765048839) (lf 4765048839)) (node (lf 12953493673) (lf 1144008873016803372) (lf 12953493673) (lf 12953493673)) (node (lf 135804116164807) (lf 9372062977818008420398) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513076) (lf 1099009161364930670) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14026940559) (lf 116561320050772) (lf 14026940559) (lf 14026940559)) (node (lf 12819292335) (lf 1144050654458658936) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 138005084798984) (lf 15101321431) (lf 15101321431)) (node (lf 2056427) (lf 1107999865461932040) (lf 2056427) (lf 2056427))) (node (node (lf 125905692598437) (lf 1144021519279570988) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852103) (lf 1135007172125491254) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 91269867290646) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 140751447654422) (lf 3244301) (lf 3244301))) (node (node (lf 1062952877763674252) (lf 1117010363385823299) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040845521) (lf 7379472340983537303592) (lf 16040845521) (lf 16040845521)) (node (lf 130307497500845) (lf 1107993270875504708) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424597) (lf 140750642413636) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155085) (lf 105562780491840) (lf 1155085) (lf 1155085)) (node (lf 94905178124558540946620442) (lf 954862086713409588) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 66526426865737) (lf 9150485886046581620800) (lf 66526426865737) (lf 66526426865737)) (node (lf 140204444672243) (lf 78071231266824) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 47832447049751) (lf 878294296917508126) (lf 47832447049751) (lf 47832447049751)) (node (lf 1614019) (lf 783718704608559144) (lf 1614019) (lf 1614019)) (node (lf 1585320401323098192) (lf 1044920335097200652) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 14093884496544365527102) (lf 140753863868424) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120685952352403462) (lf 900827140072210486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135754527527676485877828) (lf 954875281658249292) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257831) (lf 936838892849070116) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 1153012775078117412) (lf 3522847) (lf 3522847))) (node (node (lf 8781505959233624260750) (lf 98966516662324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448841) (lf 9150449844055423057960) (lf 5436448841) (lf 5436448841)) (node (lf 17114718439) (lf 1098987171132375110) (lf 17114718439) (lf 17114718439)) (node (lf 3408225) (lf 1098987168514900038) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 1153051260267364422) (lf 90119)) (node (lf 532527) (lf 116558702706772) (lf 532527) (lf 532527)) (node (lf 15101206733) (lf 9150485872852442087464) (lf 15101206733) (lf 15101206733)) (node (lf 7449976937) (lf 140754334302278) (lf 7449976937) (lf 7449976937))) (node (node (lf 1207006484530044932) (lf 112159850332227) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 2056381) (lf 1144013271063314484) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 9150548936441364922432) (lf 778333) (lf 778333)) (node (lf 140204444672183) (lf 114354578161672) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 253979) (lf 864777994370547742) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 918826693429919784) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 1130534357749841932) (lf 17248821457) (lf 17248821457)) (node (lf 9445881521099734106334) (lf 936825694213242892) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100617059360903) (lf 954868679756505152) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044949476249747652) (lf 963886878959517780) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 1130531060825522212) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 1153030367264423972) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3195253) (lf 1153051260938453072) (lf 7158066364012550996100)) (node (lf 64324987412501) (lf 1008893187614048286) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 7527172396562072010796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 138004547862616) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552966797) (lf 89620802142238) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107765) (lf 1135012668878323776) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 17181925403) (lf 2056403) (lf 2056403)) (node (lf 66528440393833) (lf 882796790993436680) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1581215) (lf 819747494782369827) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 1116987276057837612) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 1130531059349127182) (lf 1892547) (lf 1892547)) (node (lf 1157564759124213952) (lf 1071934784022446094) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 57727112224777) (lf 1117002671837872200) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 7084324430306089467934) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150634525732254580904) (lf 1044926383417786406) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3375425) (lf 7674728331454972461094) (lf 3375425) (lf 3375425)))) (node (node (node (lf 107763146522757) (lf 3506557) (lf 9003074085033454960744) (lf 107763146522757)) (node (lf 1107989974220161190) (lf 783720902826508332) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134155184283844) (lf 7822320302841473335342) (lf 134155184283844) (lf 134155184283844)) (node (lf 134706483601589) (lf 1130538761970434152) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9731956871) (lf 107214598799414) (lf 9731956871) (lf 9731956871)) (node (lf 8523358271) (lf 1117009265485086804) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 5905801224) (lf 16980353237) (lf 16980353237)) (node (lf 17249018101) (lf 108857557303304) (lf 17249018101) (lf 17249018101))) (node (node (lf 1368227) (lf 900827139401121836) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 963869286773473332) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 114359611818004) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 936838887815544854) (lf 3482023) (lf 3482023))) (node (node (lf 3020201997) (lf 963886874261880899) (lf 3020201997) (lf 3020201997)) (node (lf 121509793800333) (lf 7896161313535881281566) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501029) (lf 1130517868833275972) (lf 8389501029) (lf 8389501029)) (node (lf 3293511) (lf 7674737355146901635140) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188972292462395396) (lf 107213659177000) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 2039989) (lf 918829991159496750) (lf 2039989) (lf 2039989)) (node (lf 135254360342726) (lf 7822284278442500816950) (lf 135254360342726) (lf 135254360342726)) (node (lf 2023543) (lf 140754334629998) (lf 2023543) (lf 2023543))) (node (node (lf 115460667555987) (lf 123155772080195) (lf 115460667555987) (lf 115460667555987)) (node (lf 17114325151) (lf 810734804814692382) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 698136016963354636) (lf 14967038111) (lf 14967038111)) (node (lf 141304224719085) (lf 134148203937800) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6641602578041397330052) (lf 900827139535339566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 963875883843240000) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 16845045782) (lf 7047274535) (lf 7047274535)) (node (lf 3293455) (lf 140753058463766) (lf 3293455) (lf 3293455))) (node (node (lf 7449468967) (lf 1135030259721961539) (lf 7449468967) (lf 7449468967)) (node (lf 14966907023) (lf 6715398561528040243240) (lf 14966907023) (lf 14966907023)) (node (lf 1135037413930401964) (lf 140754334285892) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3539287) (lf 1153052359644790852) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1044949469739286608) (lf 1106053)) (node (lf 532521) (lf 138548935262332) (lf 532521) (lf 532521)) (node (lf 15101206673) (lf 9298077839840896450600) (lf 15101206673) (lf 15101206673)) (node (lf 909417) (lf 1130531063778312272) (lf 909417) (lf 909417))) (node (node (lf 95118293049483) (lf 117660831580246) (lf 95118293049483) (lf 95118293049483)) (node (lf 2056383) (lf 954863186225037366) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 9372062987713613070400) (lf 680011) (lf 680011)) (node (lf 140204310421687) (lf 91262015422472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269899) (lf 954849988058832926) (lf 1269899) (lf 1269899)) (node (lf 97926681115943860034904130) (lf 1116985077034582056) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 827459) (lf 140747891376140) (lf 827459) (lf 827459)) (node (lf 9408965512754617893054) (lf 140746884317196) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486285992611741450374) (lf 1008911876090257472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127557309112518) (lf 1135024764311535702) (lf 127557309112518) (lf 127557309112518)) (node (lf 8121032777) (lf 1098968479434702884) (lf 8121032777) (lf 8121032777)) (node (lf 3227943) (lf 8781587017975575740452) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 1062977062656868440) (lf 2483101701)) (node (lf 12685058213) (lf 774711504548495400) (lf 12685058213) (lf 12685058213)) (node (lf 48933972254741) (lf 7527082325669036064814) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306159701) (lf 135250333057112) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7527046286980976582794) (lf 107213659275304) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16980123837) (lf 963880281084444744) (lf 16980123837) (lf 16980123837)) (node (lf 9224371956932425629850) (lf 10402037768) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164312) (lf 1044926379994693640) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1843357) (lf 918826688060915747) (lf 1843357) (lf 1843357)) (node (lf 8412634141899923931268) (lf 819750800162471982) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1098963530759962638) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 936838887815544852) (lf 3187075) (lf 3187075))) (node (node (lf 15637749927) (lf 1144024264971190339) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 7084333437505344225310) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 1071947981182058534) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 891803991590617126) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 9076870070726705397868) (lf 2617319431)) (node (lf 16711606453) (lf 900814493138354220) (lf 16711606453) (lf 16711606453)) (node (lf 48934106488855) (lf 9150503890549486485550) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641205973) (lf 1130534364192292972) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222795) (lf 109961632350275) (lf 11745222795) (lf 11745222795)) (node (lf 4228243487) (lf 1117010364996714582) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 127553751547912) (lf 16980353181) (lf 16980353181)) (node (lf 2056315) (lf 1107994367903711240) (lf 2056315) (lf 2056315))) (node (node (lf 29140078370853) (lf 954870334929666092) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777927) (lf 1144013271868620852) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 138004279394324) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 140748628738070) (lf 3211529) (lf 3211529))) (node (node (lf 95119232770189) (lf 1117009263874179139) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 9150548917749667250206) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 1130531062973005892) (lf 7315497005) (lf 7315497005)) (node (lf 3293515) (lf 936856480538820676) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1188989886728839174) (lf 95667175669795) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 2039977) (lf 1116988374764159022) (lf 2039977) (lf 2039977)) (node (lf 48934106603593) (lf 9371810780636921724982) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440148023) (lf 140754334695542) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10182981059645083369476) (lf 136352529350776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1581245) (lf 918821195871780894) (lf 1581245) (lf 1581245)) (node (lf 1843297) (lf 1130493675819008012) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131196) (lf 1071984262045827080) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412526040113556504708) (lf 1135002771931029550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 1144019868938387520) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 130852286480406) (lf 7986798663) (lf 7986798663)) (node (lf 3162391) (lf 1108019656671526934) (lf 3162391) (lf 3162391))) (node (node (lf 131403384971431) (lf 1144050653250650179) (lf 131403384971431) (lf 131403384971431)) (node (lf 999913480043151502) (lf 9297942731852075089960) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 8523735147) (lf 138001997561926) (lf 8523735147) (lf 8523735147)) (node (lf 3342681) (lf 8560226107782356140102) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1107999865461997648) (lf 1597573)) (node (lf 12148170899) (lf 783713206245113886) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 9150548923247225389096) (lf 1728595) (lf 1728595)) (node (lf 893009) (lf 1130534362313244752) (lf 893009) (lf 893009))) (node (node (lf 95117487743109) (lf 136350381768824) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400987) (lf 1135007171320184886) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 9150539935839179931724) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 17180049416) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302559) (lf 1116999920575774750) (lf 1302559) (lf 1302559)) (node (lf 97926681115943859833552900) (lf 810742501396086828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 882790748645785614) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358969569) (lf 7674584203072756809742) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 2751782949) (lf 1144019866924638272) (lf 2751782949) (lf 2751782949)) (node (lf 5167996939) (lf 1144052854287220860) (lf 5167996939) (lf 5167996939)) (node (lf 108807751456828358694338600) (lf 882796796832153638) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195179) (lf 1044925280483475492) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1099008059235991640) (lf 4630618117)) (node (lf 65424633159703) (lf 900812294115098664) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762089264516544363790356) (lf 7896026214343152943150) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528305913909) (lf 17181925464) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 25840603750411) (lf 95668451639342) (lf 25840603750411) (lf 25840603750411)) (node (lf 12684992669) (lf 1144024266179592264) (lf 12684992669) (lf 12684992669)) (node (lf 8389402717) (lf 91269867290632) (lf 8389402717) (lf 8389402717)) (node (lf 1693419988130267224) (lf 936856480001851400) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1843345) (lf 1008898686447255592) (lf 1843345) (lf 1843345)) (node (lf 12027736550504451858498) (lf 963865988238589998) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876069) (lf 140754333843470) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 1107999865461932052) (lf 3260675) (lf 3260675))) (node (node (lf 90068884478223274941366282) (lf 963882476215304259) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 9297969747952281223198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1130538757541249062) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 1044926379995103270) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 117660831105059) (lf 4764852231) (lf 4764852231)) (node (lf 1499305) (lf 1008900884195442732) (lf 1499305) (lf 1499305)) (node (lf 103367511432038939215151174) (lf 9150548926545760272430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104664330421) (lf 1130538762238869612) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6420178585566483398790) (lf 112163273539660) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953575599) (lf 1135030261064368224) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 130852286480392) (lf 8523604055) (lf 8523604055)) (node (lf 2072827) (lf 1062963868517138440) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044026257412) (lf 1135001675037114412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964805) (lf 963870386285101110) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 138005084798996) (lf 15906676901) (lf 15906676901)) (node (lf 3326217) (lf 140750776483862) (lf 3326217) (lf 3326217))) (node (node (lf 846771849111306380) (lf 1144030866671910996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027415751) (lf 6420241649148895789096) (lf 14027415751) (lf 14027415751)) (node (lf 130307900154029) (lf 1130534361507938372) (lf 130307900154029) (lf 130307900154029)) (node (lf 3490125) (lf 1153035866970128452) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597722763) (lf 98965710725172) (lf 9597722763) (lf 9597722763)) (node (lf 1007677) (lf 864790094165835828) (lf 1007677) (lf 1007677)) (node (lf 66526426882121) (lf 9298113876334496874550) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975031351) (lf 140746883694600) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832446984211) (lf 139648916750462) (lf 47832446984211) (lf 47832446984211)) (node (lf 581699) (lf 1134993977985957918) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 1130512367516958732) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 140753326931976) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952419553314) (lf 954862082686738484) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933703852041) (lf 1117002669220626504) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040927463) (lf 882795697320525860) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 8560036937906308562980) (lf 3408159) (lf 3408159))) (node (node (lf 1071952929991475342) (lf 92369446895656) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071978770662473870) (lf 7084369471799921393704) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718443) (lf 1130533262130511942) (lf 17114718443) (lf 17114718443)) (node (lf 3539291) (lf 1044943972181147718) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1153049061915164752) (lf 1597575)) (node (lf 16308920467) (lf 900806796556959774) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 9150368781461153497132) (lf 14295916691) (lf 14295916691)) (node (lf 16577896691) (lf 140754334384208) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552868493) (lf 138548129792067) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362575925) (lf 954868683783176256) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 9372062998708729348180) (lf 1827019) (lf 1827019)) (node (lf 9150697582724241866934) (lf 1044925280483049480) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1302685) (lf 1144021518340046878) (lf 1302685) (lf 1302685)) (node (lf 125908377215173) (lf 918828892453175340) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 936833944174329870) (lf 1876163) (lf 1876163)) (node (lf 141303956119745) (lf 1153029266276384782) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 7046766631) (lf 963880282359513160) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 9371702681051725103134) (lf 13758980235) (lf 13758980235)) (node (lf 136904835670185) (lf 936839992360697894) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359035) (lf 8707908128071660404772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 78582687194285503361908741) (lf 3375485) (lf 1108019656671527000) (lf 78582687194285503361908741)) (node (lf 12819292327) (lf 1008898685172187176) (lf 12819292327) (lf 12819292327)) (node (lf 120960574963908) (lf 7822284274044454305838) (lf 120960574963908) (lf 120960574963908)) (node (lf 136905641320661) (lf 1130534363923857512) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1215997190170861574) (lf 98966516031540) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1564735) (lf 1117004867438575692) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 108862053597192) (lf 15101305045) (lf 15101305045)) (node (lf 141303956300009) (lf 1098986069003108360) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 319523) (lf 878297596391964716) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 1144009973333737518) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 107762541953044) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 140753058463764) (lf 3350935) (lf 3350935))) (node (node (lf 11745452171) (lf 1135019264605519939) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 7822284265248361283614) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 891820488761327684) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 8707908129171172032550) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208351879) (lf 89620802043934) (lf 11208351879) (lf 11208351879)) (node (lf 1581237) (lf 810743600102408238) (lf 1581237) (lf 1581237)) (node (lf 135804653068487) (lf 9297978767246163886132) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298276040563618382004) (lf 1130537662861443182) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14026940557) (lf 117658684194902) (lf 14026940557) (lf 14026940557)) (node (lf 12819292319) (lf 1144052853481914492) (lf 12819292319) (lf 12819292319)) (node (lf 1843423) (lf 135250333057032) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 140751447654408) (lf 2072701) (lf 2072701))) (node (node (lf 125906229469349) (lf 864786796906020910) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874311) (lf 1144014371380248630) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 107762541953046) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 134148203937814) (lf 3326221) (lf 3326221))) (node (node (lf 1062952877763625100) (lf 1117010368419266646) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040730767) (lf 7527046293573482151976) (lf 16040730767) (lf 16040730767)) (node (lf 139104127393965) (lf 1130538759554515012) (lf 139104127393965) (lf 139104127393965)) (node (lf 3473749) (lf 8707908145663846449220) (lf 3473749) (lf 3473749)))) (node (node (node (lf 42334217674757) (lf 107215269789760) (lf 42334217674757) (lf 42334217674757)) (node (lf 1564861) (lf 963869285968166964) (lf 1564861) (lf 1564861)) (node (lf 66526963769417) (lf 7822338327135587500096) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775538391) (lf 1062927584632881160) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10256777031044682629126) (lf 878296495940796446) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1630403) (lf 810740302372831272) (lf 1630403) (lf 1630403)) (node (lf 15101321425) (lf 1130531059214909452) (lf 15101321425) (lf 15101321425)) (node (lf 115457101795695841518534718) (lf 140753998102536) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100617059377319) (lf 1008913531129298998) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614661) (lf 963882480913006668) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 936838890701586468) (lf 16577847527) (lf 16577847527)) (node (lf 3178789) (lf 7674728330355460833316) (lf 3178789) (lf 3178789))) (node (node (lf 4362461229) (lf 100066028290102) (lf 4362461229) (lf 4362461229)) (node (lf 6510223437) (lf 9371810772940340330536) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452463) (lf 1130537660177088582) (lf 140203773452463) (lf 140203773452463)) (node (lf 3440993) (lf 1107994367903858758) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p33647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa478b50678a9646b20e8c5b70bc901c68d891810dce07540e8915f20ce0a72000c06f000201c28dbc3810b4146d61208190a3670bd40188314a363460437381b920ee17aa8d7c1c30bc946b60d785a2a2fb45f42f051a78c3e1b9c32d43399f160ce47c491a71ee6013c03791a50e9e20f43da90d7a35a15ec86b51ad870246b47bf51a982f246a40f38f8ea1af46b486b8f7ea35b0bd401891ab862a10bc79751a987d2079478b51a79f1215ec0a381af1e8e06440268235048201bc7c9874d08a220ec3b7810301c63cba8d2c6cb1f29468e26d90e2a21344243da51a1806245ea8cfc13f0ae208dc0bd519d827e15cc0bd519b83ca05e28ccc05100de465e3ab87a50f92446a60bc25b182d0ce619c8f46a32b0bdc2b7844d06790ce67c180511f1201bc3ab87a50f920bdc2278338a3271d3403651918d823e528c7c7f90f2546362958604a31714e42cb5185a30a165a8c4c597230f44648c2d0ff1029460e0f38178a3031b9c8bfc5e322fb14ac32d517b85ea15142168314a2f31d5c8bbc7a50f9244628bac2f7067111a617b87c50671119e233849d08d145ce20d8464a2e3187c2ac8534a2d710bc18a450d8a1a0dec7c4506985fa41a2286c82d0ede158c8b5867b0a1a165c40c87f90eaa45be0268103000a01b28b6c03100d945ae2288f88a2bb08dc8ae4f01805e00ac78051698ade115419e5167a296014440c916580da458e3fc8754a2c3153436485a6a2bf196c10c85eaa2bb04fc8ad478f8f1e1d964178764a2b7159c02c817aa2b3187c35e869ea2af1e448aac8210ee1454e271834108c14276031909ca2a3139c232514f89921102854c2e5215145361c290d78a9e1682332c68721ad059e0a2804102cd197e1cd83ee8bd7199428e865e8bcf17ac28d85e6a29715942cb51498aba05ba8a3c0770151451630f85590cb9450e16f82e3032545062998026a27f146428d8604a27b404c8078607202144ee3d2881aa2731554845513790761efc88c4153827a00d40e68152a26b01dc06b513380ee02b2350c6d90dae1c9234ec69d0a4a1a82898c147225f161c0c9512d85ae42ba3d1c85504fa1ec43d1512b847621443cec8370f3944a62bf87010d35449e2318698a24b043c08480aaa247107431548278f8220f441341bb829206ec01351218e02181288fc051220d447600e8534a23715cc88cc2f70675445e17b805d067920a63c288211051085610a829ca22b0a1414b81d6a227051c2c18534a2231ebc3a6510f89be0fba886d10d150a18cc53e510d8c6a18dc564510b80d61e063c09109907a1d3a883c2f70676441603591038f7e20ec3a64845837207ca3eec435108a20dc3ee51018c06035c1f748418a6a1b6c31284ae906b15dc2d1474390821d0c3fe84f68e8b1d1441a431385ea0c4a87fc83b0f7d43f624d84ad079943ee09e81528dc31b4437046218db6188287cc2f50a7a0dac18946218c4212ba87bc53d06de165a03cc1b900f2035a87ac6570de143ce273811c816713b4173870c815f02bc00880b2a1e3131418c83cca1df1b6427286950e15174632986430a69122e15485d10dc90ede40188050f590ece1d9848b076d43b6259847909e543ae36b84c70c961bd2874c2db0e19116622c87e38fc61de2379c4cb0de5439e1d086dd09d217dc386828b0b7d1cce36b86f10de6187c2a985348e6300343998730a1cb1b6433e870b093a18aa871c4f90dfa438642587faa1bf0b9438750dd8a9e0caa86dc551035a169286cc53f02a5435e1708708887710e421d84aea1ab13bc09d50d38cf614342cb50d1843a0a72867c4c507a11fb617f83830af60d4239cc7390fda120a387c6d90e1d431e17e90c6a19b0bf40a28045004d432e20d84aea193149c28c90c78666101419850c5898a12ba3b5c83d0ed5207e40a883b103d0aae155813aa18734b469584aea1831574022832e8f771fe43dd47eb8fd61e2641e87808e7f1cfc3c4407b821e01ea85fc8210fd942d60a390b4a17b13041cd8407079942e61ed90b8a16b06442be858907191dd685a8774a17717b40fc474b8eea1d2c3fd84f8a1730f640fc50b7828e064a85ac84d0ff542ce295865ca1630354857c1b903f142b6262843ea157426c27c50a98db213a4301870ca14f051c2c48192a14b1edc3aec82f0eb91db6410876ca14713041e650a18dae1bca84fc83d0f6942762c481908fc321343f0509ba0c61ff23f2c8050fc91f8e3a287e2a127424c5e1812d15f1424e0939092a1331eec3fc8786a12f132c1e9509589061ed441e87eaa127047c5b75091837241da384c6d90e11423e3da883d102d423631a82a70dc5422e2db85e2a11306e40fa50878af21682842c54d0cba14942d045ab8a321a6a2d4c5a90a3216aa411c57f0d351d1e3a38822a107212c41f5081852207f283fc14902960a7283ec1b903b941ee36b82b90bbe1bd283cd06b05d541de0ac82b103ad1e664218798a0eb0c0418184aea0e70c9c0135071842a41be0dc82b1053941b61068a4ea0d7418c3d450698ab20cc2404c77f0f5f20ec3c547498e921eba397c72f1012145a833c2e505ae1c8a832c41b0881418e4218840a0c31e9c82fc84d0ee94176429877b900a1dea425c84d1095416e425884d0f4d13f608384d5058a046227dc4fd090e13ea82cc5bf052e12ba82bc3a107d9) (ReplayFast.packedGroup 6 0x9f63d0827c836f1e5c0db403f8e8200fa006c73700191cd639a800c8e5b1cb4006473b8e76003239ec73d001945ae373855322fd457e29585e28673015c19c515b80ba4672287c3650a1d450e0a39142a29305148a451238db6448a0a9c54302a5446e02e911aa1e7042c87946f38dae1bca874c6d921d1437617e90dca1b715f486d40e7821a039a315c6db0c551c1e36c87068e171b64385470d8db21c320c7c147031d06360a3818c822b042408a416f828a05ba0b6c14502d905a60a2816882d705140b5432d85fa0cb2199c2fd066516fe36e85be8de31b5c37846ef8dae1bba376c6d70dd90d4617f83508443052c11044278606109a08ec10b02391bd636b86f4865f0bf4197432b85fa0caa3dfc4e90f7d43be17090ee81671b6405950a780c6429a860c2fd218141ee265907aa2af0f0419743378aca0bdc8c28336a25f106c2304f4786de3d1a0efc7290c961c9a0edc1db0506077a869c059027e473c8ab915a90670dbc419509d80e602f2838c03b1065419e2db85e09f2b15548e44f9385ba41c23cac7a50f293e46380869c9f1f0e7c1e84f8d87360f420c9c57f03251ed62bf87010f693e262db90569f0715948bb4f738afe16dc29a4f47807643dc84788329e2f12942354e9b828e09042c3818c9b0313ac6bfc39b07d935f60a391b4992b10d4639c7fd0fb7210c3ed483385ea14f48b5481b822e04ea3f7c2f723e11ed68c686988ee704fc0f681788ec310cc18ac2f5062905ee09f817a890b15948bc41938e021a62038c553234d01be74d8f89032601c403740bf800601aa037c06f035211243da8f83017e3dcc8f7837b225d02fe037837b028e427411a88331e8e1e943ab877322dd01c674d8f89032601bc2c681b31e8e01bc1bd81a9000211243da8f8300c601bc1bd81a91b0235f43ab87a50fde206c41990a7017e3e4c2b186ab0b2e462c24185370a763e342148070817f11243da8f8300c601bc0d4837b0eae1e9441990a703c21d3441d87610fde01346bf8f910906121430784b31f1e07c478b8f950682180c36080bf192a31cc16591a29f2301bc35286ad1f223e5430f912920cd20ce419881b00de08d41208f930ac61aac8694c17809a14343a991ce8f6b01bc1bd82f70aca01443da833c867714ec356914a83273a6c7c4833b03263d1c8f7806f06f606a460b8f73225f46a48af806e982f01bc0a3909d04823e4c3558451182d064e19d806f1d363e242c681b303263d1a286c02d00d9064e0318589028e01bc1bd81a91b0235f48fa87570e9a1e9441d87ef103644bc7c985630d56114428685972316120c11a85370a763e34214819300e33e447ca86c700e144be8c8912ea3ef033c013515f8c1e471c8af51f580de47ce0d48000a3e3113c19e5183827e460a8f7c04d1e8d471e2b3919a86770cec7c151878aca461a8dac58723690cee74d805100de0d9c2b282f70f6a0cea8d2c5b9095d44ee2db86e70bc144be0a3806f048244bc34e860320cf183c7c74f8ba2761d5a3dfc60321bd1ed603783670352419c3df479fa21201b2037cf8b234a3a6c7c5879f0f6a01ba22fc45f238d46063ca85170f4a20423c5c78b1076438e3a6806687cf0f9c25750d7898a1102005c00b01793dfe1a985a09e5f134c87147b59f120dc47bf479f9f0601bc7c483651d350fd61cd84ae87e30fc424f83f48ee320ec3b04755909a1e7c13e47538ee220843a9406f9f1601bc0248f2f00c63dcc7a38e9b0eaa1a9436186c91f123e4c7c882370ae2114430e867b106220cc41087a50ea61dcc8c0475580c23c5c74d80631ee601247c4819d00021d3c3aa883d0ff21ed43c9919b0a16435a7bfcf7f236f15ec8db51ed827e0794000911102e947ae21884829e5f3cbc037519b827e06748cd51e989be14228f3c61f0d31478e0ce806c9e5f01247c18f471d363e242278f2f005a478c03451e58a9607428f1c7570f4a1f248ba406f80de3a6a8d5c1472139111e33d91ab0f29110e2218495088d47863458466a2b315e48ac433185fa0cc28efd11923bb02f48edc7650f8547662bc85a2a3af129424f8460a3ab00ec21780e3062a040c3d9876f90761dba8e4c2fd008647228e9c39b07e54746224869ca39f038c08151cd85ee08dc8b4919d231f463c3e351cb85fe152c021838123930f2419743c7809a01b21dec3c7077a12ba8dbc54f236d471e22e84aea38b138c25744698ee2208423451ada20a446a19cc56b223101be7c58339234a01bc8e291aca2ef45dc3ca51c580de065429b91c38afa168a037d1a500dd46a63c5906790761d3400045118cfa14d2287c051232901be288850b0a1e01bc8d4850f0af6419a8e0c623053946fe274870e80df3dcc027806e848b090c122829ca37b142c88f51a98a6e3e342a08f7f0a1e15ec8db450f9f0601447c480010a1e142c3ab87a50f920cf42278f4686733e2c8d48338a3770e042d251ab8f4a20ca405c83d1016145a0c8c147032146a68d291a8905b20ec41651a9a35206548dc8f7f1f1246ac7a351b98af60e042a785a6a357013417a803100d21d3c41e87b5235546c68848068a3533e0c0ca91a9235b06747b9519780a2465c03451a980a20bdc0a3857d03223d1c11a82411f2645a422a87bf0f8a20ec410874d0ee246060348005020501be03787550ff21e4c8d4515f9f1e)) (q (ReplayFast.packedGroup 6 0x1e2429f8155044640e47b492850d4a414c1788271046a305c2279222a50b49dc77a81a92296488a91fcf1500e63d0477a81a924ee00043a787891e2a49f47d2909f250a49dc77a8f1500561d840818583250e3f8c022816b247e09340c65287a4ee14f418a842f20714a1684f8ef500561d843ad81690103070c04047618a6e15742ad87611fc549de77a836724ee4012941d16300cd49fe93f9223a4464012940c043065949fe77a83670aca3cb40259179032a000477a5277820649dc77a527d8a7e491a93dc55d008a0cca93cc257214d496e77a835306b6496c2d2527786f20f64812526f8a56146c330524d8056012c035522d808a0cc23b6c76d02a948ae1d28312a30707b41ea504f86fe48d2081c10324590f9e2a783852469040e77a9183200a040c1b290388207413c8c19005249a040c9108fc4820748ac7f1904f230640142b58ef50206493472b8e5500be0f9c7d2802f223d0f9e02283e6a46b010c408522ba09e460c802856b1dea4934907c031223d460e081904f07b649ba1f3c1ad24550f8e1f183e6847f15b48c141039e5a3bd482792790f5e49cc7e281af21fe1dc402581e9017a01cc78a9235200a46ac11f82350afa018c0c782ff1ed2051c3b79277249a3d0407180670e9e427c081844910621fb41a98381241e3f8c81c8041246e15247d25279a4ee3bd4025924d21c549de77a9275805a3d0291ad235067149ce2b6880ca4e3153436285a0a4df1844812526d874a49ae2a48312a4b315b40159258a4d30d6c88c51678a92459a933c56b24cb00ac88f5263873a16fa3b6c76d01dd4986217922ea4bf479c3a652359dea48d41ad80431fc549762bd838122c1496e2a78fe2a4b307b4929c06b222205e2926d04f249a494c77a81a31f4a01147f183712071494e92990490052003c0ca8ef5033a3f142be81911ed23d0411a804d01c601a43a6876f0206112430890250fda401422790388ec31d84828525787020cba92ac6cb20a5494e0d48ef4a4a316240c7524fa4964462926cef5249a068c7d252359dea0d4c1b0835b2469493677a924d033a3f12926c1951dea06a482485510afa05b413385a2a497440c034524580aa4912924d1e71f89491e01a81c721f54916039878ea487156c0b652418926119291fc2b120f948f62a8816aa477106c8e252398f7a1cfc0aa5237885e0c52911c6190c1e488c8125235a04a3f8c2a78810a467113c1ae833ca46315dc2d0522da45a4122917c54921f6426418a522d8c1e413a915c57d0aa206440c7816d1f2605aa914c55d02d9489e14581dca44b15740b547398e721f12911c3d9209d1e1627184608edb1db43c243d58ace06840bc43cf879e125c1ea52218ae601740f38842a3ff00ec8ff521f8b12032c0c7521d959e2b542368ac6a43707c42c190b6907b07c441e47ef80b61fba90cc63d0a69485e3fd84f6a42b01cc2b791dea42713dc3cb87fca3bb015c19c81e923b9087610e9122a423070429a520f83f20a440df802701ce483624e84a507e5450e8a192068cf7114433d520b894612b41f751898aca14f48c452098a461782903c4eb023942962a08073006e072c04190a5062548162b3819f0f1d480e2bb92018a96168a8ffc42f062147f6362916aa3f715342bc86bb0b4547e61cd83caa3eb1e4c0be51f18c4a064a8f7c4bf087d3e463608f90a3db187c35c8192a3cf43fc88d51db89820f2a8e6c5b71009436601b90d8a393151418a51c78ec602f28dac4eb05be04728d3c1e502f1468e13f82468e6b1cd405e519d8a9e0cba3c7c1e50f1d466e05e91db067d46462bc86c30b4d2abe54580fd155d462e2bc86bb23cd46160a38026a2ff142c18947358eca1cd28bbc5551f1945c62bb85a4a2df13b408e5169873e01ea6bdcd791af612ba8b3c3a90625455e2a585a4a24f01540f2856702f143e62c08350a1eb463c8ad50d9875243e2846c0571099210e421911aa0e315541975059893a12941f740898112009a426d11b0ae60794421478f817a1e3c0bc48438f921e540bc483d8b06063a417c493105d20ee26f865e801b1db400648378b120d42418c57b06a120be24b83ee904b161c8934821833a47b240ec36722cd204e36e905890230bf48ab433b86c60cea407c04b238d2036027919a900b0bf48b8480380ba47323fcc2f722d11fde09e90d889171b4424547f58dae43d208dc1070235055e09e815682a304f40a84155827a0552187c2f5061d0c4617a8310862f0bd418b4119820e04620bec13f02f905d609f8174867b0bdc19e4179827e05e20bbc13f02ed1be636986f88dff1b4c37f46fb8da61bea3f9c6d121191b8e36886e2867f0bdc19f46e58da21b9237ec6d30df91ec61b7907080e31ae4038477d8f621df23d0c8050f411f5e40288028f4b20143eb473d8f4a1cf23afc7a50ebd1d5e3d287568e6f1fe439b473b8ff21cea3e3c7f90f8d1d9e3fc87668fab20943ea47cb904a1f2a2bac8370ae916d642185b48f2f210c3cb427d908609f23e9c8430fa51f3642687cc8f3721343cd47f1904220c23a0c82f0e811f6641787d8836f20f40db475b907a1d6a396c83b0e5916d640e85b48aeb204c2ba45179022145a3e8c80f0a2d1f3e406851689231fdc24847cd8fe212423d0c7f509211e5e3f9849087331f441cc47418f9a0e6239bc7cf0731) (ReplayFast.packedGroup 6 0x36240e3819712424bfc6e88f151bea15cc68081451b1200d42909303065e0d4c88f8cd2a60734040a28d89038e12b424d83d1260310244344f15895a126c9808f15065d4c061c081b2a5ff0a1414b81dd1b5605146c481971a02071c256849b060a40941e9877f12921ebc1d48e1125fb4bf41ec8df4a5fb15cc02e92fca5f70a1414b81dd127e36ac68084ad09360bf417f83d31ba237d401b857300ba4bec6c481c70a92065c4a590fb07521dfc70887af25fb469c1ef8d28a5f736ac17f8df50ae60bf46e880370a3e05ac0ca8cd306b6447a49fc10d021e051c01382fd05fe147c49f8d011ba237d401b91651b1205ac0ca81ad19a638e41b992f98aca447a8b2c9590346334a4acc2fd1ba2152401b82ff1bea334c1ad92f8927f126c25682fd07a64bd40e4894b25f624fc24d84ad05fa0f4c0e4894b25f633cc01e82ff19ea150c28f8583050a172c68789590dea48b4938819506a643ec654878700a2459297dc1c90a86147c17f82fd0b060a1424d8035075a36fc30a8dcd0b96378c4ac86f5245a49c40ca835319764be60289222a5eb147c17e92f50396252c1d68d7702d606b497bc6151b994bd6676816b035a24fe30a8cfc927b0434087893f127a009a979c1c919d91fd626382b50fe91ce6226873923294bc61188168956711e423d8ab2a5df15542a9843c8f571e743d552ed8dba16f62de84aea5d7106c21f52e98c8a195429a52e789a6414487084f6a0a30b3482852e58ab20cc4971c0a30229127e252849f08c94b8608d92df8eea13da96ec84b20be0b4c95c811b0bda02d41fb52db89c63c5c1fb52d988364b5e271834108c52f0e26984d517850b6616c82e70e514b567e88ed506b63fba969c0c7069a0fc2968c2bb0de14aa626792a89ef33a847cf81a11ef14b3e271834d07ed4b3630181f683f71a14272870a83ef07ec14581f6a597138c23252c98d0a1efa963c2e50e194b162c3818ca58712dc3f952c18846039a95fc2af21414af624a8464a57717cc95cc2d309b61bf295bc3a300f54ad62ab816a9fc7154c7f185e4a31b14948c652b3897a1b923d1c6d30cda084c3d186faa563189421350bb816a42ea957c55702d11be62f986f8a55b05fc0fa52ab8ab6155c37a505189a64142954c2bb2141122e25e848a8e771cec3e8529189ae4a42953c2c70df54a9615386390dc54a5e26182b909c21c4c17090a10e161c342ea92968117025c04552a18372032c30192a0a54706e4950c2e503f14a7e2f986fc8117022c013529d8aaa0cc23d2c7a5075d4a6e0b882388ef31e743bc52998ab20cba924c58303191ac633686fb24921ac294bc57f0e654a5642586fca527107c07348398e9220e2948c66b0df54a3e20d8462a51b18dc359528b869614d2944c05f004d4a1e1a6846689e7211c3eb84f2a50b027c0ee527f88ea13ea93bc2d30df6417408d52758c42198292dc41b0879495625d86330dc549263a28850a3771e8442951038cee1bea84ac2cd20a319b437d47e58fca214a3d2c7a5108d41262ad81689e9b05fc0f94e918aa205a2747cf4d1d22017402d8e8e9d233d3475480591d213d36026804f00a23d3281cc04f06ca15cc0369103067940962a49246a00b10bc01d909506293f162a791ba9e83012c0334ef58f020002081c26f0b41002e77a92751e82040c00583e9200a3bd41ef902506c2414481c806a9e83040c00583e9200a3bd41ef902506c241247a0874d21fe446c7e2523f8ae605e27e2c1af1f89488e8859246a393142c0bc50518206002c8288ef4a093002c0818ef52092414602891c8a093002c08191c91dea49d477a904906ce15948bc903900da3bd27d2c02f221649f27a0c00b02060fa49118ef51e823e940178103001620f47e2804f2072464c8289004a45b15dc36285a2a0a34144911c00b02063bd41f4900506ce4124081857724b53d0600581031dea3d041a983e9200a0d9c82485770aa216927a0c10300163d048e4c3e9200920ce016850d221220ca7a0cef51e8200b4081800b107a3f1402790392359414e21991c8a0a3040c005883d249140e60058103032a20f481c8fc4907b017c41e5039833a3bd27f1c52b0cc13dfe0398175017203cc3984f2d8e9a1ebc4074f1587b20f423b0c02d06e248da005cf4100161d84824476b8aba48b23b0c7611f8a3bd40d0802d1e5a012c3c5912680171d847e28ef500163e940cc802d1e5a012c03387611f8a3bd40058fa50332040c2bb802d1e5a012c3a7874d213e1ebc8d38f690a1615cc82890050a9a1b2481c8f7f1dea00b408192371fc60e04918400b9e5a1d847e281e51dea06740d88551005a012c033874f0e9a1ebc3b891a70a2640e4005876b1dea00b43b08fc5027e3cb4025873100e63c54020816d044608c4077843120a13da60d185470452019c3c081548ec31d848248f691fc6153c08181af24aa20d27b4c76120923bd4796804b020600c47b4905120a63e940d180670e9e427c81c837122f5414e0d785830aa220d412d82670322003c0b64f698ec241240818e578a9a06bc3648834982f06b40b647619e5a49fc93b8ef5035200043a7909f0206160c72b8e55247e3d040168c171f4a01043b0816d02d6414c0318f690aca4012829c18f1f2606427b4d2771dea018c88f9004982f3bd40169277035200048b188190e9e))) (q (q (ReplayFast.packedGroup 6 0x37d43648e250a1e198430f8e54927b0d4c00048bb917624f4654928325ea30841d68cbb25fe0e9424d84a921ba48b42204c21927a22ec01a8285052e0774654928325ea0f6465f8cc9039600a46139165195e30843c1875d1cae4c060398082984f12b424d830506ae0f4c61352f5927a32a494184ad09364c0418283ad07a64bd2980ccbb070a4bfe30a8ccea5eb24f4142829703ba32a40e592f382122c7a941c6171985395e1ef8caa9843150c0a681cb02a6055c0ca92fb034a08a42c18ccf22c2336a49ec8bb127a308467a83d92611308649e88bb006a185467e85771cae30841b28cfa984300a4028806b0e9e427c3c4928319da150c6105283821a043c8668cf319d215043b08cfa9caf33f4142829703ba06540ce81a319e233b49798190984344dc87d8cec927b22ec01a893d18424bd472b861507be349272bc0510052185472b8dcd008a36140d1815325061e1a72bc35b1cad4bd601483d91be206a497a874f07be3d0468d52f58a7212b408684a3093612a4087909f0f12054c6bd90cd1b7e0eb41b98312a48f49f43c3916307d23d0468f4ef586f20fa46f84c2b9dea49f2610c93d0c2e1854706493d917600d40148c2b0a86068c923878722c624f497f81a30a86491c3c391630f061d740e5802900ce001c025808307564bd249ecc2b117600d41ec893d0346150c923878722c600a461092ff80a2019a616c3df1a2d308614281cb052e07746fe814d050a126c14984a91bda08cc6a18441045210c4610493d8346150c923878722c61e0c3ae81cb005230b449e52f7a5ee37a41bb8deca5ef0d841b28e08985b00a461683ab0346150c923878722c648b470480011e820d9497acd1f07d237a2916c5770d924532616c3ad0a8615dc97f8c2d24e2378a616c1a306a60e0c91180511b7d30ae45d8035185606c42bb92f51b261b2c8a68046985730b40e588bb050a0a5c0ee8c2b25f628bc97b854d245a364a97bc577095a0a1424d86f517c6185c2e5806f17be0f4c209854f0b4930ae0e58285052e0774256810d093612a408790cd0aa20f4c97886f5088a4bdc0ce8d971a7636cc1d6843318554bde5ef85cb17c54bd630b806e985b06bc45d857703960a1414b81dd032230b4979c5511d22429612785a29caf0eb48524c2d8aee0644142829703ba128c2548d7d1ab6364472b8d8308ca363c22886a904b630b28c2c293095235f4978862aa2cb32ec0228cb492930f6c70a48bb806a0a1414b81dd1176182c4a44f8b89aa4b824acc04d239d252689b8d8d19ae25246828029034628bc0a987830f0e1d748b1895901ba3d04695495992b234124a4cd05005206540a987830f0e1d748b18cd71292256670a83ab127925260ca84ad0946126c2548f4100ce430c02883db1bf124f6041800700cd22ee142829703ba12b408681090936043c86683d30c16375468283ad03962c7a436cf8b000100d6142829703ba0434087803512b20514982802710da22ec0e592f291770a5c084828d1c9a24f40fa8dab03ce22ea49ec1ad0c1e38e2436c285052e07744ac810f021a0514013849b095a43341e98035051a25248b28d011c9a37441d4886d1c22461449e80dd03f146160f480dd1a514596142829703ba126c256810f021a256486683d3028a009c0a68035051a4bd40fa91852601256601a8285052e0774086828d021e4bdc89b894912b207e40fa8147004e0bf48b292ff01ba21b28b2cd0122ca36224acd137021a043c49e9301230a39346c481e71b56051c0138527031e06544ac5185927a2524256810d0946043c1d583ad261a4c2c70a83ed03ce0bfc8c28d9ea61b12b408684a3021e3c540a3802705fe0fda985c10d021e042c06b840d261a009c290832f26154c3617e930b8c163752980cd0125e7182c6825137a26e4bcc68052f7806a0a1414b81dd095a0434146849b021e0f441e982fd004e051c0fa893f1e2a24f489b92f71a0144de0e381cb1b113c5678a81e903ca36ba78ac4ad0946126c2548d1503ce430a49fc10f0216102406b4035850a0a5c0ee84ad021a0a3424d810f127e00d489b81f326163c540a290cd004e0f4c17f930119e2339c6798cf500aa21341ad8ca8a603072c980893c9e2b0a34142829703ba24fc89b81f3006a12b4086849b021e4bdc0e58f15127a009c17e83d3260325241d68d9703ca345a97bccf119ce33b40f281c912793c561468285052e077449f913703e600d40e58f15261a4c040e5852112920eb4434840d065e4bda986c1cb127a14bc29485210c0a081c4348945081210344a4832f0b420eb438c8de29e2b0a1414b81dd006a44dc146893f03e64c2c4908521095a128c24d83d107de252478a92fea61724fc98581cb040a24f2982c10d021e4c12985c195261944de01a8285052e077449f84ad09360f7c1e89137032a4c2c986ccf1032e067c676923d19f94c2e086810f0396252497f83ab219a367c0cb806ea26f0fa41ef810d021e4c2c0e5894925fe0eac17e90cd1b3e37a4013806f0ae601742908153065e1dfc1a99136a6170f7c984c61719f14c1e888806aa60b05ac0a2851f004d4c0e16282ea9293043408789491296009a97fd2ff07560e9c67952ff99f20eb46e252fba5f6065c0d18cb6a5f735d40ce8cb4806b0a1414b81dd127e04340878d011b564bec01381450a42) (ReplayFast.packedGroup 6 0x5b42cf88d08d0301c401a85b7050a0a5c0eb85571b66043c08690cd028a32ec667857707b232fc6648f01004e14d40ad8caf0b4610bc3528681196e017489d8cc9197e1ce466f46818d4a332465f8191107a1a046558cdf00ae1ce2780c3d91e0144ee35f8ce29e03005c6648cbf0aee155c25184a90362168c0b686c319be11842268935041e09844c54db3821e043486683d90f0632fc65d835719911e0e3c1835b06e237b23c1cdbf06ca3722038c035052e0434142810f00e21e0c6d98e6d219a075c6154e6d87b239b41b983671a6539b665f8359197536ce0388db319860dd46644db3821e04340388d8f219a1e0c0d4837906ce33e4780806f248e37a26c7cd8f06e60de46e24d8f99860dac65d478380e230b41bd87828103183c6ea4071810201c43c1c60f1c510c8e3078df881031e0c7368db3064600ac087810d219a00d42ab81a90b6e363c699853d07be0f6468d8073249a1d3c84f875b06260e9404085e49b1f1e0c7368db31b1e0c8e087810d219a33cc3078d0500620c8a6d9ce6d0f06183c6d98ced1a0a00bc191c3d9064633d2732ccf3185715546154db38f0606a4038802b1cca36cc6c150738c3233e2736c0710c323822732d2f9035212b4251849b095235ec7d28e61809a358a6d9c1a91f4a183c0258e2907d234826c7c02b064534d625684a307d91e0e3c18c2d8c1e335a3d8c07323b91e0e65487b1032a067c65b8583031e20f46be81e11956337c65980730ac6014c3c183d923be32fa3d8c03519c61ec465d8ca9185a1e0a697c3e901c130b601b83d9197e15946978cdf0aca16dc29e83df185a32ac353805719b644642a986e70f82178484f922a9a5f16dc2bf870107be181465581e100e6015c8ef4c2d87be462402b8caa90db069493e47b1806a0a5c0868285021e43340eb860f19ae16dc2aa85e5077e1e0e30c8cc280e300d414b810d050a043c3d88071195232ec2aa90cd03ae32d40d2927d0c1e1e2466b88170b6e1e0c3568cdb19c61b9c2f14783821e04348668cb5034a14fc8a5930a80e306a4038878319e621b430786191baa37146f18c2d0e9a43fc6978d3387b236fa697c5650a1e0cec9788ddd1bb211248f64c2da49a30b2436c1a910d91e0e0d48035052e0434142810f219a075c3c1886d021e04348668ced0a7e183c8a586191a0a33d41ec8cf88f0715543c1810f021a43342aa860f0c3236340378c2b877e07423c1c02b0352071c93e8fa50c1e1e0c3c3800700a21d748b18083074a18642f2930d0b6e37e2038c1a9006a0a5c0868285021e1ab43558d35219a075c61580711a12363c7d2860f009e012c72e8db31a5e090490d4c2b835234346c88fa50c1e01440258e611c020fa46994071821e043486682fd035230ac0388d0f1b263e94307804f261130ae087810d219a06a47328d0f1856364a732c6e70aaa0bf4086810f0bc6179c29790729a6b126c2548dd91bc639946ee47b1806a0c143d886ad0d5639b40d48d349cdb126c2548cdb19c6337c732c43f00e134d601a87b11a6a47ca6dace650b0615fc6da4e659cc2161c6d74d3580621aac356853d0e9e427c18a860f08e234d42b28567006214f418a842925ea0bfc18983a5227639b486c8d089a6b183c018853d0e9e427c18a84291cca1d3487f92f10c3234d497a4e659cc239940388e5c9a6b16042db82ff0c1e1d343d7874f213e14f489d880f009e05e40f083e90c0a34d43808d32a5e3014419e47b18f6206a4987874f22c6427c40c92f121ed4c3e8f987b0a61b4c3467c8e15249a0fa468f530d87b20f6c682924d1a551ec6654930d032a067c65b930f0f6232ba987cd7d19be158c3d990ff0c1e186466b8cc319661fbc1ec8cbea61b4c342b1856719be32dc6be81ab196a49f43c387bb25e14c367a38caea61732fc30c930aa5e3159c2b285630ac214f42c6861925e244ec66b8cbf26170f64661513b806246841898315074a10a497a8e6d1cba0f6470c4e6d8aa64c24730913b1cd94c262a9861f00e239946dc92ff8b6e444a97ace011c0a01c46fe52f185fe4bc44d38cbf1c0238148d086b91bf94bc617e82ff071945962aa9164a45b158c355859682c305840eb5141821a043c2989140a2cb0efc1975159880a1692610c42f181522ee3c987c7067d0c863258440806b22ec01a8cd282d3128c1f7415187b634a201ac8bb050a0a5c0ee803502a23744680802902d238e41908c211bea0fa472bc60f1c9930861b9832383524be2190c8bb050a0a5c0ee803502a237440148d0102d238e41b981a91aa234a402588331c4905a66e883211b1205a41918b7386e238920b4c551032a06740b48dab0afa42940c843239ba20c846c485511aa230843a7874d213e43fc8298e51064637d488d8dab035a4bc2191cd511ba2042424d84a91c4a10fc8ff842f075238441c18b728643068c812878722c600047a0835b06da0c8a0a8cd010052011489b8d8919a6068c0a88321184330847124c27809a019a610c0011e820d941bb83239a5237d41ed8e10864334040d1874f0e9a1e243d790ff21f649f428585471c72394471283211bea49740d78dab009e469c11f8d2907d23932190c05106ca143c5ee833d1caa095c224915882a3334c0228d89034600a41918321127a1d3c3a6878921fe43ec0a8927d0a8e088c71c8e510702)) (q (ReplayFast.packedGroup 6 0x36ca8bdc0711cba33f4087810d008e0a5c14290cd03ae36140e3810907d203844fc51678c7a18aa85ac147035e34ba72ec0350a9607442c481af2356096c2d14d099a1237241b68e089a130dc41bb8dc49843136c93b4261894612a40d7919108c907460238d091986459c1308353008e07442bd82ff1cba491c87e4261a16a011c6848cc31952074401a854b05fe12b4086849b0952043c8bd85b704c205148668027079a32ec2f283a9195e056c664843f1841098601a81d122f616dc023854b095a0a5c142849b03ae09841e685e4a2f734240238cc322cf184466b50b59a1232dc0238cc3195207442bd803505fe12b414b810d051a126c254810f032a4bec0a290cd079a32ec657843f19920ea42178d2f03ea335c0f38c4a9a5f152c14984a90b6e480c29a86c90d8618aa684c047021a043c684819d25f633c46cf90cd0056459c6cb8d3b1b460ea48ff87bd0eae357402680689a13011c0e8857b006a152c17f84ad052e0434142849b021e34bc678804f216a477c1e68e9119e601ac3a7874d213e1ebc11f8d050b6e17942f081d719f605148bd80270a6a34240ad863d2405477e85a8d2f19e2013c086810f219a491c7178d05222301ac888823ea16b34bc678804719f20434087836d19e643349238e2f0f163412697c0471a5e42d46cf83771b4542d60238d2f05fe07442bd90b5248e477c70a83771c51491e1428297021e043486681d703a215ec023828d07d246dc7e280e103e609ac85951df80561e2a85ac3530056011c256849b079a397485a878b22cf367c1b68d968f17013c3c5823ea16b38541b68dd49cbb00d42a58297021a0a1408785b70bca16940eb815b028a009a697c04703a215ec01a854b05fe12b414b810d050a126c14984a9021e34bc1e68e5d0b6e17942f081d7028a009c29a815b240641b631e862b0d7e1bc272ec02b1cba013c035874f0e9a427c3d7823f1c2a37546aa83a923fe38a2780d09922cd34be02381d10af600d414b810d050a043c866838103ae0984697804f1cb934be2a58d2f1cbb367c3088dae9a5f00ac035874d0f5e043c08690cd047e3634911854723be3972130c3810af60fa48db8fc501c209ac83641d1808e01c414b810d050a043c67e8ccf1c1a369c0ce86111c7a07446e690cd03ae36140d981c71a5e28ba0e8c6111c7a013c0ce802b07520db4035874f0e9a427c3d783130a162034780404780e2011c6678261052e074414683db03f242d467e8d2500e638f40f4804b005602f43b287511e8142d60ca819d24a2369a130c071008e333c67e802b03a238f4086810f1be215ac1308e3d1be215ac667802b1b9a0d6c028924e84c343346c281a31c420d9488f404784c2074425684a3008e15ec1fb404784c20a5c0e88285008e075c01a854b216a486a90accf11b5e366c3d88d14a16b0514086810f05fe0e0c013815b0b493a46015803119e50986087810d050a0a5c02381d7219a00d42a581d1051a042c06e80d703ea15f486d81ad0b46096c85a404783a200d402384050a960a5c146826103ea24fe2be81af0b4909860e88047080a24fc90a8e9122b23c541308269146145662be9158a43712b425183f69d2310240234261832a4bec2d482611d21485602391f3881242ce859820704022932859d1f3148d0c8685985e2808f00d42a581d1095a0a5c14284a3051a126c2f285e70a46011c37886cb0b4616840d7838303ea0c841fb51f3841a298a8f6c56b223d0c86087810b081a035a023c0350a96179429180470d92168a023c035021e04342a585e50a5a14bc01383210362011a8efc6c90b4141b68368a9a8643152c24d84a9077e0e1419585e50bce148c190914ca30b07e48acc1af031d1b1612781908d031b2c36486f083a31a040e886c49c5f00bc0158cec83a300d42a581d10b6e178c71781af0aee4562717c577050a128c146849b23ba10142d087110de21aec3854db383464092362c0350d0230ac0388cfd199e373401586c51b66361481285490f0e458c7179223249a01448c24e2f86b6477a6d9cccf1b6638bc028804b230b37c4780c3e91a4938be2ab81d1074a1b146158dcd00d61d3c84f83130a160f6488f8df08d8b16dc0ca819d0346369c6c281470b06155c9829185002e14d2340c071052e0a140eb8db30d021b1467e802b1c4238bc0ca819d1e02369c7228583107a064469282351ad2012c22880690e9a1dbc8e78d4c9c5f36cc087810d219a373417a83d91c5e37c28efc3d91be1462602891050a1d3c060ca819d1afa369a717c02b00a201ac3a6877121fe1d3c1ef8d25223e45d403980bb0a2a1cc407a8d688d8b1a04142829703ae36cc362918907b200d42ab85b709460a34780870b0aee33ec6f68e2f005615bc88f819522771b2c2d14f018aee18141ef81e119f637b47178d2100a24852362c577006a16dc142829703ae155c6d9814509460a3424d918922761b1438591dd21b610142f086f10c7a193429a8017182d1b161ec84a9094611842bb810f021a0a1414b81d7219a00d42ab81450b6e126c14986c5087a18ac29a8f0123ba436c206840b112a223c236888a9e03005c2bb8035050a0a5c0eb85570b6e1c442f08f0120ee456289dc5770aae44ea8eec297051a18141ef81f2a31315dc01a8285052e075c2ab86c3227706c42d14f018212) (q (ReplayFast.packedGroup 6 0x2f82436c195247a4bea12cc18b008e03bc6558061197e017c65b85731966012414b828d0a9621b466b81f503ce096467185790d7e168c2d0819506a6332411f918f0fdd21b60c5804710da06543ac486d8b6e062c2bb854b008e03bc6558cb300be32dc0308cbf003a007c14b828509361d640d881d70bc61a041a9880319be1ccc38080d30c091e3e36185a28eb3007400f85771a5d062e0778cab0316333a12cccb3196e32fc251828d052612a466f824708d6115411b8c368317183c30c8cd707be330a077cca9008e0124039818b197e018c65b80ef240a333a077c047031632fc031828d016a0a5c0f98cb703ca096409f8cb3195201cc024800f050a21b43ac854b0f1e075c0b68223093612a41188cc9195e110466d843101c600cc4b5800d801a03ba3c7d23d0f1d21b612c8047031632fc0318cb703ca0a3405a829703e632a4007828503ba334c91e81cb0f1f4bec5eb4259808e062c65f8063196e079414680b5052e07cc654828504b2077466981cb148e038430583d919ad09660c58cbf008e0d14436878f0a96062c65f857b008e018c65b81e519660a3405a829703e60a142d081b10d8609640eb8cdf046e306a436c78f1952071c0d88cb48f1f0654023818b197e018c65b8ca900e6012466785670f1d1d660e18c288317332419a80b5095a128c1f7930b196e32cc22784a309520cd42318ca9052e0a140c581e103d2335c3ac81dd19a6072c52a8207026a30923acc0471952012414b8285239e21b466781ad03ae32d40e3875890db32cc227804906c645d43e0878910da06ac65a51cf8b0632cc2278049249208d495a91750f8a45548e78caea56b0d4c1b1930e8317011c9858cb71966113c25184a9066a118c654807300924c340c0818b256a02f43b287c3067e45d42b28353261f455c66752b5889e32a414b828503ba334c0e58a5517c204d41078c249853071c95a8cb48eb330ac65d83571966113c25184a9066a118c614875923ca0e323acc3a5077e32ec01b835726021d643ae90ff0f6e45fc19e530d8212128c254833508c632cc2278b36a6170cd405a804702e20192984c68508c14c16227903899d300b467452f3847e0f7c66b527d8d86476293bc0550f1d493e17f83eea497183c6824cf399fa071c6c241d183a233ca8ffc4ad0946126c2548cf5038e35ea730cd2503ca369a72ecd7503ca344a4a6d1e507e507460e38d7682d312b419a816882b70a5c146810f0216035c1f481f480e30cd469a4047808e2534661815b1bd201448ff8cf900e2397425684a307da0fbc73091971b3e20f4925819503a201ba730c04702b6253497b8cc2929b00d4038804702b639742568297021a0a14251810f129a0e9473091ff07da0fbc8f281d7219a1e0c925924f075236fc933d1971b2d493e67a919719e147fe086810f1c5e43347484e61929a0e94038804702b6397401a84ad052e043414284a3021e32a41d48cbb219a075c8ff494d806a01c4023815b1cba152c256810d0946126c0878e61195232fc4a68cb5219a0f3465d803706aa34d42db85e107de338c3738cdb0a8a0c4c3d990ff223632dc925c1ad1079491e06580e0929b3984657815b008e12b425183ed050a0a5c0a681d71952071c01a8071008e056c72e854b095a043408785b70aee47942f190fd05fa1a04878831d1992009c4a6843120db338c3738cda8d030a1424d86810b413986023815b25ee011c038815b1cba04340878e6119ea41b40ce81a319e249f4676506d80a20434087906d19da43347488cf3237b01ac3a7909f237a0c4a836c051006a152c14b8285029a00bc0eb806b0e9e1d3484f90ff24d633cc3088d050b6e47942f1906d223633c2730c071008e056c72e8035095a0a5c142849b0056491c0a681a31e02075c73083cd1b7e47949338dd49cc339849238285052e05340eb92f305fa0a1414b814d03ae011c01a807102b639742a5810d021e493c01381470a5e178c92581a30056366c702804f0dce488c2a38dfca49f0a1414b814d03ae042418e8b1ca497068c015805103a1491e015804700e2056c72e84ad0946126c25492471af60144925924ea48f011c038815b1cba12b4086849b021e43341e692770362043c08690cd22f6043c08690cd033a491c6cd5277808e00ac038815b1cba00d402892770f921d5c0358195033a12b425183ed07de480c41e92f58d9636e293bc04700e2056c72e8051021e0434866802b24ee4bd488d911922fe365a97ac10f021a49f68669246a4ef01448d852478712436a730c047006a01c40ad8e5d038e39843a690ff248e493e25684a3093612a46bd8051249e06bc6be8d5b0ff23642927d11b1ae941b617e8577021a0a1424d82930952043c0a39113004e0c7483685a0a48f070c256810d0946126c08790cd079a47fe8f283eca2f70e246004e6182b645ec0288e60a2f700ac0344e5d99fa333c7068df122f60d84256810d0212126c0878e5d1b0a43341e6838b16e1477e88483109cbb01441b0802b1cb945ee02883610056043408783a91b9a43346c28e5d834607468de922282b7011c0388e5d1c1a056c3088e3c82b7011c0388e5d199e383467e810f021a0bfc0e88147004e00a401a84ad093645ec1e68dcd06da0ea47808d8502b620f407083911555056e2db855702b61792780c36d1e02) (ReplayFast.packedGroup 6 0xd4c72891a10f661ef487f87570a1e39542bc8d510a1a06543c745a799a620446e8858d028a07f41a9810d021e169c6fa82ff1dea009c7128c37009220cc6a845a78352159402888111ba200c40fe83532326014440885a71ba120464108e111022340406f8f909023208470881fd19a60e1471c81a9104238440fe8cd300560dfc6fa8051070a38e42b28353220d07f60fe8881102234a40308a8a8edb151c114876c902335b45b98dd103fa003c4108e111752334c017802b1b1234042ae881097532ec40ca8ba91b562dcc6e881fd0092003c4108e1119a62f746808db980e60794289c51321c52f761f388110aba06ca5d8ccd3016a2ea46d58b731ba207f400788211c220a5c142828d03e606740f28a3101be0774912913717ad2ea644081fd00c62a2e6fa8cd306ca3892440cb731ba207f400788211c220a5c142810b1cae334c6dc805f00c634a46fa8d6d1102037c0ee8d0100564934039874f0e9a43fc5ee818115162ec45d481ff026a2ef25eecbdd244a44da545c2f700922a2c3988515223d2a2e07a9174910307f46dc80631bea0bdc6b6805f1a52334c72b8b731ba201244108e1102163e44680802b249a01cc50f8881146e1d3c0c1873101e62a2a6dcccd316e637440fe88211c22463c69480dd00c23e44680802b1b71463e6b680b51b56334c72b81fd009220847088065231e037c68081e5233300ac92680730a261d328c7ccd31cae2dcc6e881fd009220847088f911a0249641ec8e4c9caf334c0d48e3916e637440fe800f104238441f38195052e0a140ee81a3247a36225b9c1fd0092003c5b98e5719a646640d481a31c7236242a8918f182d46660fe8e5719a600c40318df516e601240078297050a0424087806b0e9e427c3c491990a1615941898e39074a436c6c481d921f602c489b519983fa395c0318df516e6483c6694e5799a600c472b8db99b56334c6fa8db91c49395e6d58cd3033a00c45b981fd009220847088297051a018469481f31ada07940358a650e9a037c28980731a0136e60ce93051ad92dce5b98cd283fb00d44108e1101be07f471c88211c2236e46fa83d91cad3e4602183c1224936e60fe8e391042384472c83c11ba20d644108e111cb20f046e883a503fa38e4669853d0aca00c46dc83129cb30a5c1428109021e02ac057804103b136e602887b30b4f43fc93441fd99a62084708803507ce37440188e590b4e36ac0ce8db91b5606744108e1107ce374414b828d07b60f646948e4d03fa07b45b98be88b4f39644108e11052e0a342be818f217239642be81911042384401a83e71ba237d41ad80df146e068c6c480410aa205b412785a69cb339640d78daa9cb300d46a88e591b1206544108e11009e3e443d987af047e4bf47264f91904238441f38dd10a9246c272cc195104238441f38dd1006204340878145008206b40138dab05fe36e60278df506b646b2410ccd31b72208472c8df49deb0434087814700c6009a72cd1990c3238e472c86cb236d20864108d89005e068c77a8d29009601ac3a690ff109a447c19c91751b5615bc72684491caa39641208f90a33320846c48dd10a9200f477a8d2919a60db4025919900d61d3c84f8d5123631d8471251999042068c6c4510b83b22faa86cc549007a433688590fa9deb208477a8d0107f20a5c14281d901b22fae25681090936043c05780a900860f2a410cef51a0204340878145008243646d591b1104243340138dd105fe37d46698031232d208666990d91b5620846fa91b1033a4662410cd6d00c234a46698049236243646d58297051a042c8e781f303ca06745cd8be906922fac07e8820a39f06c430c8e38a36336e466950d987f212b425190d900be48128c7c0310462354472891b120a5436677a8d01008205141fc84ad021a128c087802705fe0fbc77a8d01021e01041fc849b095a043486683cb1e0303648924ef580fa3bd469491cf231e334c0ce8f0119a63bd4694807d21b238e401a802b009e01ac3a690ff0f5e042408580611bea35b42b9915b067a06c407e8ae0a1b3334c015804f00d61d3c84f8f011dea34a41fc84ad093601f41e8810d021e163486c8dd1219a4304030838e9e03334c6c48f011c720de40d392511b56013c7d252519dea34a403e805f00693c0677a8d2900fa3c048c7cdab00be011a780cd891e0237448e78cd30332463a8e7ccd300fa473a8c7ccd3009e153c01583f9095a126c03e83d100d61d3487f9251231e0cba928c381223637d2780ccd300563c0277accd3016a0fe4256807d09463bd4023920580c60fba77acdab033a01f477a91cf87f212b424d83d106c20de41b68df51c7237442a79257231f003c01a4ef580e6012c6d58d6d0056493470ac74d03ca144a6dcc3771c49144e09f87710f5e05e40ba80b90a2603cc3964ca989b6046a61bcdab034238e2614c3611de9309670a823f1b3d306e6fc8d6f1b5e4c147144be1833a36e24b5d06105d521b6031925084b30424085813a831706740d48da682a712b425183f281df062c4b581b1008e003c0778cab00be062c142829704b20774436804919a632a465b8cb502a61dfc3d792f32506334a4b5c047001e03bc655805f03160a1414b825903ba21b46698ca90396018465f8cb71966128c254810b173248f465a81530efe1ebc8ad80fd08c6))))) (q (q (q (ReplayFast.packedGroup 6 0x37625eed09f006a2dcc6a190531bfa144e2a985e48647020c289832316e701a497c4aaf838602c2545c1d300dd1f0e1e183c91b89144e01a8029006200bc3078109021e37546c683c9067b074c05840bb8052447a05ccf2d00d5020e023808300be02e45d88069008e020c02f80b9006a144c05d833d0f8600ac92547c3808e0124034806b0e9a1ebc1ea81e7008e01a402f8c1a867b011c0248cfd1b4e38f4015911081772dcc05d8a8b1be102ee1b387c28173020c1ef80470106017c28980b9017637c467e8da7030b00ac8cb40bb8a26020c05c8069235201a42898083017202ec2b2911f005641ca05dc0690a26020c05c80bb006a011c02f8d9b1ac64574700857f03a2381205dc04700be01240f080bb1be2366c8d483d48177011c02480bb19fa369c015857324a502ee02380490c3233e46cf802b260e0f5205ccc291c1a0d9c6f440838a26011c024801f00d200d405c8557030a37c468d8cf500e600ac3e1924d0e9e1d343ad87af0ee2449c6cd8d63017602f40f081e91bf216dc2c191130106060c2db8049095a128c254918d07de2f6c19e85e108d610242028aae97b716dc00e801f050a126c493c18d03a21cca0c6c4a3051a0a4c254862b0dce1c2a041c0350aae011c00f85b72226160c00e800f052612a40b6816b031a070c041918d074a1a3c2f092e90c551f0e1bc8de906a60dcc0c58dbe830b011c0248069030a0d9c2b292650aca0d9c0348ce722f21f0a3d8c53d062506160c28d688e5b15cc4064185806a349467e804715161ec471e85b7009201a4015806b0e9a1dc487f80730172155c289801d003e0a1424d87f900ca39142c19113030a07840e88733067b16dc25684a30c0a17841f784050d1e1a342048aaf017507462db9120830b2a2c0248069005601ac3a68771213902e62898047009201a401a8297051a042c88a8e2f16e601ac3a7874d0f1243fc0e882f7030a07840f9818703f2060405c8d8519fa34946b4813d2446071c03987310a162e6407a833c81730bdc023804900d238bc035874d0ee243fc88a8565067a2f6c6898ced1ab601cc05c80f501fa249c3964bdb808e01240348565006a3e9430c920f1cca33e20e8cdf123fe1fdc6bc418583a201a471780350a262dcc97c80470366061402480691c5e00d42898b7300d61d3487f874f0f1200746c28cfd1a4a35a481292230f621fe46e685471c7a39145ebd1cd1c812dce88a8a8b1be20de41b98de91b7e30ac1914a8b86ce0d9471041d18a26074490d480f9a260ce46c641d18a26482c01a9115185601a44078a3117ae47fc0e8835b081a2fa2407d1151516081c100813517b5144e0238069052e0a34031806103e6144c88a81b3101e03845188a8b840228ba407c04700c6144c0d9828d00c20a5c0f98049001e01a401a83d916e6203c6d38d7519e22a2c6cb4b7386fe4592407c0470092203c71e8d8d1a0a3754545c3731f49203e7179115008e012411f879322c601ac5b981ed17ae07441b98cf28a27011c030806300922a2c1ec80690a26203c695860f1a49203e3e1874d0f5e2ec440792731c792ec66d3860f1b5d2ea61bf818a8a2701a401a835303163a445b9851306e6365c6af880f0f26458c613451396e63a4467e8d691b4e39842894b739a4a0dcc68b4a8b808e018c030804915162dcc69283791a3d2dce0348b7306f2359467c8d9f005636e25b9ccfd1ad2369c730802b0a2701cc2894a8b80c2018c0248069151633f46b48d251b4e39848cc4a8b80d2012403180610c32220668f8d6519f2367c3e1802b00e638523e1c06b249a33a23b2d0ab0dc91d6684d86e483170efc8604069806a06543ac876503161f0c2d3804700c606543ac87650f86169c023818b00be01a23e1c1a903463612034c765095a128c03483f68ecb1d640ca80ef199e169c0d28cb480d316dc3ac8195052612a40c581a9034637c46928d691b0a0bdc02885570b4e011c67e801f001e00ac039911302da05ac11881c31a9a18ac0718e9b03c202f43b187650eb61cc43e18751260214549348069074a37341a990c0904310141f747598eb206542a5927c8eb31d6414684a30aee1c3c4408821032a152c2d38047001e05b411884a90af648f424d8441151616a417887290e4641ec93d850707112a2e41081950b4e03bc3ac857d17c1220641081950b4e03bc2be86cb17c11d6641081950b4e011c007854b02da03bc40887590b46093c5f08833852e0a3402f81f90319169e02085a69043065497d857d104220446714821a5f606540d1857d1b2620462a5913a8f1f20443c78cce902320446d381991b0920460d081a71ae91e3e65b819b1969169e2ab81d302d507f61e1912482a30434087852d0a5e009a01accd31c4a05446fa80511022374401a8d89007a07f41a984a3095235b423185a7034601b22d3c1fd02a220441c68df51ba200d46c48549007a0d4c142849b0e9e1d3484f90ff23420c5428787ef1ca210a472a856b0a9a187c35d918b1c9a196c38090a082a3354401a8d89104238440fe83831c72069c71288111ba20d4c419804b02a100d62d3800f008200d22d3c8211c2207f42d38e3919a60e0c6fa805106a635443c78195035a143492f8daa8f1f169c71c878f0aa208c40b6478f904238440fe85a71c72334c1c18df500a220446e88e250aa2) (ReplayFast.packedGroup 6 0x98401a8a8b066a12b425180df124d2a2e084810f0156177c054493f803e4472410c5770b6e14c429991410ad606043b0840d03f915ae2db828509360634380873284c3011c01a808101060cd449f82610a2a017c028806900d61d3487f8051232e45d46ae844f1b451456023801d0a9615dc00f85b70a6a12b414b84a3051a14540f9860507de10145ed85e08a2b011c00e854b0aee007c2db8535052612a428a92030ad618ac320863d182e44542f1456b803a152c2bb801f0b6e14d4142849b0cfa1afc3b08733080a178228ac4ad094606b488a882123c90986028806900d61d3c17b84ad0946126c2548261223e14542b58d05218635bc039873101c6355249fc03501020cd4023818100a201a4035874d0f5e152c130893f066a485478a923e84c3011c02f919704c1060600e801f0a960a5c14685b70aee14d42d285a1129218143b083df030207ca4a4c4a3051a0a4c254867d0e1649c43154761895a128c3b08604924f03641f748438626426487d47c3895a128c0e8876181a60fba1c2c38522c9142e1d28aae820715ec0078047052e0a343e183e903e5020e0078081052e0a34081857d0ec2461401a80830ec2210c00780470082010c0148069095a042425180d907da0f0c05781c3124e0144036874f0e9a1e2487f91190a1615ac87d8d8c924f36fc6a18d7924c237b2421c00f008e010c3c14761806a0204081857d002e42d2081c1030106003c0238041008600a401a808100d20a5c084828d1b2e35d46cd805106b61d842bb87c303e6032c03590d90e9e070c84f926d015d1d8600780470086365c6cd835b005209868f68dae8207020c007804700860204034803502e2013c3c182610ec2040c78a88430e9a1ebc11f81790ae637e2421c02900d91d8600780470b6e15dc8ee86030f85098600780470086020c3c180350102152c0348761071216dc2bb868104c120362b988428ec300a4027806b0e9a1ebc87f823f223637e2081c297051a07d4023810f021634d406d80d68107003c0238081006a020c05c81028a1b03640ad4103809e15ec02080430052005400b80350a9601a468481030a1a34e403590d90e9e1d340e1909f0f5e49ac11f83a523ca3552286c0431a12013c020802900d200d4286874f0e9a427c3d7823f101a1d841898d831c520e9486c81c323c920360208069006a142c2a481791b1a07843e1c015002e152c142849b0b6e14d4302892704c3178405285e2820734240278069006a34fc6bb850d0f163da43a68dd51bb21ebc2db85350c3e37742b8880d07d2345a041c081010602ee007857b002e01a401a829702120a340d790b510da07e490f89f68107020c00780470082010c01480691b2e34ec6ba854900021d3c84f92371b4502e62bd854b0706040c8ab408381060dc46d1808106a615ec01a81af22ad020e00780470086365c007808106a620c401a854b04c1020601a808301720d4c7ca80bb06e6363c7368080817702e4041803506a63e5405d8dcc8647037c0fe40bb86e2388205cc06901722a2c6d389491be20c8c2b980ba864702e45458da7009e020c1918dcd006201a401a87c300d636143a7855703a605bc84f82311a9a414c720494981722a2c6d3804f01060c8c6e6803100d200d4084810f1292003c03087c31a4a01ac6c2874f0e9a074c84f87af0162469c1d2917e92930bfc05c8083021a043c4a48d8516e7051402080269293020c54580b91b4e01a402783231b9a00c4035874f213e15244a48d4c951702e404183231b9a01a454582ff1dea01046a68d850a920004710874f213e1d82545c3231b9a00c403480350212043c6f88051151636140e9804101620e948de4a8b864637346a6854900a200c4034806b0e9e427c4a4d2371c411f0e1918dcd0a9200c40348109021e01ac86c874f0386427c91580b0864701a401a810d0212043c17e804307923e5405891250386074c6c2802f0646369c0a38ef5004e37c4024805f00d634946b4874f0e9a1e2487f90fb06721fe42a38e3d1c8a36d45eb4323805e013c035874f0e9a1e243d790fb047e142c71e880d1a4a036c1f4838e8173020c01a8109021e0c8c30c80b9005200c4017802d0f8634fc0588bb1151502e630c832301062dcc4a480b905fe0cd477a80431a6637124a4c08306462dcc17f89491dea010c0404bb18aaa413a5b9cbdd0c320c8c5b980b987b2367c027806907b20fa405c8d1e96e72f744a4c619064601a45b98f151292012c035874d0f5e0f545d84bdd864618645ee8d470c1e0f646aa4bdd80d20c8c17f8ef50106010430c803500021d3c84f87891836414c5ee85b707b201bc70c87f70aa646ba5eec297051a2dcc0fc927910d92dce05a89498c1e12b4251849b09522524861432381060c8c5b98029006200bc0168619006a042408787c30162074c69c4b738c322f745b98be898370e943d887c297d301a401a8109021e37a41e181fd01b602c468d81c303a6012c6bc806b0f021fda5f0c04b17c2036468d4bdd806a16dc034800f18362f741d2809917d2427c3d886190f85306e020800f00d212b4251849b0952070c04b8be90f121fdc5b98d7a97d32f843a7806a97c3043c0858051009e012c6cd8d1b03e2035a5eec041008601a45ee874f00012f7603480350f122f7469f8d770a7e05542f282290aa6)) (q (ReplayFast.packedGroup 6 0x2e46678083197e0bfc77a8bb10052010465d8e6d02a632bc65a80af085e070c917408380e202e46678035199203bc1b185650646010c04140b9806a012414b828d016207e42db81f300e203bc1e18cc900d2152c55783e707b247942f08cb5197632fc0e1803d06ae48bc216906c816302c405c915900e2333c6168071199e02e405880ef006a0f0c0248cab199201a4251828d0b6e0f642c18605197e42dc02b83630aca44643e388190676336c2a985e10dce090438540b980e201246558cc900d200d465b8055017232fc06d8ccf06c6213206dc071006a33240248cab196e015405c8cbf01de01a41f38cbb06ae213205cc3d919ae183c05c8cce816301c40778035001e0c8a024c07101de00d4058800f0092036c0fe404980e202c40308cbf199232cc02f8cb70ae60124034803519860d7491092331006335c3e48cdf0f2a15fc91f81e103a2338a058c071199203bc034810b04c244d40f08339198602c465b815b197e0d740c040b1867209845eb80b0867309840388cc901de01a401a8109078607f41ed8f91015e00a40208cbf1976070c6578cb506ae4982058c07119ae33240778069006a12b4251849b0952330c1f682ff1dea00a40218041197632bc21f8cb506d210bc2a4922f0162070c66d860f199e47f4671426180e2036407741ad835a37b46f483691b7d06b60d68dc906ba37120d6c35706aa38220bcc54902f1064e6618619199d060602e880c82f300f442140839976020c0a9c07101be03ba058d053045248e2041c53d006a0f0c034810903fa02bc0148041038632bc65a8081245e1e1c3c484330f76205c66d85970aa61a9467186e7007a15249358315074a10a48be4081807a152487d4071806a020c03880b101021e0c1c292f68163020c0408035095a0a5c251828d05fe3bd4058804700c207cc1c083f3010201c417f80831dea02c40238061006a0a3414b81f30a9615ec1a985a10b4a06c413591150d0247cc2f3415180c2056a058c2ff01063bd405880610a1902c60388353006a3e5405883d91a1102c625684a307e600d4041832280e3020c01a80810a9601a414b810d051a043c0a8826100e20bfc2bd8ef507060f6c0f985a107b23c544b1802700920c8c146829703e63c544b0896500d61d3c3a687af0ee202c411f92f4816312b4251849b095234146d790c31efe35ba038c0350102020c0a88261070a01c40348dbf0162011c024806b0e9a1ebc0a9805f1b3608fc1ef8df882a7128c038849b095a12a401a8081010605441c28dbf016233d41308069008e0124035874f0f1236cc6bd874d0f5e152c0c08df9047e366c2be81ad182e429441940b180d200d4084810f078607f406d80b11a36074c02581791af1054625684a302a20fb40a88071006a02040a98193155e35e42be81470106152c03485b7067236fc17e83c90a6a20842f0433982f201245f0419382a600d4040851502a201c46cd804f02a6020c01a80691af205e46df83c91e02482a0bcc02f00d61d3c84f8109021e4364285926a82a3054c04182ff1dea15ac28682ff01063bd40a8804f009634520a8c28d05fe020c77a829703e6043c086856b004e05140a8914102a6020401a91cb00d20cf40bc8d171b2e35dc0f2802f12c6248c03583410b3e1d346f187af0326469c2b88ddc82f30514040803523960bfc0418ef500d200c4035874f0e9a427c3d7833902f20e9493583131cba47220bcc06901060bfc77a8081006a472c0a28339006201ac3a687af051a0a5c0f9857b0a96042408780b10bc2070c34090d906823974491817902ea167c2b882350d3e364219cc109021e35d419c850b21b115ae0a98081006a472c17f80831dea01a414b828d009201840f98381067a14560d885a6870300742bd82ff0a9616dc3028535068a25242d0433d867a18446e28c2500624c1a19ec109021e36346ea802f21b201ac0e1874f0162427c93643399aea365c017879f24d5054e0388083006a020403484ad0946011c19e8339070201840a9911512990e06034808300e2011c19e83390092007400f80350102152c67a802b00d61d343d7920b00be366c11f8df90b6e15dc2f085350ad61d820c0c0470a2a06020a9c047010215ec0308047003a007c01a81b11a5e054a19ec049003e37a477a806111010ce687e8047003a007c04180350102152c14b828d067a0ce42bd8ef500c207cc0708a651e2a16dc3028535129246da19cc04700e2020401a818106710cf687e8047009201c4041808100d200d41c08cf5005601ac3a687af067215dc28a805f1b36358c70287c3233e380219cc6111bf101c6041808100d200d419a805100e200ac1308339008e33e467d80010e9a43fc8ca8d0d0af2184468287c31a1d0ce601a8081010601c4130802f00620cd425684a3067235dc1e4892722490ce601a8081010601c401880690212043c0e98aaf016202a41e48d97211a036468b4261805e00c4084810f070a3a446bb83c3067901c60288083010201a401a8109021e09845458071070a0f0c0fe80db0162070c0e9806b0e9a43fc40790d91a2e0ce46ea4071951601c2557c1ad0b4d2a2e1308335006a02042a58069094616dc54585e10bc60e941e183c90386074c04f8aaf0cbe2f5c02890d924cd2f5e087810b03e2017c06b4aaf80a246f46bb4a8b8106) (q (ReplayFast.packedGroup 6 0x7740ec804124853dfe18182fd0879385670a87a699eb17e467a4f7387ee0d0420a4f698032003c0564f4d89b60b4c08c4f2f856a195c26386f499530b4c6544d138c06344a796c347071d3c560df809122d13c061a08d8f89c6363a77ac5ed016a07da748c41b1cdb0c648564e658aa6178a730c5870d3d35be6b786fc9cbb06fc95b4e578292051c0fa4e558aae178a728c5fb0c0214d2726c1f903e6160c0c84e45898a432a288c4cf02124aa428885b7016539063268711129938f626682b325c516ae30f85ab0cb51f963f284569c73108c2574e2f87e60fc41d0928a9c5320fc3724e258cce11aa70cc5532115385642588209c23010c8a34e01898a0f2a6fec5850d3537e62c3869a9bd3129c24c843e9b6715dc6d94d778cde106422cc4d908b11be62fb8de88a231b5c28880b309da15fc6bb42c985921be26fac33324f6010c0eb4df189d21c3438585f719e537a62fe92e89bbb356c3024dd98bda4ae2320c4210cfe190469a4d29856234a26b4c2d309b635a495c4dd58952128c2314dd186b23b126c9c2d31b2537361f484669b7f03349034db987360fda6dac4ab07ed36ce2bc870e9b5f0d046d5c4e307d9369e14881d69b1336247594d1589c63452616c4c91859063e2c3805f031d368e2bc869a801b10c4006438189d20f541c0870c9b3f1364169881d01fa35a2697c1bd1a5d366e2bf918d0d351bfe33386fe9b2706e40f99089016a17b46c98ca89b2f0d4c2cb4d93a0ba4ae2695c2e51a55364626481149b1f41642314d8da58a429c2334d899d4a066c7784829905218ea6c2c2a30dc5360e34a870e8df319b437c415982b2076a695c5ff0bf234aa6bdc3430711345668a84628b7f0e842fb85be9af30d041c44bd3823e2f4a6bbd0750e6535d632b8c269adf336c42a4d6d86820fc2078c34908cd03b618383b2800b03c400280ec9ad3417408c4d65892a12941e94d63858e41e26afd2b9217632a26aec11d027534ce3018d329ab71b740de829c9a53029c69440cd81a203326aac62d1aa3106c8a74ce799ce1dc26a6c0d323ed351e086821720dd350e18c92ea9a270424274839b099a344c1f64cfb898a33ea066c0cd004d34fe17091be9a7713a43854d3985220a0c14b8d0e9a6b08643154d3385ca42c2697c3a10b7d34ae158906f20fe086429a4c37898a0c6461b843c9a53133408a4d1b8b4e08ca68bc62d046533ce3498cf29a2b12941f64d0983ea34240fc4d138db2437c25785850c4a117434f4beb893612b45f583d09a1f41fc908829c9a1b017c6be4d0980be0642682c15903653406021833299fb189429a4cfb86320f2a116c22d053933e627682e70e1d33d62ff853499e71a3c29a4caf898a32ba678c535063233b620e843c99d306f49314ce78d0e1efa66fc2c120f1336e3a482ea99af0b1408d4cd3880a43c265dc4051f1930ae2668c2a996f0adc05381dc996b17e49314c2b856e30aa659c2b7014e41f2657c31923f132ae07e84d9023130de25283ca985b0ac4615c0a7022930a62e592b2984f0c642214c2589c60fca60dc1b903b1305e1a084668d630b343584be98da63cba0e8c35903a11e2e0ce878a97c30d948c448038ab2200a5eec2d1253d1e7e1cd879e82a714ec0a941038a8e040a5edc42325952f5e0279182976300ec91b46d580aa469a2dac6d50b6906de0a081b68e830be43a0439985f20e6239bc2f90e6d208626d8820903b0b3440e480d89be20323b0c4df0ec10f5627483d4878b13041e24b73807a49aa557c4bb25492a2e2bd8fc492d30dc48d049658076414a4b1c19f224d1fe602d87f8823b13ac08e4961808a48924a6c4cf25a120de0318836929301148a449278dae042415d86f50bb2174c25784210a69248e16d90e91ee61c2a440c84b09b620843338464909b12d41ff84f89087141c20a483383d24ae2410c2d30df5207626b9102901f1384170870a901b0e6c20383f290070cac26692e4823b0b8c06a811c8f8f161422e83508f87134c27b479fa2ee0f323cad2c90ee31cac85447618982101c284445988b20462006c073006600323a5c4d50da613e479787fb0bda417c89680b502351a061cd84cb20f6177c84b83d103b6156402290c70cae05b2328c4f70ad7438437d451585ba3d32288c4ed05ce1c2a286c6510881142e0fa81f900ee4a221f3c2a324a90f562fe86830e0d0f161cd840707a10e1602f913086730ce41f943838bbe1bca1c0c5f70a690cf63a5811a867344d403083ec86471a0c288426185ce45ba0fec3bb078a12ba0e8c0310a7a1594036881d0e9e1d3484f90ff062a11c49784193809e0f520b4c4c5073648ea0adc10d021e2dca0a9c5630d4e165a081c22902a903be18c839081b7101432f40bb92ce180c4d840b98d5a165a058c64b0de1020e1df85e080e333242268cde809300d42568297021a128c146810f00e203bc66480491956020c66180b1017232fc17f91cb19760da405d8cb703e6079406d810312c6009c1c083f2820701c405c8cbf016203bc01a91cb051a012414b80bb03e632ac65b81e50106036c65d82ff1992043424d84a9021e32bc21f842f12d20d1401340db895a128c08183f2817701c405880b9197e0bfc05d8ef48173020c0248168816301c40c98083809201c466480ef00d200d414b8109051a0f0c05881f303f2) (ReplayFast.packedGroup 6 0x1c748c7531385ca1c220b3c167029e01ba988c4fb076f0edc865530fa1c213ea6c0d30f26260fe42598a0724da1b5c93493110b821004501839b06324c54506931714223604504804902d14c5e2fe84e907d94c562cc83869b0319ac98a857707e2360405a8c2113e94c5618c8386a6230fe42598a0724d212c48fc831926214c4e987834326214c3e1fc84b3140e49b493484b1261e4c462008a02a61f216442e831923f217642e985350ba233b2931c5d324c54c362ec86530de94c2e1699290a60f0a7c175530589a211d427b52afa55e0fc28dac18f2369074602881d0a35b0ae48d64cb5838232d2081c039020539760678e5ca243087c89052fd852e01242e0828503b9395e017806e8e970b4c3a54927899e249a285ce570a154b7626d92dca3ab0bd48ea4765896e1d9297dc1a5032e3eca94ac4d3252a13da7ddcbff17ee367c5ce4f279d720dac7704f1b9f763c6c0f38f26a5f30aa437152f7896e23d25cfc4d309aa2e7a927c301249d4bd697989a108da26724bec9a112fa26c46cf8908a5e711cc23c89c8a5e34a8c1f652658a9e4992975c4b5160d2f4626984d509a22f42972c4a107dd4b8626984d51459194626a82d30ca14b7e2458a4ca5a3128425583f2a597138c23151f3893a47ca914d22909f14ad62c485348cb3110421f86592567010c19752af984a0d42680c3c91a01328e6518ee1033e3ab2952c51906a14a8e252849708814a7e15a86f4a40f481c429456b8ad613e294dc4d30f860b1c94ad2950ff54a2e26992a6a513082452e51b5a36a4b12941c021002602b2930c14524c149f626786f4a4f30b1c5f45273894212ac1f6526d896e283a935c2b31b2149a625a8a04a4cf0dcc7e7526580860cc292cd2591fb20d6c7fb52618292076292fd2591d720d64763525986ce0dcc7e44c7f896a12cc63f4c4b896a12cc6255237a46e284a92bc04307a1494650f91f7153549362e0804881cf108c07347538ea603fa7dbc4b509662ae2785c1c9038e3c2a7b0c4b325cd328e0ce81a91f6d321e2a78330979f19b433b8c86979719bc7b04b7d896a12cc5be4b578cda2d5a5e3cbcb08ea11ec5e34bcb979611b45e74c9f896a12cc4da4c9b993e11d423d8c9a993f328c2368c9ea4974b9c4ff52499ce63b5c1d68eb6a4870ad497486f4a47f134c3284f759eea3ab40cb8e9c9eeb068c0ce8f74a47b0a2411942178132009a073c21701cd48e625b84b5170548de50a82091439035e25b84b515810046008800f01ad2e2e25b84b3171548ce7f6900f06ce3b4a917c555065534062aa8d00a4570a841518b28a4531dd408c422f89aa4b7c08c422d845e08b2912c4d109ed3e5e7cb92250336069c75652259d3a06847ba4f979f2e3b840cc8fb6a447156432d51ffa3fe2872141c291050608ca8fed1fd190e11ec640521f86a21494213521b88ba0f8a5e2c4b7096a2f1290cc4b71b0948566558a88a423106c91d920f87ae118a903c7d709f12ace5598ac708fe2ab27ddc1e903ca3eea902c2890e1d41e61f382a320f147fe50a81ff142d31f626a82c50679246e8ff8c8308f231f2486c96b023523fe48688ff0916246a8ffc47f08f631ea8fec47508da320a8fbc4d5058a4b828f9c4a507ed47b63eb84fa9f8b0a841518a5a88af134422b4d5f9096417c0dc82dd1abd18fe31f8fc4a19f0e6c04f8409219d47961f984af083a3942853c4c7214d42ee1ea84e92176174c87350bba16242ec13f870aa3bb04b409a8a0a82cf25849578167079d473e26385d10de147360bf80cb03e5420e84186e4a3973a6c92487069a770b6c69d51c98ab619728d7c4c925d5451e8a391af0a6946fe4a4816f0aae0f2a8dec4c9087d144617381090db20aec83f8510a363008400d80d699fb41d467e84aea35f24fc01280d6a35b176c32486eea353189c110423b859608ea8d3c4c70879427607e909ca343127c7b9519989920adc0508114a3270d2c233518f855e02c28c4c4e3110146160848168a30304fc8c08176a3070a8c372517f8cfe1084230517d8846039c14a84ae908316144204f7389c63dcc6125103a11616dc881438385720e0a3d5c213058240943d58238a2f30ae431e86f0a0c34184812517785720a728b7c3df1f19459619483cea2b3156433051498aae17828a3c023003a035a89bc5d50bb633ca898c68522e544ae08581688c47188c32e512789d214d467985fd0e1d44963148423044138563368e149b2705fc16e8d92a24705fc16e90889adf0b1c6b75121884a18aa88fc393095d447682f884b1abd0a4e1499122820b167c0774101853e432a004c1050012040288cc341071d4456325907aa2230a9c614510787be481a058c4c70161440e28c8604a1c7159c0bd50cb858e0baa861c7a710964a423d1c66d0f4542ee19190b5899642d23d1c2cd0426041c26d882118421e8c42880b5036a1e7494d81f2a16f187c34d50b58bb219243764d8385c2360a858c4cb0de61bc42e985d92431248e32184e9124542ae2bd8534829b18b40a650a78c961bb2852c60303e94276166867722562072190c5530641426610d829ca0e715440b6422b816a180c951414d829a08aa836c55103b541762719172a0a713ac8b9502585820baa6afc2d31abd32ae1658caa8ef30114914423b81fa136411d877902313f1632785349f4b)))) (q (q (ReplayFast.packedGroup 6 0x1e4c8b1878d213e057c0ca80b90316121499a40b98172062e0c59329009e078c8b682c99bb61ab46e541e3a64a0dec1b9860f2685062e36d86d70462156c33191c908521b1c6f3853d06e646ca05cc3f90db61b5c18280b90316078a05cc30507f21b6c36b80b9031708c48e486c7059102e62b3837f1752062c6ff8def06a602e21bfc53906fe18546fb45398932129c220876a890b18646f585811c2d06c61ec933282f7013c0af819502f60dec1b9836703610b2699c933b1c0d078e29c853b1ca6386c5d48dfe836308fc9a1417b82be065436d86d7036205ec11891c90d8e379c018831482f70654027815f036205ec40c916322da013c0ca815f0362205411f89631bae34641f491e71b8505ee9948195009e08fc4b1856702f608d430a85970c321a9424281530b1600c417a8193040e078c0ca804f047e159c0bd813f26221d3c8b1909f0f620b248d9458b8db61b646ef88231bad121672f8e1b07be34c2164c6d70db218dc319862f0fa20e542da884f0592324412e8c64862b14f436d86d70462156c33191c908521a9418a908f264906c6027815f032a08fc0d8932d0362057c0ca804f0b161214000458ba66a160430c8dea867708c48e441b1832a013c11f815f12c64cd40d888151032458c8f1833b0b02162c1ef8d1c8b17057c027918703610cee2ae8d07209e479c6fd41b1832a013c11f93350aba0bf40af81b10dba12ac36d829b0942126436b81450c2a162c2bf88411c9e37ec1df8e2b0bd20cec6828e5f0d7a47222c5c615009e08fc4b193350aba1b7436b858b0b021ce4041800a8b174cd42c58ba91c9d1ce60a99335008a013c36d86d70b1643241ef84291a6208c48e48d231a3a1a9439c415fa65606c46688da9032a02fc707815f0c2238fc1f48df3232e00b46a7415f836206546688da9265602fc707826f0dba0a6425586db09420a3c24c86d7028a07cc69392d107de493c0f28581266a14d46e785570ab6057c71d91f91c860e9c6278c510c6a30ba05fc04f211a37cc1ec83db1c7e349c2b6823f0f2649dc8b180bea11b488484693511c7d4cae0d88cd11b52013c0ca93531b9e4cac018836d1c1e0f6471f823f0f26458c1ed8f411a4d4d4e0d88cd126a64d566f983651c454d4e0d881d31293098c4a441d3a66a160471f935319fe074c3058e3aa6a74cd42c08e3f05320a1c03e81dd17521844707535187be349a9a7c6db0db21a6434d8449046a43d29a6c66b1cdd4d2e2838e0aa1eb43d488b53498d7e3392855c6dd0db60bfc855534787d233629a2c2ff10814cee2c0933526754d0e6f78dcb1c56160499a534187b2336287bc6a521ee33328b6c37322d94cfe99f8ccd1bde0d6c6e5533fa67e32f41b28dc2a67f0d5c1b88cc0a67b183c715533b87b2371a70bc60f1c2d4ce63078e66a66f368402e8deaa66b1b7436d814505fa157429a53338c1e375a998c60f1c9d4cbe30a8daca65b186470b4d239b4a258c691532b9be6373c1ad8cd0a65314f429d8ddaa1f7072487d4f0383923c0a8a5c3ff0b961d921acc53d06b2452a993c42d0a8a18ea992c5670b2d360616384b71b014c8e2f98be8a6430aa42e687649a571b6469550c58736431298fc0310a820c520abc0390a8e055a98dc1c90346433298cd31926363b4298ec47320314c3e9878ff51f9a0da4800531b9f9a0dc48005319a6323bac1ad8fdca6330d5c1b28ec2a61f4c3c7ee835520314c3e19a835d261d0e761ce83d08f1700ac3c551e38056478a241c44f09054c4602791e2a22f15cc88b530f9fae0d5c7fa52bf87b2182c81e408183920202936d04108663cea934c03d02ad481e2699207254d47b626a84f921c2208224bc4a5092e10f28d2c4dd251d127624e85088ad7134c2b5518f88022aaa5f1c5cf17c5462e25f9064a2574bbc2f086dd234942ee2c886b69b030a8c678c7c319b7336c403464d8c9a4a7a379c747100103be3798a0101de04745f5c20713f503be3798a0124da49a4077907b2631248e38890ba81df1bcc500926901de101450189f5058a36042598a0724da195c32589fd141a0a7c23f91ed05d51bce2598a0710b22174936926909620abc98686f314221c5495f89230de11bce2598a0717d6199c82e86f297d71bcc93684b3140e49a436b8beb104244ac4fa4beb8966281c936871d141a49a40778d8110a61f5c2028a0308fe13ea379d26d0966281c38e8a0d141219ac24386f317ba20844fd811d13e91bce93684b3140e1c7450684751b024c3a077cd810966281c93686d724d212c48c78a0d2622280407789f9070641ec2ef871523f2284418c8a0308fe163c704900f02d2462c504866b202d03be2598a0724d249b48c78a0d1b021b5c0e186f30b8201240b48beb141211d40778a0d1406163c8074beba31e2834934926d03861bcc9888a011b0212cc50386d7096205a450484750ba60abc9868a0d10b2217480c87150dce284433590170af233c42d046f3a4da4c4450082af231e28346c084b3140e1b5c93484b123f21bcc37a8beb06321c540b48a031422282423f866b0b1e405c8c5900ea6234c648c78a0d24d20e6c6c084b3140e49b436b84b120f6177c32b91f913fa0c6421c829f140611fc70484af09d24c4450851eda3da1eb298cc20d13f1463e93692690966281c325907b13f21c741068a008e3b) (ReplayFast.packedGroup 6 0x5142868de90db61b5c364865a8a1b1b7436d84990dae129c2228e1b0bd210cc30685cb1829120e188833b03a206ac05c84990dae129c241855b088a14343098e1b086614f2286ce0f1c860e9c2198c0a89070c442a0833b007607440d582f702ee02e436e86db0dae1b640a284831c1e0e9c6078931125e304418985c30a6a1ecc304855f0f5e38fc39791130afe36a4723867322b5120e30a831183a206ac36e86d706220e1e8a48e1286230cec0e881ab066a05dc05c86dd0db605146f483870ab61434241842f180624cc18844838dba1b5c2f08e26870f0cec6f481d103560cd40bb80b90e7218bc2198c03070e14e4241473981720a1c24c807d0752045458346c5a22649ca331c6191c7518be05c8e530b4e342a306cc0f1262302c29a86330b3230322f4cc03085a382a2e2c6151c1d14f660a85cb181514e636e86d72291120e2a8817701721b7436d81451ca6120c29a857d0aee36b49108e4e890724cc2168e26867707440d5833502ee02e46a4917b01720e9c1d48d530b4e33aa188d3150a6907460e882c98ab61b6c36b85c483a314f42b28483067605dc99481d10592165c40a90ff0fde35820e8c33b094e126421e853d09060c4419a81770172074429c842d19b914f61888dcf09060cec19a8177017237a46a7842f0a730e3460144838db61b5c2f4853d062214e46e78cd1067605dc721842d12d21ee485f84831ad514f61888539067605dc352850d1c861aa429e8e468a1b156c28645398a7206a465e45398db61b5c29c85e98ab617161188de90cc514e6188833b066a0e340bb86db0932129c21e85c50aae06a466e842d033e267465c92ff0a71171630a81a919a916d636d86d90b17161c120869a8a7b373c6a789650f6643fc29e8587223636a229ec6db0db21a6434d84490482445c6d4433b86760f2e36b86d905e2141c393433b86760c447258e671bce0f2c30a8e5a879714f40bb80b90dba1b5c2d385570bc2395468883a5038600dc18987b70eba4c041ef8d3686770c443078e2286230f2c20683cb0aa205dc2da85c50a1a0c446e58e2d1a9625943d990ff0ff2359a188c5b5067605dc226850f0f821f1484f90bf06221aa44b491eb1a810c4619d85b50796199c2e285510a1a143c3e0909f02ee376c188842f1aad0c46018931f0622162c1d281b08b8b154436e86db028a166429a84a1066a129c3338461111e113422a8d668b6b0f2c19d855101721b7436d81450b6a166429a893f002e41cc36186c51b6e067443345b5867615440bb80b90a1a16d401891d91c6239a44b491c30f7a36dc3ab93108b6b0cd436d84a10db2129c6ef8579104a36640ce934e8b17129c24c843d09420cd42308e531ba6389c2c5800a8a1b1b6c36b8de90cb50f2e1e5850d017215448b8817705320a3c86d81f514ca1b642f98ab68a1b0f2c05c855122e20cec0bb80b921b636c40ce8a3687970374286433b8aa20cec0d8840501720f2c2d4433b86763352286c4a1066a02e42a891711b690cee2a883350172128424c84a7197a150419d8cdd0a1a168c2bc843d199a1184670858b885a1aa42268c988a1b14349a48ce08a1b337465e8551066a05dc36e86db0942126425381450cce10f46668461085a113464989c90b3214d21e5c6cb19c90cee65e855102ee1b6c36b8cb11bd2333432d86a50d763384226900483631b7436b85e082ef06c41a981770ed64cfa0d5c0b9095612641e685a7079505de0bb8353017216a40d880b903561de499f41ab8932129c286417782ee06c49aa8cd082ef06c40bb8367035505de0bb8cc083c7078c19d8def06aa382a19dc36906ae37aa0f1cdc31b8e0d746e541b18b16078c1ac81b11b9e074e1ac80b903a625820d8c1e306f20dec0d8833b266906c60d88dc68b17078c65e93350b0233641a9835919a2183466280b912c2157414c8287175248d40ee45398c1e336219dc5812679078e0f18359067512161b48e2286b305142a890aa867733441b88e2283c70dcc1b78ccc83570dec6f7418b8c2a384a0bdc6dd0db60bfc95a40b9835602e20bbc3631999057e36d86d90b0e1a6205cc19502be02e465c81771b3205ec6ce81d11b4905ee6d282ff0dba12ac14d84a1093205140bd8db71082155c997417b8ac61aac7a38d3c82ef02e40af933502f636742c0817682f702e465c817b005a34f20bdc0b9032a057c65c8da5266a2f846db857f02ef183c6d840b984de06540af8567017205ec40a87af12c632b40bb823503c643fc40b818b19ba14ec666835919820cec1a9836f0a7232f219dccdd046a0dfc670861d05fe333484f813f0dba1b6c24c86d7094e051419d93350a6a32f421e855705ea10b466a880b193a1714187433b846a0dfc6708299051e16040fa8cd90676079c1a38c4886ff1b6c36c8dfc86b31b6402e8363232a445c8e88ce086770a6414786d903ea33640f38c5d0cee315a0bbc17722b6079c9a38cc083c702e40af86a5031633743568ccc82f702e40af817b197a1574041418b8db61b5c19d40838dba1b5c30c8615198a020c66a417b8172057c2b381950a7a05ec66e818b06b2165c660836b0c1e4d04662418b8d4a1a9c6708ce50db61b5c36c860f19b21c8c128882282f702e40af8567032a1b6c36b823121ee472205cc15f02f602e41b3804f1f0502e60bd87af102a)) (q (ReplayFast.packedGroup 6 0x61617e8303234d001e02b82fd05fe4cfc29181e31dce061429c89c9060e26e400384e920ea1334471400780ae10ac18381ad13b612cc42b851f0a4e0d4c17e82ff24be3b842d0854506220fe47638cc719960bcc4f284d30d8643b477487fb100215bc30e87cd0e8e001c2d985b10c35001e40587d10f821cdc003833e8a73148c17e82ff24be3b8428f852706a6168417f830309c614e20c2c51f0a4e0d4c29182fd05fe497c77085a10a5a0c0c1c5843d0926131c2f08ee3030a14e636184608a47147c293835305fe015c1ab836f1d92168413785a488df4bcc4ed846f1399015e293835305fa3ae417f8eb506c63aec02b84ffa4e24c62255c2ff06061e1202bc2fd1d723afc02b84311d0906164dc85cb13c5015e02b8185026a222a0c2c05706a60bf475c8185035a0e2c09a841480af147c293835305fa3ae417f8eb506c63aec2d086c31d82113402b84671315015e17e851f0a4e0d4c75c82ff1d6a0d8c75d85a1263206b40c286c324e23b0422684ab08f215bc106820700ae0e2c27f92f3111614e4272872680af105406e80df1cf239c402b8073233513fe1c5907b129d12ae17f83030f0a276a241c4e909050c4617f82fd06223ae476383551da50c4617f82fd0a820bfc17e8fcf06b63fb20f1c2ff05fa1e0c66441d189aa0b2c91441ad83a20bfc17e81e3062206b41fc85070a460d5c70241e383a20bfc17e81e307f2141c25583571c0d0c4617f830105fa0c0c188930f0a0613fc25741d185fe0c0417e830303a20fe498785050a02078c0d684ae830b061417f82fd0abd16661b98dd08abf157c75a835d1d6d157e1b483571d8915061b683611f9106161b881848a7b098c32e453986a60bfc17e847f25ea4c644e88483026a1c9a0a1c7fd09f505060a0814304f9148e70485071c6512ae9a58e3689070bfc1819308862b0bfc17e8314871713147bf438785fe0bf41acc59f07190cee17f82fd0d960e320e8c33b0a0e140c0e8433b85fa3f5c6e38dc506210c56206838886271f541d743118a02141483a42c987f208c617e82ff0711079e4e4847513a1074e09b888483a30bf46f18de709fe41d20c2c2ff05fa0ddc1b28fc682ef150c98d416d8a32148c2f2405180a200bc86640bf9a02045205cc2a90b9a12dc37240378b0a201200bc1d1006e061470580b9002e1de4111933502ee08c470d8d49086202fc707853b1c2e16042c1857f1bd64cdc0b68e1c817f061405f801683a300dc0c28e0b002e4cd405c87790462386c35686a91c3a15e470741b18d1211820d5c44f1ae5061605c8185002e06a61188778830b005c2ae8499094e110402290c682f701142ae90c682db18748ca88270c75020e3088e3e806f00dc00b93350c32074c6f985770c2237ea01bc33507f21b7400b82fd0db615743628017266a157401b80830c2233442bb8cd8806f185c0bb80b90c3218440bd8e4f1b6200dc2d3818502d905ee00b933502ee02e42bb8e3b1b52169c0c28cfe82db488468340bfa66a0d64189403b88c61a7201bc19d1b61005e00b8617006d005e01d801706b202fc71d401782da00dc1fc81ab002e05dc05c8dc302f637cc1c581b11bee169c67b83a9035230020d8c0171b8605ec6f9803707f205b41c581ab02ee02e425584a1074e30040d08d9d0676181c6fd417b802e370c01b83f9035605dc36e86db028a154401d8df7074e18246fd85770a6a0e244cd416d802e05b41ac803707f206ac30b85391bed05b666880bf8c3200da01dc03707f206ac29c4037802e05ec01b8cd106b2330201bc17b007600dc00b8177017202fc6e18df305ea15042a882c91a8a37fc4b287b302da44ec703416d8abe15dc2bc857d1bf6380c6ce85af0c3a04fc39740bf86b205ec01d817701720a6414781b102da02fc6d441b186b206740e88da882f700ec30a8037802e05ec6e18df7198202e42d38cf7006e06c46f9855702ee1b6c0d4860f1bf614e40f383a51b3a1ec4884931083cf4bfc202892c836302e42d38cf70aae05dc36e86d703620e9472a81c31982079c6ce840521b5079e0ce804f26221d3c3a6875b0f5e4c0411f8d1d07be37ea0bdc17701721b7436d814505fe0d641888dcf1c76169c2ab8cff02f614d401b8da90abe160471f81e719a20674027925286230f6405c8299051e0c440b6819f0a790c4699982ff02ee02e436e84ab0536128424c814506224cc430785a70aae341c0bd8841006e36c4731831502a6397a188c8150f5e05143078e4f0aae05ec6d8896307b634b20e8c0b905320a3c0b6d0b910d900ee36e86d703560e1c00b8deb06b2171200bc1d1007605b400b8e0f0352331200bc1d1066a49cc2a880b90dba1b6c0a2801682db02e436e86db028a120c1888551002f15dc29a801702da099c41a431183a206ac29c83110a1b185c71d431183a2120c19a8311007602e441e850d0a7b06a465c450d833e00ea241c33503a249ca188c4ab25c900ee188803b03a2120a188c03b03a206ac36e86d70aa20c442f08dd28907371c30c8dce867720f41f743138aee49ca188c1d10076185c6e3403b83a206ac17b817701721b7436d86d70db2051419d803b0622150424185510a1a0e9c6008c0f126224bc60883130a6a1ecc2af85990aee15e460686090b86398c334872e8a1b120c2a88311067607440d581770172) (q (ReplayFast.packedGroup 6 0x4a9c42987d701760bfc27d83f907e108c642e888e81ab0354447885d01ab157c3358057004a001c4d3405780ae0354202823081ab074c2a182fd0606035202bc1d30a8615142af83dd0e0a08c41fc84f90ff6212c9458667095615140e985430abe0f74382823107f213e43fd884b2516417c01282fd0606015c27e82c903ce11448de88e2859315142af83dd03a6150c382823107f213e43fd905f10964a2c02b84fd0906009439482ff20021154206888e80af00942af83dd122e19ac48940258602074c2a182c90966015c012888a80af0f4c17e8303237a015a164c30106761fec0e9854307ba1c14164430186761fec00381d30a860f7438288d10d8a267425984f9060215ba19dc2ff0a8a074c2a1855f10964a2c333846707ba001c19d825b12f90cee17f854503a6150c2af884b2516199c82f838709fa119c16383dd0e0a046c05a80bb07e21034447845108aa0bfc19d900089d704f42a4803d0e750e1e003854507ba24241c384ea90bb04ac471405780ae23d21eec1250a8a04741ee48578cd64a9a422c7290fe9210642585af254d11be2708706804b327c012841308dd0c0605d82ff06020fe46d543f781760bfc18084e907ed1fbe2698bdc8fab0b44991409b8136075a3e8c71521d11d7631992f88eb736240cc81a71f81079e0f3847b08da277a39cd0210c1e406a2f4c7430dc9044e14c81128a63068c0cb81a51d5d035625a84b301aa1d3a296c3f90bda49e2293c2cd17d1147e84192b888df0c0417e8738885f0364023442ba3ce1dfc0404315816a32a2089c01703b10446169929481ab46f44da40bb8bda14b4293800703a6150c05d83f901aa04440898605062a103420489b113021d3c93c431583a63572089c1110c06044c18a83dd840e21ca089c60301760444003840d0fdd044609a885d01ab04b408480bb01aa0f7423790750992074c2a185e90bda001c29685310eba147c2f083f905fa1c9c3ad831505460444215903b1e863f9421789d709a61d92088c1d30a8602ec06a83dd0bd2001c29685270c0a14c4084846f20ea044c088851f0bc241f2237c1d30a8602ec06a83dd0bd217b4003852d0a621d7428f85e107f20a1c14c801708de1c9c72d875b03b210aa3adc99524f227ca237c75d0246196c23784f90e0b134c26a891e88df1fec3fe884b20c623fc95c846f13e5196e00b8299050e0762298c5e907f210143ad89ab13620a1c14c801709a64c844a380a703ad035609681d30a86150436c81090176001c28f853105fa03541ee90750bd2132432d812b0e0a3f74936888a8e0b210423d888a81ab150438285e90e5502ee00380bb01aa049c18a82310fa902ee17f82fd071217b442b81d30a86001c48484d50fa21fec425884525720b3c05d47d1800e074c2a187d109662344362899c8fa313e409a87d090af074c00382311212260416288450ff6150c48484d51302083442689471336234418082fd099a029c1e648459096417c0e98543000e0bfc18082fd09aa046c95c80b507de13a41c489b089d7083c47e40d585fe0c0427580d507dd1ce626687389083269c206889a904f0a8c6144825a0c232aa3fcc48908b1007e1fc801e8a8309b42a0800711a20c541c38541041e22ba2a0c12d0a811fbe4c087d5840e259a012c4b311b9007e27482ff003e0c04012910107d91f4620088848f830ffc8c747bd86ce3ada3dcc4f50f631f544004785857242823c1c2e703f51d7625b84b513811d6e08484cd20e91d3e25a88d68e7302741e64737a0d64c0a397c4cd013a0452334c2c70cd11b1617e83032379037e26780df0ce70aec08a4669853e430c865463b842619bc11d462f86020bf42ef809f212d05f62b8817c8c1b11547af460989ce118a2f4c6d70212133c83a45c585a24a522d9c2c7247d150600385b30a8204ac1c3820f10cd16ce09588848b5f199c23343d387a6151624183148a8304ac43f4483825a04d442e43d384ce0a8c0e9830105fa0c0c2a0897b096e120c4608979237a13442b787fd20c61b942e0914b0b9a25cc4a184cd014e0f4a2a0c5410b5e0a8c2a2902504b6231a2a0c1d3000e0bf418189a3090623448de84b70a8226742d8c7fd20c62aba2d7c2a30a8a16bc25b848305fa0c0c1c391bd041e24d449984d1155e426c2b745af83a6409412d897e8a8b099c0e982fd06061ea483185450b5e25ec8de8aaf139916be2a287ad0fae1ea4831826709060c0c25b8d850c5a453c2b784d113922abc4bc456f800e0b242a045458f5a1f5c24181d3000e234447488e3096e1344164c2c909f115064d092f52449120e17f91e10906231c09588788907120c2a285410abf23ec09588a48a8b074c2a1c8e9025622522a0c4d3054640943d3884b254e14e633384aa8a47199c945431590fe001c18a898083a7074c205823089ff130c27087130a1111be4e2848b12b9074e00381d28857172c2e6894a87171374231433f85fe0c0c965431185ae2112179c2d72111078e2a190fa835b071c786400785fa0bfc00381ad06a6147c29381e2835b49641b2837b06e23f2a0c2c4e5095d015e3258184800f0d4c29382ff05fa001c291925f09fe3b82003c057035a14b428f82ff000e1124179835708e611bc1c58185137a17844f485cb1d950bce1a985270a3e0bfc17e925f1dc2078e2d086cb2631) (ReplayFast.packedGroup 6 0x36e271834101b511c62388d768cc725ac08c463f8bbe32da317c1c124c517a62048f8c8ba313f438545b589a212622cbc6910d1a06922c4c4df08ce11941ec84950a1115f615d84cf25c515be1cd82bb099e177c83d80a71976200c84b45658bbe32ca2afc4d309661d0c55745498d0a18f429a854081ab06e485781f320fa03540eb40cf8372023c06792b68a8b0c1c1d745438f620eba2a0c4e50e0d144e26792a9129a142c289453f881647a229cc4e109861c2c27e870c8a6b17f42fb81a48a1f41648a9450d833a08fa285c2b922f246b485085d5034913f62bf90a10b6e06aa255c687101d12862bb915680cf16dc2c081a48057012c0158066893312cc27b4485863a028c1e6448389d20e842fb83f288c3010c6808333088b156437a4007800e490a215c007239d0fde003892287bb001c8f243d3800e18fa1e5c007226d0f1e0039126875b001c85843ab800e39421d4c00719e90e9e00386f8870f001c7174381800e0e0219fc0071b7d0cee0038df0866f001c6a640cd800e0332191c0071a550c0e0038d0e8603001c69c42ff800e33ca17ec0070a150b260038322851f001c97f4273800e249a118c00725d1022e003808a842f001c94b41bb800e06ea0f8c0070ba106ae0038732834b001c29a4027800e009a0bcc04d01c61d4c0bc419389ca1a14383418b896e134c2f44179805e0f1a0a9c5071c3500ee25086d9094e0dfc01d40838d7217ac8a2843e806306ac1e582170062020c0a9850d1c1d054e04186190315044e00b81130462362a089c1c9038e340a041c0830dba1b5c2aa85e28107005c14c828703ae3e540894031842e005c0a98d871c1e373c2a48031038633441b681a321b201440258df31a4e0fa40414031842e054c6e78e0f090a085c0a98031002e361c0d18cd08063085c0a98dcf1c1e09cc0418e23002e1b7424c86d70db2129c84591030bce399497783a51c8610b46688c03036600c40f8804b1a4d054e13981ab002e186403781a51c2e371c00b806f0dba1b5c36c8cc506e605e40e185e7220639941d281e11c362dcc3d9909f0f5e205c0c981531c3a1b04147417986e6005c037803d0dba1b5c0bc87f7074a1e1c2f087bb0aa6386c4b48e0a84e7085c13986150c2e383a147ce1d0b6a3682139c6631c2508c60e58cee842f06ac36586d70db20bc439141ab842e381c0d58e4b046238dc6ac80171b2a09cc6f3854906ae2ec43d990ff19ca005c6ca81990a1e36ec73786c30b6909ce00382171c0e06ac7258231032a153c8c88e6f002e365436e86db0942129c71b8461089a09cc4cf85350afa065c6dd4231846209ce10b8e071c6e0d9467242318356392c10b8e070db208c422482fd04e636ec0d7815f18124d346034273800e085c70381ab1c9608c417e86dd0db61b641398e670aee0a3c29a82c913590bf63618e6f089a38da164c4490db61b6434c934d13490a3e00b8d950a9e152c6f3842b1cb509ce10b92211c0d08c610b828f0356392c10b8e07002e365460281af1b76339402e9117005e44120d5c2171c0e005c6ca853f1c6e0d8c0d58e6f089a1aac19b8017034a36520d5c0171b2a09cc10b8e071c6e0d8c36c82310b6a36ec164869d046a06ac87a42c9842e0a3e25084a708c508c61b18565002e365429f86a50d7a165c73588170f12040c6ac4217802e365411882171c9609ce0d38ce4842f08c46ac8195042e39bc00b8d95050e126436b8295094e15ec8b08e6b046608a41398de7088a10cc63189752156152c72d8e370c3a151c354932710561cfc2e6926884e7001c6ac80171b2a39ac1148295050e08cc36e86db0932129c2a785351c6e11042188974846338dc10b8e6f09420a3c14a84a70462379c6b9846508a220dc6dd8247046e31c41b88ce48463085c11885890af639bc7258dbb1ae6114411b90d31ab108c610b8e6f002e365425084a70462392c29f8273245a20543d78d7308ca457441b8dba84e708c4725837b19c908c610b86dd0db61284253854f127e11941a842178db61b642c28d73042e392c36185b504621a646dd844900b209cc164825723710b2611a8e37002e36546f3854923aa3562139c2171c961b0c71b858519ca0dc41bb8de7229a387a10bcce51ae638dc00b8d95005e069c026837b00da1d343d782170d4a16d41bf8dbb046a438a10bce371ae6005c6ca802f06f6069c026806d22c6206429f85970ac2399c1ec821684631b6c36c8da2842f186470f41e786964b6a0e9c6c30b51056e2f3855507990256003808d042d0226003809501110356003855725fd01ae003815b008d00c601891df00d5009601280d51e0e0e9c78240d587560eb47e74025a0223c341d48fda803f10341c8400787ba001c455812b10c5001e01281d30a86001c1ee8545058a13540f3801f09f61fec82f80d50235079e095802503a6150c2a2820d116a03548fb874f0c5e4bda06ac0b507ee001a05dc27305d5015e162822e804b074c2a18541067e079c36281d30a861504471847511dd001e0e98543004a015c05d8007134e11ec118899c8177035429c80ba8463035402b82fd235e001c46840bb8462157c61080b5017508c602b83dd0461035602b83dd01aa08c6003890881ab157c06a8c21016a08c405d8057004a074c2a1847308ea269a05dc55f03a6150c2a283dd0e0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43404592fc81ab0b740dc81f3030e1b5c15c80d50116043484c40d585721b5c16e81b925fa434406a477589ca1a1438882e50e151d4e3fd883f0d9d1bce3bb905f20c61fec367d1830c2e13e2362d0630c2e460a0a2c4b5028a4bac0958a38828b12cc0a28b09025628ea0a9c5ed0a410516174814518560ba40a945d1853e1eaa242c4cd090911c616584708b33134c42b436b86d6166229cc2dd2399143625f885c809f013c28644ab897e496a14cc4cb2619055e114815685170a2c14c44878e2e12aa1e3c5d719d10e1e271838686770b841e3422d802e08b2180c2e106750a6614c830082a70514106812b145d05161628147090e054c3d387ad20be212c3eb811b0a7202d45858cab1602096c58580ef028e12c458786c526160fe45898401028a13a48e98b05261a20d418c801e82a70b140a9907b0cae4c1c57f4539858a121c08d81470dae22b407780b50a6710240b4920b021e04341a68095004e0c9c87e452f89ca437c31785968a430e6c2048c2486ff13942cb870a85b71394143c2af05b61c542e887d083f71b5c8c241d58e2202c20d9d27f21c24c2a0cbc7bf0c0618bc17f41818c960aec8758c2708863e5412a415395f608345814147896e051c521414b85b61c640fd4149a5b21b3a0a3c4b702562c420a2c3f909662c2497588ad09620a1c142840101de0e6c2748b05095e43c418c8389083e02640468345004d02ae66d84f681531c4c29c409b8572177c9424015802a007609680a8802b007400a926105720adc1bf8180802b005400e8149028a02ac0a3809b040e22da0a3c20710e1032636b91768157005400e80ab03aa257c2e08049028e05240a5814501921b5c40b829d10f6260c15f8205024a04dc4958905036626340a9858d07fe13540f4861b0de62132064c52f0a4203242f040ab803a05240a281d7056e232a00ac01d002a02ac0c0c87b028a052404d88ca8193029c46540ab83c200740a382f301560c441f482f100620d4c0a381971b7606047034015803a083c00a81450292026c0648147029622b4453837f04c61b5c15c88bd24c20a7c2e08533009223dc3a6c2e505390056174874d002a0dfa3a6c20f0e9a0a7c432826310e91d360a48145056e075c05392610a5e14840a385e10e9a047c172885f0a66228204dc2b70135007600e8945059a083c49045338a664c0a39fc8331951143e109909c82a724144c6898309aa046c3ba884c81570b5c40c40238682143a00ac01500461cfc0a9881701551cfe0a481450e7e1d4c0a9473f8292051415781d7003919ce236822e8cbb0b9c34290f30c77373467c45e3a57a1422299c7a720be212c40145298546337c371437f86fe09bc3d9437f91e223ac33988c305460dfc46f90250f4e1ea482f884b20c632ac40e88a711ee18ec29488bd105648642f1452984c60ac429988ac86ff23c4339837f11ca12dc42c88c30296051413188ad0a5218b411982b10a67082445845298546337c90c437f8ce623c42948521028e14cc0a284dd10c612ec25e873f11b2234c32e841b251e45cc736826306fe4584456878f02d1218e42c82630f65216633988c311d623c415188bd19be1fca3d9c20f11591cfe25d918b11b119ce478825b11d619cc453824d117a1cdc3d988e48e6f12dc15187370fe519ce09288588a7b12dc90c82e3a1364c12166c2cd02560b8a176c4d510d10b8e171826f11d50b8e17185210a661a94176853c8c77042c33942ed84ae0bb439f863a88e303f4238463b914e230c46f82630c7622f2176c6a505da0b8a401cca91dea4ae2176c521028e14cc0a2825704c619840d984c7083610fc8db85290a664a3c17684668e7f049416642e385c6049408f885885c70b8c137825704c61cfc44b812b11d51cfe433801d10c6200c39f812b02a51cfe39f88bd10ce230c453863b11ca237c26a82eb0f5a1f5c43488d9098e4192434c47b0931218e401873f10c60bac09587a910ea224444e90632585219e16282c11205218e39f88f105d61ea483188bd2586239242ec4dd0a11205625b84f685c7007443d812b119503260a3814905c6032239fc29f05422502390c4d30df91b3e01881688ce71b64173907e8bc7230c45e88e511be18ec40a42ef8db205a2176c4e50d350b3600e815284ab133c33941c585d620e435a415390f608344344113855217342008764803b0bb400e40a9826a216200ec01d02a604d409685210dae14bc00a80230152178c089415384be1484299801d0dae071432e852f0e7e39ac12a85e31ca6185c0a9425584be1484299801d0dae071432e873f0db21c8473541c5803a09ac17881c5032e24820e2c01d05e2097c401826b04aa07140cbc147028a36ec0cb8d94838b1b3c36b86d9028a249449c893b126e24a415384b704260b346538d95038a07243aa8e28803b0bbc0a4814b053a04d400e40c9819207ca415c8f10c6a23aa00ec015003a008c08480a9008d20660a4814b055a4984926829c902f177c15c92608d7b137425f841b20ca1af42324815825204bc453480f897e1422401c12f0f6704dc42c47538572075a3a7c4e522611d3608486d7057641fa3a1c72921411cfe4aa89410c6a255a39dc6bf0b451cce34a87be851f195c83241f983f20a3c0f94705a3560bca37cc0fd14651b16587927f1615006600c800f0155) (ReplayFast.packedGroup 6 0x26dc1c1820d12a109ee4a687e52551050e4a692a90aa615244c48131111902fe15d889105ea0be405f871113d612d41ff827b13aa43ac2e08143075d09ee25a82f505f60be40a183af0b821eac316843518e613ea0a1c7d3028502fe1d282bb099e2244954894d0162170431680bf11ca0c4c28887e51222276426a827a86270e94472889105ea0bec17c89eb13aa10d41ff83130fbd1f962a9854889af09dc470889111ce135c25a84b3096e235446d88f30dae230a299c0cb0a6514862f680cb0a41135e42d889111ce135c26987e70f59135e13b88e11122239c17d82f911f213943f288a9020e135426b88cd102a22cc47987151c6a484a459c8f904ee238427284d7119a205444888e70fca22a426a88de902b224447384b1096e0a1c47947e189aa205226bc8f910b6083445992a108af081c45c43b185ce43ca13bc3b1117e233413b8127115109de1d882771122239c268810708ae23e426b921688af041c1d888bf119a09dc44888e709a20bec17b82f909ee484c3fd86d10fc223cc22b87150cce0ec445f8d3b119922fe1d8889111ce134413b82748fcf1b4c13c47e5824a216a13bc3b110b6224447382fb05ee09dc22b87e70e921eb41d888eb11d2233213bc3b111d6233444888e7096e23cc25988db096a235445f83b111d6233442d84490d4a1f9433788c504ee1eb609288a884ef22441d888e711d6233425a84b311b6235425b88f304ee12c426882c526061e9c3d6905f0fae046c27d80b507f210044678319073647e4274839107e6176412b883491d70ec409a885a91d30ec444888e70966236c25a88d5096e23cc13b9302917f23b4435c64b20f6083445943b1912204ac449886b0256134445f82f505f2221c25a83ff0762095245fc89f11d222fc26888df11b923a644884b7097a26ea472c89111c6272c25c89ba91c712cc25a89b291bf1b4413c486b825621aa46ec11f10c1236608f8918902b041c17c82fb0da212dc3cb87fd102921ae096886a917f2244449486b90fa1fce615820d10d509e617d82f9020e484a13bc29f054222fc46088b284eb0bec17c84f704f21fec13b82750f990b8e25b82e30fe509ee17a82fb05f237946f0921284f30bec17c80ab04f209ec90948d78242221a469c4c7050d1ee6274828688c30aec267846104a9048e091813110c10ec603e87b90761234609088a289af0bec17c86d309ae1f32465c12312211abe2c786ae8fcb23e43f288e0918f36cc2d048c3918605a221fc39b2476106c087810d087e0d34947443f804e0c9c21f48c3821a043c17a82f71bda37241a68327004d230632b907a917b05a429980c7085d22de02190688233046445ac451104122c601884ae915f226444484bb113d22b6196832b001e4a923d2c2f505f21e92455c7a70201229e1468285015122961ec8fe6914317542cb489d85ca02a23d2c2a3097a1e923f2c2c70fc9226e1a0822c8fcb0bec17b84d70cd61f9494847a58b961e9461446e58c5a1b942e08c368efb0c6467d81f10bb233b403344919af2153c1c74119820e0bec17c84910efa046244bcf01016a046c610877b0cce214c6ec840b0682475c6d748958d0a454a3eec69508cd12ee17a82fb0c6612ec3ee83e689c3138438b850888b319bc16580fd08b1224609b812f10b5223e1519302845b139c94741cf839e08b2445c57b07e1221679786571a351cfe82f884b0e7d15f61cd82bb053215f408484c70dae12bc3e883ab0c5e107c0d283371e2a36e41a78026802b06c426481090682005241dc1b10992042420d9153002b00c491d83a10029125e17c82fb0f2d10f6203883a883b13143258497087a380420e887f8ba6069243dc061106121e626186f4877f0efc9174875858e0a8c175487389f613e426984d517aa11ec5e64871833a068c7bd48679f7a08dc7b1486585124202431c2e52111217e93c860b0ec9217638b846e9053137c2038d7e82eb079402a817482ab08a40aa467b8c3a1aa433d41559052055242cc55307a716e40d24015802a0f4a06ac01501a907ce00a81f2850f005414342db802a0b6a1bfc01506fd14be00a852e832f00540cb4533802a14ca033c01500cd14d600a85348b2f00542cb44fd802a13f2285c0150a15144e00a85128a9300542a440a9802a02a2044c0150111025600a8094806f005401b4805802a42aa003c015000d10ae00a842a87ef00541fb43dd802a0f723c0c01526890f2e00a83ca8677005419d43ad802a0eb21d5c01507550ea600a83a8874f00541d34387802a0e1a1c0c01507010cfe00a833e860300541804337802a0cda066c01501990bfe00a82fe859300541644273802a09ca118c0150461022e00a808a842f005410b476d802a20120f8c01503e106ae00a81aa834b00540d24027802a009a02cc059233d0fae8e086f0803b00542db857f07d633f200ac01d04160052166c43100721db20cdc7810205007600e819b0599007600e892b03360834490419b838600520cccf7903363efc0cc8eec8337069c0cd8eb090af12d40e848339cee073477b475b8eb636247be81a11f4513ce25b84f3155d20ae0ae8c1a87a70f4c6a8481992c2110a0d8c41b09c60d2c0d8473589961bd2029c05300e61cd240bc21b25811db6071876c8fa3107486247b38212139420d83bd235d1eae15d927c83e7)) (q (ReplayFast.packedGroup 6 0x6de16b825104d606da22bc2d709b606e431f911d15761fec426443f85ae06e465b911d0b8238a20dbcacf0f462a4207cc20d14aa083c51e81e11b262a4403a826314fd01d626d86d3058a041c14f82131ade4c0c33185ef0f4e03e482f8755195201d40db443582662b321bfc4e504fe0a1438692ed06fd0f4e272841b098e1b5c37690a10ca609fc142837f0b7a1c321d7c7a705d50c7e1628cda836f06dc8e343138ab20caa17dc4e911a5027695c8ca9104217b405a866701390be6344867f03490bde20491d285eb106c8c442db8736334a13dc4211a6909d62ed86f483f70e842ea881283570c9c19f41938d521b8a0a1c4c5087d04c61a0839b080a36aa010c02111221e94473411989d209ea05fc40519f5008608c80210966236c25b88f3017e12d446a871d10d6233205fc021023212cc46d84b511aa02fc25888ed08fe11d44678d4311c1048631d82608233008405f885b023223e436c8125115204d4466813111da11ec23a812111b6238405a88bd028631f2098c02110b604d4466811911f204c447092c908ad050e1ff88d48263008442d8135119a046447c81251152135409887bf08ad04c617d82f70cce1a1c46280fd19561f8c22d4121804202fc23f847b08ea233c46d88e1081a0d04011868d1af20fc418f85348233008442d87ad004202fc09088e109a61b4c08c412189a61b4c01082fb05f20494454810705a61e5c42787fd0dfa2f7445c8521109a235204ec49f18490086010812d0fc900860fd80bf00420484095888908f20d044414021804207ec05f809d024304ac090409d89a61b4c095811f111221842598107092e213c291846680430ebc05f827503f6008416d40918e22064c954858105761c440c983ad0b6e144a010c2bb099e13a400f813100420e6c048809d080a0c4c6d7409d803e008412a809d1565024636b8109099e0e6c2578423069a0954044c0910146009a010c01f0262047c0a184cf09d20a1c0d582c509aa0aec47184610112008417a82fb05ee0be46de8dc10f2e1ddc08d80b523e60c4e23382ef8e0213f20a1c143121d06ae4c8847b130d0226230801f026213a426786d7021212bc1d080890682454c2cb838d015b15342a587aa8113007c09884e908ca007c09880ad0dae042427484cf095e09541d082bb0d2206ac380808881bf0d3496540898dae042426784af0262483c0988ab325a60222056c01f0262108c9658021868204ac559401f89d2133c36b81090e220fdc4a692a907aa142c230863d0c92216429a8549095e1c1c21386bb0042004c00d8255015a037c06c801f255d0b6e4f889d308f211ec23689a913da278413bc685182d07ee13a81fb04ee0b6c095889e85b70aec87585c103aa192c0c0811f1aa2270c5e882ee84ef07ec13a80bf05b609da177c2f505f212d41ff854310990b6e26982790da604ac0c0811f111a218444384b5023109e615d90eb0dae1324084841b107606c491d92ef0cfe0f4a13bc8d909a61bdc369889105ea00544f08473135204b408c84b509e226fc18c84050e4e3f5a00ac41b002a4b2a0fdc275017e09e40fd89ed08fe4b644d441fb83f602fc13a82790fc21b5c13b810908fe04b4095811f10c2041c16d816925b2266216dc4d30da60bec17c84b50f9a21f4455887684ef09dc13cc12b113204ac23a888c84ef4b648d78d510ab209e423f89ed04ee27ba13cd1af1aa215644d489af04ef09543d992b284eb04ac09684bb10fa135436884b7020e0be417d87cd0ea5050e23d8914826304c44ee847b138d04c623a846d139d046617d82f9020e46ec1698118824322342368888817f135c05f8121026204ac25b86d306262372098c131017e048426b82770da60424096811f1312241c18984b5096626140a489868263048405f84d704ee047c0958131111a1b4c08488890286246418984b5029226fa0a1c88909a6042436b87e104ea12d43ef84d304ea12d420d8435053e4c0c8c487a68263134c36984b304f22182090c14309ad02fe26b8277112202fc090813113ce27644f58891099e0b6c4c78891041a254c103872f112507ee09588988263135c28884b3026204ac444413189ae144425a81310256221a098c13109ae144405f8277024207ec17747b38dae1ecc12a42ef896612d408489f1137e0bbc4e9451189ae04b426b85110fcb04ac43e47e1899e0a3a288c4d704ea135425dc11f025621821d7c12b114504c613b84d702562232091c4cf0f710486090889113b21f841d74121828604c40a187e10db2050c36f810909760484091887d115e05a428888868977048c48a89070976243c36c81090a221f7e0b4890a886b25dc0b4897084f71cac385414391221e9205fc4d704ee224405f8143086a1f7c13d89d90296263a13dc6d1096e09ec4c48313119509ee0a584b70da20bec17c87e504f6241a3f2c14b024221f23efc9e10296264a21ac43513c21a143df820712dd10d644884350f4b04ac449472fa54225b221ac4350a230ffc3d244358fc20ebc34284350f7e081c480443591ae04843f943af92220484446414384ee135c05f814313e10c4e17d82f904f7041c26a9212828722444f581318fc209ea05fc0bf02621c440a189c284f7234448e414385761cbc4514131817e050c4e1838312b608344cb81311145050e05f814304f6) (ReplayFast.packedGroup 6 0x13bc08f8a1d05a621341ff91ed0ff62fa4333905f0bda32a405a91a0802b30ac1a481cf002a2b0c55b83fb0df62a1c56f8acb08f2047c97084f2802b073c1a48c2b002a1bec16384d301ae188c5648a85156a0a7c23c80aa8c47191c31182a309a6358c1db84f907f62ab45578a788c8f0a8c02fc2c719e100560e784d31856035c54e834915360fec27c87fd20c6051c00a805e8c472ae423c8aaa8b17287c23c8a2286930d245548adf054630ac561811f25c2452a1a4c05f1856073c06b88190692305a1f3ca2314361cbc50c43498cce1a2c94588550e920d2454287b1152d0d26269928b10a61f5c27c86c5109d073e133805e828f2a7c5538aaf14ed017e615805f0df6017c27787251856035c559811f25c213dc3fe880720c61d240a383e70692073c126910d0bd641021a4caa5111e2b6a02fc05f056e1cf426491af1aa2156408a8349228a188c07892c10cc90d262648d5110c2191c1a480f10b16019239ecc2b023e206c1a0873c90e711ec54f8ac90e6e29f239ec73d10d5216e42d8ada90d72b7423d8aca8e7b06a406b873c903730ac08f92e109de1c9406b84f70ff61ff44259063028e0f9c410866701e220ec43085eb1035218615b80e70f2d20ee24a924087cf2aa456f8add07ce2b2a0e7d2e7151221d454b405f9856017c0e791af233235442ac8341065d073e05a8c2b01ae20ec0e7485b95062abc563484195b618e4541481b9036410241dc34100bf02d461580d700be073c37dd1af23324a646a841cf9566047c97084f70ff61ff482f9063028e47dc6548aa8828f288c50e8a2907ce28aa02fc0b500be051c8d78d51228a119a0a3cc2b1f6e047c0a381a90b5e30845548adf15ba1cdc54341a9944611ec5144147a5c217ac2778725208213dc88687fb154a210456e405f816a13bc3928c2b056e20ec04780a101ce009c233811f00be098c12681cf235e35440d490b70af20e3c3ad83f9146a051c63e8a12839f4b8433380a1056e04247db85ab10b21a6c28e8219066608cc1c481cf07f20afc27c86fb0ff5216628c857906660e3241dc115092a124c231481ba21a2b6c541855f158d20665548aa714ee2a7426983808bbb0b4c2d98a1c8baf17742eb81a48edb1db41c647e78fce009a40ac10114bd204e25b84b315911bee82f884b02361bec51647bd8842208a1b5d2d506d61ef47e343e3819a108c1f192ca901719fc35c87e485f3414c17c90ea8fe74bb41e347e7837645a217cc5db0baa0be2296d2cb23e614b482c47e58c7e1eaa3f1c68923251f7e8f992ca819f033c27180e70e620954322865501420eac01392cf069a129423147cfa0be212c410866708ce46ac401435986820d623e6c41b235e30ac8cc8d510ab24b5c19747b1853e40923d6c8070e924c1a3d2c4e309a613bc93c8c7d09f21fec2f680b5110212947b947a386821cf23cbc1150ccb023c3324765856e04240dc82dd04a21ca44a692a90eab176c33047538436032239ec4e3022e119c9658667094a308496e80b50ff6363c1fc88728e631ca44a6472f8c7214a238cc3ff157d0246342809108cd0c0e26783028e2b38448fc447d88fa18dc35b470780360d4237ec3a103e11bb68d682c889eb12d423c830709ea1b463d883b28ccb028401343038dca0b9415d81090dae390438886d1129a4aa431e864902da0ea4181866504424a0c12a46d185761c444a690b5075a18f436846e58e2246b428591790da30ea43419312892f1c4424b46878a6a0ce233ec4b516fd18fe2ed85d5034918ee165811a8c4f32245e78c68848b09143138e608b7b14748af4549888606ae36c84ed218a107c17381aa8a871efc27492b1095d122e25b84f92136122a291cb8d16ae2e42290c53519f1145e154813284a31b6c868405384a20cc2010c02100a513ae01084ea8a2700848c0400d80420032288c0210e7913f601087ce89e3008440544d78042145a25dc0210e61127e1e2929d2179115e906841f066d10d62838fdc87030a9c8a542878dca1b8a135c07d04a902a615c80a883bf13a40ef42658e2246b40ef42518026109a0efc70b0cfa0e020dbc38303be41ea099d255213621a207cc0f9144a06dc550811d093d03e61438acd026603e421a825104d61c54550826514d6159455d84b507fe08ac63e4287825e0942132c43504a203e426784e9050e0992128c251154204cc21a82b901f2115c44e849f840e29aa24bc3d50a15115e40d8251886a03e438a825104d2081451e4435886a135422b4435886a115e566812f141110d65688133141204b455082a3229630ac55d426b81f210d41284133826609aa128d0a914d504ce50480f9024628240998acd09aa09445358a5515a217341548a0901f2452c3b28abb07f242a438c82531a2509ae1358aa081f303e45358435836e09961038aa084a3080452a41b7825a282207ccad304a2099453f80f914aa0a940db40f9941203e422b843484cb097c550820f04c628f2128cad315a2094452a82a904ca29fc0dbc20d04162a840db8a3c887f412440c42659412136c0968aa1041228f41328acf08b6092c548425195a22b4c504825114fe0a9c07c81b905ae447441f8c29157610fc09984b71599094626d825f1542099c567845b1522364c128445b8546425482d902481f303e4550426b841a2952128c20f1479))) (q (q (ReplayFast.packedGroup 6 0x4c406d85df09961c0430180f1043d06a6277817905be1ca41a081a907f2119c3808d14835300540bc84ef05be12440d4834109f60cfc23341a98c4606a426a884d100e1d241e7847b1419124639582b90e520d0408582d90c12048424a842108461a4434a91a90c7e356c37a85970a9a1db2234c40109f50b7e00a817905be0fb655983e7070617ac820910d14190f9e277873c87c727f431b8a0c879f2a7c53e81cf14450cfe333833e85bf13bc00a813b02f213bc3948ab30062005409086670e021a3419f84fb07f21f0468a806d05bd0cfe3ff8745140e27f49468a0c82f313bc00a817902750afe1518a0e82f30f3c1a091e1067e13bc08e82bf02f10f3e00a84ef027600545018401002a280c3f1811d067e1e0c07784ef079e11e480c8415057e0d341ec83db207a450c7948fbd03da27ea19fc4ef002a04ec3f184ef09c6197419f8726879f2b2c3ea8a68871b29943ea8ab6867f0ae436086c71076119437a84210c7d0b7e1cd84e30e560b64265805b067d01b6052834b0bae0b7c03642bf89c6118c21184a9094e1254233868522fe1f8c00a8383171604740bb83e3067e036c6dc8d8f057e17b489f83f9218e2fa498c8b7a82ef12542eb80a500da35948b78176870b1dac0ed4329819a023a036c06d21e50b7e2eb80a507b60fa41e78177878e0ca40d2406d84fe489a02dc10d1c7100a61cd83ed0f3e14d2004c34108ce1a5c96b842323c243bc11a83530892045c08e82df067e00a41c28d1504ae46d4747806d229a168c2a8854b0a6e016c0048e971ed605dc7a5405ba0023cd47ab91d51f990026004805b08d10e1616f913f220e0e3c12b85a286d74b5c21084a9094e12541a0846706a6045c1b58df910461a6c8f9857900da0f8a1b5d2d70842129405982e7220e05720bcc7e302f2305c342834106d505e608b92d70952129c24a8c1706820d4c8f9838507c61b0c036ce8f00521124359927b0eb60e340bc91750f8a1f248aa875701fe01b40718e8a82f33cd47c381791da10e367b18f571e9e40e474b436ba27e18140de86c3071e0e34883827f1be909d615c864904e90ce632481a4843f44d48b7408f8fce024c01340158f9a0052028c207142d005600a805105c21a543d184ef0232133c40a92870691019636c81b90e9901463d18015023e023c1a080511a523edc96b8467092a1294210869110c2098c0ae806508c218fc1c691fb0f5501961fc84e509de1cac3ca91cb00ca02d41ef870d057e0cf45118a1d145241e4515415d8682087c6d74051811e0d043d18015056e13bc96b8467092a0ce4202805108c214a41778597015a1aca028c08f002a047c96b84230682119c19c84051f6e0fe43338421094a12541a987a309de070c395879507ce135427c87fd20c6051c63e80b51ee614d429b834900ca05c4962819502ba0dac8008eeb00a23e721b5c64710e617445414349856e1e5a19cd2d708420d0468a821f892214d2047c01509ca13bc0478d29082a0ce43468691043e133c1a4863f10c2001c1a69056867313bc00a811f1a52105427287bf043e133c1a4825510c20ce41a68f16843f34a43d18ab30e7d023e3d18ab309de023c1fc841509f615bc3fe872b0bd6418c3f09040811f1e8c559801509de30ac3e0808f09f61ff4831880b08c214a437d408f802a1efc3d18ab3023e13942778fb70f8213ec3fe90631016133c230852904aa023c050821f102a009c1a6846b094a416498b80b5228e02b41b59250902b1394084842322fa11ac96083e12409202e39585eb205a1f86886885a87cf28741f38a2a8f47005434287a28f4b172c8c147a397b60adc233883b069a1e5a3b2c63f1a5e001a39fc4ef0e561cf620a87c120310cf626a833c8df730ac26782b709de1a3434882ef0b2e18fc05686b3068210543e0913c8d6734541c68414843f1084235834d004e087c960458b8c7e076a294c5d524de1eaa1a4c4cf056e0e9c2fe87ab0c7e0bbc13d40cf988211ec61f40758c5a14a200ac015019e09e403a8aa9002a033c20d8c2b158613bc3988add069211fc96b8ab686931f84543829f096a0d249708a2d058a02aa1a4c7e1150e18b420d84cf0dae042427384af074207c41a5811d08d629cc33382c30d6620e498340cf985601d45618aa9019e21ac133811f150e4b84516829f04070c7c42640cf80ea30ac5618aa9019e0ffc27d88070e92047c5168267150e073e14f9302819f01d45658c2b158612d4554801509de047c9708a2d09320b147c58807016a1d249838a8704c6033c522820314e501d600a807504f2005403a841b099e1b5c08484ef0e6248ec1d081f106964b2a03ac1cf002a30ac1a480750cca047c60b8fb70b161f043d24665899e1a24405850a80eb00541a48c2b08c23edc0e784ef038616cc33386fb09c6047c5ed807523c21f8c2328341069a108420a87c10cca18fc3d28025144101d6163929509a617cc03a83ff0f4a2864397c29f015501d653d8a8d00ea288237dc267069330ac7db83491566047c362c7a30351191e54a847b151d188e55f847b15710d266158fb7039e005427787c3100e1d2408f86230c8e0d243b288151f6e1f0c40387490ff6040439f8a188c8f16cc3e1866d15060a7c1db4623839e30ac7db85b30cce0054267928710c10d260808a74839f30ac54e84b509a6) (ReplayFast.packedGroup 6 0x7640a686f48eb3028412a417f819605fc96641a383463e7210ec5db0dce17541e5821d067514e60dc85388e9b17043ac43af979e19ac63542c7903a2ba20c9c2a3058e360443a83af0f52212c831819325151cfe83180b88e7b131c97783d28e730a8414f8a48846708c4119470d8546452a382c6031ee51bfe21091668df74b7c553421585ba0852376c0c1018a009a03fc07f00411b161068b188d67083458b4689841e2bea331c7b115d119768d585b48cb7032c06a44f388f213ca324c3410b6918f62068f00837717b416a41658c7a0692045c08b0c7e07740ed81bd037605940d2461b8b1e07a430d45b59096138c96e8821094a38922d9c40116e1155e1cd85568353106c0d4457f856a221201dd18d00750e8630b83a08a2b1c4437641ab821606aa132c4e904c9142e23685b489cf1b6c3e8428f853e0a3a08cc2c5023111ae00480f887db06e428a438d89c648421b5c2c50cc5008e6b6836b0afe008a1c1c2a101550c4625b82a301550276427877701390bce169834109c6417c425811b016a35b482c85ed0dfe11aa16cc4b516650b562068d6c855b08145ce416f82de010412a424389c6196c93a403ba27e019a004c0090076139c12f826904a609b412182f30621090e16b81b9055a067c16c82d70372037c965850b1c99067e024865d25f9063e51492e71435050e09680ee8077063c2d984e3007621b4947403b89ce063c00485b30e0a090c271825322e64b6401d8143033d090e121818f001204b407785b325b21a22121c4e70012052c0c784e50b66192436c812d028627dc96c819f89de16a43e08415203e067c7da418f8b66139c1c186b300120ab46c682d51b1a21b4121818f08cd0e0e273838d0e0a16cc0048127025a03bc37d8009025a03bc093825f07060fb4362886a8e0b09b4004438d89ce16cc004812d029627dc1c683828df728c45208a451476284c2f9847b02211ace27290ef23951a864368e9b08cd1a6e97d806e836312d40d845c58be6171234ac5f302211a2651b8a31148a10043ea45b384d200222c1cfb70e3a035a1b5c34124160d042718d6d0b6641641b5456f87fe2b0a179c50b04a6119c68682f307cb42a41f2431185ae06e4156912d0622160c2b7825f04a639348d58467003646a46ea829c8c1318242334681868e168a302c5b70aee18121f2c4670f7a4b2a036c4e307ca01b232ec5c11cb1196e36b865a8487138c23384630fbe090c2c384a91bb9196e263923a8c9321b43ee8d8c830b1b640c24647896a12cc64b46418a9641b21a3c3470af2119a311c4e51b0518561c783890a9e20d2304c4210d35174627181428b670d0441745ab88ce1084894456f8db6175c32d4557880a175c67d452b8a324822285c3e90e09139e178800889231ce41d0c60b0c2a40721c1ceeb033a3ef21b5d2ed0c090cfe943913485f307742ab81d685b3129c892829c851f0a9c5b6401586f60dbc75b40098012005450041b187fe1f520bbc4ef1ab902ce263828e80db016c19b403785820b0c5304009802a13bc09d811d036202cc16c866709de0054004803701de09340368729070616ac0bb8ab31b3604c20bbc5b320822b2c56e863315bd01b605984ef002a002409d81b105b2039c27380ef0c821a24036846302ee0334248406d869a01b419442d989de005409d800901ce45442338421069a0d2c0bb8328816713bc00a813b001206c41d080b2836313bc00a813b023a0b6400484ef002a04ec133833f002a13bc004813b09ce106c23182670db20be40d8872a85b3142c2778015001214ac09d841506d60d0496b872b0e520b6423384950842441c34887648a57142c00a84ef02760024295836b02761ca409087010a5b0d0468a452b8a1613bc00a813b15661f0480c873f0e520484380868d0d22404c31f860b2021142e1338008892314b41d8c20714e50e8632e813a845b1c041d040378276131420d810b09ce1fcc20d9151215a435c01b822c867f1ca43fa824d08360cfc96b87c0867f13bc394841b22a208b496b8585082a0cfc34d4119858e0b045dd40b38762034405980a501ce0ca2059c3b101ce0334131868105ce1cac08c80b30d221a3429a83df0bae45921f3c57b08cd0dae126836a879f132c00343a1878e165a1c6ca0d08f6281a16fc3a90a5d087e25b8b6c83f712cc5b241a98572125421086f10eaa42820bcc2811b4d03c688681a8801300542778009083603c410f81790682182409d41798836138c277803104b24a3c1a58179098e07ec257417989de138c018814302764a3c17c811d07ce10543e0923905be05e48db908508850cfe28e852b231a16842f09029203e181c81342f981660fa41d8421f89de1ca439586a1036204ea0fdc4c7074207c422041698572131c20d84e30d1a1a44380863f03f605a20d8c2b9098e106c271810b076212bc1d083e519f21a34348863f02d307c437a40f18012005427780f102d2226c09d4169802a13bc09d80310362106c00a84ef02161e0c0b487c1082a0f9c8a8811d043e0b7c258850b24710b7e3e0838c843f1b0c0bcd01f06f63b7a078c4ef0012005486a874f0e4e0ae417c4009802a13bc0bc82df01e2002409d41a990822b1a004c3410c12119c2108423001204c406d857f02ee0332004c00906d503c616f817909de1ca439584910352)) (q (ReplayFast.packedGroup 6 0x12940ae42ad96d611ec5b2418587f606141038263040a2fea0c2c3fb055a17a40958185040e13d42d7cb6b08f611fc5b292d916c113d61fd84ef0e560b3c26a8b6d16d612dc7c584f7016a20043a3863d16c2100427a8b630b96186a27ac409203106160c2837d840e0fea0c2c3fb055a17a4095818507f602cc0fd82cf09aa2dac5b18b6507fe213423d833d10021ffc05a87cb0e8a18f41be8b60830b2dac0c2847b0b7d06162778185108a2dbc0fd86948537052414d85d0855b0fec103852107f6098c1564441840e08045d343fb80ae0fec0958b2c882f0b1426a8cdb10990fee02b8a5e85b30ffc53341d18c22185c28f41bb89aa0a8c25b8b3f02b30edc6b186ce819f0fec27a405784ce097c02b407589ee1cfc3fe405780ae3104131862880af148402b8159019e17f426a84b7037611d423f847b16620b1415186f30236452c05a81d1049a2ccc59b841b1d22435c03a8c3283a3314c31e8c468377135425b84f7100e1d244478b3082b304ac067ca6f09de04ec2fe80cf08ea17a2067c24d09aa12dc27b87fd20c602e43fd905f148e34a42358cab18621e9461a405784be148406781bb00ae056462d847518b105660ac847508e611b46248c551aea093462781d11871056607c812b166d015e29080cf0376015c59e812b14e1015e20b812b0882056416c8057166e03f4095824d165d056609585af0bbe027c0ac8b370c4e18a61078bec8c4f230409586268b5f04ac2fc4441882e04ac598441781f2298c2d78a6f01f2105c16c805701fa083c131824d17cd105e07c84cf049a18a432b844114c2105c22c4629989603e402b80fd14c1074625a83ff03a116be53785af21662304313c24d166a11c459745af9a5242ca0ddcbaf041e098c5cd40cf8a4217f40678c43041e098c5f740cf816616bc31580cf0c4e312c314812b0c7e31546278c5d08f20ffc6248c7d24f202d40dd46278166033c27782930c4e11ec1068c1c8c5718a40958b3b0b5e1914314812b0166312c3158c4525ce0934618464589de16bc0598293216604ac2fc81fb188a0b4c13d45af816616bc314812b0c7e2cea2d7c62902562cec314812b0b5e18ae107826315f916be059824d0c5618a426a8c4b09ee1ffc3a288010f9630fc6188c3d05960ffc7c580b50c7a30ec1bec58f060e0df419a85af0d6918fe23d8b348c570614314c0092165189e1068c1e8bfb2b940958a1683a303f40e8427b822209ec7c545f9841a2c52110c6290441155e2e6818a8aa7139c2ab4521824a14821d7c3af0c4d148629085528bef19bc54c45e988d642ca24bc475092d154e09385528bab11b423a8b888b7f02cc5b24553823e28022a2c66b0cee2a522a0ca0f017227e2290c1250a4114e61928e008a5f11d423d8b8688d311e42344521840e047c4fd42938996177c1494515896e2d3224bc66b247d124e2598b8889072e045c48caf16ed10be35c8520879f081c53842ef8436025215ec01505dd0a0614091a2853b0af414e4015879e005438b43cf86d20dd41bb8eba874f3b5491983631d890bbe7938ed285bf3b8c81781a11f7107ce36b80d51f2603140f942c9813e177c26585e88437086c94940bb826a02ea15ac413186d0a4e15a864d0e8509fe38890b503aa192c853828104fe43942e982c9034a1c242bb86cc84f702d40a9418d831a174c2ec82df0b2e191413d418d89964a7c65a83cf0caa17fc2974185856a139426586d7073610240c2805b0186031c04a80271f1a0f343cf85d3008a0e9c2cb85410e1e1b9c91e418589ca132c36b839b0812474c32f805b09060d3404a83d10f3e14d42cb8421031a06120f8c29909d2132c8e984830bfa0bbc29a81f10526139a0dac4e9019606d2180c6f12142154c180432385ca1394191842f0e1d07be14e81ef048d10be2ff85f9079e08c42ec827b05bd0c8e15d84cf0d1a1a4417782df0c5e0bde2ec83ce836b180c17b40ed87fa151203fc07f01d905be15d84cf255605ba0a6c79904fa06d40a642fd85120996148821903f108ee8d587de83b31ca411d40bb82562da405d87c483131a042d440bb84ca06243d1826f0a7204ac0928af317262d6426d80bb0bda35bc14f82631691062609587bc82c71c440c44007857206e40ec907d05ca1b646a3816305fa17fc2fc83230936001a0b2c71102c90cee26386f5067606f60de85be829b0ae40a640ed87fa03b211dd2a91fc6253200fc711003d0846108823a83130b943728493258e1c2c2fc851481b306e417282b901aa0364062842f20fa0be4128863f0752062443143d588361cf2132c12b04ca2da21d3c5f7074e14d42cb827a84cb04ac5ca87c10f4505968d682b907aa099424b82890baa439c0b286ee8bab12542ea863f0dd6145431547a382561e8a3e2c12b041e2c323e0d2a10f7b081c59c47a3841a2c92357d30b0cd611dc42887450d5d1e762f9851e8d071a0c684410190f60fca05dc4db058a19b461092a7016a214442a81f70f3a1d240b880bb047102c670a8100803f0aec058801e8f2f102c6bc478387ae117a37ec6d70dfa10ea3a9c2b90bb6153437a47179fa2403c1b88ed48d0b0ae42ed882a8ca706e416e87528b1332ac07c45478e2e1a142c485468c87042415b80648a8f1a1442e41558a8e055219dc6430ca60cea3b6c1bf004d1d961068ba0829b) (q (ReplayFast.packedGroup 6 0x104c6bd85d9083907fe08e90b283f32dbc40e8b5083bb207482d87b0838b081c2fc41a38036180c19b839b259d05f6086841f07e9039e0ac8c66800b099c07380050a4205f407380050a42189c02b417d825604b48ff411981722db2073c22301ce04ac12f824d000a015c0c28449038207fc58c818d164d039e12f8223000a061402b80e703fe03cc0c68aa481e7093454440e7844600140c280e7031a2962073c24d149503162248119018a08bc07e8b5b092e2d7a062c4890966124c22c8b5481670834571400584ce03cc002811d02fa0ba4073812b15c62bd415080b30ba22bdc0c980c4816704ac57a824d01662ba457882c108ea19bc0e282630b222b820bec0f3023a039c09a812b15d503ce13381a3041a068c0be812b01e5068e12681a302fa04ac09a81c196d62d440c68b66837f2d446558b668347098c0be812b0346083434441a3800a05f4095813501662c6c5b682a90172211c3eb8135043e135427b914b08fe146c5b1418d88ea09620bec26701cd05661658d9f01fa19cc642400584ce00120a2c50b153d04ce2778a9d07fe173c1da83930e090016002812b01cd03ae1698496800b099c00280eb163603ce107826315f5001608e8005028a001408e813513e90016106800516ca04d4503400584ce001203ac46d08f205645b34005896601d40798135000903ce5b782ad16d64b9c0b54005896628440028a0d049611ec9254075841a099c0758b6500ea099c07982ad08f604d450640f384ce04cc09a8b6b01e62d9c238816b849a2d42079c1351192135425984f70ffa1f4c0f0824d031a2d445b182cb1f1608bc05a80f300fe056631e8b6080ff173c03f4133800a0974500407580ea04cc08e8ae2826705ac09984d500ea2e2c4fc8b2b026a2c6c915815882d704cc26a807513f204d458d922b229606d458f4133965201d608e807502d503fe5b5813316c901d607f8b8b09aa13dc3fe906300ea150409a820d16d901d607f8b8b09aa01d20b5c9f5026a05161068aea823317542978b8c81ff099c07f41158f2a03e207fc0e701d603fc10691fc81ff03ac065820d0c7a246a075c13504ba0012073c263000903163228af8808312dc594402d89aa2872002c24d04be047427782ab0276001401680e70166010406280eb0d2a246c126825f09de1ca407f40eb818a001401680b301d606fa062c11d04be093427782ab0276001401680e70082045405980c515120464554814519064b9c63f82f71c7a05ac39481a2828b135424c87cf0ff504665ff8bf91ec22ff2062c11d04be093427782ab0276001401680e700820454059811902fa05149448209018a3d84529414589aa051427b80ab0ff60a843e78be482fb05f426a814507062f62020c25505ca0c8c7b4845b03820cdc30187bf008207d43488231050507061728e4d0caa07dc14881c1008217fc119411584be047491b402d84be13bc08e813b000a093407c802d0d3a07742c39237022a07e410c8d9f0c7e323a10ccc6718de12cc1d7865083bb13bc422402d84be03e412a824d023a13bc016923703ba03e410c87bf0cce2a2416580fd0c51096616580fd08b21224117421981f204540fcc17d058a134407e822f06d612cc1508a5282fb08245254115822a2fdc5fe847117f104562688145058a08bc05580fd0b3100b61728f2f0cae15fc22182910432010c1e48555226607e2002c25f09de047409d8259049a0acc366802d24d61324002817d022a11d41888c6b1b3e323a188c475018905f612f9236822b03e420d92d902921962002c22304be13bc08e813b005a10a43668725056609340f08eeb1e763d8c02680050ed21ebc91b8115235e25840d141158d3a03e482180fd08aa40048d5817d1f7900b612f84ef0d9a1c94159811d02760aac1268311005a03fc075891a81ff138c96b8341092a10841f284670c1204546fc8131068e2164020875a81d708242f4402d823a088c12f824d0d9a0c4422484ef0e4a3bac79d8f63009a038c01680eb0ed21dbc07f895910261b3c55492e715490c4607c8587062248dc25b84b30c551b3e26a82c51f8a02aa366c25f0c891ad607e836a8623134491b84f70ff61ff482f906319560c446338c6d18d61d746114311858a0c4454b42b384be047412686b521520aca35ac25f09de1caa34acbfd08f62fe22ccc2a117b1161e64d8bc708da11d46cf8c7488b746ac2c3819085672e7c5198a351482291422d8a4285570acc1554517954a145c553439f903a166454a42f98966142c20c8c9484cb13bc0eec475243906fe520847b147503161048a58818308341058a3480f71b641728d470562027c03d92fd00c901ee15881b9013e01ec0b081dd05f20314013409d89aa02e404e9320811b0f640fb407b837e03041cf808d00f5031606282648d032e3c6558b5c8b0f161c233451b8196036a17bc5190a360bda05fc39b017d08c60e082308cbf0d847fb41a383463baa32ac76d1c9919367ac84551fd91826304846282c306e415881608c8b13bc3b8463f81fa2f2a315cca11b3e31da1fac6d909d20fd2314c7f9045d02761fc90630139189e1008ae2830b097c0c245fd8db222f223fcb6b08fe2d8228bca4d0a2e2a7a2f4ca5308f6296203bc077004d174625b8af68b7f12dc5c7418584ce061227ac5cd05521e720aec895081a) (ReplayFast.packedGroup 6 0xfe454d82db184e02fc0448e65068a3e2205cc0a301d203e406d806d008207fc2858a9f03022a9493f83f90369028e06d811b09ca1ff483186d900da03a402084cd01722a9c1cd805b04aa028c04481a32165056631b90ba823703a407c87fd20c61fec82f80db00da01040ff8005143a29dc05c8cab154e2a240b783f7154a046c23a821b04aa0224859818704ae3dd451a411b8ff6417c3fe906301722a9c1fb8aa501f232ac54487ff0e8a133454f846d0c6e0be4182811b153610148fc85d90402065c531411b8b1e11f206dc06d01b604660748a4c81b707fc0368bc301d201042668109000a13bc50e8aa902b2046c5528729255225342ec862d01b6214c3eb8869153e064c08c825501f20f0c1e486af1af62a6a06dcaa52616036a0acc00514ee0a945539321022602e42e683f9153620fc0c582f320be212c18880f8823701b407480410576060454f839b02361fec285846901f22a6c27187e3182e0eb435c8272823701b407481ff143a2aa40208181153e12cc169884b0e424aec2f68a630c5e096c544815902ce03e2036c06d041a03a402081ff000a285452484d5058a071452e81bf03a2296439b930714b61e9c15d87b320be03e408d927f016a0fe40f841d1837e03a410681c514ba07fc50a84d500da09fc52d84b709f20fe452d84b703fe285416284d50de6100408d8a4f09d202fc05a8c271c32474a0dfc0e9041a07fc0df8a14838b08340748005149201040368109038a296c0c08a590cd2092a0e2c0e9041a07fc50a81bf09aa001439c84b709f204c625b81d081b703e41cd824280db0834074804103fe285452984d5058a01b452e80db0a16126407c85e908f209dc52740db800a1eb4524406d94a612cc16284d5000a29240df87c30a1613e423c80f9149e01b452d8aaf107e212c308872080db0fe426686d7040e0e6c06d8131148e121403641bf800a1ce418f41b5821213a4273839b057609542be82990d0d064e15d92a90ba610aa0bfc6b5152d05c62d8850a82cf1b5c1cd84cd0212138c3f184af04e6108419c4119a35e0f2412a40e982560102059c2d3059e3112020c04103fe4352020c0b31636010406582b2816707fc277813b008202d405980cb09aa0b1408d905f0f4e4c1c1be40b3808207fc06582b4813b1d24331409996ba2abc5aa407f909e1ddc3fe831109ed01060ff84ef008204ea03ad23917062e140c98b80808301d4020807e80eb02cc26a804100ea00145a18b1b054a026404e81b516c6452c4268b6d0ff6417c0b38b6b08fe11d496c8b66813b0a9426a8b6f02e22d8c0748b6d0232087c20485cd0226027428f883f16c22d9c2f6884b05b607e413d83f082e3135425a83ff109a47b43fd905f05ea3d342288b6681d31b5c2998b6708ea11cc5b5820916c10266002804116862c6c05984d501322d8c42687fb0f3603a41058b0302fe4b343df8b5102e2199c16582130471059e3ba825b037d03a602080b309aa02645b1884d0ff601d458d8b6f02ce03a45b54167896a082c9738b0304ae2d42074cb6f10960bd40748b66813306d4002804116862c6c1528b6f0132155c5b6409980ea131402086d702ce0fe42008b6107360c6416d80bf1af602641c44167808201d400284fb0ff6212c204853302ce2d9c12b81f8816701040ff8aea813302642e98e6d0efa115a020c1c50166010417341538f5a2132020c0b309aa01d40028153041a010458b8b2904ba1cdc27c8b2707f2100458e81050d11054e0a980750dae08342998b2308ea11cc59382091639054e0a981fb096a083458f41fb83f60962141c4b515dd096600281ff04b208345d583ff09f6201c3a487b1174a083c12b8b9882a7071403a815303f60a0c106804104ba13ec2008b1d25b208240da8b23164e19a4595427b868a0bba0fdc2ab0505054e03a81ff000a07ec0a985d115ce2bb41048af5036a4b6457c866915e1054e0a981ff041a18440da929b175907ee200815389f6201c3a481ff036a0aa414f90cb041a2eb203ac075055a01fa076c40901c1039e5b080db16cd01fe1598b1a80eb0ab403f807516c901fe1568b65055a07ec0ff80e715d6135427b87ff0e8a1ff483181e1000a2d0c58d8b63023201fc3df90a90cce1c449468b6a80ff0ab41ff8b1b03f6135427b87fd119200145a187db0fa61fec425905f09de2dbc0888ca91e9a17b403f8b61081a0b5480c8b670e5203a612d81f880ff173c18380ed00fe123c074843681cf0ab40fd81ff04f60bdc5df81b5190a0b4c0a98c7b01b632048fe825b01cd0c8e82f884b062322d47a6415388e61004640815317d10bde13d82ad08da11e45b0851b16cd09ee15681fb03fe2d9457584d509321fec42581b516de0b4c13d8b67092e07e412d8b6a82cf2c6c0b38b42855b02cc15682e789aa0a0c1068b1f109a09764038749041e1ec412e42ad81660ab41068b2108da11e459180db16390ab61568282856b11043b242b384022cc20b3c1671605091e1708246816707fc05942ad855612cc1068b2085570b1426a872e8553001412c4283800a1aca12ec25d04ae1b1212ec20d15f509661068ba283bf042c27684e705ce0964327842f03bd096608585488497052407c42338cd22afa118ca1113fa28043348a0c84333d6c80b844f1fe507fe092812703fd082632582b50632))))) (q (q (q (ReplayFast.packedGroup 6 0x7e45b382630f9d001e0038075012e12dc04e80cb040e2cf2065c0d5005a001c03a8097013a48e404f92fd171612dc14f84ef0e4e102416d814916f2039498e85be813b001c03a8097005a032c25a82c90139032e01684b5091a12c416284d5020e0a7c0dc809b16fa032c5c280d916a64c1c10986b50f5219f40a684e522e6176c45040cb805a06e404d8b7d096a135414f865b16a61ad43d8867d05ea1e9a04bc0cb012e081c1078b3d15fa1cdc1378b3a8197025c06580d5a54200b2065c0cb040e06ec59e40cb805a03541fc83ff0196038404f8b8301da2e12072c40116f604c45bc40d589aa0a7c18f84f8812f0b1426a802d012e4a84164820702a62cca04bc02d09aa0a7c04b82c9040602761038b32812f00b426a829f0372026c32d8203012d022e5ed80e50115025e26a829f170a2d4c35a87b1076e2dfc3d384f90c9216ca03ac00700ea081c0928ae480eb00b4092829f00ea2bdc0c0812509a6452c06a8aee80eb06040dc809b15de134c42688070cb60272003c16109aa001c03a884d0ffa418c4138b4d06fa135442687fd20c6209c3fd84b507fe00b4950802d1096417c63e80b5172e49e46af88030bda025c3404075800e05840168075169a0df40b180ed854612dc26a813110bd01d6003837d005a099c950802d00ea035604f80cb01d9001e003837c818b0ae42638301043a0ae419d400782c213540be884d0ff6212c25a83ff18fa02d401680d5000e2d040628b4b20a2058e9508b4e818b417c01680d5168232ac5a38163169e09bc3e74007805a12d41ff8c7d016a035416284ef000e099c39487f5018a098c26a884d0ff6212c82f83ff096a06148f688030cba148a0c2c20f162505f601682c9168a098c1078b0682c304945738161040e015a0b0c02d02c22bdc151817d15de452c2698181a5422be20bec1b9013e41dc1078ae082c300b40dc809b000e07cc577828315f22ba41ff92070a4e19dc2f680cb15e207dc04bc2630475001e36c82e5012e351c00386ed0b82176c17e804920dd057e3fd87fd1096418c0fc91110cb62db20aac40109e501b60af806c826713140be40b3858a02ca04bc09702c1044e086865281cb19fc37f408784460612042c0e5044100a6274802880db0a4412240418db60faa01cc03902a9000e0438003010900b6036802d025a01044fc406d80da01040c5818109aa00b4096800502ba27f2036c1130266062c36f806d000a02fc1908c26831700b40968193031601045074193808200b403681330226060409692d9142204b41698a0d01de125c07c415d870228120a7cf0b00dd044e0168269008200b40968a03029e060426a8112829f00b4096814f04162c120a7c041005a04cc096800502ba064c2d4843f032e27dc0a7859505e23e8a0cbc20b161d064e0168133025a1c741058b1082bb0104016812d02b9062e01682fb026506060168269008207fc1058a1282670604016813513f200b40208133041609a451d4181825a00b2099c02d025a0104036813309aa00b40028a0d07c611ec43487ff0e8a42ec13489f682bb00144fe4133808207fc4fa411b95064c2c5434119a1260b1c57840e981d2072c78140e9835a3e62036c26d0059010609a802d82360464020811b005a03a403681330302057426a8aa508ea03e48d783050b9e0ffc990816f04d62a9a099c13302ba12d4020806d01d2046c0ff8a1d09aa13dc3fe90630df6095403e84d50b9e082c0b78a35060a46bc07c818d04ae2a22099c0e9005a046c552406d81d200b408d806d154a11ec54f406d80da00b4277815d031600140208193023601b4074802d03fe13bc0ec8a1d18fe135427b87fd0fa61fec82f825500fa080453181330e6602d431d8a888327046c074802d03fe044428b800503fe046c01680e900da31fc0ae804109de076408884f70ffa1f4c26786d718fe04242e783ff04d60ed410082550726298c94185428317179c39585cf2075033e1a283ee805b046c08c811b03fe057407480cf07fe00b424540cf81d2033c08d8aa68223134426a8bc0819f0104074811101f209e408d80e9153e07fc08d804100da03a400f8bc302ba044407c826b08c2062c25a8aa90b9e0ffc8f680cf0cce305c54d418b97862efc2e780cf177a0d641058b9c8223134402082bb02ba044432590eb04aa110c2e0807d060a05be1ff86d110990446020811b01d2007c54f81810a161fec82f87fd0fa611b4020811b02ba03a4135800502de12d42e783ff07660ed41ca8397031610cc55482d30ad604442f88f4d0ce203d407d84eb1f3a3e643738f9a8317142c3fe87db08da106425a843706160c243fd905f19561f4c1ff83b5072a0e5c798813d0316096c637418b85a615ac08885f11e9a19c426b80f501f614420c0c0e9023607fc50e416785a63e2c2288c2082bb046c03680e91539046e0ae811b02ce0a7c20b416781d208340028a4882bb083403680e914a1046e10681ff01d2285206dc4e5068245fc0ae408989a2022205cc2bb03a9028e1198a7a812312d4982408988ea02aa036c0e900da29340ff804101d201b406d80890122042450e8aa709aa0524089851704ee2a6a048c0db0112028c03680e9008207fc3d98091143a2a7c1768aa48113028c06d806d01d2010407c84d10a1602e42668aa7153e13a40be93210226) (ReplayFast.packedGroup 6 0x1f6c7a680fb01ea114c9098397017a1d8c25d84f10b920c340b7807d006627ec21b8d9114d101ee03d812301f20224050820700ca160c38e80ab036217142368ab881570024051c12d142102860048add03622afa03dc12301f2002403d8a7305b206ca044c00915be06c4560407b80f6050c167807b024603e40c68009092e094c54c407b8d4a048c07c80090166019403684b5092e0ec2036c0a3158501960048aa9153a06c45314037a42a287200fca97104e2a32004c01f006e001469980e5000e13bc09d801f000a00dc36c810904c63e4c004800503720b9407286450f7e180c3414009803e001401b86d902120b946a38643000e002415882670eb20cdc03d401f800e00b401b8065003e34cc50c406588d6134400f806d01121454032803701ca13bc54286f31956339c53a4089800e00b403680650112007c23584d11856047c5da870d176d02262358c2b00ca134400f80890546452c53d408989a201b401b801f01ca13bc630884d0ff6417c6738cab18bd01b6003802d00da007c4fe406d806e0c0c091806c80f71efc30180d880cb001c00f80e514ed00de01b801f06f900de00380e50a42287401b801f005a039453b8d29140100de01680e709a2039454e884d0ff6417c235801f01ca32ac0798a76803f007c032807b005a34cc003846b09a200dc1c0808903be081c5334089800e00b42358171040e29a203dc007005a00dc0b28d33079d019600f80e5000e00b4235803702ca01940ef807a80cb0394003802d08d600dc0b284d10111007e0038135000e047c016800901f21344615801f00ca0e045104065801203e42688065053e1ad41c0803704b62a3200fc00901f200dc00f84d100ca0a7c07284ef079e339c0bf8a2a80cb001c08f812301ca044401b8065017203940168c2b01132a9c1c08a9c80cb00dc00f806480f72a9c0b88a9e80cb03940328123028a03e2032c0e504461ff48318146806f001c03280371419019608f806500f600dc044407b805a048c07c84d1053e00dc03d8a290d6a031454a406581ca43540a48135024603e426880370c8e01ec11180ff0ff6201c82f87490112081c3d88a6f005a0aec08480650f7e180c04580d9177202d466b408b8f7e1a3c349860305760424294806502260f2c3f282ff01b20cdc2ad80a103b502260728aa4806f001c016807b02a6048c07c814d053e02ac04580ef01120314699803682a7001c07380ab02a605562858a0682a7201c3a4814d015600b498382c3011634cc4fd414d8156039450040ab823e022e0038135029200b403d814d024603e423a84d101160a7c0a98a21096a02ac16080c51435054e09180f9053e0b140c68089096a0314546414d824603e4045847509a20a7c7db80ab058a0b0450d820f04ae284a045c14d011601ea036c2bb021201940dc82e50f7e180c03681f48117039409180f908ea287454e818d096a2a2498287ff0e8a022c54f86372176095c51a414d826a0526615802c826b039486a4131858a12d40444123801200b2045c0e5143a00b40c680c5151101ee03d80e50c8901ee045800700f600b400480f905c6036e1038a6e811701ec0728007005a002407c82e3154901ee016800715b601ec699807b023e001c0778007001203e4091829f011629c203dc00715b6048c14f8007001203e409880db026a30ac03d8bc4826b0a7c2e8807b845601ea06dc00901f20a7c04482c501b504c609884b501de30ac5604131853e022404582c51765048e0728007154d03fe26893050e3213e2072c00701ca048c07f8007026a04c4072413581ce04b426880e504d21ee425884c70baa13dc3ff8745140e28340ac89f68263059401640e788d600b2072c127025a03940168007001203e407380ff84be27f2073c00705c609b450640e5800e28ac016826d000e002407c8adb031a094c54b40db94560b8c51440d980da219206ac44904c9032e7cb84511d1a3d240d08f44813f17dc56e409d8bb2174c2cb409b907e0a1a04bc32300bd022e161808880f71354162890c80eb18848904007826a04ac0168007024a2bac26a807500f6022c10f8b6d051e0e045b1809716ce026c2fe80fe81371d3c06d8b6502aa2d8204bc09f02e2025c5b284f70e9a433a045c07b00ea001c0928aeb09aa00b415c92a116620b3c0b282c916d62d8c25a83ff109a0cf440087ff016a1d1c3a2808b16ce16bc31e8b610b1e186c2e086b70c5a18dc37a84c716c9022e0168165089207041028257160501ee03a8007024a2bac26a802d16de01ec10f8b6d07022d8c204809f248e2cc43f785c50faa214c04b84010ef60c54073407b96de00b403d8b3103620b245b1407b805a0ae45b782d309aa06e404d8b63096a0ffc42691ed17d20cf43fd86670bda02d46af911d02be2d441448b670cda16d40f38b6b069a022a03ac007024a2bac26a802d168601d403d8b63109a1fec82f92a1010e32ac0b5407b968600b404f807b07f6021c16782c9043e025c11780fd02d5025e239846d16c20b6c5b24075805a001c5a1812515d613545b782d3012e087c065809d16c621343fd884b1abe01d204ec007168604945758b6f05a6025c10f809d01972dbc5a18087092e099c5b5409d881200b404f9246812f001c5b7812515d6135401684ef05262d8c0d8884d16621fec0f9884b00eb)) (q (ReplayFast.packedGroup 6 0x456b8aa315b201b403dc001041a295a036c00115460a7c51384d900da1ad4549406d80061124062808a80cb295c1068aa280bf000456b4057800e0004151803f944e209454940378002289c56b8ad515262b1413182550cde08442bf40338002289c56a8471152500b65578ac48013151404f4003800604bc0008a6c8007081c001400780022a8a001c001025e04b4551400180020474001800704be025a001c007000627f4003803700fe11cc016803f0012015c019805f01320a9c032812700020b5c25b81b90006280c4fa874b223a0fe404d406580fe000c50081dd00c9017e03f846d0006281a02bc009013201fc268800302b900fe01b800300fe11d45064009800e00241368057006e01fc23a8009007e01fc0018b5b1b3e049c57a405784a60026003805f0012015c048807e80af000c02b405f800e017a004c00700da000408e8009145901b601b8009022e00b403f846d159601ec036403f80122b7201bc007006e00fc03f84d1000200b40dc80030142021c16b8099096e13dc3fd884b223a20740938ae8810f028403f84d10006028c25b808681472db40ee8b5c814301fc268800300122d7c5cb84b709ee1fec403905f0e9232ac3d890928133000c5074037806600dc03f84d3000603bc043c4f70ff6212c40e89fe806f00dc03f803300be1c74093800301de283407589f480bf01fc001800904b608c201bc003006e2e2c01984d309ee1ff483187fb1096017c04c881d00fd017e019803700062e2c02f8003010e094c5b240878006157c1298b6c806f00cc01b807f010e02460ee800313fd021e04880870ff502460018154810f000401681b90892000c004884b03f20b5c88e8127023100de0008087012200da04bc00321a90246157802d037241ec2ef82571f49021e0018b7d0066021c02fc29f00bd021e0018033007e28041368001005a06e40018b7d09a613dc3fd82d7223a049c0c7403f84a600de0018177000100ce001803e803f0e6c8e24005a0c6209a001c007006e00b403f811f09a204b4001801f0066021c0028a19145634a4151914b14410016019807f023e04b40018087003e367c0768004810f29dc50e824f1b3e2a22019c01f005a04b4001807f09a200245438adf155234a4151914b1585007e000802d025a000c08f807f0012133c13a8267150e28646cf808914e9000e048811f00fe000c0ee825b143601fc00180870122052406b825b03ba00cc831801e8007000c048c08700fe134408f800915be28b4153812d15521ad412d8a98810f0004016811f00fe04b42b2806d010e0774137825b041e28ca044c4cf03720adc08482dd0226094406483490756061c0698864810f04b4001c11f00fe000c50e406d89a200040048aa9145a15bc561829f096a1ad463e8a99041e02d41f68a44806f001c01b806d025a01fc268811f010e052406b8089154a2afc3868ada811311d433585dd092d021e000802d023e06e415b807f021200245438adf15ba2aa4044853d052a005c68b4037800e021c09682bb0dae0424000800909de00b403f81b9023e159404480370ff6025c4228a7b01222a0a04bc0d51f6e1f0a01bc0010012417c42580371f26046c50c4089800200245438add145a08540c68a98810f001c036c12d029201b409180f909a2047c0438a29154a2afc14f84b5109a025c3fd40878cd2287454e83ff036501b609180f90446002456e8aa9023e052414f806d026228b201bc39f006d01fe00380e680f7002427781b680031484000406584b627fa02bc007140100fe0048a108003001c000403389aa01fa002ca97049e2a12001cd9f04b62a22000c001001228b49708a1703622f7451088530fae000c50c8005010e142c5118c2d13e9000e073800925c2000450b8a2d17ba214c3eb884f20c606c4510850b1446000c51584b7054e1f541fc8401050e287a001c00100124b8450b8a2d17ba214c3eb850b144606c451082d1001228b40168149222a03bc24b8a288003000402b82cf010e001426a80330006367c0d88bdd10a61f5c01f8c2d01de125c12f8267040e2a9201fc005007e035c13380fe807f09344608a8c800700cc043800509aa002401f8adf000630b4508400380122b0c8a582a3000500fe0028009049a230454c8ac30ade03f442b4033810e015c26a803f1b3e06c45ee88530fae142c55c8a8f00662b240768a9f025a281a01fc0570012081c508812d155100ce002800909de0924149400381460192000c033000200b461589fa800300cc000802d185627f2000c0e700f600cc1d28089014212dc0b882a70da60b3c26a810717ba17cc27a87d50b8a213c4288853109635a428f840108a2113c2259063028203ec07a81670b8e170c30987a10dc602dc1cc87410c621d5c3af85110f6e13f4001830f0aea07ac0b9827d0002089c112803e814300b46158a0e811302240a480ee811313545ee88530fae142c2f98d690da60b3c08387d5092e17141fc840108961e841c9802d09960e942ef83d1014e281c88a848280f700cc016800918562842019c4d5006601ec1fd838114cd01ee03d8089025a2812044c03309aa06c40048ac307022a1a03dc20700c900ce09180f909aa041c004807b14e621bc5388a6705b21b4c169802d0572213425a833d0ad62fa43fd87fd0ce219d42f7905f0646) (q (ReplayFast.packedGroup 6 0x1b4779860b1df1077e0fb8f1b14d105460fb86412165036e06d8aa4804b017c2ce813702a20e942a7854b015a03ec057924900da00920a8c59d0a9e054428281b082a3167402f81df04d206bc2cd81ef02a2079a0f7c12f0b3a017c0ef826909be0e940d781370a9e15342cd85090e464b348598641003220c413184ab01e207ae76d806d2029079e01884df07d221ec90d81250e46437c09090b3067e19020efc59d026e07760ee8ec502ba3b4a0eec06d02be3fb20ddc1bb1d96057477141d5829605cc7714137813e04dc2ce81d5020f041c0ecc007025e28120eac00707f2153c2a580e683a338240aa8e2083973b8c0b28ff8838b408c823811d206d070677b900702be3f920dfc1bf1fb6055c7ef41bf82fa01b481741bb80da057c7fc41b782e605c47ed403d80de395c01e8eb6836b0a8405041b3a066055480c40ff81fe43740d840ff897e132407f41b183623f7480c81731dd506c60d88fd702e23b0a0d8c14b00da3b7a0d1c09b0a0e064c0d1816902d640ca0d6c61f22b1068e768900302ae40020d0c2190c9a11442268f5282870cdc03f81431051065e7838e7302ae3c220bbcef102ee3b0a046c3db0119064e7758ef102ce3b42046d1ab0119063e40687610d96063a059c93d0ea21f6405941418ae605020c2c4dd1c89016602c8237088d05260c28148802300441c3419192c2476c2d390a2814f288c09b80a6831f153c918418d800e04bc5004185830a183481f418b841e28020c3c16f0c7d0616227844d1edd060651a820514c502ce1a980b280db0dc4036417f8b2601b20bec37300d905de1b7806c82e70db4036417186ee01b20b7c47700d905ae1b3806c82d30d94036416786c601b20b2c36100d9058e1af806c82c30d74036415f86b601b20aec35700d905661aa806c82af0dec036415586f201b208ec37500d903be94080ee81731c4c05c405580aa04720a9c2dd03dd015e2a3805682970da403640578066017c0a5813b00be099c0a58056829b096c1378190829340247fe8f5508ce051e22880f8828b15e439d412b825604bc0034143884a0eaa0a0c05d1175005600a839100d9049e03685a90029041e1fe806c81fb48c444585a08147049c2618006802f005c860876b0772391204fc05f000d002600480f881370e3c07e806c805b0c1c0364007820e001c04f820d041e028c016809a826b000c07c40b7827202da098c39b080e137c30187bf10520fcc06987c6812f106c895406d80da017c04b412d8262412c0969054826304c435386ad208504c682686a9206504b635590408253125424e412589ba178a036c12f00d90216042829c80db280c09b806c822302fc20283191af617040248552820f04b404f40ff806604ea07ec0fd020e03fc0888ec6806f00dc0928c18824f130c00041258dbe00dc609863917e501fe260839b00fd048e0918be3181d048e2e685cb17bd047e2078000823b15b43b9411b865648bc2224119897e48ea020c6f1214201043aa41158bb221fa019c129024a047409380328223041c1af8ee0820f03f407f837506ba3b2207fc37906ee197a07ec3a724660dec1b28fee81f7130c3a940f5a53a0cb4834873481e70f6c13040efa45e0e12050c9f9026e0282048c40b012103b61cd840709be10f401d83f281d7101c26087150789039e26091f880d7011c0358297050a01242e0910a81cb043425184a9021e009c030846281b30e8424886110c32411206bcf77033a3a7a06ac3d7095d031621881570fd602aa05dc2e107524ab205cc41b09861b5c26e88a707a60f5425785b906fe165c215846f0b0244ba000c001017502de00091dc8167000420140ab80021202053c0011791028e0008a5681430004592409f8002282a04dc001147d02660008c4c812f0004558409189b6225a045c2a713f902262a59066810f130c38d850880f71b6c36e81a4805b098c016406d80022dd2032cfdd245e40ea02fc001026e02ea02bc001005a04bc032403f87824a0200ac2bd002a00fc38b836d1fb100fe1bc9266805b04b40164037806e305431a8bf0806f18cc31b8bf4805b00fc01b802c807f00dc097803e805b30ac000812f000603e45408aa315ae2b6455e829f1ac612f40168d551b0900b60008a81005a2b5a01bc00301f200dc267866508ce0d345ed8348806f04bc0008033023e289c02b8ad909b600dc56b8a8115aa18d4551829f00f62af425e85cb0a3e083c30785ed147e1ac48918a9280af00dc01fc0330006045201bc0010066047c513803715b2136c398862d15aa000c07c872903524aa496b85db156202242c786b1152500de00180f900661ccc3df90a902d21a4434687e50cc21a141384033800229b41038aa2800704b40368267000601b4097811f049a015c02f400380da04bc003824d000204bc36f811f0dae000c52b82a1007d000e036812f000604247c98033006d01b6097806c80ff137c257406d80da0004540406d825a01fc003806d00022a4c153811f104a289a03fc0070002083c12b8a3e80f700041068c2b14ad01b60008ad700fe01b408f8001144e143c549406d800e01ec00184cf010e01b203fc00100da000c03f808b194a2f4c000829f09b2339c35a8c788117000c000830315b1021e13a808880ff00046458303191901b6036800115aa19a4551406d823e) (ReplayFast.packedGroup 6 0x27da011c05f0066025c10881d10146065c37486e703ce046c2aa80230bca16dc29640238aaa0ccc00781d10146065c37481e91bea06e403c802284270d1c7964211812e074405181970dd21b9c0f38d790237028c08d8015013f00040a883e6812f0744295809f000204ec00a922f038a025a04fd119011214b2008c011013d0206040809e81cf039c04f420ba34a027a0c8c191013d063e0c7809e830b061404f41438286027a098c131013d08268ed809e840b443c04f41198232027a03fc07f013d03ae075809e8407203c04f40b98172027a076c0ed013d021e043809e8123024404f42018f2e027a054c0a9013d07fe453809e83f7138404f41f99052027a0fbc43d013d07ce286809e83e31af404f41ef890e027a0f5c53f013d07a627f809e83cf462c04f41e5901a027a0f1c761013d077e1e2809e83bb085c04f41d189ba027a0e4c4df013d071625f809e83831c4c04f41bb8822027a0d7c407013d068e38d809e833f1c7c04f41978a12027a0bcc505013d059e281809e82bf140404f415b8982027a0a9c1530c22186481881711ddd054e0cb81531f6640743c58ed482a7183c80981571db104e60b8902e80eb027c26f83ab0f0201d2094c4250a69049e7ad8f3702be40aa092c40b013d03fe17290a481bf42f404f40d98346027a000c5a900021682041c831001e4672020d00702d240ea01dd11f076900de3108345228100461e283f5080e0e6c85e849f0b7a056c09891390022014a012c25304b61c8a00fc09f003e096c0dd81390062140c203805f1086020c01282dd0076067c7c981b9006e17ac07890b902cd00ee12b80c0806f0b740cf8f9303720ae40204025813e007c12d81bb0106101c09c805f216603bc42181ae803f096c041809f0272017c271801f0ec2142409284c3049a03fc0e891450ed6095c12081df0eb600da00fc083013e138c2828031004a0e2c0dd813b002a007c257922f07c20362012c1bb0842027c06f80830272017c04d8015049a0d2c3b5804304ae0094311803a804b026c210801522b2010c3b5845d0696009414086a10e6600ee391858b01810096021876b08ba12a4018802502f20302012c15310da091c01d802481bf037c943834d0d16345407ac0ad0135037e126809f01be04a4041813900be070438d8257024e03d415c80c08383096c0dd808301be12542528423004e027c02f81c1093e024c8df81c50106017c07841c58bd6005494e81c503ba072400341dd9f4201bc08e8f9a8383020c196801481bf037c0ee81c1021e043401341dd813e138c232868b0106017c12681dd09c6142426185eb01e2077e8259041023a40b20eec4e308ca1a2c0a841d181fe00520e0c09f09c611941c580df0a0a00c422f83a3102e009a041c09f03821434126905d0d2e12fc8d2841b09c6462c8f780830dfa095c92e813a8383417404f841b01be12fc8d2805f07ae00c422f91ef1f22011a060c0c1000d06ee12b85a882cf41048058167209506be0ba8177086a05f4819417782ae01b47f0417582ee3baa0a5c17102c2052c75a415f859a01ba0aec69b1f2e14c40b8811d1d3d05462d48001210d04ee09d81511c1a055c661415182e20474667413b83a2332209bcf5708a24032097c20d000d03ce160907881bb231c00085a8800f001c09780a0815b16a400092308133083c0c0408189823e3a02ecefd00da3fa201ec03d02d201b47e6403d9da20574761402d82be4002012c8790e45000600080ad007a00940d7854b07b200b40f481e51f8500b6012803d07b606bc1ec81f700ba020402f826900590206040880d081e299a040c0070812026202cc57100b1000601e80250b36000406e80ad00ba009401e81af0aa206547598ea501021dfc3d7805507b23bea06ec59d00ba01b401292bf007902b602e8025007a0f6c2ce859b015a01b40008f28815b009401e83db0a9639fc1ec860b1d010176012803d0a9e152c2cd80011fca166c2a78025007a000430588a480030bc4283872b0e5202b400080f3027500f601e8025009f141c04f403d8b3a152c2a78551004a00f4027819500ba07047e68ec31f02001c01781e30efe03743d7872d1e3d017601e854f1d863f342ce81690a9e009401e8434809f06bc0ca8fa91d4e3dc401781e30f0e458c0d78ea7032a182c7d583df1e823c6201ec59d007a057c0368025035e15442a5859b0a3a06540dd8faf1f0a02043bf87af009e3fec80083df1e4205d436a82350ae244a47ff403d804a06bc2a8854b0b3614740ca803d1d323aa47658137010100f60d7859d02ba017401e8eac80bb15443bf8e9d0a9606540408ee2807b06542ce802502ba15cc02e87af047e1b5401e8e7c826f1dfc3d7860b1d9a0f7c73d81750daa08d42b88ecf22523b4201ec3df1dc900962a881370a9e00f403781af0a9615342ce859b0a3a14dc0ca815103d6077476b8ed303c610b43c387bb062e017c012800683bb054407d806d1f6240440f1877f0f5e013c80983e91e4605d436a82350ae2405c89481b082a303ec7e98eb71f4e078c3bf87870f5e458c0278fd507d23d0478e40fb83ba3f3c75b81691f8d00b62ce83a5082a009402f83a5035e0f6c1ec802d015a03ec0578150805b00941ed81af07b2166c2ce805f005a0e942a7854b0a9a04bc0a8801904c620c425580f103be)))) (q (q (ReplayFast.packedGroup 6 0x117c77f8569029a19ec11b8eb2818700b41ed8e8300be020441b88311d6606bc1ec8efb0ada039c2288eff0256074c00c8195248a39da044c1af23390216016811500be04ac05b811a810302047ae81af01023d740928f63010a3d9c0ab8e96810b02047ae81251d2e35c46b98f6300da05a47a88f5721ba020c0e2838c8103078c04086191ecd02061fc81c90c2e18447b58f6d010a022203dc455089a3d8a034c05f2165019e0a0915a808f056c0d285d7073900960ca81e300d2031c5458047001e01841a281e500f6009402f8080804b01a4063804700c207940ca8a8b001e0d1403d8067069e03041a68025064a15743c7817c81030eac178809880cf1554033407b835e072428e833100a704ec273404780be078c0348195018e2a2c029834101f20c6c1a180c1035e011c03f807b084a069401282f1073614c404c828b01fe0eac0fa83c705ba064435180cb029501ee0d78069018e06545458053004a0c7418c802701860f24040807a818706bc06381e300a60c7401382f11cba030c04cc1950131030e06180e080a700c40ca8069018e00940d7815b016e017c545813b00fe03247c6879f003e0d4487c80f90a4a014c193845702ba1de41338ca302de036a064c1af0392031c0ca8069151600c4012804302ba038c3b5809302da009a063c1af002a06540bb806880f71a6c298861901ad01a603481f903ee078c0d7815b032a02547c6879f01be026c90184a10aee07ec18e807b0286181204ac1af01f606bc04d805f03ee06bc0958e110086056c01981f90392153c2bb8145106a169403d855303f601fc0a1918d23620cfc213406983ee078c0d7839b02b60654087810d00d217047c6800d0086009c06380e5013603e42a781450c2e0682012c1af0392056c0ca813700c6011c0128196808f0434023809500d5009602f8024818301ec18d8030804b065409b886d00c635f43df91ab047a0b7406081b901920092060c195018206bc0e4815b05e2065a09bc1f7107a07e207dc38901f5025e02f809680371f1c00d92b0823f049441b4103826e4002000c577000220d42a78200818f047c063820481d3056c1cd878103f1039e02f80f881c725244b040d580be00641a888310a324acc00a40a7869a009a045cd6f0116283a04ec0a71456287404e8a2880ab00c403f404b82fa22b2020ca110cee27fa01cc4ad0936321c92b90dc8017002c01a803902ca05a4808400b801600d401c8ff102e2072a01cc00b006a3b2c76b8161039500d60058035009e010200bc54f035e0caa005c017001600d60278ef68017002c02780168017002c036903a802f002c18281d502b201b476b400d82b606bc8fc400b806a002c01c804b001a056c0d7839b03be039c02180e9190e48ec00b400d80160034025ce3b1ba6153c402400d8072002c06a8103001a00d401590c107b60f6441b808303320152006c035005643041ed83d7023200fc86e902f1e223cf47cf8f2b208e3d94071813d009608a4006410381aa013c7f240d5807203540db8fd280ab3e7c79590451f7e411c79e80551012040a06ac03900160354074c1392035035602f90c1233a010c0ed800701d205c40a7403980163af4776854f007243041978ea1008639d402f81db038e001a01cc54f19aa00d41cd81df00860cc40c2801790f6063a005c035002e3af466a8ee3023a3b5c0058ef3035e00ae18981c907ae10ea005cee3023a3b5c66a858d006a00ac0058e95035e43047508189106e06641668e8880573b8c08e8ed70c3a06bc8608ea11dc61ab4744843102fe00e200bc17902aa055c2c6805f2022005c41b82df1f720f6c0d783d91e4a430481a81351f322f5c3c687930f1200bc8b187f70056070c0578f0c802f055c0aa90111c4e00d40e880171f32069c0cd81c5083603520cdc1d1006a005c7cc803f1e1a0f6c0d78f2506263ce4015819b206d05f60ef807f00860cc428e85190e0e109a0bcc58d037d05de2bd81af03c60e6c3658811237208220bac1b51add05ce0b981751da2058476f417582e205a47fa4173a0323bac0b2900082db043420f83bc82bf07140ad928082b33f6c0ea9010807b05d40bb903302fa3f72016c03d1fba00b47754101840e28c203cc04f00f2057c06c8101015a03ec91780010a561b9c978410180f2013c06c854b02be068c7c485e080f301e4373810102be05e4027813b002a48bc21c912a829721c42988ea280f304040af804f002a430491790711f2a079c951800f06a243e402f852b02da0fcc374803300f2075a093c127202d04060af804f0af6152c00081a30bc202242dc801f020103ee07d814b01f605cc75c81591d8d05ce07d816502e63f220fec5ab259502064b0927b012602020c4c1670f0504562bd800081e703cc28c854f07120002079c4670af2098c2d1409d81e6286a042c0a3032d008e2ef812e803f0744011815b032e021400f86cb013d007e05b805f010a00c40e8802302b6065c019801502760eec1e481fd030a108400f809d022a175c0088722813b0d2c04d401f802a155404d802303a20214018813b03fa108403383c9003e09bc8d58152810b446410981d10046056c0cb80b70b8204ac365854b031201ec12b826300920d0496584670c120274381822d0b2e16ec0424023816e017c0958023023709bc5008097841e) (ReplayFast.packedGroup 6 0x8e0e485c1009200d427380130a6a33e406887c703f1004e0e4805f035e0e6c01a84e702621a1a005c1c900be00fc1068111000d000e009805f03c60e6c001803f05d202fc006803100161c8c7978023053608c407c40238392042421d87aa8027000c01180130016008e02f803f05d2078c0118722802704ac01c805f004a27da004c05f057d000e01980090006004c09581c9035e0e6c0ad801f001a077c0528093005a00ac0188c8700b6029c06c402d80be27d2009c05f035e0e6c01f812b003e03ac61285ed02ea136c4fa400980be04ac508400380be03e4004800314210026019800900be04ac4fa4009807e083402380a1007a00fc17481e300121c8c01b80b50026029400581c900be06bc8e986010bf60e6c1f7815b068a023c035802100ea175c18d800c802707240d791d30bf60e6c1f7815b01be00b497e801300ea0c741a2808e806f017c01f81e3008e00f400482e90e4603e4610805f04b60102004c1c900be06bc043907b0bbe00340ef8559008622dc01b80b5066e30840898008806f07240d7839b02b6474c1f78037075500f601f803d008f017c09a4045a1f21f1c69f403f80be02dc0c6403d80be2faa014c1af0051003e18e800e8033043400c40398376041200dc45d003500d60ad83f4805b06bc3cf4021821a008200ec0a30f09000600081af0135000602f8001005a07e41cd81af03920fbc0f180fb01f20c7401a801d021a00e419b87b4803b017c000802d035e07e401a86150aee03ec060831d063603e41cd81c907de056c03f8143003a00cc8d884270c4246340f4805f0292098c078403580be07e42bb81af01f6078c060831d063603e40ad81fb0d7e167c01a81df012a00e60388cbe806b07e41cd81af03920fbc2e086050092050a016c1f9035e026c00580ac800300040d7802d25ae00d40248cbf0b82058c0068039199d00d696b8054805b07e41cd81af03920fbc01680d303c6119c04d80fb0e021afc05b872300d241ec07981ac805b108c21081f9073606bc0e483ef02b6026c07d85770a9e00bc0d28f8907a100060d78e93000200b476e805f035e051c769402d83c61b0402f81e3035e3314661807f000200742c2801b256218941cd80250d3e1a648f88ed903ca00b401991b0805b07a437b81e1005a46dc104854b24020a2c05d402d9da6005476a831b244615840d28edb0b5a14ec35685f5103e365a00ec1f9035e078c04d86bf23e100060d78cc5198601fc1cd802502b60724224805b005a11746d583ef1d8a026c07d81e30a9e1afc0fe8001003a08d40ef8067005e060c755402d835e0e6c7498c1708ce0d2c0f18ed3005a007c104402d835e00b4012876b116e01bc76d82cd1d0d00b60d78cc5198601fc210839b004a056c1e883cd0f3e011c3b58e8700de0b3476d916b001700b406c800b04b609bc04680b700be026408081808017002c41b802d002a04ec137825b04ce00d401e801307d2054a01ec05f005a002c137825b04ce072400a877901f220dc4568107038a080c34d81fb0d821b1c5228a330cee049a009c1c902b60e6c7c6879f03f622c4076803107ba004a01ac05f0392021c07c8135016e04ec00a815f01aa07ec0198025073622c40188fbb002605b4570803509b201841f985ed0116291201ac1c921f200bc8e94013801e129c94e817c801f004c0078327243d002e1378017009e002a017c04300ed002e0058017033e04ac01280971605002e02f802d002a005c0d18079020e43041a5834d0016053434d8123005a00540f880ee805b1b2c00b402b85a60242010c6db084a01fa00cc15b02520fd200bc01702e606c400c80210056407c0b88ef08057055c08e8ede804305cc0d8801903663baa00cc01903a207cc0cb815b21b900660f18082802f020400b803d00423bac8198019035e410c819816b200238cc1828031005643040e483d907b604b48208f9d207a3ca429d861d034e00b408f91730c0e0192016c5631f7a219c5eb81ed0f22144c3f885ef0cf10066775816b200238cc02f803107b616140d781891e52430441b835107b23e747de903d005e159c0f680188043005c0408021005a064c0ab8169200500b6016803d006206bc0c4802b218220dc3ad803502ae3a9477e82cd1d1500d68258fa3059a3cfa016cce302ae3922010c017007a017c040802d08a203e40e8917302f60efc01f8035004206bc1894021805a11440968020805b3bfc0ab904c804300840ab8efd1d4a3a2c41980c48043412c7d18f131e7e0734062401780420cd4016805f008a005c07c807b20861b0c0a840178416005a022c021066a017c040844f01f2027c36184668043017c04080850042013401680451e6a3e1c02e80f9020601640a8405d8102027c233805983a61aec0ca82cd20150136042800f07ae06bc3f681150042017c018808104b6059c02680591bc6046422f8feb022a15ec364806300ba3eb47998431046e2a3a02cc1f121b9013608a8021060a01b2010c085001e0204800811500b21fb200cc13f009a04ac07c80191e1e01cc05e80210ece03dc8fa40598d92112408a80590d86410a02cd041022a1a942bd8eeb0c3a018c7de819d00b1018e031814c810b0224042406d8d9201b4061802d022a1124352803100ba10b405587e9105a338c2bd808107ae0f641a68efb02ce)) (q (ReplayFast.packedGroup 4 0xe9401281af03c6002c0078013001a077c18d831d002a06f4049801f0032009c1a281f703f2000419b870101660cfc0084019804200640d2834303f1007e0e4810b003e00640748cf8803f07240d7839b06520334067401580be04bc01f40138066004c01f8003001604ac2e081af03d2056c0fd801500be283c02f80f100121b8442487490037017c4fa81cf13f9005601f82e90006002c0078341025606bc0f4800902b607ec012824d00be03e4174809d09b2098c37c836a8027017c00181f9007e0ba4005800f035e078c3808001004a0e9400f80b30023068407c400f8026056c0d781fb001e03d40fc400f80be06bc0f4815b03f6045400a813b1f2a4a7401a800f003610841a581210bae0042009c05f035e1b6400681df24ca010c09d80d9006a012c0988423069a00bc04790b2801707240ad8003035e07ec1cd800b017e00340ef8539035600ac009400b8392056c00181af03f6002c0148023016a474c07e80530a6900a6192854b0029008e0e4800b02b6000c0d781fb0046474c07e853509ce3484692811d1a3d008e0e4800b0006056c0d781fb004600a4015c28d01ba04ea014c1c900be000c09980df064e0cdc0d5800b035e056c0fd839b0db200d408c84e701f200a403080450f8e017c01f82e9040e036c028818714c1) (q (ReplayFast.packedGroup 3 0x27f405889fe8007017c09580031421001e02f812b17d5000e02f80030256002c5f5805f05d2062c10680068017017c095800103b227f400d829f0f52418c6148a0f040e27ec17280a9025d001e003909113ed000e001800580be04ac107826313ed000e02f800b058a000c000812b015e001400689ff03ba28441038d9313f5003602f81c90d4a04ac03e800b058a27f400286d70146045c00d87a90fa61e9c82f8001015e076465580b101f2284405c81c103d207fc503801d03520fe425c85c10075002e02f812b0015001602f80090002076417587a9000a283a005c03313e9000e09580968003017c001803f05d2) (ReplayFast.packedGroup 2 0x5b805f031a04ac02f800100062832000c0010146068c0f58016800300cc095805f0002000c0ec8a0f13ea2834413883f20be00140f780570b1227fa002c05f1422017c00081d9141e209c0048d62800700cc02f812f00be04ac4fa8003000e083c4fb80051b26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33647 : (runProg 6 (evenMask 217) (s33647,get4 s33647 0) p33647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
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
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h56 h64 h76 h80 h92 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R (R Z7781 u64 64) u108 108),(R u1 Z3 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4757 u8 8) u14 14),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u56 Z2047 56),Z5373,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u103 Z2832 103),Z6594,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4009 u8 8),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u93 Z1485 93),(R Z4833 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2265 u12 12),Z5732,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3029,(R Z6744 u68 68),Z3029,Z3029⟩⟩,⟨⟨(R Z535 u12 12),Z4199,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5076 u14 14),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2471 80),Z6082,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3242,Z6951,Z3242,Z3242⟩⟩,⟨⟨Z968,Z4516,Z968,Z968⟩,⟨Z1847,(R Z5162 u14 14),Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z6372,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3489,(R Z7530 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7808,(R u65 Z28 65)⟩,⟨Z1304,(R Z4775 u8 8),Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z5436,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2927 113),(R Z6630 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z290,(R Z4046 u8 8),Z290,Z290⟩,⟨(R u29 Z1502 29),(R Z4853 u8 8),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z5852,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3050,(R Z6801 u68 68),Z3050,Z3050⟩⟩,⟨⟨(R u80 Z805 80),Z4254,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1753,(R Z5095 u14 14),Z1753,Z1753⟩,⟨(R u113 Z2510 113),(R Z6142 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3311 u120 120),(R Z7138 u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z999,Z4568,Z999,Z999⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5208,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2675 u120 120),Z6420,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3591,Z7554,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R (R Z7831 u64 64) u108 108),(R u65 Z67 65)⟩,⟨(R u92 Z1395 92),(R Z4796 u8 8),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5539,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2976,Z6662,Z2976,Z2976⟩⟩,⟨⟨Z329,(R Z4140 u14 14),Z329,Z329⟩,⟨(R u29 Z1554 29),(R Z4874 u8 8),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),(R Z5996 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u92 Z3085 92),(R Z6846 u68 68),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4318,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1796 103),(R Z5115 u14 14),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2528 49),(R Z6196 u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3329,(R Z7285 u74 74),Z3329,Z3329⟩⟩,⟨⟨(R u93 Z1083 93),Z4616,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,Z5262,Z1963,Z1963⟩,⟨Z2734,Z6535,Z2734,Z2734⟩,⟨Z3644,(R Z7622 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3983 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u92 Z1452 92),(R Z4814 u8 8),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R Z2236 u108 108),Z5623,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2996,Z6694,Z2996,Z2996⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4167 u14 14),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1592 93),(R Z5057 u14 14),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),(R Z6024 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3180 u64 64),(R (R Z6863 u68 68) u108 108),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z926,Z4381,Z926,Z926⟩,⟨Z1825,(R Z5138 u14 14),Z1825,Z1825⟩,⟨(R u49 Z2576 49),(R Z6256 u75 75),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3382,(R (R Z7381 u75 75) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z1148,Z4687,Z1148,Z1148⟩,⟨(R u103 Z2015 103),Z5321,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2781 u120 120),(R Z6565 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3716,(R Z7758 u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3765,Z7794,(R u1 Z9 1)⟩,⟨(R u24 Z1212 24),(R (R Z4762 u8 8) u14 14),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2060 103),Z5381,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u56 Z2843 56),(R Z6602 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z275,(R Z4023 u8 8),Z275,Z275⟩,⟨(R u93 Z1489 93),(R Z4838 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),Z5742,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3033,(R (R Z6759 u68 68) u74 74),Z3033,Z3033⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4216,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1729,(R Z5081 u14 14),Z1729,Z1729⟩,⟨(R Z2482 u108 108),Z6090,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3259,Z7010,Z3259,Z3259⟩⟩,⟨⟨Z980,Z4531,Z980,Z980⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5175 u14 14),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2617 113),Z6382,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,(R Z7539 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3847,(R Z7814 u64 64),Z35⟩,⟨Z1327,(R Z4781 u8 8),Z1327,Z1327⟩,⟨Z2136,Z5467,Z2136,Z2136⟩,⟨(R u113 Z2939 113),(R Z6638 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z294,(R Z4123 u14 14),Z294,Z294⟩,⟨(R u29 Z1509 29),(R Z4858 u8 8),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2324 109),(R Z5954 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3055,(R Z6809 u68 68),Z3055,Z3055⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4266,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1757,(R Z5100 u14 14),Z1757,Z1757⟩,⟨(R u113 Z2514 113),Z6150,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3315 u120 120),(R (R Z7157 u64 64) u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u24 Z1008 24),Z4583,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1937,Z5212,Z1937,Z1937⟩,⟨(R Z2679 u120 120),Z6428,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3615,Z7592,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7835,Z88⟩,⟨(R u92 Z1440 92),(R Z4800 u8 8),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2189,Z5548,Z2189,Z2189⟩,⟨Z2983,(R Z6670 u64 64),Z2983,Z2983⟩⟩,⟨⟨Z334,(R Z4145 u14 14),Z334,Z334⟩,⟨(R u29 Z1564 29),(R Z4887 u8 8),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),(R (R Z6002 u68 68) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u92 Z3093 92),(R Z6850 u68 68),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4334,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1800,(R Z5122 u14 14),Z1800,Z1800⟩,⟨(R u49 Z2532 49),(R Z6204 u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,(R Z7314 u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u24 Z1108 24),Z4652,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1969,Z5293,Z1969,Z1969⟩,⟨(R u56 Z2746 56),(R Z6542 u108 108),(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3651,(R Z7734 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z3990 u8 8),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R Z4819 u8 8),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5657,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3000,Z6704,Z3000,Z3000⟩⟩,⟨⟨Z469,(R Z4172 u14 14),Z469,Z469⟩,⟨Z1606,(R Z5061 u14 14),Z1606,Z1606⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6034 u74 74),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3199,(R (R Z6867 u68 68) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z931,Z4394,Z931,Z931⟩,⟨Z1829,(R Z5143 u14 14),Z1829,Z1829⟩,⟨(R u49 Z2586 49),(R Z6270 u75 75),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3412,(R Z7390 u75 75),Z3412,Z3412⟩⟩,⟨⟨(R u24 Z1158 24),Z4704,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2022 103),Z5330,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2785,Z6570,Z2785,Z2785⟩,⟨Z3725,(R Z7767 u64 64),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R Z7798 u108 108),(R u65 Z20 65)⟩,⟨Z1254,(R (R Z4767 u8 8) u14 14),Z1254,Z1254⟩,⟨Z2067,Z5389,Z2067,Z2067⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6610,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z282,(R Z4030 u8 8),Z282,Z282⟩,⟨(R u93 Z1493 93),(R Z4843 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z5752,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3042,(R (R Z6770 u68 68) u75 75),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z712 80),Z4231,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1734,(R Z5086 u14 14),Z1734,Z1734⟩,⟨(R u49 Z2494 49),(R Z6100 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3291,Z7022,Z3291,Z3291⟩⟩,⟨⟨Z986,Z4543,Z986,Z986⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5182 u14 14),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u56 Z2646 56),Z6394,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3503,Z7543,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3855,(R Z7819 u108 108),(R u1 Z39 1)⟩,⟨(R u92 Z1348 92),(R Z4785 u8 8),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2152,Z5521,Z2152,Z2152⟩,⟨Z2953,(R Z6648 u108 108),Z2953,Z2953⟩⟩,⟨⟨Z298,(R Z4130 u14 14),Z298,Z298⟩,⟨(R u93 Z1531 93),(R Z4863 u8 8),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,(R (R Z5964 u68 68) u74 74),Z2329,Z2329⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6813 u68 68),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z817 80),Z4280,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1762,(R Z5104 u14 14),Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z6160,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3319,(R (R Z7208 u74 74) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u92 Z1030 92),Z4588,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1946,Z5225,Z1946,Z1946⟩,⟨(R u49 Z2687 49),Z6436,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3620,(R Z7605 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,Z7846,(R u1 Z92 1)⟩,⟨(R u92 Z1444 92),(R Z4804 u8 8),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2199,Z5557,Z2199,Z2199⟩,⟨Z2988,Z6678,Z2988,Z2988⟩⟩,⟨⟨(R u103 Z344 103),(R Z4152 u14 14),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1568 29),(R Z4892 u8 8),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),(R Z6008 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6855 u64 64) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z904,Z4347,Z904,Z904⟩,⟨Z1815,(R Z5127 u14 14),Z1815,Z1815⟩,⟨(R u113 Z2552 113),(R Z6214 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3353,(R (R Z7361 u64 64) u75 75),Z3353,Z3353⟩⟩,⟨⟨Z1131,Z4664,Z1131,Z1131⟩,⟨Z1974,Z5302,Z1974,Z1974⟩,⟨Z2754,Z6550,Z2754,Z2754⟩,⟨Z3670,Z7742,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R Z3994 u8 8),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u92 Z1461 92),(R Z4824 u8 8),(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨Z2245,Z5666,Z2245,Z2245⟩,⟨Z3011,(R Z6721 u68 68),Z3011,Z3011⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4182 u14 14),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u92 (R u80 Z1651 80) 92),(R Z5067 u14 14),(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨Z2446,Z6050,Z2446,Z2446⟩,⟨Z3207,(R (R Z6873 u64 64) u68 68),Z3207,Z3207⟩⟩,⟨⟨Z936,Z4435,Z936,Z936⟩,⟨Z1833,(R Z5148 u14 14),Z1833,Z1833⟩,⟨(R u49 Z2590 49),(R (R Z6290 u64 64) u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3427,Z7491,Z3427,Z3427⟩⟩,⟨⟨Z1193,Z4731,Z1193,Z1193⟩,⟨(R u103 Z2026 103),Z5345,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u56 Z2792 56),Z6578,(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3733,Z7771,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R (R Z7802 u64 64) u108 108),(R u65 Z24 65)⟩,⟨(R u93 Z1287 93),(R Z4771 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z5415,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6618,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z286,(R Z4039 u8 8),Z286,Z286⟩,⟨(R u93 Z1497 93),(R Z4848 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z5840,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3046,(R Z6797 u68 68),Z3046,Z3046⟩⟩,⟨⟨(R Z747 u16 16),Z4247,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1749,(R Z5090 u14 14),Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z6132,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3297,Z7097,Z3297,Z3297⟩⟩,⟨⟨Z992,Z4555,Z992,Z992⟩,⟨(R Z1894 u39 39),Z5193,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2662,Z6412,Z2662,Z2662⟩,⟨Z3564,(R Z7547 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3864,(R Z7825 u108 108),(R u1 Z43 1)⟩,⟨(R Z1382 u28 28),(R Z4790 u8 8),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2170,Z5529,Z2170,Z2170⟩,⟨Z2965,Z6654,Z2965,Z2965⟩⟩,⟨⟨(R Z321 u8 8),(R Z4135 u14 14),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1535 93),(R Z4869 u8 8),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2334 45),(R Z5980 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3079,(R (R Z6841 u68 68) u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4306,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1787 u39 39),(R Z5110 u14 14),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),(R Z6178 u74 74),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3324,(R (R Z7273 u74 74) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u93 Z1070 93),Z4600,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,Z5255,Z1951,Z1951⟩,⟨(R u113 Z2713 113),(R Z6446 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3637,(R Z7613 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3978 u8 8) u14 14),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u92 Z1448 92),(R Z4810 u8 8),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨Z2212,Z5575,Z2212,Z2212⟩,⟨Z2992,(R Z6686 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z381 80),(R Z4162 u14 14),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1582 93),(R Z4897 u8 8),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),(R Z6016 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6859 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z920,Z4364,Z920,Z920⟩,⟨Z1821,(R Z5133 u14 14),Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3372,(R (R Z7370 u75 75) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z1143 u88 88),Z4675,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2009 103),Z5315,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2777,Z6558,Z2777,Z2777⟩,⟨Z3691,(R Z7748 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4004 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1475 29),(R Z4828 u8 8),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2253,Z5700,Z2253,Z2253⟩,⟨Z3021,(R Z6738 u68 68),Z3021,Z3021⟩⟩,⟨⟨Z529,(R Z4187 u14 14),Z529,Z529⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5072 u14 14),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6070,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3233 u64 64),(R Z6878 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z959,Z4448,Z959,Z959⟩,⟨Z1837,(R Z5155 u14 14),Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6366,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,Z7496,Z3463,Z3463⟩⟩,⟨⟨(R Z1198 u88 88),(R (R Z4753 u8 8) u14 14),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,Z5366,Z2030,Z2030⟩,⟨Z2828,Z6586,Z2828,Z2828⟩,⟨Z3756,(R Z7777 u108 108),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R Z7786 u64 64),(R u1 Z4 1)⟩,⟨(R u24 Z1206 24),(R (R Z4758 u8 8) u14 14),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5375,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),Z6596,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4011 u8 8),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1486 93),(R Z4835 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2266 u12 12),Z5735,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3030,(R (R Z6747 u64 64) u68 68),Z3030,Z3030⟩⟩,⟨⟨(R Z536 u12 12),Z4206,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5077 u14 14),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2476 80),Z6084,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3244,(R Z6952 u108 108),Z3244,Z3244⟩⟩,⟨⟨Z970,Z4518,Z970,Z970⟩,⟨Z1850,(R Z5163 u14 14),Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z6374 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,Z7531,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,Z7809,(R u65 Z29 65)⟩,⟨Z1307,(R Z4777 u8 8),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z5443,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2928 113),(R Z6632 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z291,(R Z4047 u8 8),Z291,Z291⟩,⟨(R u29 Z1504 29),(R Z4854 u8 8),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z5861,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3051,(R Z6804 u68 68),Z3051,Z3051⟩⟩,⟨⟨(R u80 Z806 80),Z4258,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1754,(R Z5096 u14 14),Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z6144 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3312 u120 120),(R Z7145 u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u24 Z1001 24),Z4572,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5209,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2676 u120 120),(R Z6422 u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3596,(R Z7556 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R (R Z7832 u64 64) u108 108),(R u65 Z68 65)⟩,⟨Z1401,(R Z4797 u8 8),Z1401,Z1401⟩,⟨(R (R Z2186 u74 74) u108 108),Z5540,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2978,Z6664,Z2978,Z2978⟩⟩,⟨⟨(R u103 Z330 103),(R Z4142 u14 14),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1555 29),(R Z4875 u8 8),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),(R Z5998 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u92 Z3087 92),(R (R Z6847 u64 64) u68 68),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4320,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1797 103),(R Z5116 u14 14),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2529 49),(R Z6198 u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3331,(R (R Z7286 u64 64) u74 74),Z3331,Z3331⟩⟩,⟨⟨Z1095,Z4619,Z1095,Z1095⟩,⟨Z1966,Z5267,Z1966,Z1966⟩,⟨(R u56 Z2736 56),Z6536,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3645,Z7623,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3984 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z4815 u8 8),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R (R Z2237 u75 75) u108 108),Z5636,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z2997,Z6696,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z408 1),(R Z4168 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1593 93),(R Z5058 u14 14),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6026 u64 64) u68 68),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3181 u64 64),(R (R Z6864 u68 68) u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z927,Z4382,Z927,Z927⟩,⟨Z1826,(R Z5139 u14 14),Z1826,Z1826⟩,⟨(R u49 Z2577 49),(R Z6258 u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3384,(R (R (R Z7382 u64 64) u75 75) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u24 Z1149 24),Z4688,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2016 103),Z5325,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2782 u120 120),(R Z6566 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3719,Z7761,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R Z7795 u64 64),(R u1 Z12 1)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z4763 u8 8) u14 14),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u103 Z2061 103),Z5383,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6604 u108 108),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z276,(R Z4024 u8 8),Z276,Z276⟩,⟨(R u93 Z1490 93),(R Z4839 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),Z5745,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3035,(R (R (R Z6763 u64 64) u68 68) u74 74),Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4219,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1730,(R Z5082 u14 14),Z1730,Z1730⟩,⟨(R u49 Z2490 49),Z6092,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3260,Z7011,Z3260,Z3260⟩⟩,⟨⟨Z981,Z4532,Z981,Z981⟩,⟨(R Z1867 u68 68),(R Z5176 u14 14),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2626,Z6384,Z2626,Z2626⟩,⟨Z3498,Z7540,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,Z7815,(R u1 Z36 1)⟩,⟨(R Z1329 u28 28),(R Z4782 u8 8),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2144,Z5474,Z2144,Z2144⟩,⟨Z2942,(R Z6640 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z295,(R Z4124 u14 14),Z295,Z295⟩,⟨(R u93 Z1527 93),(R Z4859 u8 8),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),(R Z5958 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3060,(R Z6810 u68 68),Z3060,Z3060⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4270,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1759,(R Z5101 u14 14),Z1759,Z1759⟩,⟨(R u113 Z2515 113),Z6154,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3316 u120 120),Z7158,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u92 Z1017 92),Z4584,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1940,Z5213,Z1940,Z1940⟩,⟨(R Z2680 u120 120),Z6430,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3616,Z7593,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R Z7841 u64 64),(R u1 Z89 1)⟩,⟨(R u92 Z1441 92),(R Z4801 u8 8),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2193,Z5552,Z2193,Z2193⟩,⟨Z2984,(R Z6672 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u103 Z336 103),(R Z4146 u14 14),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1565 29),(R Z4888 u8 8),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2363 109),(R (R Z6003 u68 68) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u92 Z3096 92),(R Z6851 u68 68),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4336,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1808 103),(R Z5124 u14 14),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),(R (R Z6208 u74 74) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3341,(R (R Z7319 u64 64) u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u24 Z1111 24),Z4655,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1971,Z5295,Z1971,Z1971⟩,⟨(R u56 Z2748 56),(R Z6544 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3656,Z7735,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3991 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u92 Z1457 92),(R Z4820 u8 8),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R Z2241 u75 75),Z5660,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3005,(R Z6708 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4178 u14 14),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5062 u14 14),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6036 u74 74),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3201,(R (R (R Z6868 u64 64) u68 68) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z932,Z4395,Z932,Z932⟩,⟨Z1830,(R Z5145 u14 14),Z1830,Z1830⟩,⟨(R u49 Z2587 49),(R Z6272 u75 75),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3413,(R (R Z7391 u64 64) u75 75),Z3413,Z3413⟩⟩,⟨⟨Z1160,Z4707,Z1160,Z1160⟩,⟨(R u103 Z2023 103),Z5334,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2786 u120 120),Z6572,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3726,(R Z7768 u64 64),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R Z7799 u108 108),(R u65 Z21 65)⟩,⟨(R u29 Z1255 29),(R Z4768 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2069,Z5400,Z2069,Z2069⟩,⟨(R u56 Z2852 56),Z6612,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z283,(R Z4031 u8 8),Z283,Z283⟩,⟨(R u93 Z1494 93),(R Z4844 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z5768,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3043,(R (R Z6771 u68 68) u75 75),Z3043,Z3043⟩⟩,⟨⟨(R u80 Z713 80),Z4232,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1735,(R Z5087 u14 14),Z1735,Z1735⟩,⟨(R u49 Z2497 49),Z6114,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3293,(R Z7026 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z988,Z4547,Z988,Z988⟩,⟨Z1871,(R Z5184 u14 14),Z1871,Z1871⟩,⟨(R u56 Z2647 56),(R Z6398 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3505,Z7544,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3857,(R (R Z7822 u64 64) u108 108),(R u1 Z40 1)⟩,⟨(R Z1358 u74 74),(R Z4787 u8 8),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2156,Z5522,Z2156,Z2156⟩,⟨Z2958,(R (R Z6650 u64 64) u108 108),Z2958,Z2958⟩⟩,⟨⟨Z299,(R Z4131 u14 14),Z299,Z299⟩,⟨(R u93 Z1532 93),(R Z4865 u8 8),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),(R (R Z5966 u68 68) u75 75),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z6817 u64 64) u68 68),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4288,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1763,(R Z5106 u14 14),Z1763,Z1763⟩,⟨(R u113 Z2519 113),Z6162,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3320,(R (R Z7256 u64 64) u74 74),Z3320,Z3320⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4595,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1947,Z5233,Z1947,Z1947⟩,⟨(R u49 Z2693 49),Z6438,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3632,Z7606,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,(R Z7848 u64 64),(R u1 Z99 1)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R Z4806 u8 8),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨Z2205,Z5566,Z2205,Z2205⟩,⟨Z2989,Z6680,Z2989,Z2989⟩⟩,⟨⟨(R u103 Z345 103),(R Z4154 u14 14),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1569 29),(R Z4893 u8 8),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),(R Z6010 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6856 u68 68) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z906,Z4351,Z906,Z906⟩,⟨Z1818,(R Z5129 u14 14),Z1818,Z1818⟩,⟨(R u113 Z2553 113),(R Z6216 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3355,(R Z7362 u75 75),Z3355,Z3355⟩⟩,⟨⟨Z1140,Z4667,Z1140,Z1140⟩,⟨Z1975,Z5305,Z1975,Z1975⟩,⟨Z2768,Z6552,Z2768,Z2768⟩,⟨Z3672,Z7743,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3996 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1469 29),(R Z4825 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2247,Z5669,Z2247,Z2247⟩,⟨Z3012,(R Z6723 u68 68),Z3012,Z3012⟩⟩,⟨⟨Z524,(R Z4183 u14 14),Z524,Z524⟩,⟨Z1659,(R Z5068 u14 14),Z1659,Z1659⟩,⟨(R Z2456 u64 64),Z6062,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3208,(R Z6875 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z943,Z4436,Z943,Z943⟩,⟨Z1834,(R Z5150 u14 14),Z1834,Z1834⟩,⟨(R u49 Z2591 49),(R (R Z6292 u64 64) u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3430,Z7493,Z3430,Z3430⟩⟩,⟨⟨(R Z1195 u88 88),Z4732,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2027 103),Z5349,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u56 Z2796 56),Z6580,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3735,Z7774,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,Z7803,(R u65 Z25 65)⟩,⟨(R u93 Z1292 93),(R Z4772 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z5419,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6620,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z287,(R Z4040 u8 8),Z287,Z287⟩,⟨(R u93 Z1498 93),(R Z4849 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z5842,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3047,(R Z6798 u68 68),Z3047,Z3047⟩⟩,⟨⟨(R Z748 u16 16),Z4248,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1750,(R Z5091 u14 14),Z1750,Z1750⟩,⟨(R u113 Z2507 113),Z6134,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3302,(R Z7100 u108 108),Z3302,Z3302⟩⟩,⟨⟨Z993,Z4556,Z993,Z993⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5194,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2669,Z6414,Z2669,Z2669⟩,⟨Z3572,(R Z7549 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R (R Z7826 u64 64) u108 108),(R u1 Z44 1)⟩,⟨(R Z1383 u28 28),(R Z4792 u8 8),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2179,Z5532,Z2179,Z2179⟩,⟨Z2970,Z6656,Z2970,Z2970⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4136 u14 14),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1536 93),(R Z4870 u8 8),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2335 45),(R Z5990 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3080,(R Z6842 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u80 Z827 80),Z4310,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R Z1788 u39 39),(R Z5112 u14 14),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),(R Z6182 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R (R (R Z7277 u64 64) u74 74) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u93 Z1076 93),Z4603,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,Z5257,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z6448 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3639,(R Z7614 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3979 u8 8) u14 14),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R Z4811 u8 8),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨Z2215,Z5584,Z2215,Z2215⟩,⟨Z2993,(R Z6688 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z383,(R Z4163 u14 14),Z383,Z383⟩,⟨(R u93 Z1583 93),(R Z4901 u8 8),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),(R Z6018 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6860 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z921,Z4367,Z921,Z921⟩,⟨Z1822,(R Z5135 u14 14),Z1822,Z1822⟩,⟨(R u113 Z2557 113),(R Z6238 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R Z7375 u75 75),Z3373,Z3373⟩⟩,⟨⟨(R Z1144 u88 88),Z4676,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2010 103),Z5316,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2778,Z6560,Z2778,Z2778⟩,⟨Z3708,(R Z7749 u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z244,(R Z4006 u8 8),Z244,Z244⟩,⟨(R u29 Z1476 29),(R Z4829 u8 8),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2254,Z5710,Z2254,Z2254⟩,⟨Z3023,(R Z6739 u68 68),Z3023,Z3023⟩⟩,⟨⟨Z530,(R Z4188 u14 14),Z530,Z530⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5073 u14 14),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6074 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),(R (R Z6880 u64 64) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z960,Z4452,Z960,Z960⟩,⟨Z1838,(R Z5156 u14 14),Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z6368,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3465,Z7499,Z3465,Z3465⟩⟩,⟨⟨(R Z1199 u88 88),(R (R Z4754 u8 8) u14 14),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,Z5367,Z2041,Z2041⟩,⟨(R u103 Z2829 103),Z6588,(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3758,(R Z7778 u108 108),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7789,(R u1 Z5 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4759 u8 8) u14 14),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u103 Z2057 103),Z5376,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2835 u120 120),(R Z6598 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4012 u8 8),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u93 Z1487 93),(R Z4836 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2267 u12 12),Z5737,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3031,(R (R Z6754 u68 68) u74 74),Z3031,Z3031⟩⟩,⟨⟨(R Z537 u12 12),Z4210,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1712,(R Z5078 u14 14),Z1712,Z1712⟩,⟨(R u80 Z2477 80),Z6086,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3245,(R Z6994 u108 108),Z3245,Z3245⟩⟩,⟨⟨Z972,Z4519,Z972,Z972⟩,⟨Z1856,(R Z5164 u14 14),Z1856,Z1856⟩,⟨(R u113 Z2615 113),Z6378,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3493,(R Z7532 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z7810,(R u65 Z30 65)⟩,⟨Z1316,(R Z4778 u8 8),Z1316,Z1316⟩,⟨(R u109 Z2128 109),Z5458,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),(R Z6634 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z292,(R Z4048 u8 8),Z292,Z292⟩,⟨(R u29 Z1505 29),(R Z4856 u8 8),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z5868,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3052,(R (R Z6805 u64 64) u68 68),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4262,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1755,(R Z5097 u14 14),Z1755,Z1755⟩,⟨(R u113 Z2512 113),Z6146,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3313,(R Z7153 u108 108),Z3313,Z3313⟩⟩,⟨⟨(R u24 Z1002 24),Z4578,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1924,Z5210,Z1924,Z1924⟩,⟨(R Z2677 u120 120),(R Z6424 u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3613,Z7559,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,Z7833,(R u65 Z71 65)⟩,⟨Z1404,(R Z4798 u8 8),Z1404,Z1404⟩,⟨(R Z2187 u74 74),Z5541,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2979,Z6666,Z2979,Z2979⟩⟩,⟨⟨Z332,(R Z4143 u14 14),Z332,Z332⟩,⟨(R u29 Z1556 29),(R Z4884 u8 8),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),(R Z6000 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3089,(R Z6848 u68 68),Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4326,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1798 103),(R Z5118 u14 14),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2530 49),(R Z6200 u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,(R Z7307 u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u24 Z1096 24),Z4620,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1967,Z5283,Z1967,Z1967⟩,⟨Z2742,Z6538,Z2742,Z2742⟩,⟨Z3647,Z7625,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z3986 u8 8),(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u92 Z1454 92),(R Z4816 u8 8),(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5652,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z2998,(R Z6698 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z452 65),(R Z4170 u14 14),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1594 93),(R Z5059 u14 14),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),(R (R Z6028 u64 64) u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3182 u64 64),(R (R Z6865 u68 68) u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z928,Z4383,Z928,Z928⟩,⟨Z1827,(R Z5141 u14 14),Z1827,Z1827⟩,⟨(R u49 Z2578 49),(R Z6262 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3385,(R Z7383 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R u24 Z1154 24),Z4692,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2019 103),Z5326,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2783 u120 120),(R Z6567 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3722,(R Z7762 u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R Z7796 u64 64),(R u1 Z18 1)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4765 u8 8) u14 14),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u103 Z2063 103),Z5387,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u56 Z2846 56),Z6606,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z277,(R Z4027 u8 8),Z277,Z277⟩,⟨(R u93 Z1491 93),(R Z4840 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),Z5746,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3037,(R (R Z6765 u68 68) u75 75),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4220,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1731,(R Z5083 u14 14),Z1731,Z1731⟩,⟨(R u49 Z2492 49),Z6094,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3261,(R Z7017 u108 108),Z3261,Z3261⟩⟩,⟨⟨Z984,Z4534,Z984,Z984⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5180 u14 14),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2628,Z6386,Z2628,Z2628⟩,⟨Z3500,Z7541,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3850,(R Z7816 u64 64),(R u1 Z37 1)⟩,⟨(R u92 Z1335 92),(R Z4783 u8 8),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2150,Z5496,Z2150,Z2150⟩,⟨Z2946,(R Z6644 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z296,(R Z4126 u14 14),Z296,Z296⟩,⟨(R u93 Z1528 93),(R Z4861 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),(R Z5960 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3066,(R (R Z6811 u68 68) u108 108),Z3066,Z3066⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4276,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1760,(R Z5102 u14 14),Z1760,Z1760⟩,⟨(R u113 Z2516 113),Z6156,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,Z7165,Z3317,Z3317⟩⟩,⟨⟨Z1019,Z4586,Z1019,Z1019⟩,⟨Z1943,Z5221,Z1943,Z1943⟩,⟨Z2681,Z6432,Z2681,Z2681⟩,⟨Z3618,(R Z7596 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R Z7842 u64 64),(R u1 Z90 1)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z4802 u8 8),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨Z2197,Z5554,Z2197,Z2197⟩,⟨Z2985,Z6674,Z2985,Z2985⟩⟩,⟨⟨(R u103 Z341 103),(R Z4147 u14 14),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1566 29),(R Z4889 u8 8),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),(R (R Z6004 u68 68) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3099 u108 108),(R Z6852 u68 68),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z883,Z4342,Z883,Z883⟩,⟨(R u103 Z1809 103),(R Z5125 u14 14),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),(R Z6210 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3351,(R Z7323 u75 75),Z3351,Z3351⟩⟩,⟨⟨Z1114,Z4656,Z1114,Z1114⟩,⟨Z1972,Z5297,Z1972,Z1972⟩,⟨(R u56 Z2749 56),Z6546,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3665,(R Z7740 u64 64),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z3992 u8 8),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z4821 u8 8),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨Z2243,Z5661,Z2243,Z2243⟩,⟨Z3006,(R Z6710 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4179 u14 14),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u92 (R u80 Z1638 80) 92),(R Z5063 u14 14),(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u109 Z2424 109),Z6046,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3205,(R Z6869 u68 68),Z3205,Z3205⟩⟩,⟨⟨Z933,Z4403,Z933,Z933⟩,⟨Z1831,(R Z5146 u14 14),Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R Z6274 u75 75),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3417,(R (R Z7394 u64 64) u75 75),Z3417,Z3417⟩⟩,⟨⟨Z1167,Z4723,Z1167,Z1167⟩,⟨(R u103 Z2024 103),Z5337,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2787,(R Z6574 u108 108),Z2787,Z2787⟩,⟨Z3729,(R Z7769 u108 108),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R Z7800 u108 108),(R u65 Z22 65)⟩,⟨(R u93 Z1281 93),(R Z4769 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2082 u120 120),Z5401,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6614,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z284,(R Z4032 u8 8),Z284,Z284⟩,⟨(R u93 Z1495 93),(R Z4846 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),Z5787,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3044,(R (R Z6774 u68 68) u75 75),Z3044,Z3044⟩⟩,⟨⟨(R Z722 u74 74),Z4243,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1736,(R Z5088 u14 14),Z1736,Z1736⟩,⟨(R u49 Z2498 49),Z6118,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3294,Z7029,Z3294,Z3294⟩⟩,⟨⟨Z989,Z4548,Z989,Z989⟩,⟨(R u45 Z1879 45),(R Z5186 u14 14),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2648,(R Z6400 u64 64),Z2648,Z2648⟩,⟨Z3506,(R Z7545 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7823 u108 108),(R u1 Z41 1)⟩,⟨Z1360,(R Z4788 u8 8),Z1360,Z1360⟩,⟨Z2157,Z5523,Z2157,Z2157⟩,⟨Z2959,(R (R Z6651 u64 64) u108 108),Z2959,Z2959⟩⟩,⟨⟨Z300,(R Z4132 u14 14),Z300,Z300⟩,⟨(R u93 Z1533 93),(R Z4866 u8 8),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),(R Z5974 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6839 u68 68),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4292,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1765,(R Z5108 u14 14),Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R Z6166 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3321,(R (R Z7264 u64 64) u74 74),Z3321,Z3321⟩⟩,⟨⟨Z1042,Z4596,Z1042,Z1042⟩,⟨Z1948,Z5238,Z1948,Z1948⟩,⟨Z2705,Z6442,Z2705,Z2705⟩,⟨Z3633,(R Z7611 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R Z7852 u64 64),(R u1 Z100 1)⟩,⟨(R u92 Z1446 92),(R Z4807 u8 8),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨Z2209,Z5569,Z2209,Z2209⟩,⟨Z2990,Z6682,Z2990,Z2990⟩⟩,⟨⟨(R u103 Z346 103),(R Z4155 u14 14),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1580 93),(R Z4895 u8 8),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),(R Z6012 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6857 u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z907,Z4358,Z907,Z907⟩,⟨Z1819,(R Z5131 u14 14),Z1819,Z1819⟩,⟨(R u113 Z2554 113),(R Z6218 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3357,(R Z7367 u75 75),Z3357,Z3357⟩⟩,⟨⟨Z1141,Z4671,Z1141,Z1141⟩,⟨Z1976,Z5311,Z1976,Z1976⟩,⟨Z2769,Z6554,Z2769,Z2769⟩,⟨Z3675,Z7744,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3998 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1471 29),(R Z4826 u8 8),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2248,Z5690,Z2248,Z2248⟩,⟨Z3016,(R Z6726 u68 68),Z3016,Z3016⟩⟩,⟨⟨Z525,(R Z4184 u14 14),Z525,Z525⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5070 u14 14),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),Z6066,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3209,(R Z6876 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z957,Z4442,Z957,Z957⟩,⟨Z1835,(R Z5152 u14 14),Z1835,Z1835⟩,⟨Z2600,Z6350,Z2600,Z2600⟩,⟨Z3460,(R Z7494 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R Z1196 u88 88),(R (R Z4751 u8 8) u14 14),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2028 103),Z5350,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2813 u39 39),Z6582,(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3739,(R Z7775 u64 64),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,Z7804,(R u65 Z26 65)⟩,⟨(R u93 Z1293 93),(R Z4773 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z5424,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),Z6624,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z288,(R Z4042 u8 8),Z288,Z288⟩,⟨(R u93 Z1499 93),(R Z4850 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z5850,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3048,(R (R Z6799 u68 68) u108 108),Z3048,Z3048⟩⟩,⟨⟨(R Z776 u75 75),Z4251,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1751,(R Z5092 u14 14),Z1751,Z1751⟩,⟨(R u113 Z2508 113),Z6136,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3303,Z7129,Z3303,Z3303⟩⟩,⟨⟨(R u24 Z995 24),Z4564,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u109 Z1905 109),Z5197,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2670,Z6416,Z2670,Z2670⟩,⟨Z3575,(R (R Z7551 u64 64) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R (R Z7829 u64 64) u108 108),(R u1 Z45 1)⟩,⟨(R u92 Z1388 92),(R Z4793 u8 8),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R Z2183 u108 108),Z5533,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2973,Z6658,Z2973,Z2973⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4138 u14 14),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1552,(R Z4871 u8 8),Z1552,Z1552⟩,⟨(R u45 Z2337 45),(R Z5992 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u92 Z3082 92),(R Z6843 u68 68),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4314,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,(R Z5113 u14 14),Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R Z6184 u74 74),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3327,(R Z7278 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u93 Z1077 93),Z4604,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1957,Z5258,Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z6533,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3641,(R (R Z7617 u64 64) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3980 u8 8) u14 14),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1450 92),(R Z4812 u8 8),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2229,Z5585,Z2229,Z2229⟩,⟨Z2994,Z6690,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z388 80),(R Z4164 u14 14),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1590 93),(R Z4902 u8 8),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R Z6020 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6861 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z922,Z4368,Z922,Z922⟩,⟨Z1823,(R Z5136 u14 14),Z1823,Z1823⟩,⟨(R u113 Z2558 113),(R Z6242 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3375,(R (R Z7376 u64 64) u75 75),Z3375,Z3375⟩⟩,⟨⟨(R Z1145 u88 88),Z4683,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2011 103),Z5317,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2779,Z6562,Z2779,Z2779⟩,⟨Z3710,(R (R Z7753 u64 64) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z247,(R Z4007 u8 8),Z247,Z247⟩,⟨(R u29 Z1483 29),(R Z4831 u8 8),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2256,Z5714,Z2256,Z2256⟩,⟨Z3026,(R (R Z6741 u68 68) u108 108),Z3026,Z3026⟩⟩,⟨⟨Z531,Z4192,Z531,Z531⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5074 u14 14),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6078,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R (R Z6882 u64 64) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z962,Z4476,Z962,Z962⟩,⟨Z1839,(R Z5158 u14 14),Z1839,Z1839⟩,⟨(R u113 Z2605 113),Z6370,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3467,(R Z7500 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z1200,(R (R Z4755 u8 8) u14 14),Z1200,Z1200⟩,⟨(R u56 Z2042 56),Z5370,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u103 Z2830 103),Z6590,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3759,(R Z7779 u108 108),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R Z7790 u64 64),(R u1 Z8 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4761 u8 8) u14 14),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u103 Z2058 103),Z5379,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u56 Z2841 56),(R Z6600 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4015 u8 8),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u93 Z1488 93),(R Z4837 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z5740,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3032,(R (R Z6756 u68 68) u74 74),Z3032,Z3032⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4211,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1723,(R Z5079 u14 14),Z1723,Z1723⟩,⟨(R u80 Z2481 80),Z6088,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3258,(R Z7009 u108 108),Z3258,Z3258⟩⟩,⟨⟨Z979,Z4527,Z979,Z979⟩,⟨(R Z1865 u108 108),(R Z5172 u14 14),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2616 113),Z6380,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R Z7538 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3843,(R Z7811 u64 64),(R u65 Z34 65)⟩,⟨Z1317,(R Z4779 u8 8),Z1317,Z1317⟩,⟨Z2133,Z5464,Z2133,Z2133⟩,⟨(R u113 Z2934 113),(R Z6636 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z293,(R Z4122 u14 14),Z293,Z293⟩,⟨(R u29 Z1507 29),(R Z4857 u8 8),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),(R Z5950 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3054,(R Z6808 u68 68),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4265,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1756,(R Z5099 u14 14),Z1756,Z1756⟩,⟨(R u113 Z2513 113),Z6148,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3314 u120 120),(R Z7154 u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z1005,Z4580,Z1005,Z1005⟩,⟨Z1936,Z5211,Z1936,Z1936⟩,⟨Z2678,Z6426,Z2678,Z2678⟩,⟨Z3614,Z7589,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3878,Z7834,(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1412 u75 75),(R Z4799 u8 8),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R (R Z2188 u74 74) u108 108),Z5544,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2982,Z6668,Z2982,Z2982⟩⟩,⟨⟨(R u103 Z333 103),(R Z4144 u14 14),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1557 29),(R Z4886 u8 8),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2361 109),(R (R Z6001 u68 68) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u92 Z3091 92),(R (R Z6849 u68 68) u108 108),(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4332,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1799,(R Z5121 u14 14),Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R Z6202 u74 74),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,(R Z7312 u75 75),Z3335,Z3335⟩⟩,⟨⟨(R u24 Z1107 24),Z4651,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1968,Z5292,Z1968,Z1968⟩,⟨(R u56 Z2745 56),Z6540,(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3649,Z7733,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z3988 u8 8),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u92 (R u76 Z1455 76) 92),(R Z4817 u8 8),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R (R Z2239 u75 75) u108 108),Z5656,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z2999,(R Z6700 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4171 u14 14),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1595 93),(R Z5060 u14 14),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2421 109),Z6030,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3195,(R (R Z6866 u68 68) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z930,Z4384,Z930,Z930⟩,⟨Z1828,(R Z5142 u14 14),Z1828,Z1828⟩,⟨(R u49 Z2579 49),(R (R Z6268 u75 75) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3388,(R (R Z7387 u64 64) u75 75),Z3388,Z3388⟩⟩,⟨⟨(R u24 Z1155 24),Z4703,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2021 103),Z5328,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2784 u120 120),(R Z6568 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3724,(R Z7765 u64 64),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R Z7797 u108 108),(R u65 Z19 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R Z4766 u8 8) u14 14),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u103 Z2065 103),Z5388,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6608,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z281,(R Z4028 u8 8),Z281,Z281⟩,⟨(R u93 Z1492 93),(R Z4842 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z5751,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3038,(R (R Z6766 u68 68) u75 75),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4227,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1733,(R Z5085 u14 14),Z1733,Z1733⟩,⟨(R u49 Z2493 49),(R Z6098 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3263,(R (R Z7021 u64 64) u108 108),Z3263,Z3263⟩⟩,⟨⟨Z985,Z4535,Z985,Z985⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5181 u14 14),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u56 Z2645 56),Z6390,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3501,Z7542,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7818 u108 108),(R u1 Z38 1)⟩,⟨(R u92 Z1344 92),(R Z4784 u8 8),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2151,Z5512,Z2151,Z2151⟩,⟨Z2949,(R Z6646 u108 108),Z2949,Z2949⟩⟩,⟨⟨Z297,(R Z4128 u14 14),Z297,Z297⟩,⟨(R u93 Z1530 93),(R Z4862 u8 8),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2328 109),(R (R Z5962 u68 68) u74 74),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3073 u64 64),(R Z6812 u68 68),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4277,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1761,(R Z5103 u14 14),Z1761,Z1761⟩,⟨(R u113 Z2517 113),Z6158,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,(R Z7207 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u92 Z1024 92),Z4587,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1945,Z5224,Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z6434,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,(R Z7598 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,Z7844,(R u1 Z91 1)⟩,⟨(R u92 Z1443 92),(R Z4803 u8 8),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2198,Z5556,Z2198,Z2198⟩,⟨Z2986,Z6676,Z2986,Z2986⟩⟩,⟨⟨(R u103 Z342 103),(R Z4151 u14 14),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1567 29),(R Z4891 u8 8),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2365 109),(R Z6006 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3105,(R Z6854 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z894,Z4344,Z894,Z894⟩,⟨(R u103 Z1810 103),(R Z5126 u14 14),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2551 113),(R Z6212 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3352,(R (R Z7331 u64 64) u75 75),Z3352,Z3352⟩⟩,⟨⟨Z1127,Z4663,Z1127,Z1127⟩,⟨Z1973,Z5300,Z1973,Z1973⟩,⟨(R u56 Z2750 56),Z6548,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3668,(R Z7741 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z3993 u8 8),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z4823 u8 8),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨Z2244,Z5662,Z2244,Z2244⟩,⟨Z3009,(R Z6712 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R Z483 u12 12),(R Z4180 u14 14),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z5064 u14 14),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨Z2435,Z6048,Z2435,Z2435⟩,⟨Z3206,(R Z6870 u68 68),Z3206,Z3206⟩⟩,⟨⟨Z934,Z4415,Z934,Z934⟩,⟨Z1832,(R Z5147 u14 14),Z1832,Z1832⟩,⟨(R u49 Z2589 49),(R Z6278 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3422,(R Z7395 u75 75),Z3422,Z3422⟩⟩,⟨⟨Z1187,Z4727,Z1187,Z1187⟩,⟨(R u103 Z2025 103),Z5338,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 Z2789 56),(R Z6576 u108 108),(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3732,Z7770,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R Z7801 u108 108),(R u65 Z23 65)⟩,⟨(R u93 Z1286 93),(R Z4770 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z5405,Z2083,Z2083⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6616,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z285,(R Z4038 u8 8),Z285,Z285⟩,⟨(R u93 Z1496 93),(R Z4847 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),Z5799,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,(R (R (R Z6778 u64 64) u68 68) u75 75),Z3045,Z3045⟩⟩,⟨⟨Z724,Z4244,Z724,Z724⟩,⟨Z1737,(R Z5089 u14 14),Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z6130,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3296,Z7087,Z3296,Z3296⟩⟩,⟨⟨(R u24 Z990 24),Z4551,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u45 Z1880 45),(R Z5192 u14 14),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2652,Z6410,Z2652,Z2652⟩,⟨Z3519,(R Z7546 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7824 u108 108),(R u1 Z42 1)⟩,⟨Z1380,(R Z4789 u8 8),Z1380,Z1380⟩,⟨Z2158,Z5526,Z2158,Z2158⟩,⟨Z2962,(R (R Z6652 u64 64) u108 108),Z2962,Z2962⟩⟩,⟨⟨Z314,(R Z4134 u14 14),Z314,Z314⟩,⟨(R u93 Z1534 93),(R Z4867 u8 8),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2332 45),(R Z5978 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6840 u68 68),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4294,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1786 u39 39),(R Z5109 u14 14),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2522,(R Z6168 u64 64),Z2522,Z2522⟩,⟨Z3323,(R Z7270 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z1065,Z4599,Z1065,Z1065⟩,⟨Z1950,Z5245,Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z6444,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3635,(R Z7612 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3950,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R Z4808 u8 8),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨Z2210,Z5574,Z2210,Z2210⟩,⟨Z2991,Z6684,Z2991,Z2991⟩⟩,⟨⟨Z347,(R Z4156 u14 14),Z347,Z347⟩,⟨(R u93 Z1581 93),(R Z4896 u8 8),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),(R Z6014 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6858 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z908,Z4362,Z908,Z908⟩,⟨Z1820,(R Z5132 u14 14),Z1820,Z1820⟩,⟨(R u113 Z2555 113),(R Z6224 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3359,(R (R Z7369 u64 64) u75 75),Z3359,Z3359⟩⟩,⟨⟨(R Z1142 u88 88),Z4672,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2004 103),Z5313,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2770,Z6556,Z2770,Z2770⟩,⟨Z3677,(R Z7747 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3999 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1472 29),(R Z4827 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2250,Z5691,Z2250,Z2250⟩,⟨Z3018,(R (R Z6730 u64 64) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z528,(R Z4186 u14 14),Z528,Z528⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5071 u14 14),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6068,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,(R (R Z6877 u64 64) u68 68),Z3211,Z3211⟩⟩,⟨⟨Z958,Z4443,Z958,Z958⟩,⟨Z1836,(R Z5154 u14 14),Z1836,Z1836⟩,⟨(R u113 Z2602 113),Z6362,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,Z7495,Z3462,Z3462⟩⟩,⟨⟨(R Z1197 u88 88),(R (R Z4752 u8 8) u14 14),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2029 103),Z5352,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2827 103),Z6584,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3741,(R Z7776 u108 108),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R Z7807 u64 64),(R u65 Z27 65)⟩,⟨(R u93 Z1299 93),(R Z4774 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z5428,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2921 113),(R Z6628 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z289,(R Z4043 u8 8),Z289,Z289⟩,⟨(R u29 Z1501 29),(R Z4852 u8 8),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z5851,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3049,(R Z6800 u68 68),Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4252,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1752,(R Z5093 u14 14),Z1752,Z1752⟩,⟨(R u113 Z2509 113),Z6138,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3309,(R Z7136 u64 64),Z3309,Z3309⟩⟩,⟨⟨(R u24 Z996 24),Z4566,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u109 Z1906 109),Z5207,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2674,Z6418,Z2674,Z2674⟩,⟨Z3589,Z7552,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z61,Z3873,(R Z7830 u108 108),Z61⟩,⟨(R u92 Z1391 92),(R Z4794 u8 8),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5535,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2975,Z6660,Z2975,Z2975⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4139 u14 14),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1553,(R Z4873 u8 8),Z1553,Z1553⟩,⟨(R u109 Z2356 109),(R Z5994 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3083,(R Z6845 u68 68),Z3083,Z3083⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4316,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1791 u39 39),(R Z5114 u14 14),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),(R Z6194 u74 74),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,(R (R Z7282 u64 64) u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1082 93),Z4615,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,Z5261,Z1962,Z1962⟩,⟨Z2731,Z6534,Z2731,Z2731⟩,⟨Z3642,Z7618,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3982 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R Z4813 u8 8),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨Z2232,Z5596,Z2232,Z2232⟩,⟨Z2995,Z6692,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z394 80),(R Z4166 u14 14),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1591 93),(R Z4903 u8 8),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6022 u68 68),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3158,(R (R Z6862 u64 64) u68 68),Z3158,Z3158⟩⟩,⟨⟨Z924,Z4378,Z924,Z924⟩,⟨Z1824,(R Z5137 u14 14),Z1824,Z1824⟩,⟨Z2575,(R Z6254 u75 75),Z2575,Z2575⟩,⟨Z3380,(R (R Z7380 u75 75) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z1147 u88 88),Z4684,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2013 103),Z5318,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2780,Z6564,Z2780,Z2780⟩,⟨Z3712,Z7754,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z266,(R Z4008 u8 8),Z266,Z266⟩,⟨(R u93 Z1484 93),(R Z4832 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2259,Z5718,Z2259,Z2259⟩,⟨Z3028,(R Z6743 u68 68),Z3028,Z3028⟩⟩,⟨⟨(R Z534 u12 12),Z4196,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5075 u14 14),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2470 80),Z6080,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3237,(R (R Z6883 u64 64) u68 68),Z3237,Z3237⟩⟩,⟨⟨Z967,Z4496,Z967,Z967⟩,⟨Z1845,(R Z5159 u14 14),Z1845,Z1845⟩,⟨(R u113 Z2612 113),Z6371,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3488,Z7523,Z3488,Z3488⟩⟩,⟨⟨(R u24 Z1203 24),(R (R Z4756 u8 8) u14 14),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u56 Z2044 56),Z5372,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2831,Z6592,Z2831,Z2831⟩,⟨Z3760,(R Z7780 u108 108),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33647 ok33647)
